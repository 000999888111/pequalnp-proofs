import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130318__k13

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

def s1_T : Nat := 0x606060606060606
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8,16,32,64,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c]]
def s1_P1 : List (List Nat) := []
def s1_D1 : List (List Nat) := decS s1_W 2 [5514802]
set_option maxHeartbeats 0 in
theorem s1_I1 : LevelN true s1_T 1 s1_D1 := levelStep_fast (nl := 0) (nx := []) (decH s1_P1 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_X1 := toC16 s1_D1
set_option maxHeartbeats 0 in
theorem s1_N1 : 2 = s1_D1.length := by decide +kernel
def s1_P2 : List (List Nat) := [[1,0]]
def s1_D2 : List (List Nat) := decS s1_W 4 [0x163501340230233]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 2) (nx := s1_X1) (decH s1_P2 3 [1]) s1_cfg s1_I1 s1_N1 rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 4 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[1,0,2,3]]
def s1_D3 : List (List Nat) := decS s1_W 1 [531]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 4) (nx := s1_X2) (decH s1_P3 4 [12816]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0x1a1a1a1a1a1a1a1a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b0]]
def s2_P1 : List (List Nat) := []
def s2_D1 : List (List Nat) := decS s2_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s2_I1 : LevelN true s2_T 1 s2_D1 := levelStep_fast (nl := 0) (nx := []) (decH s2_P1 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_X1 := toC16 s2_D1
set_option maxHeartbeats 0 in
theorem s2_N1 : 2 = s2_D1.length := by decide +kernel
def s2_P2 : List (List Nat) := [[0,1]]
def s2_D2 : List (List Nat) := decS s2_W 4 [0x1063150310431303]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 2) (nx := s2_X1) (decH s2_P2 2 [16]) s2_cfg s2_I1 s2_N1 rfl (by decide +kernel)
def s2_X2 := toC16 s2_D2
set_option maxHeartbeats 0 in
theorem s2_N2 : 4 = s2_D2.length := by decide +kernel
def s2_P3 : List (List Nat) := [[2,3,0,1]]
def s2_D3 : List (List Nat) := decS s2_W 1 [4611]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 4) (nx := s2_X2) (decH s2_P3 4 [12816]) s2_cfg s2_I2 s2_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0x18a018a018a018a
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s3_y0 : SliceProp true s3_R s3_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_y1 : SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_y0,s3_y1,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,128,256]
def s3_QM : List Nat := [1,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaa00aa00aa00aa,0x5500550055005500,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xeecceecceecceecc,0xf0a0f0a0f0a0f0a,0x3322332233223322,0xfaf0faf0faf0faf0]]
def s3_P3 : List (List Nat) := []
def s3_D3 : List (List Nat) := decS s3_W 5 [0x3019412009413804,0x129204325441]
set_option maxHeartbeats 0 in
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P3 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_X3 := toC16 s3_D3
set_option maxHeartbeats 0 in
theorem s3_N3 : 5 = s3_D3.length := by decide +kernel
def s3_P4 : List (List Nat) := [[0,1,5,2,6,4,3]]
def s3_D4 : List (List Nat) := decS s3_W 4 [0x3205132045132065,0x13205571]
set_option maxHeartbeats 0 in
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep_fast (nl := 5) (nx := s3_X3) (decH s3_P4 10 [0x2615021403]) s3_cfg s3_I3 s3_N3 rfl (by decide +kernel)
def s3_X4 := toC16 s3_D4
set_option maxHeartbeats 0 in
theorem s3_N4 : 4 = s3_D4.length := by decide +kernel
def s3_P5 : List (List Nat) := [[0,1,2,4,3,5]]
def s3_D5 : List (List Nat) := decS s3_W 1 [78340]
set_option maxHeartbeats 0 in
theorem s3_I5 : LevelN true s3_T 5 s3_D5 := levelStep_fast (nl := 4) (nx := s3_X4) (decH s3_P5 8 [0x10543210]) s3_cfg s3_I4 s3_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_I5 (by decide +kernel)
def s4_T : Nat := 0x8282828282828282
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,128]
def s4_QM : List Nat := [1,4,8,16,32,64]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0x8888888888888888,0x2222222222222222]]
def s4_P1 : List (List Nat) := []
def s4_D1 : List (List Nat) := decS s4_W 2 [5514082]
set_option maxHeartbeats 0 in
theorem s4_I1 : LevelN true s4_T 1 s4_D1 := levelStep_fast (nl := 0) (nx := []) (decH s4_P1 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_X1 := toC16 s4_D1
set_option maxHeartbeats 0 in
theorem s4_N1 : 2 = s4_D1.length := by decide +kernel
def s4_P2 : List (List Nat) := [[1,0]]
def s4_D2 : List (List Nat) := decS s4_W 4 [0x2063205310431033]
set_option maxHeartbeats 0 in
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := levelStep_fast (nl := 2) (nx := s4_X1) (decH s4_P2 3 [1]) s4_cfg s4_I1 s4_N1 rfl (by decide +kernel)
def s4_X2 := toC16 s4_D2
set_option maxHeartbeats 0 in
theorem s4_N2 : 4 = s4_D2.length := by decide +kernel
def s4_P3 : List (List Nat) := [[2,3,0,1]]
def s4_D3 : List (List Nat) := decS s4_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep_fast (nl := 4) (nx := s4_X2) (decH s4_P3 4 [12816]) s4_cfg s4_I2 s4_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_I3 (by decide +kernel)
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P2 : List (List Nat) := []
def s5_D2 : List (List Nat) := decS s5_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s5_I2 : LevelN true s5_T 2 s5_D2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_I2 (by decide +kernel)
def s6_T : Nat := 0x8ea08ea08ea08ea
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s6_y0 : SliceProp true s6_R s6_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_y0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64,128,2048]
def s6_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s6_P4 : List (List Nat) := [[0]]
def s6_D4 : List (List Nat) := decS s6_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s6_I4 : LevelN true s6_T 4 s6_D4 := levelStep_fast (nl := 0) (nx := []) (decH s6_P4 1 [0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_I4 (by decide +kernel)
def s7_T : Nat := 0xe8e8e8e8e8e8e8e8
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128]
def s7_QM : List Nat := [1,2,4,16]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s7_P3 : List (List Nat) := []
def s7_D3 : List (List Nat) := decS s7_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_I3 (by decide +kernel)
def s8_T : Nat := 0xe8eae8eae8eae8ea
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6,7,11,13,14,15],[0,2,4,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64,128,2048,8192,16384,32768]
def s8_QM : List Nat := [1,4,16,256,512,1024,4096]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P4 : List (List Nat) := [[0]]
def s8_D4 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := levelStep_fast (nl := 0) (nx := []) (decH s8_P4 1 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_I4 (by decide +kernel)
def s9_T : Nat := 0x88a288a288a288a2
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem s9_y0 : SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,4,[3,2,1],true) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_y0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,5,7,11,15],[0,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,32,128,2048,32768]
def s9_QM : List Nat := [1,4,8,16,64,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P4 : List (List Nat) := [[0]]
def s9_D4 : List (List Nat) := decS s9_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s9_I4 : LevelN true s9_T 4 s9_D4 := levelStep_fast (nl := 0) (nx := []) (decH s9_P4 1 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_I4 (by decide +kernel)
def s10_T : Nat := 0xacacacacacacacac
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128]
def s10_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s10_P2 : List (List Nat) := []
def s10_D2 : List (List Nat) := decS s10_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s10_I2 : LevelN true s10_T 2 s10_D2 := levelStep_fast (nl := 0) (nx := []) (decH s10_P2 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_I2 (by decide +kernel)
def s11_T : Nat := 0xa8c8a8c8a8c8a8c8
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s11_y0 : SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s11_B s10_B s10_L (by decide +kernel)
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_y0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,2048,8192,32768]
def s11_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P4 : List (List Nat) := [[0]]
def s11_D4 : List (List Nat) := decS s11_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s11_I4 : LevelN true s11_T 4 s11_D4 := levelStep_fast (nl := 0) (nx := []) (decH s11_P4 1 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_I4 (by decide +kernel)
def s12_T : Nat := 0xeae8eae8eae8eae8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,4,16,256,1024,4096]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P4 : List (List Nat) := [[0]]
def s12_D4 : List (List Nat) := decS s12_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep_fast (nl := 0) (nx := []) (decH s12_P4 1 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_I4 (by decide +kernel)
def s13_T : Nat := 0xa8c8fcc4a8c8fcc4
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11),(4,2,18)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xcccccccccccccccc,6,[4,3,2,0],true),(0xf000f000f000f,4,[1,0,4],false),(0xc0c0c0c0c0c0c0c,4,[4,3,0],true),(0x5555555555555555,5,[1,2,3,4],false),(0xffff0000ffff,5,[1,2,3,0],false),(0xf0f0f0f0f0f0f0f,5,[1,0,3,4],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0x5050505050505050,3,[1,3,4],false),(0xcc00cc00cc00cc,4,[0,4,2],true),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xaaaa0000aaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s13_y0 : SliceProp true s13_R s13_T (0xcccccccccccccccc,6,[4,3,2,0],true) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y1 : SliceProp true s13_R s13_T (0xf000f000f000f,4,[1,0,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y2 : SliceProp true s13_R s13_T (0xc0c0c0c0c0c0c0c,4,[4,3,0],true) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y3 : SliceProp true s13_R s13_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y4 : SliceProp true s13_R s13_T (0xffff0000ffff,5,[1,2,3,0],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y5 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,5,[1,0,3,4],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y6 : SliceProp true s13_R s13_T (0xf0f00000f0f00000,3,[0,1,3],false) := mkSlice (w := 20) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y7 : SliceProp true s13_R s13_T (0x5050505050505050,3,[1,3,4],false) := mkSlice (w := 4) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y8 : SliceProp true s13_R s13_T (0xcc00cc00cc00cc,4,[0,4,2],true) := mkSlice (w := 2) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y9 : SliceProp true s13_R s13_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y10 : SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y11 : SliceProp true s13_R s13_T (0xaaaa0000aaaa,4,[1,2,3],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_y0,s13_y1,s13_y2,s13_y3,s13_y4,s13_y5,s13_y6,s13_y7,s13_y8,s13_y9,s13_y10,s13_y11,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(3,[]),(1,[]),(4,[]),(9,[]),(6,[]),(10,[]),(11,[]),(8,[]),(5,[]),(2,[]),(0,[]),(2,[(1,0,1)]),(2,[(3,1,2)]),(0,[(2,0,3)]),(1,[(0,0,1)]),(0,[(0,0,3),(1,4,2)]),(0,[(0,0,3),(1,4,1)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(1,0,3),(2,4,2)]),(0,[(1,0,3),(2,4,1)]),(0,[(3,0,3),(2,0,3)]),(0,[(3,0,3)]),(1,[(2,0,2)]),(4,[(0,0,3)]),(3,[(2,1,2)]),(1,[(2,0,1)]),(1,[(0,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,6,7,10,11,12,13,14,15,19,22,23,27,29,31],[0,1,3,4,5,8,9,16,17,18,20,21,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,64,128,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,0x8000000,0x20000000,0x80000000]
def s13_QM : List Nat := [1,2,8,16,32,256,512,65536,131072,262144,1048576,2097152,16777216,33554432,67108864,0x10000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 29 29 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0x5555000055550000,0xcc00cc00cc00cc,0xaaaa0000aaaa,0xf000f000f000f000,0xf000f000f000f0,0xaa00aa00aa00aa,0xffffff00ffffff00,0xc0c0c0c0c0c0c0c0,0xffffaaaaffffaaaa,0xaaaa0000aaaa0000,0xcc00cc00cc00cc00],[0xff55ff00ff55ff00,0xccc0ccc0ccc0ccc,0x30f030f030f030f0,0xc0c0c0c0c0c0c0c,0xff0fff00ff0fff00,0xfa00fa00fa00fa,0x8888888888888888,0xcccc0000cccc,0xfff0fff0fff0fff0,0xff00ffccff00ffcc,0xff88ff88ff88ff88,0xfffff0f0fffff0f0,0xa0a0a0a0a0a0a0a,0xff00aa00ff00aa,0x8888cccc8888cccc,0xff0aff0aff0aff0a],[0xffaaff00ffaaff00,0xff00f000ff00f0,0xf5f5f0f0f5f5f0f0,0x4444444444444444,0xfafafafafafafafa,0xf000f000f000f00,0xf0f00000f0f0000,0xffaaffaaffaaffaa,0xcccc0000cccc0000,0xff000000ff0000,0xfcf0fcf0fcf0fcf0,0xcc44cc44cc44cc44,0xc4c4c4c4c4c4c4c4,0xccccc0c0ccccc0c0,0xcccccc00cccccc00,0xfafaf0f0fafaf0f0],[0xf0f0a0a0f0f0a0a,0xc000cc00c000cc,0xcc0ccc00cc0ccc00,0xcc04cc04cc04cc04,0xc800c800c800c8,0xf800f800f800f8,0x55f500f055f500f0,0xf000fc00f000fc,0xaa00aa00aa00aa00,0xff000000ff00,0xf0f00000f0f0,0x5500550055005500,0xff000000ff000000,0x5050505050505050,0xa0a0a0a0a0a0a0a0,0xf0f00000f0f00000],[0xffffa0a0ffffa0a0,0xaaaa0a0aaaaa0a0a,0xcc88cc88cc88cc88,0xc0c0ccccc0c0cccc,0xffffaa00ffffaa00,0xaaaaffaaaaaaffaa,0xaaaa00aaaaaa00aa,0xffff00f0ffff00f0,0xaaaafafaaaaafafa,0xf0f0f000f0f0f00,0xfa00fa00fa00fa00,0xf0faf0faf0faf0fa,0xffccff00ffccff00,0x4444cccc4444cccc,0xf000ff00f000ff00,0xc8c8c8c8c8c8c8c8],[0xcccc8888cccc8888,0xc000c000c000c,0xaafaaafaaafaaafa,0xff44ff44ff44ff44,0xcc00cccccc00cccc,0x55ff000055ff0000,0xf8f8f8f8f8f8f8f8,0xaa0aaa0aaa0aaa0a,0xf0fff0f0f0fff0f0,0xfcfcf0f0fcfcf0f0,0x5f5f00005f5f0000,0xf0f0fcfcf0f0fcfc,0xf0a0f0a0f0a0f0a,0xf4f4f4f4f4f4f4f4,0xff0f0000ff0f0000,0xffc8ffc8ffc8ffc8],[0xff88ffccff88ffcc,0xffccff88ffccff88,0xc0c0c0ccc0c0c0cc,0xf555f000f555f000,0x3f3f2a2a3f3f2a2a,0xffccffc0ffccffc0,0xc400c400c400c4,0x4400cc004400cc,0xcc08cc08cc08cc08,0xc0c4c0c4c0c4c0c4,0xcc88cc00cc88cc00,0xc0c0c4c4c0c0c4c4,0xcc00cc44cc00cc44,0xcc00c000cc00c0,0xc0c8c0c8c0c8c0c8,0xcc44cc00cc44cc00],[0xd5d5c0c0d5d5c0c0,0xffc0ffccffc0ffcc,0xffc4ffc4ffc4ffc4,0xaaccee00aaccee,0xff44ffccff44ffcc,0xcc008800cc0088,0xc4c4c0c0c4c4c0c0,0xc8c8c0c0c8c8c0c0,0x8800cc008800cc,0xcc00cc0ccc00cc0c,0xc0ccc0c0c0ccc0c0,0xdd55cc00dd55cc00,0xfff0aaa0fff0aaa,0x5f550f005f550f00,0x33ff22aa33ff22aa,0x7777770077777700],[0xff0faa0aff0faa0a,0xff0fff0aff0fff0a,0xfa00f000fa00f0,0xeaeac0c0eaeac0c0,0xf500f000f500f0,0xfc00f000fc00f0,0xf400f400f400f4,0xeeaacc00eeaacc00,0xaafa00f0aafa00f0,0xfaaaf000faaaf000]]
def s13_P4 : List (List Nat) := []
def s13_D4 : List (List Nat) := decS s13_W 7 [0x5541589754059975,0x950a105195291a10,0x7537912895379029,266459]
set_option maxHeartbeats 0 in
theorem s13_I4 : LevelN true s13_T 4 s13_D4 := levelStep_fast (nl := 0) (nx := []) (decH s13_P4 0 []) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_X4 := toC16 s13_D4
set_option maxHeartbeats 0 in
theorem s13_N4 : 7 = s13_D4.length := by decide +kernel
def s13_P5 : List (List Nat) := [[0,9,5,11,7,2,1,29,8,30,31,32,33,15,4,34],[6,3,35,16,20,22,21,13,26,12,17]]
def s13_D5x0 : List (List Nat) := decS s13_W 32 [0x1069576361d41026,0x25996371d410264,0xd41026346b802634,0x80576348027b6381,0x1028b62918025641,0x109b263b91026634,0x9b263b91028b63b9,0x676341091d263410,0x4a634a1d10264105,0x1d631a4105631802,0x63c1d4102634102b,0x4102e1d634102d1d,0x2d263410f1d263,0x2d26341012d26341,0x663413925a634102,0x26318051963102c9,0x34125a66341032d]
set_option maxHeartbeats 0 in
theorem s13_I5x0 : LevelN true s13_T 5 s13_D5x0 := levelStep_fast (nl := 7) (nx := s13_X4) (decH s13_P5 40 [0xb9301a9783937043,0x401425231209c904,0x59101016321949d9,5]) s13_cfg s13_I4 s13_N4 rfl (by decide +kernel)
def s13_D5x1 : List (List Nat) := decS s13_W 32 [0x10242d6493402996,0x52d263410ab2634,0x62d2641039576341,0x692634103b563410,0x8963791026637910,0x2629410519634125,0x634172d026379180,0x93412896310ab2c9,0xd41026382d410264,0x102634102a2d6392,0x2634102c2d63b2d4,0x30a1021963410d2d,0x4102bb637a102096,0x2f2d63410e2d263,0x3d26341003d26341,0x26349a0392634101,0x6410258a634123d0,0x29410d95]
set_option maxHeartbeats 0 in
theorem s13_I5x1 : LevelN true s13_T 5 s13_D5x1 := levelStep_fast (nl := 7) (nx := s13_X4) (decH s13_P5 26 [0x6940986933920401,0x1905101292301352]) s13_cfg s13_I4 s13_N4 rfl (by decide +kernel)
def s13_D5x2 : List (List Nat) := decS s13_W 32 [0x4102b563102c9bb6,0x243d63410233d63,0x2563410253d6341,0x63d634102cb6341b,0x96410519e9634102,0x64104b2562910250,0x31024a09631028a6,0x3d41026373d41026,0x2598964105b25638,0x293d634102db6341,0x3d6341a3d0263410,0x534102c3d634102b,0x5349a020963102cb,0x9634102eb63102eb,0x6340299763791020,0x36a4105634102d3d,0x1050976341e3d026,4]
set_option maxHeartbeats 0 in
theorem s13_I5x2 : LevelN true s13_T 5 s13_D5x2 := levelStep_fast (nl := 7) (nx := s13_X4) (decH s13_P5 37 [0x1089024296492079,0x792f9e9102199596,0x990425072100a289,4]) s13_cfg s13_I4 s13_N4 rfl (by decide +kernel)
def s13_D5x3 : List (List Nat) := decS s13_W 9 [0x3412897636a10266,0x10f3d262931a1026,0x1802631050919634,0x102634025999637a,0xa4102563404d]
set_option maxHeartbeats 0 in
theorem s13_I5x3 : LevelN true s13_T 5 s13_D5x3 := levelStep_fast (nl := 7) (nx := s13_X4) (decH s13_P5 10 [0x62981a21619093]) s13_cfg s13_I4 s13_N4 rfl (by decide +kernel)
def s13_D5 : List (List Nat) := ((s13_D5x0 ++ s13_D5x1) ++ (s13_D5x2 ++ s13_D5x3))
theorem s13_I5 : LevelN true s13_T 5 s13_D5 := (LevelN_append (LevelN_append s13_I5x0 s13_I5x1) (LevelN_append s13_I5x2 s13_I5x3))
def s13_X5 := toC16 s13_D5
set_option maxHeartbeats 0 in
theorem s13_N5 : 105 = s13_D5.length := by decide +kernel
def s13_P6 : List (List Nat) := [[0,7,2,5,8,10,1,3,4,6,9,13,12,11,14,25],[15,86,24,38,124,84,50,65,102,51,80,58,36,37,101,129],[71,30,62,92,44,68,69,72,119,98,94,109,75,126,70,57],[131,61,120,32,39,83,27,67,82,133,56,89,47,127,35,46],[103,28,21,105,91,60,108,122,125,130,16,33,116,104,20,66],[76,40,41,48,43,64,128,77,93,74,73,79,29,34,45,97],[42,90,19,95,96,49,59,78,31,63,22,99,115,52,17,54],[88,85,111,110,114,132,18,23,87,81,113,123,106,118,117,112],[53,55,107,100,121]]
def s13_D6x0 : List (List Nat) := decS s13_W 32 [0x5379410267c41025,0x2534109c2634108c,0x253410ac26341b0,0x263ea4102a97bc41,0x534102097734102b,0xcc53b91025341289,0x39273410dc53410,0xfc5ec4102549341,0x2673410200d6341,0x95341025a9734ba1,0x2534102da6734029,0x73420d1026310d10,0x4103b26341025909,0x3102c9530a410263,0xd41026341039257,0x240d629310209633,13328]
set_option maxHeartbeats 0 in
theorem s13_I6x0 : LevelN true s13_T 6 s13_D6x0 := levelStep_fast (nl := 105) (nx := s13_X5) (decH s13_P6 277 [0x4960ddaca0925825,0x8257019019faea89,0x2414190191414252,0x5a970d9951240b30,0x4050902482499151,0x947874290291b640,0xb2b24b9130101012,0x9190d80d3915b4b3,0x2624248242103903,0x525825a0d3197324,0x2020720b0d490151,0x506b409c96092020,0xb9b8b7b419050350,0x3214142bb78a947a,0x923232349c0d3232,0xcb78009019d0d030,0xddb5eb6db656504,0x96096fb45737d9e,0x21434319319340c8,0xd129129001d29f0d,0x9609192c1c491911,0x414140390394178e,0x213390f931339339,0x10a21d20]) s13_cfg s13_I5 s13_N5 rfl (by decide +kernel)
def s13_D6x1 : List (List Nat) := decS s13_W 32 [0x41060d263150d025,0x802196341070d263,0x802573410280d631,0x692731a41026341,0xd549341026749341,0x963b941026341090,0x6341069257341051,0x934180273a0d4102,0x12a966341025ca74,0xb0d2634104b2634,0x24a64102c0d5341,0x19e972a410256341,0xb26341025a634102,0x2563410d95634105,0x57534102c9629410,0xd102634102567410,0x31020919634d0]
set_option maxHeartbeats 0 in
theorem s13_I6x1 : LevelN true s13_T 6 s13_D6x1 := levelStep_fast (nl := 105) (nx := s13_X5) (decH s13_P6 341 [0xc931d79517951414,0x404011a41d232151,0xd40430404042a030,0xb593a2a609ea4751,0x379043c64644a785,0x278b373744c64379,0x392151541a3761d3,0xb61621212a971dbb,0x7a06a2a5a1416131,0xab0b8a609ca281d1,0xd140290294141478,0x235c2a1d32733b91,0x25420786097b1d6c,0xac1d8c57c8096096,0x14141901918c5859,0x19019d1d9c1a1214,0x101012101ac6c9c1,0xfb0103e1dbc07c80,0x59789f1d2025a134,0x80900907cc591c09,0x66943948439039dc,0x3c35966946956959,0x14169aa059696696,0xf94adc87a131aa8,0x292121202d29c921,0x12d0e9161616126b,0x968947b903aba8a,0x3796535badacc487,0x9032d22d32793535,0xa029029302902912,662]) s13_cfg s13_I5 s13_N5 rfl (by decide +kernel)
def s13_D6x2 : List (List Nat) := decS s13_W 32 [0xa4102634102a90b7,0x31802637a4102636,0x10e0d5341053a629,0xb102634f0d102634,0xfa27341025097346,0x73401d10263f9410,0x418025973f941025,0x1025e96341802773,0x49a1026341028a64,0x209734106925973,0x7734106927749341,0x26410211d5341026,0x4103925973421d10,0x102aa73410392773,0x7b63410231d63f94,0x62934102d9734102,0xa34102673441d102,0x51d410252]
set_option maxHeartbeats 0 in
theorem s13_I6x2 : LevelN true s13_T 6 s13_D6x2 := levelStep_fast (nl := 105) (nx := s13_X5) (decH s13_P6 283 [0x942dfc2ec6262353,0x62d52d1737362d94,0xa31019019cb00d0a,0x2136eceb31343404,0x4972d02025625131,0x10d382d10d312020,0x719a2d792d3220d3,0x96a4fa1930d78609,0x2050508723753f9b,0x4c2d03232315b2d0,0xbd2d009400d1920d,0x8184be2d3a313132,0x5a1315941580c01,0xc80282f2d499a009,0xd04903d2c0840d2b,0x9223d0313d02330,0xac233d32736097b0,0x25ba1619b08a101,0x9553d43d02050505,0xe910100919063d9,0x2073d49009620095,0x83d50d0202102010,0x4c105c50d01293d0,0x50096aaa3d36734,0x489a13b3d0205051,22107149]) s13_cfg s13_I5 s13_N5 rfl (by decide +kernel)
def s13_D6x3 : List (List Nat) := decS s13_W 3 [0x4102197341023a67,0x341025967293]
set_option maxHeartbeats 0 in
theorem s13_I6x3 : LevelN true s13_T 6 s13_D6x3 := levelStep_fast (nl := 105) (nx := s13_X5) (decH s13_P6 16 [0x107a132fc609d946,614564]) s13_cfg s13_I5 s13_N5 rfl (by decide +kernel)
def s13_D6 : List (List Nat) := ((s13_D6x0 ++ s13_D6x1) ++ (s13_D6x2 ++ s13_D6x3))
theorem s13_I6 : LevelN true s13_T 6 s13_D6 := (LevelN_append (LevelN_append s13_I6x0 s13_I6x1) (LevelN_append s13_I6x2 s13_I6x3))
def s13_X6 := toC16 s13_D6
set_option maxHeartbeats 0 in
theorem s13_N6 : 99 = s13_D6.length := by decide +kernel
def s13_P7 : List (List Nat) := [[7,2,8,10,4,1,11,0,5,3,6,9,65,19,18,72],[83,64,92,126,110,68,112,73,47,125,127,69,113,90,77,123],[50,86,121,118,105,75,106,66,96,76,36,48,93,107,14,97],[89,57,104,101,82,87,116,43,117,102,111,53,38,59,35,80],[37,52,33,49,91,67,122,74,39,41,42,62,51,88,56,45],[31,34,71,40,61,32,119,115,55,84,109,30,103,58,63,120],[81,79,99,78,108,70,98,44,124,29,114,54,94,60,100,95],[23,85,46]]
def s13_D7 : List (List Nat) := decS s13_W 32 [0x3410219634102fb6,0x6341026634106926,0x634102aa634102d9,0x26341020c6341802,0xc634102ca634ba10,0xc634102da6341021,0x963ea41026341022,0x2634102e9634102a,0x56341024c6343c10,0xa263410392634102,0xb6493410263410f,0x962a34102634102,0x3a6341025c634102,0x2763410259634102,0xc0263f9410263410,0x293410263416]
set_option maxHeartbeats 0 in
theorem s13_I7 : LevelN true s13_T 7 s13_D7 := levelStep_fast (nl := 99) (nx := s13_X6) (decH s13_P7 688 [0x525126c025c41252,0x5450518c7c52512,0x8979202172169515,0x15119101a9017991,0xac9c16e9d9c9b916,0x3219252161610914,0x1a20af9324209392,0x27a6a3235a4a3a2a,0x5605452cc53bc565,0xa0373237368a5253,0x30602ec03dc06029,0x925219202aa36020,0xfc26eadacaba8922,0xfa22922920924229,0x241241210d5200d0,0x931320d030103041,0xd40d030d101350f,0x7120914121511915,0x370d5360d01210b8,0xd0480d0304341341,0x7a3130b0d1a0d90,0x201020120103013,0x1202c0d01b210202,0x393231935305d0d0,0xa32b87271b234309,0xd46454043b82325,0x7902080362f0d43e,0x24243423836464b4,0xb030303013020120,0x121d09111d01d095,0x8b7b09696b8a1909,0x9bea4b094ae92b5b,0x16151191cbbb0bab,0x610914168bfbebdb,0x6241d0331d060161,0x9849eb0203020c30,0xc8ca4951d402ac94,0x271d010461d01041,0x3b21040191d81d0,0x45bb407070370101,0x347373a1d46a3130,0x1c1d191b1d414104,0x1d091e1d4131d1d5,0xc13ab3c1c2c9913f,0x35312d0302d41354,0x132d5022d5351351,0xa31816b515150545,0xd42d059081810800,0xb0505050162d0152,0x2c7ba01ab959759d,0xb7b0404040404040,0x3c7da03ad972d7f,0x219b87151191aa27,0x3091412820c39121,0x20801029a030130,0x82d42821045cb4a9,0x404292d4144c1fa2]) s13_cfg s13_I6 s13_N6 rfl (by decide +kernel)
def s13_X7 := toC16 s13_D7
set_option maxHeartbeats 0 in
theorem s13_N7 : 32 = s13_D7.length := by decide +kernel
def s13_P8 : List (List Nat) := [[33,11,34,54,37,55,46,29,42,30,41,56,50,57,47,48],[43,31,32,49,44,35,58,53,38,59,52,39,40,45,60,36],[51]]
def s13_D8 : List (List Nat) := decS s13_W 1 [3412005]
set_option maxHeartbeats 0 in
theorem s13_I8 : LevelN true s13_T 8 s13_D8 := levelStep_fast (nl := 32) (nx := s13_X7) (decH s13_P8 33 [0x9291909876543210,0x9a99989796959493,0xa2a1a0af9e9d9c9b,0x7a6a5a4a3]) s13_cfg s13_I7 s13_N7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_I8 (by decide +kernel)
def s14_T : Nat := 0xa8dca8dca8dca8dc
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x3333333333333333,4,[2,0,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0x3333333333333333,4,[2,0,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,6,7,11,13,15],[0,1,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,64,128,2048,8192,32768]
def s14_QM : List Nat := [1,2,32,256,512,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P4 : List (List Nat) := [[0]]
def s14_D4 : List (List Nat) := decS s14_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 0) (nx := []) (decH s14_P4 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_I4 (by decide +kernel)
def s15_T : Nat := 0x8fa08fa08fa08fa
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,2048]
def s15_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P3 : List (List Nat) := []
def s15_D3 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_I3 : LevelN true s15_T 3 s15_D3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_I3 (by decide +kernel)
def s16_T : Nat := 0xa88aa88aa88aa88a
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s16_y0 : SliceProp true s16_R s16_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_y0,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,7,11,13,15],[0,2,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,128,2048,8192,32768]
def s16_QM : List Nat := [1,4,16,32,64,256,512,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P4 : List (List Nat) := [[0]]
def s16_D4 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_I4 : LevelN true s16_T 4 s16_D4 := levelStep_fast (nl := 0) (nx := []) (decH s16_P4 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_I4 (by decide +kernel)
def s17_T : Nat := 0xaac8ffc4aac8ffc4
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,2,18)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xcccccccccccccccc,6,[4,3,2,0],true),(0xf0f0f0f0f0f0f0f,5,[0,3,1,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xff00ff00ff00ff,5,[1,2,0,4],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0xf000f000f000f,4,[1,0,4],false),(0x5050505050505050,3,[1,3,4],false),(0xcc00cc00cc00cc,4,[0,4,2],true)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0xcccccccccccccccc,6,[4,3,2,0],true) := mkSlice (w := 2) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y1 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,5,[0,3,1,4],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y2 : SliceProp true s17_R s17_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y3 : SliceProp true s17_R s17_T (0xff00ff00ff00ff,5,[1,2,0,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y4 : SliceProp true s17_R s17_T (0xf0f00000f0f00000,3,[0,1,3],false) := mkSlice (w := 20) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y5 : SliceProp true s17_R s17_T (0xf000f000f000f,4,[1,0,4],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y6 : SliceProp true s17_R s17_T (0x5050505050505050,3,[1,3,4],false) := mkSlice (w := 4) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y7 : SliceProp true s17_R s17_T (0xcc00cc00cc00cc,4,[0,4,2],true) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,s17_y1,s17_y2,s17_y3,s17_y4,s17_y5,s17_y6,s17_y7,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(1,[]),(5,[]),(6,[]),(3,[]),(7,[]),(0,[]),(0,[(2,0,3)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(0,[(2,0,3),(3,0,3)]),(0,[(3,0,3)]),(0,[(1,0,3),(2,4,1)]),(0,[(1,0,3),(2,4,2)]),(0,[(1,0,3)]),(0,[(0,0,3),(1,4,1)]),(0,[(0,0,3),(1,4,2)]),(0,[(0,0,3)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(0,[(3,2,3)]),(0,[(1,2,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,6,7,8,9,10,11,12,13,14,15,19,22,23,25,27,29,31],[0,1,3,4,5,16,17,18,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,0x8000000,0x20000000,0x80000000]
def s17_QM : List Nat := [1,2,8,16,32,65536,131072,262144,1048576,2097152,16777216,67108864,0x10000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 23 23 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x5555000055550000,0xcc00cc00cc00cc,0xf000f000f000f0,0xaaaa0000aaaa,0xffffaaaaffffaaaa,0xaaaa0000aaaa0000,0xffaaffaaffaaffaa,0xff000000ff0000,0xff55ff00ff55ff00,0xaa00aa00aa00aa,0xfff0fff0fff0fff0],[0xffffff00ffffff00,0xfafaf0f0fafaf0f0,0xf0f0a0a0f0f0a0a,0xff00ffaaff00ffaa,0xfafafafafafafafa,0xf0f00000f0f0000,0xfffff0f0fffff0f0,0xa0a0a0a0a0a0a0a,0xff550000ff550000,0xaaffaaaaaaffaaaa,0x55000000550000,0x5555550055555500,0xff00aa00ff00aa,0xffaa0000ffaa0000,0xffaaff00ffaaff00,0xff0faa0aff0faa0a],[0xff0fff0aff0fff0a,0x5555aaaa5555aaaa,0xaafa00f0aafa00f0,0xfa00f000fa00f0]]
def s17_P4 : List (List Nat) := [[0]]
def s17_D4 : List (List Nat) := decS s17_W 12 [0x1526a03152089165,0x1996503578527a03,0x2494165a90435520,0x752039a150438a55,0x56852031aa524931,4]
set_option maxHeartbeats 0 in
theorem s17_I4 : LevelN true s17_T 4 s17_D4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P4 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_X4 := toC16 s17_D4
set_option maxHeartbeats 0 in
theorem s17_N4 : 12 = s17_D4.length := by decide +kernel
def s17_P5 : List (List Nat) := [[0,2,26,3,34,32,1,23,29,27,14,11,28,5,17,33],[24,13,25,30,16,31]]
def s17_D5 : List (List Nat) := decS s17_W 27 [0x904313962031576,0x2f90431622904356,0x6249043162089315,0x620430a162690315,0x6204311a60920317,0x6790431560920416,0x6204313a6204312a,0x5043153962043559,0x5852041566203199,0x1786229043196043,0x119662a904316203,0x431624a04316204,0x416862031197625a,32]
set_option maxHeartbeats 0 in
theorem s17_I5 : LevelN true s17_T 5 s17_D5 := levelStep_fast (nl := 12) (nx := s17_X4) (decH s17_P5 51 [0x158690759602495,0x9190689010093791,0x9029a90438091909,0xb91037392204293,19601]) s17_cfg s17_I4 s17_N4 rfl (by decide +kernel)
def s17_X5 := toC16 s17_D5
set_option maxHeartbeats 0 in
theorem s17_N5 : 27 = s17_D5.length := by decide +kernel
def s17_P6 : List (List Nat) := [[0,3,4,1,6,2,8,5,32,18,19,37,42,25,20,45],[33,49,40,41,29,23,34,38,48,31,43,24,12,26,22,9],[46,28,15,39,36,30,10,21,27,47,44,35]]
def s17_D6 : List (List Nat) := decS s17_W 15 [0x20b9431620431596,0x2290431620431c96,0x1752043156204165,0x2043162690315203,0x2043162043139609,0x43119620431e96d9,0x9204316204318620,7]
set_option maxHeartbeats 0 in
theorem s17_I6 : LevelN true s17_T 6 s17_D6 := levelStep_fast (nl := 27) (nx := s17_X5) (decH s17_P6 191 [0x931314a031311931,0x1015a0101011912,0x131010120106a201,0x4807a31591594939,0xa750560998979691,0x6a90202294906288,0x54545e9d92c9b999,0x41b9021c91a0af94,0xaa050a0799a06031,0x2a40148ca3ba072a,0x10da101201040e9,0x92010101010ea01,0x3920926270b25fa2,0x71b03af92690920,0xb03d91a0893aa903,4210754]) s17_cfg s17_I5 s17_N5 rfl (by decide +kernel)
def s17_X6 := toC16 s17_D6
set_option maxHeartbeats 0 in
theorem s17_N6 : 15 = s17_D6.length := by decide +kernel
def s17_P7 : List (List Nat) := [[7,3,24,34,26,23,35,31,36,28,27,30,29,33,25,37],[32]]
def s17_D7 : List (List Nat) := decS s17_W 1 [2114325]
set_option maxHeartbeats 0 in
theorem s17_I7 : LevelN true s17_T 7 s17_D7 := levelStep_fast (nl := 15) (nx := s17_X6) (decH s17_P7 19 [0x9119009876543210,0x79695949392]) s17_cfg s17_I6 s17_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_I7 (by decide +kernel)
def s18_T : Nat := 0x8fefa0008fefa
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,19],[0,2,8,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,524288]
def s18_QM : List Nat := [1,4,256,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s18_P5 : List (List Nat) := [[0]]
def s18_D5 : List (List Nat) := decS s18_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s18_I5 : LevelN true s18_T 5 s18_D5 := levelStep_fast (nl := 0) (nx := []) (decH s18_P5 1 [0]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_I5 (by decide +kernel)
def s19_T : Nat := 0xacfcacfcacfcacfc
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s19_QM : List Nat := [1,2,256,512,4096,16384]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P3 : List (List Nat) := [[0]]
def s19_D3 : List (List Nat) := decS s19_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s19_I3 : LevelN true s19_T 3 s19_D3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P3 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_I3 (by decide +kernel)
def s20_T : Nat := 0xaaa8aac8aaa8aac8
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s20_y0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_y0,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,6,7,9,11,13,15,19,21,23,25,27,29,31],[0,1,2,4,5,8,10,12,14,16,17,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,64,128,512,2048,8192,32768,524288,2097152,8388608,33554432,0x8000000,0x20000000,0x80000000]
def s20_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384,65536,131072,262144,1048576,4194304,16777216,67108864,0x10000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s20_P5 : List (List Nat) := [[0]]
def s20_D5 : List (List Nat) := decS s20_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s20_I5 : LevelN true s20_T 5 s20_D5 := levelStep_fast (nl := 0) (nx := []) (decH s20_P5 1 [0]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_I5 (by decide +kernel)
def s21_T : Nat := 0x2fe02fe02fe02fe
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s21_y0 : SliceProp true s21_R s21_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_y0,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512]
def s21_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P3 : List (List Nat) := [[0]]
def s21_D3 : List (List Nat) := decS s21_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s21_I3 : LevelN true s21_T 3 s21_D3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P3 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_I3 (by decide +kernel)
def s22_T : Nat := 0xaaacaaacaaacaaac
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s22_y0 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s22_B s10_B s10_L (by decide +kernel)
theorem s22_Y : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨s22_y0,by simp⟩
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Y (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s22_PM s22_QM (toC16 s22_t.cuts) (toC16 (s22_t.kws.map mkKwM)) := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P3 : List (List Nat) := [[0]]
def s22_D3 : List (List Nat) := decS s22_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s22_I3 : LevelN true s22_T 3 s22_D3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P3 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_I3 (by decide +kernel)
def s23_T : Nat := 0xa8a8fcdca8a8fcdc
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13),(4,2,18)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x3333333333333333,5,[2,0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s23_y0 : SliceProp true s23_R s23_T (0x3333333333333333,5,[2,0,3,4],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
theorem s23_Y : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_y0,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,6,7,10,11,12,13,14,15,19,21,23,27,29,31],[0,1,5,8,9,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Y (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,64,128,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,0x8000000,0x20000000,0x80000000]
def s23_QM : List Nat := [1,2,32,256,512,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,0x10000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s23_PM s23_QM (toC16 s23_t.cuts) (toC16 (s23_t.kws.map mkKwM)) := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s23_P5 : List (List Nat) := [[0]]
def s23_D5 : List (List Nat) := decS s23_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s23_I5 : LevelN true s23_T 5 s23_D5 := levelStep_fast (nl := 0) (nx := []) (decH s23_P5 1 [0]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_I5 (by decide +kernel)
def s24_T : Nat := 0xfeeafeeafeeafeea
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s24_y0 : SliceProp true s24_R s24_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
theorem s24_Y : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨s24_y0,by simp⟩
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Y (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s24_QM : List Nat := [1,4,16,256]
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s24_PM s24_QM (toC16 s24_t.cuts) (toC16 (s24_t.kws.map mkKwM)) := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P4 : List (List Nat) := [[0]]
def s24_D4 : List (List Nat) := decS s24_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s24_I4 : LevelN true s24_T 4 s24_D4 := levelStep_fast (nl := 0) (nx := []) (decH s24_P4 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_I4 (by decide +kernel)
def s25_T : Nat := 0xfeeafeeefeeafeee
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s25_y0 : SliceProp true s25_R s25_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s25_B s24_B s24_L (by decide +kernel)
theorem s25_Y : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨s25_y0,by simp⟩
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,19,21,22,23,25,26,27,28,29,30,31],[0,4,8,16,18,20,24])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Y (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s25_QM : List Nat := [1,16,256,65536,262144,1048576,16777216]
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 127 25 7 128 0x1020408102040810204081020408102040810204081 0x7fffffffffffffffffffffffffffffffffffffffffff s25_PM s25_QM (toC16 s25_t.cuts) (toC16 (s25_t.kws.map mkKwM)) := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s25_P5 : List (List Nat) := [[0]]
def s25_D5 : List (List Nat) := decS s25_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s25_I5 : LevelN true s25_T 5 s25_D5 := levelStep_fast (nl := 0) (nx := []) (decH s25_P5 1 [0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_I5 (by decide +kernel)
def stop_T : Nat := 0xfffefaaa33733222
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,0,16),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,9,[5,4,2,3,1],false),(0xff00ff00ff00ff,8,[5,4,2,0,1],false),(0xff000000ff0000,6,[1,0,2,5],true),(0x55000000550000,4,[1,5,2],true),(0xf0000000f0000,4,[1,0,5],true),(0xffffffff,6,[4,2,0,3,1],false),(0x5555555500000000,5,[4,2,3,1],false),(0x5050505050505050,4,[5,4,3,1],false),(0x505050505050505,5,[4,5,3,1],false),(0x1111111111111111,5,[4,2,3,5],false),(15728880,3,[4,0,1],false),(0xcccccccccccccccc,6,[5,4,2,0,3],false),(0xc000c000c000c0,3,[5,4,0],false),(0xf0f0f0f0,4,[4,0,3,1],false),(0xc0c0c0c0c0c0c0c0,4,[5,4,0,3],false),(0xf000f000f000f,5,[5,0,4,1],false),(0xf0f0f0f0f0f0f0f,6,[5,0,4,3,1],false),(0x3333333300000000,5,[0,2,3,4],false),(0x3333333333333333,6,[0,4,2,3,5],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0x5555555555555555,9,[5,4,2,3,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[5,4,2,0,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0xff000000ff0000,6,[1,0,2,5],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0x55000000550000,4,[1,5,2],true) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0xf0000000f0000,4,[1,0,5],true) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xffffffff,6,[4,2,0,3,1],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0x5555555500000000,5,[4,2,3,1],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0x5050505050505050,4,[5,4,3,1],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0x505050505050505,5,[4,5,3,1],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0x1111111111111111,5,[4,2,3,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (15728880,3,[4,0,1],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[5,4,2,0,3],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xc000c000c000c0,3,[5,4,0],false) := mkSlice (w := 6) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0xf0f0f0f0,4,[4,0,3,1],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[5,4,0,3],false) := mkSlice (w := 6) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0xf000f000f000f,5,[5,0,4,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[5,0,4,3,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0x3333333300000000,5,[0,2,3,4],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0x3333333333333333,6,[0,4,2,3,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(4,[]),(10,[]),(14,[]),(12,[]),(13,[]),(11,[]),(5,[]),(18,[]),(6,[]),(2,[]),(16,[]),(15,[]),(2,[(2,0,3)]),(9,[]),(8,[]),(7,[]),(2,[(0,0,3)]),(2,[(1,0,3)]),(1,[]),(1,[(3,0,4)]),(2,[(2,0,3),(3,0,3)]),(2,[(3,0,3)]),(3,[]),(2,[(1,0,3),(2,4,2)]),(2,[(0,0,3),(1,4,2)]),(0,[]),(1,[(3,2,4)]),(1,[(1,0,2)]),(1,[(1,0,4)]),(1,[(1,2,4)]),(1,[(2,0,2)]),(0,[(0,1,2),(3,0,4),(1,6,2)]),(0,[(1,2,4),(0,5,1),(3,0,4)]),(1,[(0,0,4)]),(0,[(1,0,2),(2,5,3),(0,1,6)]),(0,[(3,2,4),(1,5,3),(2,1,6)]),(0,[(2,0,2),(3,5,1),(3,0,4)]),(0,[(1,2,4),(3,0,4)]),(0,[(3,0,4),(2,1,4)]),(0,[(3,2,4),(1,5,3)]),(0,[(2,0,2),(3,0,4)]),(0,[(3,1,2),(0,0,4),(1,6,2)]),(0,[(3,1,2),(1,0,4),(2,6,2)]),(4,[(1,0,1)]),(0,[(0,0,1),(3,0,4)]),(0,[(0,1,2),(3,0,4),(3,6,1)]),(0,[(1,0,2),(2,5,3)]),(0,[(0,0,2),(1,5,4)]),(4,[(3,1,2)]),(0,[(2,0,2),(3,5,1)]),(0,[(0,0,1),(1,5,2)]),(0,[(2,2,4),(3,5,0)]),(0,[(2,2,4),(1,5,0)]),(0,[(3,0,4),(0,1,2),(2,0,4)]),(0,[(1,2,4),(0,5,1)]),(0,[(2,1,4),(1,5,2)]),(0,[(1,0,2),(0,5,1)]),(0,[(0,1,4),(1,5,2)]),(0,[(0,0,4),(3,5,1)]),(0,[(3,0,1),(1,5,2)]),(0,[(0,0,4),(1,5,2)]),(0,[(3,0,4),(1,5,2)]),(0,[(3,0,4),(3,5,1)]),(0,[(1,0,4),(0,5,1)]),(0,[(1,0,4),(2,5,2)]),(0,[(0,0,2),(3,5,4)]),(0,[(3,2,4),(3,5,1)]),(0,[(1,0,4),(0,1,2)]),(0,[(2,1,4),(1,5,2),(3,3,6)]),(0,[(2,1,2),(3,0,4)]),(0,[(3,0,4),(2,0,4)]),(0,[(0,1,2),(0,0,4)]),(0,[(0,1,2),(2,0,4)]),(0,[(1,0,4),(0,1,2),(2,5,6)]),(0,[(0,1,2),(3,0,4)]),(0,[(3,0,4),(1,5,2),(0,1,6)]),(0,[(0,0,4),(0,1,2),(1,5,6)]),(1,[(3,0,4),(2,0,4),(1,5,6)]),(0,[(0,2,4),(1,2,4),(3,5,6)]),(1,[(3,0,4),(2,0,4)]),(0,[(0,0,4),(1,5,2),(0,1,6)]),(0,[(2,1,2),(1,2,4)]),(0,[(0,0,1),(1,5,2),(3,3,6)]),(0,[(3,0,1)]),(0,[(3,0,4),(0,1,2),(1,5,6)]),(0,[(1,0,4),(1,3,4),(0,6,1)]),(0,[(2,0,4)]),(0,[(0,0,4)]),(0,[(3,0,4)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(1,2,4),(1,1,3)]),(0,[(0,1,4)]),(0,[(2,2,4)]),(0,[(0,0,2)]),(0,[(0,2,4),(1,2,4)]),(0,[(3,2,4)]),(0,[(0,2,4)]),(0,[(2,1,4)]),(0,[(0,0,1)]),(1,[(2,0,4)]),(1,[(1,0,4),(2,5,2)]),(0,[(3,2,4),(1,5,3),(0,1,6)]),(1,[(0,0,4),(1,5,2)]),(0,[(0,0,4),(2,0,2),(3,6,1)]),(0,[(0,1,2)]),(0,[(1,2,4),(3,0,4),(2,5,6)]),(0,[(1,0,4)]),(0,[(1,2,4)]),(0,[(2,1,2)]),(0,[(1,0,2),(2,5,3),(2,1,6)]),(2,[(0,0,3),(1,4,1)]),(0,[(1,3,4),(0,5,1)]),(0,[(1,3,4),(0,5,0)]),(1,[(0,1,2),(0,0,4),(1,5,6)]),(0,[(2,2,4),(3,5,0),(2,1,6)]),(0,[(1,3,4),(2,5,0)]),(0,[(1,0,4),(1,5,2),(3,3,6)]),(0,[(1,2,4),(2,5,0)]),(0,[(1,2,4),(1,1,3),(0,6,2)]),(0,[(2,2,4),(3,5,0),(1,3,6)]),(0,[(3,0,4),(2,0,4),(1,6,2),(3,3,7)]),(0,[(1,3,4),(2,5,2)]),(0,[(2,0,4),(1,5,2),(3,3,6)]),(0,[(2,2,4),(1,5,0),(0,1,6)]),(0,[(2,2,4),(1,5,0),(3,3,6)]),(0,[(1,0,4),(2,5,2),(2,1,6)]),(0,[(1,3,4),(3,2,5),(2,2,3)]),(0,[(3,2,4),(1,5,3),(3,0,4)]),(0,[(3,2,4),(1,5,3),(1,0,4)]),(0,[(1,1,3),(2,5,2)]),(0,[(0,0,4),(1,0,2),(2,6,3)]),(0,[(3,2,4),(1,5,3),(2,2,4)]),(0,[(1,2,4),(0,5,0)]),(0,[(1,2,4),(3,2,4)]),(0,[(2,0,2),(1,5,4)]),(0,[(2,0,2),(1,5,3)]),(0,[(2,0,3),(3,5,1)]),(0,[(1,2,4),(0,1,2)]),(0,[(2,0,3),(1,5,2)]),(0,[(0,0,1),(1,5,4)]),(0,[(1,2,4),(2,2,4),(1,6,0)]),(0,[(1,2,4),(3,1,2)]),(0,[(2,1,4),(1,5,0)]),(0,[(2,0,3),(1,5,4)]),(2,[(1,0,3),(2,4,1)]),(0,[(2,1,4),(3,5,0)]),(0,[(0,0,1),(1,5,3)]),(0,[(2,1,4),(1,5,3)]),(0,[(2,0,1),(1,5,4)]),(0,[(0,0,2),(1,5,4),(3,3,6)]),(0,[(1,1,4),(0,5,0)]),(0,[(1,2,4),(2,5,3)]),(0,[(0,0,2),(1,5,4),(0,1,6)]),(0,[(1,1,4),(2,5,0)]),(0,[(2,1,3),(1,2,4),(2,6,3)]),(0,[(1,0,4),(1,1,3),(0,6,2)]),(0,[(1,0,4),(2,5,3),(2,2,3)]),(0,[(1,1,3),(0,5,2),(1,0,4),(2,7,3)]),(0,[(1,0,4),(2,2,3)]),(0,[(1,0,4),(1,1,3),(2,6,2)]),(0,[(1,1,3),(1,0,4),(2,6,3)]),(0,[(1,0,4),(1,1,3),(0,5,6)]),(0,[(1,0,4),(2,1,3)]),(0,[(1,0,4),(2,1,3),(0,5,6)]),(0,[(1,0,4),(2,5,3)]),(0,[(3,0,4),(2,0,4),(3,6,1),(1,3,7)]),(0,[(1,0,4),(1,2,3)]),(0,[(1,0,4),(2,5,3),(2,1,6)]),(0,[(1,0,4),(1,1,3)]),(0,[(1,0,4),(2,2,3),(2,5,6)]),(0,[(1,0,4),(1,1,2)]),(0,[(1,0,4),(2,5,2),(1,3,6)]),(0,[(2,1,4),(3,5,0),(3,0,1)]),(0,[(2,1,4),(1,5,0),(0,0,1)]),(0,[(1,0,4),(2,1,2)]),(0,[(2,1,4),(3,5,0),(1,0,3)]),(0,[(1,0,4),(3,1,2),(2,5,6)]),(0,[(2,1,4),(3,5,0),(1,0,2),(2,7,3)]),(0,[(1,0,4),(3,1,2)]),(0,[(1,0,4),(1,1,2),(0,5,6)]),(0,[(1,0,4),(1,1,2),(2,6,3)]),(0,[(2,1,4),(3,5,0),(1,3,6)]),(0,[(2,1,4),(3,5,0),(1,0,2)]),(0,[(3,0,4),(2,0,4),(1,6,2),(0,1,7)]),(0,[(3,0,4),(2,0,4),(1,5,6),(3,3,7)]),(0,[(0,0,1),(2,5,4),(3,0,4),(1,6,7)]),(0,[(3,0,4),(2,0,4),(1,5,6),(0,1,7)]),(0,[(0,0,1),(2,5,4),(1,3,6),(3,0,4)]),(0,[(0,0,1),(2,5,4),(1,3,6)]),(0,[(0,0,1),(2,5,4),(1,2,6),(3,0,4),(3,3,7)]),(0,[(0,0,1),(2,5,4),(1,2,6),(3,0,4)]),(0,[(3,0,4),(2,0,4),(1,6,2)]),(0,[(0,0,1),(2,5,4),(3,0,4)]),(0,[(3,0,4),(2,0,4),(1,6,3)]),(0,[(3,0,4),(2,0,4),(1,6,3),(3,2,7)]),(0,[(0,0,1),(2,5,4)]),(0,[(2,0,1),(1,5,2)]),(0,[(3,0,4),(2,0,4),(1,6,3),(0,1,7)]),(0,[(3,0,4),(2,0,4),(3,6,1)]),(0,[(3,0,4),(2,0,4),(3,6,1),(1,2,7)]),(0,[(0,0,4),(1,5,2),(3,3,6)]),(0,[(3,0,4),(1,5,3),(2,1,6)]),(0,[(3,0,4),(1,5,2),(2,2,3)]),(0,[(3,0,4),(1,5,2),(3,3,6)]),(0,[(2,1,4),(1,5,0),(3,3,6)]),(0,[(2,1,4),(1,5,0),(2,0,3)]),(0,[(3,0,4),(1,5,3)]),(0,[(3,0,4),(1,5,3),(2,2,3)]),(0,[(3,0,4),(1,5,3),(2,1,3)]),(0,[(3,0,4),(1,5,3),(0,1,6)]),(0,[(1,0,4),(0,5,1),(1,3,6)]),(0,[(3,0,4),(3,5,1),(3,1,2)]),(0,[(3,0,4),(3,5,1),(1,3,6)]),(0,[(3,0,4),(3,5,1),(1,1,3)]),(0,[(3,0,4),(3,5,1),(1,1,3),(0,7,2)]),(0,[(3,0,4),(3,5,1),(2,1,3)]),(0,[(3,0,4),(2,0,4),(1,5,6)]),(0,[(2,1,4),(1,5,0),(2,0,2)]),(0,[(3,0,4),(2,0,4),(1,5,6),(3,2,7)]),(0,[(0,0,4),(1,1,2),(2,6,3)]),(0,[(1,2,3),(0,0,4)]),(0,[(0,0,4),(2,2,3)]),(0,[(0,0,4),(2,2,3),(1,5,6)]),(0,[(0,0,4),(2,0,3),(2,2,3)]),(0,[(1,0,3),(2,1,4)]),(0,[(2,1,4),(2,0,2)]),(0,[(2,1,4),(2,0,2),(1,5,6)]),(0,[(1,1,2),(0,0,4)]),(0,[(0,0,4),(1,1,2),(3,5,6)]),(0,[(0,0,4),(1,0,4),(0,6,1)]),(0,[(2,1,4),(3,0,2)]),(0,[(0,0,4),(3,1,2)]),(0,[(0,0,4),(3,1,2),(1,5,6)]),(0,[(2,1,4),(3,0,2),(1,5,6)]),(0,[(1,0,2),(0,5,1),(2,1,4)]),(0,[(2,1,4),(1,0,2),(2,6,3)]),(0,[(0,0,4),(2,1,2)]),(0,[(2,1,4),(1,0,2),(3,5,6)]),(0,[(0,0,4),(1,0,2)]),(0,[(2,1,4),(3,0,1)]),(0,[(0,0,4),(1,5,2),(1,0,4)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,0,4),(1,5,3),(1,0,4)]),(0,[(0,0,4),(1,5,3),(2,2,3)]),(0,[(0,0,4),(1,5,3),(1,1,3)]),(0,[(0,0,4),(1,5,3),(1,1,3),(0,7,2)]),(0,[(0,0,4),(1,5,3),(0,1,6)]),(0,[(0,0,4),(1,5,3),(2,1,6)]),(0,[(2,1,4),(1,5,3),(2,0,3)]),(0,[(1,0,2),(2,1,4)]),(0,[(0,0,4),(3,5,1),(1,3,6)]),(0,[(1,0,4),(0,0,4),(3,6,1)]),(0,[(0,0,1),(2,1,4)]),(0,[(0,0,4),(1,0,4),(2,6,2)]),(0,[(0,0,4),(1,0,4),(2,6,3)]),(0,[(2,1,4),(2,0,3)]),(0,[(2,1,4),(2,0,3),(1,5,6)]),(0,[(2,1,4),(1,0,3),(3,5,6)]),(0,[(2,1,4),(3,0,4),(1,0,2),(2,7,3)]),(0,[(0,0,4),(1,0,3),(0,6,1)]),(0,[(2,1,4),(3,0,4),(2,0,3)]),(0,[(0,0,4),(2,0,3)]),(0,[(0,0,4),(2,0,3),(1,6,2)]),(0,[(0,0,4),(2,0,3),(3,6,1)]),(0,[(3,0,4),(1,0,3),(2,1,4)]),(0,[(2,1,4),(3,0,4),(2,0,2)]),(0,[(3,0,4),(1,0,2),(0,6,1),(2,1,4)]),(0,[(0,0,4),(0,0,1)]),(0,[(3,0,4),(0,0,1),(2,1,4)]),(0,[(3,0,4),(1,0,2),(2,1,4)]),(0,[(0,0,4),(0,0,1),(1,6,2)]),(0,[(2,1,4),(3,0,4),(1,5,6)]),(0,[(0,0,4),(0,0,1),(1,6,2),(3,3,7)]),(0,[(0,0,4),(0,0,1),(1,6,3)]),(0,[(0,0,4),(3,0,1)]),(0,[(0,0,4),(3,0,1),(1,6,2)]),(0,[(0,0,4),(3,0,1),(1,6,3)]),(0,[(2,2,3),(2,1,4)]),(0,[(2,1,4),(0,0,2),(1,5,6)]),(0,[(0,0,2),(2,1,4)]),(0,[(0,0,4),(1,0,2),(0,6,1)]),(0,[(0,0,4),(2,0,2)]),(0,[(0,0,4),(2,0,2),(1,6,3)]),(0,[(2,1,2),(2,1,4)]),(0,[(0,1,2),(2,1,4)]),(0,[(1,1,3),(0,0,4)]),(0,[(0,0,4),(1,1,3),(3,5,6)]),(0,[(1,0,4),(2,1,4)]),(0,[(2,1,4),(2,2,3),(1,5,6)]),(0,[(1,1,3),(0,5,2),(0,0,4)]),(0,[(0,0,4),(1,1,3),(2,6,2)]),(0,[(0,0,4),(2,1,3)]),(0,[(0,0,4),(1,0,3)]),(0,[(1,2,3),(2,1,4)]),(0,[(0,0,4),(1,0,3),(2,6,2)]),(0,[(2,1,4),(3,0,4),(3,0,1)]),(0,[(0,0,2),(1,5,4),(3,0,1)]),(0,[(0,0,1),(2,5,2)]),(0,[(0,0,1),(2,5,2),(1,3,6)]),(0,[(2,1,2),(3,5,0)]),(0,[(2,1,2),(3,5,0),(1,4,6)]),(0,[(1,1,3),(2,1,2)]),(0,[(2,1,2),(2,1,3)]),(0,[(2,1,2),(1,0,3)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,1,2),(0,0,1)]),(0,[(2,1,2),(3,0,1)]),(0,[(0,0,2),(1,5,4),(1,0,2),(2,7,3)]),(0,[(0,0,2),(1,5,4),(1,0,3)]),(0,[(2,1,2),(1,5,3),(2,0,3)]),(0,[(0,0,2),(1,5,3)]),(0,[(0,0,2),(3,5,1)]),(0,[(1,0,2),(2,5,4)]),(0,[(1,0,2),(1,1,3)]),(0,[(1,1,3),(0,5,2),(1,0,2),(2,7,3)]),(0,[(1,1,3),(1,0,2),(2,6,3)]),(0,[(1,0,2),(1,1,3),(0,5,6)]),(0,[(1,0,2),(2,1,3)]),(0,[(1,0,2),(2,5,3),(2,1,3)]),(0,[(1,0,2),(2,5,3),(1,4,6)]),(0,[(1,0,2),(2,5,3),(3,4,6)]),(0,[(0,0,1),(1,5,2),(0,1,2)]),(0,[(0,1,2),(1,5,3),(1,0,3)]),(0,[(0,1,2),(3,5,0)]),(0,[(0,1,2),(3,5,0),(1,3,6)]),(0,[(0,1,2),(3,5,0),(3,0,1)]),(0,[(0,1,2),(1,0,2),(2,6,3)]),(0,[(1,0,3),(0,1,2)]),(0,[(0,1,2),(1,0,3),(3,5,6)]),(0,[(0,1,2),(1,0,3),(2,6,2)]),(0,[(0,1,2),(2,0,3)]),(0,[(0,1,2),(2,0,3),(1,5,6)]),(0,[(2,0,3),(1,5,2),(0,1,2)]),(0,[(0,0,1),(0,1,2)]),(0,[(1,0,2),(2,5,3),(1,1,6)]),(0,[(0,1,2),(3,0,1)]),(0,[(3,0,1),(1,5,2),(0,1,2)]),(0,[(1,1,2),(2,5,3)]),(0,[(1,1,2),(0,5,0)]),(0,[(3,1,2)]),(0,[(3,1,2),(1,5,4)]),(0,[(3,1,2),(3,5,0)]),(0,[(1,0,2),(2,5,3),(3,1,2)]),(0,[(2,1,2),(1,5,4)]),(0,[(2,1,2),(1,5,4),(0,0,6)]),(0,[(2,1,2),(1,5,3)]),(0,[(0,0,1),(2,4,5)]),(0,[(2,0,3),(0,5,1)]),(0,[(1,0,3)]),(0,[(1,0,3),(2,5,4)]),(0,[(1,0,3),(2,5,2)]),(0,[(1,0,3),(2,5,2),(2,1,6)]),(0,[(1,0,3),(0,5,1)]),(0,[(2,0,3)]),(0,[(2,0,3),(1,5,4),(0,1,6)]),(0,[(2,0,3),(3,5,4)]),(0,[(2,0,3),(1,5,2),(0,1,6)]),(0,[(2,0,3),(3,5,2)]),(0,[(0,0,1),(1,5,4),(3,3,6)]),(0,[(2,1,3)]),(3,[(1,1,2)]),(0,[(0,0,1),(2,2,5)]),(0,[(1,0,1)]),(0,[(1,0,1),(2,5,4)]),(0,[(1,0,1),(2,5,2)]),(0,[(3,0,1),(1,5,4)]),(0,[(3,0,1),(1,5,2),(3,3,6)]),(0,[(3,0,1),(1,5,3)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,5,4),(3,2,6)]),(0,[(2,0,1),(1,5,4),(3,2,6),(1,3,7)]),(0,[(2,0,2),(1,5,3),(2,1,6)]),(0,[(1,0,2),(2,5,3),(3,1,6)]),(0,[(2,0,1),(1,5,4),(1,0,2),(2,7,3)]),(0,[(1,0,2),(2,0,1),(1,6,4)]),(0,[(1,0,2),(0,5,1),(1,3,6)]),(0,[(3,0,2),(1,5,4)]),(0,[(3,0,2),(1,5,3)]),(0,[(3,0,2),(3,5,1)]),(0,[(2,0,2),(1,5,4),(3,3,6)]),(0,[(2,0,2),(1,5,4),(0,1,6)]),(0,[(2,0,2),(3,5,4)]),(0,[(2,0,2),(1,5,3),(2,1,3)]),(0,[(2,0,2),(1,5,3),(0,1,6)]),(0,[(0,1,2),(1,5,3)]),(0,[(2,0,2),(1,5,1)]),(0,[(2,0,2),(3,5,1),(1,3,6)]),(0,[(1,1,3),(2,0,2)]),(0,[(2,0,2),(1,1,3),(3,5,6)]),(0,[(2,0,2),(2,1,3)]),(0,[(1,1,3)]),(0,[(1,1,3),(2,5,4)]),(0,[(1,1,3),(0,5,2)]),(0,[(1,1,3),(0,5,2),(2,4,6),(1,3,7)]),(0,[(1,1,3),(0,5,2),(1,0,6),(3,3,7)]),(0,[(1,1,3),(0,5,0)]),(0,[(3,0,4),(1,1,3),(0,6,0)]),(0,[(3,0,4),(3,1,2),(1,6,4)]),(0,[(3,0,4),(3,1,2),(3,6,0)]),(0,[(3,0,4),(0,0,1),(2,6,2)]),(0,[(0,0,2),(1,5,4),(3,0,4)]),(0,[(3,0,4),(1,0,2),(2,6,3),(3,4,7)]),(0,[(3,0,4),(2,0,2),(1,5,6)]),(0,[(3,0,4),(2,0,2),(1,6,3)]),(0,[(1,1,3),(3,0,4)]),(0,[(3,0,4),(1,1,3),(3,5,6)]),(0,[(3,0,4),(1,1,3),(2,6,4)]),(0,[(1,1,3),(0,5,2),(3,0,4)]),(0,[(1,1,3),(2,5,2),(3,0,4)]),(0,[(3,1,2),(3,0,4)]),(0,[(2,1,3),(3,0,4)]),(0,[(3,0,4),(2,0,3),(0,6,1)]),(0,[(3,0,4),(2,0,3)]),(0,[(3,0,4),(2,0,3),(1,6,2)]),(0,[(3,0,4),(2,0,3),(3,6,1)]),(0,[(3,0,4),(0,0,1),(1,5,6)]),(0,[(3,0,4),(0,0,1),(1,6,2)]),(0,[(3,0,4),(0,0,1),(1,6,2),(3,3,7)]),(0,[(3,0,4),(0,0,1),(1,6,3)]),(0,[(2,0,1),(1,5,4),(3,0,4)]),(0,[(2,0,4),(1,5,2)]),(0,[(2,2,3),(3,0,4)]),(0,[(3,0,4),(2,0,4),(2,2,3)]),(0,[(3,0,4),(1,1,2),(2,0,4)]),(0,[(3,0,4),(2,0,4),(1,1,2),(2,7,3)]),(0,[(3,0,4),(2,0,4),(3,1,2)]),(0,[(3,0,4),(2,0,4),(2,1,2)]),(0,[(3,0,4),(1,1,3),(2,0,4)]),(0,[(3,0,4),(1,1,3),(0,6,2),(2,0,4)]),(0,[(3,0,4),(2,0,4),(1,1,3),(2,7,2)]),(0,[(3,0,4),(2,0,4),(2,1,3)]),(0,[(1,2,3),(3,0,4)]),(0,[(3,0,4),(1,2,3),(3,6,0)]),(0,[(3,0,4),(2,2,3),(1,5,6)]),(0,[(2,0,4),(1,5,2),(0,1,6)]),(0,[(3,0,4),(2,2,3),(1,6,4)]),(0,[(3,0,4),(2,2,3),(3,6,0)]),(0,[(3,0,4),(2,0,3),(2,2,3)]),(0,[(3,0,4),(0,1,2),(1,6,4)]),(0,[(3,0,4),(0,1,2),(3,6,0)]),(0,[(1,1,2),(3,0,4)]),(0,[(3,0,4),(1,1,2),(3,5,6)]),(0,[(3,0,4),(1,1,2),(2,6,4)]),(0,[(1,1,2),(2,5,3),(3,0,4)]),(0,[(3,0,4),(1,1,2),(0,6,0)]),(0,[(3,0,4),(3,1,2),(1,5,6)]),(0,[(2,0,3),(1,2,5),(2,2,3)]),(0,[(2,2,3),(1,5,4)]),(0,[(2,2,3),(1,5,4),(0,1,6)]),(0,[(2,2,3),(3,5,1)]),(0,[(2,2,3),(1,0,5),(2,0,3)]),(0,[(2,2,3),(1,0,2),(2,6,3)]),(0,[(2,2,3),(3,5,0)]),(0,[(2,2,3),(3,5,0),(2,1,6)]),(0,[(2,2,3),(2,0,5),(2,0,3)]),(0,[(2,1,3),(2,2,3)]),(0,[(2,2,3),(2,0,3),(0,6,1)]),(0,[(2,0,3),(2,2,3)]),(0,[(2,0,3),(1,5,4),(2,2,3)]),(0,[(1,2,3),(3,0,1)]),(0,[(2,2,3),(2,0,3),(3,6,2)]),(0,[(2,0,3),(3,5,1),(2,2,3)]),(0,[(2,2,3),(0,0,1),(1,5,6)]),(0,[(2,2,3),(0,0,1)]),(0,[(2,2,3),(0,0,1),(1,6,2)]),(0,[(2,2,3),(3,0,1),(1,5,6)]),(0,[(2,2,3),(3,0,1)]),(0,[(2,2,3),(3,0,1),(1,6,2)]),(0,[(3,0,1),(1,5,3),(2,2,3)]),(0,[(0,1,2),(1,5,4)]),(0,[(0,1,2),(1,5,4),(3,3,6)]),(0,[(2,0,4),(1,1,3),(2,6,2)]),(0,[(2,0,4),(1,5,3)]),(0,[(2,0,4),(1,5,3),(0,1,6)]),(0,[(2,0,4),(3,5,1)]),(0,[(2,0,4),(3,5,1),(1,3,6)]),(0,[(1,2,3),(2,0,4)]),(0,[(2,0,4),(2,2,3)]),(0,[(1,1,2),(2,0,4)]),(0,[(2,0,4),(1,1,2),(2,6,3)]),(0,[(2,0,4),(3,1,2)]),(0,[(2,0,4),(2,1,2)]),(0,[(1,1,3),(2,0,4)]),(0,[(1,1,3),(0,5,2),(2,0,4)]),(0,[(3,0,4),(1,2,3),(2,0,4)]),(0,[(2,0,4),(2,1,3)]),(0,[(1,2,3),(2,5,4)]),(0,[(1,2,3),(2,5,4),(2,0,6)]),(0,[(1,2,3),(0,5,1)]),(0,[(1,2,3),(3,5,1)]),(0,[(1,2,3),(0,5,0)]),(0,[(1,2,3),(0,5,0),(1,4,6)]),(0,[(1,2,3),(3,5,0)]),(0,[(1,2,3),(3,5,0),(2,1,6)]),(0,[(1,2,3),(0,0,1)]),(0,[(1,2,3),(0,0,1),(1,6,3)]),(0,[(3,2,4),(1,5,3),(1,1,2),(0,6,7)]),(0,[(3,2,4),(1,5,3),(1,3,4)]),(0,[(1,1,4),(3,2,4),(1,6,3)]),(0,[(1,1,4),(0,5,0),(3,2,4),(1,7,3)]),(0,[(3,2,4),(1,5,3),(2,1,4)]),(0,[(3,2,4),(1,5,3),(3,0,4),(2,0,2)]),(0,[(3,2,4),(1,5,3),(3,0,4),(2,0,6)]),(0,[(3,2,4),(1,5,3),(3,0,4),(0,0,1)]),(0,[(3,2,4),(1,5,3),(1,2,6)]),(0,[(2,2,3),(3,2,4),(1,6,3)]),(0,[(3,2,4),(1,5,3),(3,2,6)]),(0,[(3,2,4),(1,5,3),(0,1,2)]),(0,[(1,1,2),(3,2,4),(1,6,3)]),(0,[(2,2,4),(3,5,0),(3,2,4),(1,7,3)]),(0,[(3,2,4),(1,5,3),(1,1,2),(3,6,7)]),(0,[(3,2,4),(1,5,3),(3,1,2)]),(0,[(2,1,2),(3,2,4),(1,6,3)]),(0,[(3,2,4),(1,5,3),(0,0,2)]),(0,[(0,0,2),(1,5,4),(3,2,4),(1,7,3)]),(0,[(3,2,4),(1,5,3),(2,0,2)]),(0,[(3,2,4),(1,5,3),(2,0,2),(1,7,4)]),(0,[(3,2,4),(1,5,3),(0,1,6),(1,2,7)]),(0,[(3,2,4),(1,5,3),(1,1,6)]),(0,[(3,2,4),(1,5,3),(1,1,3),(0,7,2)]),(0,[(3,2,4),(1,5,3),(1,1,6),(3,2,7)]),(0,[(0,0,1),(3,5,2),(1,2,4)]),(0,[(1,2,4),(1,1,3),(0,5,6)]),(0,[(1,2,4),(2,1,3)]),(0,[(1,2,4),(1,0,3)]),(0,[(1,2,4),(1,0,3),(0,5,6)]),(0,[(1,2,4),(2,0,3)]),(0,[(1,2,4),(2,0,3),(3,6,4)]),(0,[(1,2,4),(2,0,3),(1,6,2)]),(0,[(2,0,3),(3,5,2),(1,2,4)]),(0,[(1,2,4),(2,0,3),(2,5,6)]),(0,[(1,2,4),(0,0,1)]),(0,[(1,2,4),(0,0,1),(3,6,4)]),(0,[(0,0,1),(1,5,2),(1,2,4)]),(0,[(3,2,4),(1,5,3),(3,1,6)]),(0,[(1,2,4),(0,0,1),(2,5,6)]),(0,[(1,2,4),(1,0,1)]),(0,[(1,2,4),(1,0,1),(0,6,2)]),(0,[(1,0,1),(2,5,2),(1,2,4)]),(0,[(1,2,4),(1,0,1),(0,5,6)]),(0,[(1,2,4),(3,0,1)]),(0,[(1,2,4),(3,0,1),(2,5,6)]),(0,[(1,2,4),(2,0,1)]),(0,[(2,0,1),(3,5,4)]),(0,[(2,0,1),(3,5,4),(1,2,4)]),(0,[(1,2,4),(2,0,1),(2,5,6)]),(0,[(3,0,4),(0,0,1),(3,2,4)]),(0,[(3,2,4),(3,5,1),(2,0,1)]),(0,[(3,2,4),(1,5,0)]),(0,[(3,2,4),(1,5,0),(2,0,2)]),(0,[(3,2,4),(1,5,0),(3,3,6)]),(0,[(3,2,4),(1,5,0),(0,1,6)]),(0,[(3,2,4),(3,5,0)]),(0,[(3,2,4),(2,2,4),(1,6,0)]),(0,[(2,2,4),(3,5,0),(3,2,4)]),(0,[(1,1,4),(0,5,0),(3,2,4)]),(0,[(1,0,4),(3,2,4)]),(0,[(3,0,4),(2,0,2),(3,2,4)]),(0,[(3,2,4),(3,0,4),(2,0,3)]),(0,[(3,2,4),(3,5,1),(0,0,1)]),(0,[(1,2,3),(3,2,4)]),(0,[(2,2,3),(3,2,4)]),(0,[(0,1,2),(3,2,4)]),(0,[(1,1,2),(3,2,4)]),(0,[(1,1,2),(2,5,4)]),(0,[(3,2,4),(1,1,2),(2,6,4)]),(0,[(3,2,4),(1,1,2),(2,6,3)]),(0,[(3,2,4),(3,1,2)]),(0,[(2,1,2),(3,2,4)]),(0,[(0,0,2),(3,2,4)]),(0,[(0,0,2),(1,5,4),(3,2,4)]),(0,[(3,2,4),(1,5,3),(1,1,5)]),(0,[(3,2,4),(1,5,3),(0,0,6)]),(0,[(3,2,4),(1,5,3),(2,0,6)]),(0,[(3,2,4),(1,5,3),(2,0,3),(1,7,4)]),(0,[(3,2,4),(1,5,3),(0,0,1)]),(0,[(3,2,4),(1,5,3),(0,0,1),(1,7,4)]),(0,[(3,2,4),(1,5,3),(2,0,1)]),(0,[(2,0,1),(1,5,4),(3,2,4),(1,7,3)]),(0,[(3,2,4),(1,5,3),(3,0,4),(2,0,3)]),(0,[(1,2,3),(3,2,4),(1,6,3)]),(0,[(3,2,4),(1,5,3),(1,1,3)]),(0,[(3,2,4),(1,5,3),(2,1,3)]),(0,[(3,2,4),(1,5,3),(2,0,3)]),(0,[(1,1,3),(2,5,2),(1,2,4)]),(0,[(3,2,4),(1,5,3),(2,1,5)]),(0,[(3,2,4),(2,2,4),(1,5,6),(1,3,5)]),(0,[(3,3,4),(2,5,2)]),(0,[(3,3,4),(2,5,2),(2,1,6)]),(0,[(3,2,4),(3,5,3)]),(0,[(3,2,4),(3,5,3),(2,1,5)]),(0,[(3,2,4),(3,5,1),(1,0,4)]),(0,[(3,2,4),(3,5,1),(3,0,4),(0,0,1)]),(0,[(1,1,2),(3,2,4),(3,6,1)]),(0,[(2,1,2),(3,2,4),(3,6,1)]),(0,[(3,2,4),(3,5,1),(1,3,6)]),(0,[(3,0,4),(1,3,4),(1,6,2)]),(0,[(1,2,4),(3,3,4)]),(0,[(1,2,4),(0,1,4)]),(0,[(1,2,4),(3,1,4)]),(0,[(1,2,4),(3,1,4),(2,5,6)]),(0,[(1,2,4),(0,0,4)]),(0,[(1,2,4),(0,0,4),(2,5,6)]),(0,[(1,2,4),(1,0,4)]),(0,[(1,0,4),(1,2,4),(2,6,3)]),(0,[(1,0,4),(1,2,4),(0,6,1)]),(0,[(1,2,4),(3,0,4),(1,0,2)]),(0,[(1,2,4),(3,0,4),(1,0,2),(2,7,3)]),(0,[(1,2,4),(3,0,4),(2,0,2)]),(0,[(1,2,4),(2,2,4)]),(0,[(3,0,4),(1,2,4),(2,6,3)]),(0,[(3,0,4),(2,0,3),(1,2,4),(2,7,3)]),(0,[(3,0,4),(2,1,2),(2,6,4)]),(0,[(3,0,4),(2,0,2),(2,6,4),(1,5,7)]),(0,[(3,0,4),(2,0,2),(2,6,4)]),(0,[(3,0,4),(2,0,2),(2,6,4),(1,3,7)]),(0,[(3,0,4),(2,0,2),(2,6,4),(2,1,7)]),(0,[(1,2,4),(3,0,4),(1,0,3)]),(0,[(1,2,4),(3,0,4),(2,0,3)]),(0,[(1,2,4),(3,0,4),(2,0,3),(1,7,2)]),(0,[(1,2,4),(3,0,4),(0,0,1)]),(0,[(3,0,2),(0,5,4)]),(0,[(0,2,4),(3,2,4)]),(0,[(3,2,4),(2,2,4)]),(0,[(0,2,4),(2,2,4)]),(0,[(0,2,4),(1,5,3)]),(0,[(3,3,4),(0,5,2)]),(0,[(0,2,4),(0,5,1)]),(0,[(0,2,4),(3,5,1)]),(0,[(0,0,4),(0,5,2)]),(0,[(0,2,4),(1,5,0)]),(0,[(0,2,4),(1,5,0),(1,2,4)]),(0,[(0,2,4),(1,5,0),(3,3,6)]),(0,[(0,2,4),(1,5,0),(0,1,6)]),(0,[(3,0,4),(0,0,1),(1,6,2),(1,2,4)]),(0,[(0,2,4),(3,5,0)]),(0,[(0,2,4),(1,3,4)]),(0,[(0,2,4),(2,1,4)]),(0,[(0,2,4),(2,1,4),(1,5,6)]),(0,[(0,2,4),(2,0,2)]),(0,[(0,2,4),(2,0,2),(1,5,6)]),(0,[(0,2,4),(2,0,3)]),(0,[(0,2,4),(2,0,3),(1,5,6)]),(0,[(0,0,1),(0,2,4)]),(0,[(0,2,4),(0,0,1),(1,5,6)]),(0,[(1,2,4),(0,5,0),(2,1,6)]),(0,[(1,2,4),(2,0,2),(3,6,4)]),(0,[(1,2,4),(2,5,0),(2,0,2)]),(0,[(1,3,4),(1,5,2)]),(0,[(1,3,4),(1,5,2),(0,1,6)]),(0,[(1,2,4),(2,5,3),(0,1,6)]),(0,[(1,2,4),(2,5,3),(2,1,6)]),(0,[(2,0,3),(1,2,4),(2,6,3)]),(0,[(1,2,4),(0,5,1),(1,3,6)]),(0,[(1,2,4),(3,1,5)]),(0,[(2,1,2),(2,5,4)]),(0,[(2,1,2),(2,5,4),(1,3,6)]),(0,[(1,2,4),(0,5,0),(1,3,6)]),(0,[(1,2,4),(2,0,2)]),(0,[(1,2,4),(0,5,0),(1,0,3)]),(0,[(1,2,4),(0,5,0),(3,0,1)]),(0,[(1,0,4),(1,5,2)]),(0,[(1,0,4),(1,5,2),(0,1,6)]),(0,[(1,2,4),(2,5,0),(1,3,6)]),(0,[(1,2,4),(2,5,0),(2,1,6)]),(0,[(1,2,4),(2,5,0),(2,0,3)]),(0,[(1,2,4),(2,5,0),(0,0,1)]),(0,[(2,0,2),(2,5,4)]),(0,[(2,0,2),(2,5,4),(1,3,6)]),(0,[(2,0,2),(2,5,4),(2,1,6)]),(0,[(1,2,4),(1,1,2),(2,6,3)]),(0,[(1,2,4),(3,0,4),(3,0,1)]),(0,[(1,2,3)]),(0,[(1,2,3),(1,2,4)]),(0,[(1,2,3),(1,2,4),(2,6,3)]),(0,[(2,2,3)]),(0,[(2,2,3),(1,2,4)]),(0,[(2,2,3),(1,3,4),(1,6,2)]),(0,[(1,2,4),(0,1,2),(2,5,6)]),(0,[(1,1,2)]),(0,[(1,1,2),(1,2,4)]),(0,[(1,2,4),(1,1,2),(0,6,4)]),(0,[(1,1,2),(1,2,4),(0,6,1)]),(0,[(2,0,2),(3,2,4)]),(0,[(1,2,4),(3,1,2),(2,5,6)]),(0,[(2,1,2),(1,2,4),(0,6,1)]),(0,[(1,2,4),(0,0,2)]),(0,[(0,0,2),(3,5,4),(1,2,4)]),(0,[(1,2,4),(1,0,2)]),(0,[(1,2,4),(1,0,2),(0,6,4)]),(0,[(1,0,2),(1,2,4),(0,6,0)]),(0,[(1,2,4),(0,5,0),(1,0,2),(2,7,3)]),(0,[(1,2,4),(1,0,2),(2,6,3)]),(0,[(1,2,4),(3,0,2),(2,5,6)]),(0,[(3,0,2),(1,2,4)]),(0,[(0,1,4),(1,5,3)]),(0,[(3,3,4),(0,0,2),(1,5,6)]),(0,[(3,3,4),(0,0,2),(1,6,4)]),(0,[(3,3,4),(2,0,2),(1,5,6)]),(0,[(3,3,4),(2,0,2)]),(0,[(3,3,4),(2,0,2),(1,6,4)]),(0,[(0,0,1),(3,3,4)]),(0,[(3,3,4),(0,0,1),(1,5,6)]),(0,[(3,3,4),(0,0,1),(1,6,4)]),(0,[(0,1,4),(1,5,2),(1,0,4)]),(0,[(2,2,3),(0,1,4),(1,6,2)]),(0,[(0,1,4),(1,5,2),(0,1,2)]),(0,[(0,1,4),(1,5,2),(3,3,6)]),(0,[(0,0,2),(3,3,4)]),(0,[(0,1,4),(1,5,3),(1,0,4)]),(0,[(0,1,4),(1,5,3),(2,2,3)]),(0,[(0,1,4),(1,5,0)]),(0,[(0,1,4),(1,5,0),(3,3,6)]),(0,[(0,1,4),(1,5,0),(0,0,1)]),(0,[(0,1,4),(3,5,0)]),(0,[(1,0,4),(0,1,4)]),(0,[(0,1,4),(3,0,4),(2,0,2)]),(0,[(0,1,4),(3,0,4),(2,0,3)]),(0,[(3,0,4),(0,0,1),(0,1,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(3,3,4),(3,5,1)]),(0,[(1,3,4),(3,5,0)]),(0,[(1,3,4),(3,5,0),(2,1,6)]),(0,[(1,3,4),(0,0,1)]),(0,[(1,3,4),(0,0,1),(1,6,3)]),(0,[(1,3,4),(0,0,1),(2,5,6)]),(0,[(1,3,4),(3,0,1)]),(0,[(1,3,4),(3,0,1),(2,5,6)]),(0,[(3,3,4)]),(0,[(3,3,4),(1,5,2)]),(0,[(3,3,4),(1,5,2),(1,0,4)]),(0,[(3,3,4),(1,5,2),(0,1,2)]),(0,[(3,3,4),(1,5,2),(0,1,6)]),(0,[(0,1,4),(2,2,3)]),(0,[(3,3,4),(3,5,1),(1,0,4)]),(0,[(3,3,4),(1,5,0)]),(0,[(3,3,4),(1,5,0),(0,1,6)]),(0,[(3,3,4),(3,5,0)]),(0,[(1,0,4),(3,3,4)]),(0,[(3,3,4),(3,0,4),(2,0,2)]),(0,[(3,0,4),(0,0,1),(3,3,4)]),(0,[(0,1,2),(3,3,4)]),(0,[(3,3,4),(0,1,2),(1,5,6)]),(0,[(0,1,2),(1,5,3),(3,3,4)]),(0,[(2,1,2),(3,3,4)]),(0,[(2,1,4),(1,5,2),(1,0,4),(3,3,6)]),(0,[(1,1,4),(2,0,2),(2,5,6)]),(0,[(1,1,4),(2,5,0),(2,0,2)]),(0,[(1,1,4),(0,5,0),(1,2,6)]),(0,[(1,1,4),(0,5,0),(1,2,6),(3,3,7)]),(0,[(1,1,4),(2,5,0),(1,2,6)]),(0,[(3,1,4)]),(0,[(3,1,4),(1,5,2)]),(0,[(3,1,4),(1,5,0)]),(0,[(3,1,4),(3,5,0)]),(0,[(3,1,4),(2,0,2),(1,5,6)]),(0,[(2,0,2),(3,1,4)]),(0,[(2,1,4),(1,5,2),(1,0,4)]),(0,[(1,1,4),(2,0,2)]),(0,[(2,1,4),(1,5,2),(3,0,4)]),(0,[(2,1,4),(1,5,2),(3,0,4),(2,0,2)]),(0,[(2,1,4),(1,5,2),(3,0,4),(3,3,6)]),(0,[(2,2,3),(2,1,4),(1,6,2)]),(0,[(2,1,4),(1,5,2),(0,1,2)]),(0,[(2,1,4),(1,5,2),(0,0,2)]),(3,[(2,0,2)]),(0,[(2,1,4),(3,5,2)]),(0,[(2,1,4),(1,5,3),(1,0,4)]),(0,[(2,1,4),(1,5,3),(3,0,4)]),(0,[(2,1,4),(1,5,3),(3,0,4),(2,0,3)]),(0,[(2,0,3),(1,5,4),(0,1,4)]),(0,[(0,1,4),(2,2,3),(1,5,6)]),(0,[(0,1,2),(0,1,4)]),(0,[(0,1,4),(0,1,2),(1,6,4)]),(0,[(0,1,4),(2,1,2)]),(0,[(0,0,2),(0,1,4)]),(0,[(0,1,4),(0,0,2),(1,5,6)]),(0,[(0,0,2),(1,5,4),(0,1,4)]),(0,[(0,1,4),(2,0,2)]),(0,[(0,1,4),(2,0,2),(1,5,6)]),(0,[(2,0,2),(1,5,4),(0,1,4)]),(0,[(0,1,4),(2,0,3)]),(0,[(0,1,4),(2,0,3),(1,5,6)]),(0,[(1,3,4),(2,5,0),(0,0,1)]),(0,[(0,0,1),(0,1,4)]),(0,[(0,0,1),(1,5,4),(0,1,4)]),(0,[(1,1,4)]),(0,[(1,1,4),(0,5,0),(3,0,4)]),(0,[(1,1,4),(2,5,2)]),(0,[(1,1,4),(1,0,2)]),(0,[(1,1,4),(1,0,2),(2,6,3)]),(0,[(1,1,4),(0,5,0),(1,0,2),(2,7,3)]),(0,[(1,1,4),(1,0,2),(0,6,1)]),(0,[(1,0,2),(1,1,4),(0,6,0)]),(0,[(1,1,4),(1,0,2),(0,5,6)]),(0,[(2,2,4),(3,0,1),(1,5,6)]),(0,[(2,2,4),(3,5,0),(1,0,2),(2,7,3)]),(0,[(2,2,4),(3,5,0),(1,0,3)]),(0,[(2,2,4),(3,5,0),(3,0,1)]),(0,[(2,2,4),(1,0,2),(2,6,3)]),(0,[(1,0,3),(2,2,4)]),(0,[(2,2,4),(1,0,3),(3,5,6)]),(0,[(2,2,4),(2,0,3),(1,5,6)]),(0,[(2,2,4),(2,0,3)]),(0,[(2,0,3),(1,5,2),(2,2,4)]),(0,[(0,0,1),(2,2,4)]),(0,[(2,2,4),(0,0,1),(1,5,6)]),(0,[(0,0,1),(1,5,2),(2,2,4)]),(0,[(2,2,4),(3,5,0),(0,1,4)]),(0,[(2,2,4),(3,0,1)]),(0,[(1,3,4)]),(0,[(1,3,4),(1,0,4)]),(0,[(1,3,4),(1,0,4),(2,2,3)]),(0,[(1,0,4),(1,3,4),(2,6,2)]),(0,[(1,3,4),(3,0,4)]),(0,[(1,3,4),(3,0,4),(2,2,3)]),(0,[(3,0,4),(2,2,3),(1,3,4),(3,7,0)]),(0,[(3,0,4),(1,3,4),(2,6,2)]),(0,[(3,0,4),(2,0,2),(1,3,4),(2,7,2)]),(0,[(1,3,4),(3,0,4),(1,0,2)]),(0,[(3,2,4),(2,0,1),(1,5,6)]),(0,[(2,0,2),(1,5,4),(3,2,4)]),(0,[(1,1,3),(3,2,4)]),(0,[(3,2,4),(1,1,3),(3,5,6)]),(0,[(1,1,3),(0,5,2),(3,2,4)]),(0,[(1,1,3),(2,5,2),(3,2,4)]),(0,[(3,2,4),(2,1,3)]),(0,[(3,2,4),(2,0,3),(1,5,6)]),(0,[(3,2,4),(2,0,3)]),(0,[(2,0,3),(1,5,4),(3,2,4)]),(0,[(0,0,1),(3,2,4)]),(0,[(3,2,4),(0,0,1),(1,5,6)]),(0,[(0,0,1),(1,5,4),(3,2,4)]),(0,[(1,3,4),(3,0,4),(1,0,2),(2,7,3)]),(0,[(3,2,4),(2,0,1)]),(0,[(2,0,1),(1,5,4),(3,2,4)]),(0,[(2,2,4),(1,5,3)]),(0,[(1,3,4),(3,5,2)]),(0,[(1,3,4),(3,5,2),(1,0,6)]),(0,[(1,3,4),(3,5,2),(2,0,6)]),(0,[(2,2,4),(3,5,1)]),(0,[(2,2,4),(1,5,0),(2,0,3)]),(0,[(2,2,4),(1,5,0),(0,0,1)]),(0,[(2,2,4),(3,5,0),(3,0,4)]),(0,[(2,2,4),(3,5,0),(3,3,4)]),(0,[(1,3,4),(3,0,2),(2,5,6)]),(0,[(1,3,4),(0,1,2)]),(0,[(1,3,4),(0,1,2),(2,5,6)]),(0,[(2,1,2),(1,5,3),(1,3,4)]),(0,[(1,3,4),(2,1,2)]),(0,[(1,3,4),(0,0,2)]),(0,[(1,3,4),(0,0,2),(2,5,6)]),(0,[(1,3,4),(1,0,2)]),(0,[(1,3,4),(1,0,2),(2,6,3)]),(0,[(1,3,4),(0,5,0),(1,0,2),(2,7,3)]),(0,[(1,0,2),(1,3,4),(0,6,0)]),(0,[(1,3,4),(1,0,2),(0,5,6)]),(0,[(1,3,4),(3,0,2)]),(0,[(0,0,2),(1,3,4),(2,6,2)]),(0,[(1,3,4),(2,0,2)]),(0,[(1,3,4),(2,0,2),(1,6,3)]),(0,[(1,3,4),(2,0,2),(2,5,6)]),(0,[(1,3,4),(2,5,0),(2,0,2)]),(0,[(1,3,4),(3,5,1)]),(0,[(1,3,4),(0,5,0),(2,1,6)]),(0,[(1,3,4),(0,5,0),(3,0,1)]),(0,[(1,3,4),(1,5,0)]),(0,[(1,3,4),(1,5,0),(3,2,6)]),(0,[(1,3,4),(1,5,0),(0,1,6)]),(0,[(1,3,4),(2,5,0),(2,1,6)]),(0,[(1,3,4),(2,2,3)]),(0,[(1,3,4),(3,0,4),(2,0,2)]),(0,[(1,3,4),(3,0,4),(2,0,2),(1,7,3)]),(0,[(3,0,4),(1,3,4),(0,6,1)]),(0,[(3,0,4),(1,3,4),(3,6,1)]),(0,[(3,0,4),(1,3,4),(3,6,0),(1,5,7)]),(0,[(3,0,4),(1,3,4),(3,6,0)]),(0,[(3,0,4),(1,3,4),(3,6,0),(1,2,7)]),(0,[(3,0,4),(1,3,4),(3,6,0),(2,1,7)]),(0,[(1,3,4),(3,0,4),(0,0,1)]),(0,[(1,3,4),(3,0,4),(0,0,1),(1,7,3)]),(0,[(1,3,4),(3,0,4),(3,0,1)]),(0,[(1,2,3),(2,1,4),(1,6,3)]),(0,[(1,3,4),(2,2,3),(1,4,6)]),(0,[(1,3,4),(2,2,3),(2,4,6)]),(0,[(2,2,3),(1,3,4),(0,6,2)]),(0,[(1,3,4),(0,5,1),(2,2,3)]),(0,[(2,2,3),(1,3,4),(0,6,1),(1,2,7)]),(0,[(2,2,3),(1,3,4),(3,6,1)]),(0,[(1,3,4),(0,5,0),(2,2,3)]),(0,[(2,2,3),(1,3,4),(3,6,0)]),(0,[(1,3,4),(0,2,5)]),(0,[(1,3,4),(2,5,2),(2,1,6)]),(0,[(0,1,2),(1,3,4),(2,6,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,9,12,13,16,17,20,21,22,24,25,28,29,33,35,37,39,41,43,44,45,46,47,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[0,2,3,4,6,7,8,10,11,14,15,18,19,23,26,27,30,31,32,34,36,38,40,42,48])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,512,4096,8192,65536,131072,1048576,2097152,4194304,16777216,33554432,0x10000000,0x20000000,0x200000000,0x800000000,0x2000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM : List Nat := [1,4,8,16,64,128,256,1024,2048,16384,32768,262144,524288,8388608,67108864,0x8000000,0x40000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x10000000000,0x40000000000,0x1000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 897 897 33554431 39 25 33554432 0x4000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffffffff00000000,0xcccccccc,0xf0f00000f0f00000,0xf000f000f000f0,0xffffffffcccccccc,0xcccccccc00000000,0xf0f0f000f0f0f000,0xf0f0f0f00000000,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xff00ff00000000],[0x3333000033330000,0xffff000000000000,0xff000000ff0000,0x3333333300000000,0xff00ff00f000f0,0xff0cff0cff0cff0c,0xf0f00000f0f0,0xffff000033330000,0xffffff00ffffff00,0xc0c0c0c0c0c0c0c,0xfffffffff0f0f0f0,0xffff0000,0xcccc0000cccc0000,0xf0f00000f0f0000,0xfcfc0000fcfc0000,0xf0f00000ffff0000],[0xff00ff00ffccffcc,0xfff0fff0fff0fff0,0xff000000ffff0000,0xffcc0000ffcc0000,0xffffffffff00ff00,0xcc00cc00cc00cc,0xf0f0f0f0fcfcfcfc,0xf0f0f0f030303030,0xf3f30000f3f30000,0xffff0000f0f00000,0x3030303030303030,0xf0f0f0f000000000,0xf3f3f0f0f3f3f0f0,0xfffff0f0f0f0f0f0,0xf0c0f0c0f0c0f0c,0xf0fff0fff0f0f0f0],[0xff33ff00ff33ff00,0xffffff00ff00ff00,0x33333333cccccccc,0x33330000ffff0000,0xffff0000cccc0000,0xf0fffff00000000,0xfcfcccccfcfccccc,0xff0fff0fff00ff00,0xfc00fc00fc00fc,0xff00ff00ffffff00,0xff00ff00cc00cc,0xffccff00ffccff00,0xffccffccff00ff00,0xfff0ff00fff0ff00,0xfffff0f0fffff0f0,0xf0f0f0f0c0c0c0c],[0xfcfcfcfcf0f0f0f0,0xffffffff33330000,0xcccccccccccc,0xcfcfcfcf00000000,0xf0f0f000f0f0f00,0xfcfcfcfccccccccc,0xfcfcf0f0fcfcf0f0,0xf0f0f0f0fffff0f0,0x303030300000000,0xf300f000f300f0,0xff00f000f000f0,0xf300f300f000f0,0xffccffcc00000000,0xccffccffcccccccc,0xffccffcc,0xccccffff00000000],[0xfcfcfcfc00000000,0xcfcfcfcfcccccccc,0xffffcccccccccccc,0xcc00cc00cccccccc,0xfcfcfcfc,0xc0c0c0c0cccccccc,0xf3000000f30000,0xff000000f00000,0xffffff00ff33ff00,0xffff0000ffffcccc,0xffffffff30303030,0xc0c0c0ccccccccc,0xf0f0f0f0f000f00,0xcccc0000ffff0000,0xf3f3f3f300000000,0xf0fcf0fcf0fcf0fc],[0xf3f3f3f3f0f0f0f0,0x3333333330303030,0xfcfcfcfc30303030,0xf0f0f0fcccccccc,0xf0f0f0f0,0xc0c0c0c0c0c0c0c0,0xff00f000ff00f0,0xf0c0f0c0f0c0f0c0,0xf000f000f0f0f0f0,0xfffcff00fffcff00,0xfff0ff00ffffff00,0xffffccccffffcccc,0xffff00000000,0xfffffffff0f00000,0xfff00000fff00000,0xc0ccccc0c0ccccc],[0x33003300000000,0xff000000cc0000,0x33000000ff0000,0xf0000000f00000,0xffffcccc00000000,0xccccffffcccccccc,0xfcfc0000f0f00000,0xff33ff00ffffff00,0xf0f00000fcfccccc,0xf0f00000f3f30000,0xfffff0f0f3f3f0f0,0xffff0000f3f30000,0xffffff00ffccff00,0xf0f0c0c0f0f0,0xff00ff00ff0cff0c,0xf000f000f0c0f0c0],[0xff00ff00fc00fc,0xff0cff0cff00ff00,0xfffcfffcfffcfffc,0xf000f00000000,0xf0f0f0f0f0f0,0xc0c0f0f0c0c0f0f0,0xf3f3f300f3f3f300,0xff000000330000,0xf0fffff0c0ccccc,0x33330000ffffcccc,0xfcfcccccf0f00000,0xfff3ff00fff3ff00,0xc0cfcfc0c0cfcfc,0xffff0000cccccccc,0xffff0f0ff0f00000,0xffffff00f0f0f000],[0xffffff00fff0ff00,0xff000000ffcc0000,0xffcc0000ffff0000,0xffffffffcccc0000,0xffffffff0c0c0c0c,0xff0fff00ff0fff00,0xcccc0000,0xcccccccc0000cccc,0x3333000000000000,0xccccccccc0c0c0c0,0xfc000000fc0000,0xf0f0f0ff0f0f0f0,0xf0000000ff0000,0xf0f30000f0f30000,0xf0ff0000f0f00000,0x3c3c3c3c3c3c3c3c],[0xf0f00000fcfc0000,0xff0cff00ff0cff00,0xff00ff00ff0fff00,0xf000f000f0c0f0c,0xff0fff0f00000000,0xccfcccfcccfcccfc,0xff33ff33ff00ff00,0xc0c0c0c00000000,0xfffffffffcfcfcfc,0x303000003030000,0xf0f000000000000,0xc0c0c0c,0xf0fffff0000f0f0,0xf000f000fc00fc,0xfcfcfc00fcfcfc00,0xf0f0f000ffffff00],[0xfcfc0c0cfcfc0c0c,0xf000f000f0f0f00,0xffccccccffffcccc,0xf0c0f000f0c0f00,0x33ffff00000000,0xaaaaaaaaaeaeaeae,0xffaeaaaaffaeaaaa,0xffaaaaaaffafaaaa,0xff30ff30ff30ff30,0xff330000ff330000,0xf0f0000ffff0000,0xfcfc0000fcfc,0xffff0f0fffff0000,0xffff0000ff000000,0xfff0fff0ff00ff00,0xcfcf0000cfcf0000],[0xff03ff03ff00ff00,0xfcfcf0f0f0f0f0f0,0xf0f00000f0ff0000,0xf0f0f0f0f3f3f0f0,0xf0fc0000f0fc0000,0xf3f3f0f0f0f0f0f0,0xfff0f0f0fffff0f0,0xfffc0000fffc0000,0xfff00000ffff0000,0xfffcf0f0fffcf0f0,0xf0cffcc0f0cffcc,0xc0c0ccc0c0c0ccc,0xff00ff00ff33ff00,0xf0ff00fff0f00000,0xffccff00ff00ff00,0xfffffffff0f0f000],[0xf0f3f0f3f0f0f0f0,0xff0cffccff0cffcc,0xff00ff00f00000,0xf0f0f000f0c0f000,0xf030f000f0f0f000,0xcccc0000cccc,0xffffffffffff0000,0xffffcccc,0xff000000000000,0x3333ffff00000000,0x30303030f0f0f0f0,0xff33ff3300000000,0xf0f0f0f0c0c0c0c0,0x33000000330000,0xccccccccffffcccc,0xcccc0000cccccccc],[0x3333333333003300,13369548,0xffffff0cffffff0c,0xf0f000003030000,0xf0f0f0f0f0c0f0c,0xfcfcf0f0fffff0f0,0xf0f0fff00000000,0x3030000ffff0000,0x33333300ffffff00,0xfcfc0000ffff0000,0xfc00f000fc00f0,0xf3f3f0f0fffff0f0,0xf000f000ff00f0,0xccff0000cccc0000,0xfff0fff0fffcfffc,0xf000f000300030],[0xfffff0f033333030,0xffff303030303030,0xffff0f0fcccc0c0c,0xf0f03030f0f0,0xf0f0000030300000,0xcfcf0000cccc0000,0xc0c0f0f00000f0f0,0xff000000f0,0xfffff0f0fcfcf0f0,0xffffff00cccccc00,0xfcfcfcccfcfcfccc,0xf030f030f000f00,0xf0fcf0fcf0f0f0f0,0xff00ff00330000,0xf3f3f0f033330000,0xf0c0f0cffccffcc],[0xccccfcfc0000f0f0,0x330000ffff0000,0xff00ffccffccffcc,0xffccff00ffffff00,0x30ff30ff30303030,0xf3000000f00000,0xff00f000f300f0,0x33003300cc00cc,0xfff0ff00ff30ff00,0xfafaaaaababaaaaa,0xffaaaaaaffbbaaaa,0xffeeaaaaffaaaaaa,0xf0f0f0f0f000f000,0xf0f0c0c0f0f0c0c0,0xf0f00000f0f0f0f0,0xcc0ccc0ccc0ccc0c],[0xffffffff00cc00cc,0xffffffff00f000f0,0xf030f030f030f030,0x3333303033333030,0xffffccccffff0000,0xff0f0000ff0f0000,0xffff0000cccc,0xc0c00000c0c0000,0xf0f0000,0xfffff0f000000000,0xcccccccccc00cc00,0xfffffffffcfc0000,0xfffcfff0fffcfff0,0x30300000f0f0000,0xfffcfffcff00ff00,0xffcfffcfff00ff00],[0xfc00fc00cc00cc,0x30300000ffff0000,0x33ff000033330000,0xff33ff00ff00ff00,0xffccffffff00ff00,0xffffff0033333300,0x33ff00ff33330000,0x30300000f0f00000,0xfff0fff0fffffff0,0xffcc000000000000,0xf000f0ccfcccfc,0xfff0fff0ff30ff30,0xffccffcc0000ffcc,0xf0f00000c0c00000,0xc0ccccc0000cccc,0xf0f00000f0f0c0c0],[0xffccffccffcc,0xf3f3f0f000000000,0xff00cc00cc00cc,0x3333303030303030,0xcf00cf00cc00cc,0xf0f3f0f300000000,0xf0f0ccccfcfc,0xcccccc0000cccc,0xffff000000330000,0xffffffffffcc0000,0x3300000033330000,0x303ffff00000000,0xfcfc0000cccc0000,0xf0f00000c0c0000,0xf0f0000cfcf0000,0xaeaeaaaaaeaeaaaa],[0xf030f000f030f00,0xaaaaaaaaafafaaaa,0xf0f0f000f000f00,0xccff00ffcccc0000,0xfcfcccccffffcccc,0x3033303330303030,0xf0f0f000f0c0f00,0xff000000f30000,0xfbaafaaafbaafaaa,0xf300f000f000f0,0xf030f000f0f0f00,0xffaafaaafaaafaaa,0xf0ff0f00000f0f0,0x303f0f00303f0f0,0xf0f00c0cfcfc,0x51000000510000],[0x55000000500000,0xf0f03030f0f03030,0xfffff0f0,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0000,0xffff0000f0f0,0xffffffffc0c0c0c0,0xc000c000c000c,0xffff0c0cffff0c0c,0xf0f0f0f00000f0f0,0x3030f0f03030f0f0,0xffff0f0f00000000,0xfffffffffff0fff0,0xf0f0fcfcf0f0fcfc,0x33330000,0x3333330033333300],[0xf0f0c0c0f0f0c0c,0xf0f0fffff0f0f0f0,0xf300f300f300f300,0xffffffffffccffcc,0xff00ff00f000f000,0xccccc0c0ccccc0c0,0xcccccccc0c0c0c0c,0xccccfcfcccccfcfc,0xffffff0000000000,0xcccc000000000000,0xcc00cc00000000,0xf0000000f0000,0x3333333330300000,0xff00ffcccccccc,0xf0f0f0f0f0fcf0fc,0xccfc00f0ccfc00f0],[0xf0f0f0f0fffffcfc,0xf3f30000f0f00000,0xf0f0f0f0fcfcf0f0,0xf0fcfcf0000cccc,0xf0ff0f00f0ff0f0,0xfcfcf0f0fcfcfcfc,0x33330000f3f3f0f0,0xffff000030300000,0xff330000ff000000,0xf0fffff0f00ff00,0xc0c0f0f0c0c0c0c,0xccfc0000ccfc0000,0xccccccccc0c00000,0xfffffcfcf0f0f0f0,0xffccffcc0f0c0f0c,0xf0f0f00],[0xffff0000ff330000,0xfcfccccc00000000,0xff0fffffff00ff00,0xc0c0c000c0c0c00,0xf0f0f0000000000,0xfcfc000000000000,0xfcfcfcfc0000fcfc,0xf3f3000000000000,0xff0fff0fff0cff0c,0x303030003030300,0xf3f33333f0f00000,0xffffffccffccffcc,0xf000f0ffff00f0,0xffcc0000,0xfcfcfcfcfcfc0000,0xfc00cc00fc00cc],[0xf3f3000033330000,0xf0fc00ccf0fc00cc,0xccccffffcc00ff00,0xfc00fc00f000f0,0xfff0fff033303330,0xff00ff00300030,0xcfcf0f0fcccc0000,0xf0f0c0c0f0f00000,0xc0c00000cccc0000,0xc0c00000cccccccc,0xf0c0f0c0f000f00,0xcc000000cccc0000,0xffccffccff00ffcc,0xff0c0000ff0c0000,0xffccffcc33003300,0xff00ff00ffccff00],[0xf0f00000f0f03030,0xff000000ff0f0000,0xf0000000f0f0000,0xf0fff0fff0fcf0fc,0x33003300300030,0xfcfccccc,0xffffc0c0c0c0c0c0,0xffff00cc00cc00cc,0xcc00ff00000000,0x3333000030300000,0xfcfc0000,0x3300ff00000000,0x3030000033330000,0xf300f300000000,0xf0c00000f0c0000,0xf0f0000cfcfcccc],[0xcfcfffffcccccccc,0x303333300000000,0xff0cff0cffccffcc,0xffccffccffffffcc,0xffffffff0c0ccccc,0xf3f3333300000000,0xeeeeaaaaaaaaaaaa,0xc0ffc0ffc0c0c0c0,0xff00ff00cc0000,0xaaaaaaaabbbbaaaa,0xf00000ffff0000,0xfffcfffcff30ff30,0xf0f0f000fcfcfccc,0xf3f3f300f0f0f000,0xff000000fc0000,0xfc000000ff0000],[0xf3000000ff0000,0xf0f0fff0c0c0ccc,0xf0fffff0c0cfcfc,0x303ffff0000f0f0,0xf0f30000f0f00000,0xf0fc0000f0f00000,0xfcfc0c0cf0f00000,0xf000f00cc00cc,0xf0fc0000f0ff0000,0xfcfc000030300000,0xfcfcfc00ffffff00,0xf0f00000f0f30000,0xff00ff00ff0cffcc,0xf0f0000cccc0000,0x330033cccccccc,0xf300f000ff00f0],[0xff00f000fc00f0,0xff0cff0fff0cff0c,0x33330000cccccccc,0xfffcff00ffffff00,0xffffff00fff3ff00,0xfff3ff00fff0ff00,0xff0fff0fffccffcc,0xf3000000f0,0xfcfcfcccf0f0f000,0x3333f0f03030f0f0,0x303033300000000,0xfc00fc00300030,0xfcfc0c0cffff0c0c,0x303f3f30000f0f0,0xf0c0f0cffff0f0c,0xf0f0000033330000],[0xff00fc00f000f0,0xf3f3f33300000000,0x3030000cfcf0000,0xff0ff0000f0f0,0xafaaaaaaafafaaaa,0xfffc0f0cfffc0f0c,0x33ffff0030f0f0,0x3033f0ff3030f0f0,0xf3f3f0f00000f0f0,0xbbaaaaaabbbbaaaa,0xffeeaaaaaaaaaaaa,0xffcc0000ffcf0000,0xc0cf0f00c0cf0f0,0xf3f3f333f0f0f000,0xf3f30303f0f00000,0xf0f30033f0f00000],[0xafaeaaaaafaeaaaa,0x30303030c0c0c0c,0xff0c0000ffff0000,0xff0c0c0cffff0c0c,0xf0f00f0ff0f0,0x3333333330303000,0x50505000505050,0xfafaaaaabbbbaaaa,0xfffcff00ff30ff00,0xfff0ff00ff33ff00,0xfefeaaaababaaaaa,0xf3003300f00000,0xffaefaaaffaefaaa,0xffaafaaaffaffaaa,0xfff0fff0,0xf0f00000],[0xffffff00,0x3f3f3f3f00000000,0xf0f0ffff00000000,0xf000f000000000,0xffff333300000000,0xffffffff0000cccc,0xffffffff0000f0f0,0xffffffff0f0f0000,0xc0c0c0c0f0f0f0f0,0x3030000030300000,0x30303030,0x3330333033303330,0x30003000300030,0x3f3f00003f3f0000,0xccccccccfcfcfcfc,0xff00ff00fff0fff0],[0xffff00000f0f0000,0xc000c000c000c0,0xfff0fff000000000,0xc0c0c0c0,0xcc000000cc0000,0xcccccc00cccccc00,0xc0c00000c0c00000,0xccc0ccc0ccc0ccc0,0xffc0ffc0ffc0ffc0,0x3030303000000000,0xcfcfcccccfcfcccc,0x3333333333330000,0xc0c0c0c000000000,0xcccc0c0ccccc0c0c,0xc0c0ccccc0c0cccc,0xcccccccccccc0000],[15728880,0xf0f0000000000000,16711680,0xffffffffff33ff00,0xfffcfffcf0f0f0f0,0xfffcfffcfff0fff0,0xf3f30000ffff0000,0xf0f0f0f0fffcfffc,0xf0f0f0f000c000c,0xf0f0f0f00000c0c,0x33f300f033f300f0,0xfcfcfcf0fcfcfcf0,0xf3f3c0c0f3f3c0c0,0xfcfc3030fcfc3030,0xc0cffff0c0c0c0c,0xf0f3f0f0f0f3f0f0],[0xf0fcf0f0f0fcf0f0,0xf0f0f0f0c0c0000,0xf0f0f0f03030000,0xccfcccfc00f000f0,0x33333030fffff0f0,0xfffffffffcfccccc,0xf0f0f0f0ffff0000,0xf0f0f0f0fffffff0,0xf0fff0f0f0f0f0f0,0xf0f0f0f0f0fff0f0,0xfcf0fcf0fcfcfcfc,0xffffffff0000,0xfcfc0000fcfcfcfc,0x30303030ffff3030,0xf000f000c000c,0xf0f00000fcfc],[0x33f3000033f30000,0x33330000f3f30000,0x30303030fcfcfcfc,0xff330000ffff0000,0xf3f3f3f0f3f3f3f0,0xc0f0c0f0c0c0c0c,0xc0ccccc,0xf0f0c0c0ffffcccc,0xffcfffcf00000000,0xffffccccf0f0c0c0,0xff0cff0c00000000,0xcc00cc00cc,0xf0f0f0f0c0c0f0f0,0xfff0ff00ff00ff00,0xfcfc0000f0f0,0xffff0f0fffff0c0c],[0xcfcfcccc,0xffff0000fcfc0000,0xfff30000fff30000,0xffff0000ffcc0000,0xffffcccc33330000,0xffff0000fff00000,0xffff0000f0f0f0f0,0xfff3f0f0fff3f0f0,0xf300f000f300f000,0xfff3fff0fff3fff0,0xc0ccccc00000000,0xcfcfcccc00000000,0xfffffff0fff0fff0,0xfffffff0f0f0f0f0,0xfffff0f0fff0f0f0,0xff00f000f000f000],[0xccfcccfccccccccc,0xff30ff00ff30ff00,0xfcfcfcfcfc00fc00,0xffffcccccccc,0xfcfcfcfcfcf0fcf0,0xf0f0fcfcfcfcfcfc,0xfcfcfcfcfcfcf0f0,0xfcf0fcf00cc00cc,0xfcfcfcfcf0f0fcfc,0xcfcfcfcfc0c0c0c0,0xcfcfcfcfcf00cf00,0xccccffffc0c0f0f0,0x333300003f3f0000,0x3333000033ff0000,0xfcfcfcfcfcfc,0xffffffff30300000],[0xffffffff33303330,0xfcfcffffcccccccc,0x3f3f000033330000,0xffccff0000000000,0xf0f0c0c0c0c0c0c,0xff00ff00fffcfffc,0xf0f0f0f0cccccccc,0xffccffccff0cff0c,0xff030000ff030000,0xff03ff00ff03ff00,0xffff000003030000,0xffff00000c0c0000,0xffccffccf0c0f0c0,0xffff000000cc0000,0xff000000ff330000,0xffff000000f00000],[0xff0fff00ff00ff00,0xffccffccffc0ffc0,0xff0f0000ff000000,0xfc00fc00fcfcfcfc,0xfffcfffccccccccc,0xfafaaaaaaaaaaaaa,0xfcfccccccccccccc,0xfcfcfffff0f0f0f0,0x3f3f0f0f33330000,0x3300330033333300,0xcc0ccc0ccccccccc,0xf0c0f0c0ffccffcc,0xccffccffccfcccfc,0xcfcfffff00000000,0xcccfcccf00000000,0xffff00ffffff00f0],[0xf0f00000f0f0c0c,0xffff0c0c0c0c0c0c,0xf030f030f0f0f0f0,0xc0cffff00000000,0x3333cccc3333cccc,0xfffff0f0ccccc0c0,0xc0c0000cccccccc,0xffffccccfcfccccc,0xffffccccffcccccc,0xff0c0000ff0c,0xff0fff0fcc0ccc0c,0xfcfcfcfc0c0c0c0c,0xfcfcf0f0cccc0000,0xffff0000c0c00000,0xf0fcf0fc00cc00cc,0xffcc0000ff000000],[0xffc0ffc0ffccffcc,0x3030f0f0f0f0f0f0,0xf0300000f030000,0xf0f00000f000000,0xff00ff000c000c,0xffff00f000f000f0,0xff00ff00c000c0,0xcff0cff0c0c0c0c,0xffffffff00300030,0xbabaaaaababaaaaa,0xf0f0f0f0f0c0f0c0,0xccffff00000000,0xc000ccccccccc,0xc0ccccccccccccc,0xfffcfffcff00fffc,0xffcf0f0fffcc0000],[0xffcfff0fffccff00,0xfffcfffc33303330,0xf3f3f300ffffff00,0x330000ccff0000,0xfffff000ccccc,0xf00ff000c00cc,0xf0000000fc00cc,0xccfcccfc0000ccfc,0xf3f00000f3f30000,0x30300000fcfc0000,0x330000ccffcccc,0xfc000000f00000,0xf0000000f30000,0xf0000000fc0000,0xc0fccff0c0ccccc,0x3030300ffffff00],[0xf0fffff0f0cffcc,0xf0fffff000c00cc,0xf0f30000f0ff0000,0xf0ff0000f0fc0000,0xf0ff0000f0f30000,0xfcf0cc00fcfccccc,0xfffcffccf0f00000,0xf3f3f0f033333030,0xfcfcfc00f0f0f000,0xfffcffccfff0ff00,0xfffcccccfff00000,0xffffff00cccccccc,0xfcfcfccc,0xfcfc0000fcf00000,0xfcf00000fcfc0000,0xf0f00000fcfc0c0c],[0xf0f00000fffcffcc,0xf0f00000f0fc00cc,0xccfccccc00f00000,0xaaaaaaaaaeaeeeee,0x33333300ffffffcc,0xf0f00000fffc0000,0xf0f00000fff30000,0xf0f00000f0fc0000,0xf0f0f000f3f3f300,0xf0f0f000fcfcfc00,0xbabaaaaabbbbaaaa,0xfefeaaaaaaaaaaaa,0xf0f0000cccccccc,0xcfcfcfcfcccc0000,0x33330000cccc0000,0xccff0000ccfc0000],[0xf0f0f0fff0f0f0f0,0xff33ff00ffffffcc,0xff0fffffff0cffcc,0xfff0ff00fffcffcc,0xfff00000fffccccc,0xffffff00fcfcfc00,0xffffff00fffcff00,0xfffcff0cfffcff0c,0xfff3ff00ffffff00,0xffffff00ffffff0c,0xffffff00f3f3f300,0xfffc0000f0f00000,0xfffc0000fff00000,0xfffcff00fff0ff00,0xfff00000fff30000,0xfff0ff00fff3ff00],[0xfff00000fffc0000,0xfff0ff00fffcff00,0xff000000fc,0xf00ff000000f0,0xffffffff0c0c0ccc,0xcccf000fcccc0000,0xcfcfffffcccc0000,0x33000000ff00cc,0xf0f0f0c0f0f0f0c,0xfffff0f03333f0f0,0xccfcccfc00300030,0xf00000ccfccccc,0xfc00cc00f00000,0xf00000ccfc0000,0xccfc000000f00000,0xfcfccccc30300000],[0xfcfcccccfcf0cc00,0xfcfc0000fcfccccc,0xfc00fc000000fc,0xfcfcfc0000fcfc,0xffffff0cffffff00,0xf0fc00ccf0f00000,0xcf000f00cc0000,0xff0fff0fcccccccc,0xf0fff0ff30303030,0xcfcfcfffcccccccc,0xc0cfcfc0000fcfc,0xf0cffcc0000ffcc,0xf0fcccc0c0ccccc,0xff000f00f00000,0xff30ff00ff33ff00,0xfcfc0c0cfcfc],[0xc0cfcfc0000f0f0,0xfcf000000cc0000,0xf3ff00fff3f30000,0xf3000000f3f30000,0xf0c0f0ccfcccfcc,0xf0f0000f0f00000,0xff03ff00ffffff00,0xff000000fffc0000,0xff000000fff30000,0xc0c0ccc00000000,0xf000fcccccccc,0xf0fffffcccccccc,0xcfcfcf00cccccc00,0xff0cfffcff0cfffc,0xffcc0f0cffcc,0xffcfff0fcccc0000],[0xfc00cc00fcfccccc,0xfcff00fffcfc0000,0xfc000000fcfc0000,0xfc00fc00fcfcfc00,0xfcfcfffff0f00000,0xfffcf0f0fff0f0f0,0xf0000033f30000,0xfff0f0f0fff3f0f0,0xffffff00ffccffcc,0xcf000000cc0000,0xf0c00000ffccffcc,0xff0000cccc0000,0xf3f0f0f0f3f3f0f0,0xf0c00000ffcc0000,0xf0c0f000ffccff00,0xf0f00000cccc0000],[0xff0000cccccccc,0x3030303cccccccc,0xfcfcfcfc0000cccc,0xc0c0c000cccccccc,0xf0f0fff000000f0,0xf30000ffff0000,0xfffffffffcfcfccc,0xff00ccccff00,0xc3c30000c3c30000,0xfffcfffc0000fffc,0xfcfccccc0000cccc,0x3030000cfcfcccc,0xc0c0cfc0c0c0cfc,0xcf0fc000cf0fc,0xfcfcfccc00000000,0xfcfcfc0cfcfcfc0c],[0xff0fffffcc0ccccc,0xfffcff00ff00ff00,0xffcc0000f0c00000,0xffcc0000ffc00000,0xffcfff00ffccff00,0xffc00000ffcc0000,0x303000003ff0000,0xf00ff000f0cffcc,0xf0f00000ffffcccc,0xccccfcfc00003030,0xffff0f0fcccccccc,0xfffff0f030303030,0xc0c0ccc,0xccccccccc0c0c000,0xffff0f0ffcfc0000,0xffff0f0ff3f30000],[0xffff0f0ffff00f00,0xffffff0ff0f0f000,0xffff0f0ffcfc0c0c,0x3000000ff0000,0xff0cf000ff0cf000,0xfffcf0f0f0f0f0f0,0xff00f000ff0ff000,0xff000000cc00cc,0x55000000440000,0x11000000550000,0x50505000405050,0x303fffffcfc0000,0xf0f3f0f330303030,0x33333030ccccc0c0,0xffcc000033330000,0x10505000505050],[0xf0ff0f0c3c3f0f0,0x3030000cccc0000,0x33333300cccccc00,0xc3c3f0f00f0ff0f0,0xffcc0000ff330000,0x3c3ccccc3333cccc,0xfffcffccff00ff00,0xcf00ff00cc00cc,0x51005000510050,0xff00ff00fc00cc,0x55000005550000,0x55005000500050,0xffaeffaaffaeffaa,0xffaaffaaffbbffaa,0xffaaffaaffafffaa,0xffeeffaaffaaffaa],[0xff0cffccff00ff00,0x33330303cccc0c0c,0x330000cccc0000,0xfcfc000033330000,0xf3f3f0f030303030,0xf0ff0f03c3cf0f0,0x33ffffffcc0000,0x33000000cc0000,0x33000000cc00cc,0xfcfc0000ffffcccc,0x3000300cc00cc,0xfcfc0000f3f30000,0x30333330c0ccccc,0xff03ff03ffccffcc,0x455000004550000,0xfffff000f3f3f000],[0x33cccccc3333cccc,0xaaaaaaaaaeaeaeee,0xff33ff00ffccffcc,0xff00ff00f3c0f3c,0xff33ff00ffccff00,0xffeeaaaaffbbaaaa,0xffeeaaaabbbbaaaa,0xfffcff00ff33ff00,0xfefeaaaabbbbaaaa]]
def stop_P4 : List (List Nat) := []
def stop_D4 : List (List Nat) := decS stop_W 11 [0x90ebd6512902be65,0xe651c31f326512,0xd651d31f32651ea0,0xf0d94d2065129020,0x2470e553be2460e5,0x2651e31f206554be,1307423]
set_option maxHeartbeats 0 in
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P4 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 11 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[2,4,44,0,49,5,902,903,897,21,900,9,898,7,901,3],[899,16,192,14,6,907,906,904,905]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0x2460e654d1349066,0x6130a1d5b665d6d3,0x470e651cd324f01f,0xcd324011f65e6d32,0xa066130fc43d6652,0x1cd34111f6f7d323,0xdae613240211f651,0x311f206651e6d4b9,0xb96613f9e206613,0x96613eae24661aa2,0x51fae240612ae20b,0xa05b661378dea066,0x9e661320d9e66136,0x66510be24061320e,0x63d0fc661320411f,0x98d61294190b9613,0xa8d4082d61294190,0x320661309bbc6651,0x12cd34611f61511f,0x1c651b8d4092d65,1217561]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 6 [0x35593149]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x811f6651340711f6,0x6e994d320661320,0x29401c6609513c29,0xa20661320911f661,0x6513d1fbd40639a5,0x940b966132909ba9,0x90661294098d6612,0x1391d6b066134ae2,0x6ae2066135ae2066,0x1d661308aed96613,0x13290cae66132908,0xd2a661c9039d966,0x661371d290661200,0x7d2099661209bd1d,0x270661378d706617,0x9b6aa326a06694d3,0x12020dd966513290,0x9a20661c99ae2066,0x1f061aae320661c9,5321889]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 6 [0x69096857]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0xb9d9661b11f32066,0x1f6135a6b0661490,0x6dc94dae651320c1,0x4061303934d6651d,0x951c92906515dd29,0xb970e651fae20660,0x512940bed65e6d24,0x29065d6dc92460e6,0xd11f29406095188d,0x11f61fbd20a96651,0x1ea000d66512940e,0xf11f651ea40dbd65,0xa102d206651ffd24,0xb206651294073d6b,0xe6512ceb20661aae,0x512940021f612000,0x4121f651a8d401c6,0xe24221f654b20e2,0x651321fd6d246512,0x6d24651421f1cd24,0x1c926a06651521fe]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 19 [0x4149919028923579,0x29029121]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0x31be246513eae246,0x4651621f2cd24651,0x1f29406513d130cd,0x661320821f665172,0x391d06612020dcbd,0xe66e7d3202a664b1,0x5183d29406132067,0xc290661320921f66,0xa9661329409b6513,0x61320cbd66e93290,0xcb8d406f912020d6,0x9b661208ebd66513,0x61351d2906613290,0x7020d661ea4010d6,0x10d661320a7e6612,0x613c7dea066123a0,0x21f20661389e2906,0x94061a8e3206613a,0x61339e206651c9ec,0x13b21f206]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 9 [0xd9c9193960b9a90]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 32 [0xd5d20661c8e32066,0x66e930ad206614c,0x51340c21f64b135a,0xd21f6130cd2a966,0xe661347e20661324,0x1320e21f66120858,0x9e661329019e66,0x7066133b6a066132,0x61320f21f6613c7d,0x3c9d706613702bd6,0xfc6652d3241d0661,0x6133b0a1d6613290,0x1f206601d30ad206,0x6613b7e20661303,0x6132049e6613f7e2,0xc20fb6619a20fb6,0xe20661320131f661,0x66132059e661318,0x320331f6613231f2,1]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 1 [5]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x5 : List (List Nat) := decS stop_W 32 [0x20ca661209920d66,0x66f9120ebd66112d,0xd7a206612020de8e,0xd661431f32066177,0xd12072d661ea0872,0x65ffd3b24531f6f0,0x40b9a9e610be2406,0x294065131be26651,0x5631f329406523d3,0x731f65188d29066,0x6d651c9290665132,0x153d29406513294c,0x831f61e932098e65,0x5138e29406513294,0xd7a206615a20b966,0x1f61931f320661ad,0x129402be651340a3,0xd6514030e10d65,0xb31f32066514040e,0x2086651294020d61,6477]
set_option maxHeartbeats 0 in
theorem stop_I5x5 : LevelN true stop_T 5 stop_D5x5 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 10 [0x96807360393]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x6 : List (List Nat) := decS stop_W 3 [0x13be2451abd20866,0x514be2455]
set_option maxHeartbeats 0 in
theorem stop_I5x6 : LevelN true stop_T 5 stop_D5x6 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 15 [0xf94141e92020120,4]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := ((stop_D5x0 ++ (stop_D5x1 ++ stop_D5x2)) ++ ((stop_D5x3 ++ stop_D5x4) ++ (stop_D5x5 ++ stop_D5x6)))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append stop_I5x0 (LevelN_append stop_I5x1 stop_I5x2)) (LevelN_append (LevelN_append stop_I5x3 stop_I5x4) (LevelN_append stop_I5x5 stop_I5x6)))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 195 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[2,0,4,1,3,5,11,6,10,21,16,13,9,7,12,24],[1063,1043,15,44,903,962,78,1035,1002,1008,897,966,1064,920,1005,8],[1073,123,947,921,1069,933,968,938,1020,1037,1038,25,1034,1001,1013,1003],[1081,980,1006,1007,1017,1041,942,963,958,404,981,878,925,1058,18,1009],[1057,1079,948,949,992,1028,1075,982,983,910,952,1088,17,1015,1026,1089],[927,1087,953,1042,932,955,923,1051,821,915,945,1049,1050,1040,956,951],[904,928,49,935,1067,1022,1062,819,954,1027,978,929,950,1044,999,1032],[1016,1047,1080,1048,1053,116,960,1011,1059,1012,924,977,768,996,936,941],[582,912,1033,986,427,984,764,189,1076,188,964,505,957,917,922,1074],[1021,836,914,908,22,187,1025,975,432,363,931,1060,1030,1045,1046,959],[1036,1010,973,971,899,916,946,939,26,19,1023,909,906,1054,1019,317],[397,799,160,20,944,1024,1018,1072,1082,1031,1084,616,967,1071,772,610],[614,763,1029,937,1061,431,940,1000,943,221,197,1085,104,1014,269,261],[504,310,499,420,112,919,1068,969,589,934,794,979,1065,622,595,1004],[890,513,502,519,581,1086,1039,880,961,987,988,506,881,168,523,694],[1056,994,913,993,918,376,976,989,898,180,905,990,147,900,991,901],[579,998,997,911,1066,857,1052,930,522,217,1070,396,275,373,577,985],[883,186,202,1083,1055,965,972,974,517,619,875,193,618,637,748,520],[248,121,1077,1078,926,995,113,902,1090,190,200,1091,512,752,907,970]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0xf324071e9320fc67,0x51f6d7a240751560,0x324071aa320b6d67,0x2c32026e6751660f,0x696751760f324071,0x1bb340dfd7517b20,0x43d7513d13ea4075,0x36b7406751340a9d,0x320671240b9d9671,0x5127e3240751860f,0x7d74075133b6a407,0xb75132ad7407513c,0xa3209b67e932740c,0x94075c13209b6718,0x31bd2906751337e2,0x967139a20eed6751,0x76e062d7196d3206,0x6710b34920675132,0x320d0d675132015d,0x407513fa240d0751,0x24c6d997513960f2,1299]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 30 [0x3912d216b902dfa5,0x52b81b0b7c91422d,0x657e90832dd91c8d,2]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x9975153d240efd7,0x51d2099675153d24,0x40751320a60f6713,0x4d39678b15930d2,0x7132079a1d671320,0xc60f7513240b60f,0x513da40a2d751324,0x99967517a240a2d7,0x13209b9967e9320a,0xa9671b4e320a967,0x13240d60f77ad132,0xdcbd713db20cb675,0x1347e24075124020,0xd4075132e60f4075,0xf60f2407537d32ca,0xa7513240070f7513,0x24057e75e7d32402,0xd751324067e7513,0x24077e75185d240d,0xfd7513240efd7513,0x3240997523d3240e,0xf91351d2067523d]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 24 [0x3b139642d4290108,0x4b0692662d52d415,89081]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x170f671592082a67,0xb15924050d751320,0xf75138d24082d78,0x240370f751324027,0xf7513294087e7513,0xea0a967513240470,0xf7513240cbd718a3,0x240e0d7513240570,0x75e935a20675195d,0x24097e7134970396,0xfd7513240a7e7513,0x35a209c75135a246,0x407513240670f751,0xd15920675f9183d2,0x8758b15920675f0,0x240770f75108daa4,0x407513b7e2407513,0x3240870f7513c7e2,0x4d67517b7a240751,0x37cd7e40717a320f,0x67513970f240751,12391204]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 18 [0xa1a690a169229714,0xb92d82d3a6b072d2,7]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x97e6c7513240f3d7,0x7513240e7e751340,0x70f240751324087e,0x713ea0a9867513a,0xd403967513b70f24,0x7513de9374071363,0x5e24087513f7e240,0x7b6e13240cb7513,0x9bd2407513c70f24,0x6751308e206758b1,0xe7d3206751376d20,0x24075102d3206751,0x185d5a2407513d2d,0xb0d75135a2a0d075,0x1318e24075132940,0x240751e7dc924075,0x124d320675124dc9,0x40875159320a1d75,0x70f324075130de1d,0x9d7513740b9d751d,0x84e206751328e40b,1299]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 19 [0xdd8d0a2d294a7916,0x2d20346b2d8b4be8,44]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0x20d4d75165e24087,0x513e70f2067513db,0xd20678c138ed2407,0x75f913c20675135b,0x70f240751314d206,0x751080f32407513f,0x409b75132ad40edd,0x51180f32407f9132,0x406c71eb24190997,0x51375e406c751329,0x4046d7517ada4087,0x75184d24087517a2,0x20a967f9e9320a96,0x716b4069867cdd13,0xd240671f1d406986,0x7280f13240671348,0x40380f7510cec408,0x513480f240751329,0x3ad7513580f2407,0x10c2403ad7519a24,0x4c6d751c92065d65,332583]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 17 [0x17ab129b3d2d65a5,0xf8d08070]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x80f4075153d27407,0x75159da086751326,0x80f40751592046d6,0x751361d706751327,0x880f40751352e740,0x751243a000d75132,0x87d740751327d6e4,0xd751240d3a087513,0x260d40751243a010,0x75132980f40710b3,0xa294071314d2402a,0x7513da6ed407513d,0x2d407501d3275d40,0x75e93ea74075132f,0x9b8675e9327062d,0xf7f913209b67132,0x38e27407513274a8,0xf6713db202a6751,0x13237e40751320b8,0x29067513c9d74075,0x513275d40751349]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 20 [0xde2d06a0bb323210,0xcb6713d03d109df2,137]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0x3d40751387d5a407,0x7523d32740751320,0x4050d7144d593206,0x513228e40713ced2,0xf4075132c80f407,0x132e80f4075132d8,0x2d407573e3274075,0x1392e740751387dd,0xea067b2d1240b965,0x751ffd3b2465133b,0xd03d40751327407e,0x7513a7d7407513a7,0x20f9d675138d2740,0x407513c229407513,0x2090f4075132f80f,0x7501d3da7407513,0x26a407513d13bad4,0x51326a4190f750b3,0x48fd7513a7d6a407,0x195d26a40751326a,0x96b06613270fc675,308]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 31 [0x233d223d4019d05,0x539d30329d233d23,0x3ddb22d53d43d260,0xeb049d6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x5a247ba5102d2407,0x9d1c92067513290f,0x32407893fa206659,0x5e94c324075e952d,0x31d713240390f67,0x5112d2407ba514c4,0x92d71c9206966ba,0x48d2419075158d24,0xe6713403943d6713,0xd12406971324048,0xb97120b9b5e665f,0xf7d240b97564d124,0xca7574d1240b9751,0x124073d75102d240,0x4086132058e665f9,0x514c24089d75108d,0x16d675112d240ca7,0x514c2401c71323a0,0x401c7533d12401c7,0x86132020d6658b12,0x1383e240751d7d40,1069]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 68 [0x14929059d017a08b,0x949b973dfb073d10,0x30c20c83d20c1213,0x69d152cd92c1c234,0x79d03093dd92c3c,0x8a010a3d5c4c299,0x2019037c6c08a0a]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0x96967514c241dd07,0x341906cd9717b207,0x40b97120a9d1d661,0x1320aed9c75155d2,0xb975124010d9c75,0x651c927067515a24,0x90fac4075124000d,0x6512c3280d071324,0x124068e65124000e,0x78e65157d2401c75,0x6751240dbd651240,0x124010d6132741d0,0x24065124036db975,0x7512c240fb75188e,0x1c9240651274073d,0xd0651c9280d06b2d,0x512000d6651c92c2,0x2419071326a07967,0x7136b7419070bd13,0x3a8d40751229401c,2385]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 60 [0x47b3d0090b3d32d2,0x3d04019089d018c0,0x9cb571904019019c,0xd099d30193401900,0xd0423d0b9d3040a9,0x3d5920b9c0d3d0d3,10]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0xa96713275d0a967,0x3209ba9d971326ed,0x86e671320590f661,0x7132290a96713270,0x205e07132c5d02a6,0x12690f40b97513db,0x24071a13490d9675,0x132098e6651c976d,0xa967124190b9d97,0x1d3270a96713da7,0x40b97132f2d0a967,0x13bfd2f4e075126a,0x88bd751c926a4075,0x75158d2740751240,0x25db961eb240996,0x6651790f40b96124,0x83d274071c92046e,0x867130390ad96751,0x51592089c751aa20,0x323a067512c20867,0x136b23a0671b5d]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 53 [0xd13bc9d5e3d17101,0xf3d1c91a89ac01e3,0x47104d1d9d7b504d,0x1903934390bc14d,0xa024d34d024d1014,0x144d519a2]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x2419075124000d67,0x1a13294190754d13,0xbd6768d132941907,0x1240f8d86751240d,0x26a0675124010d67,0x754b135a4071349,0x324c6d751c945d24,0x75f9153d24075f91,0xeb24075f0d159240,0x7512cdc408751aa,0x240f6e87512ceb24,0x2067517b7a206751,0x12404bd8751890f3,0xf324075134010e65,0x751340dfd651990,0xc3da4075152d3da4,0x751a90f32407514,0x17a24075f0d17a24,0x6751b90f3240758b,0x7d9a408713c6e270,0x519bd2408751d]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 23 [0xdcc0312d54daa430,0x19019529fcecdc64,6208]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0xd40bc65185d40bc6,0x751c95a24075195,0xf1324075c90f1324,0x751a8e324075d90,0xc9206751e90fc924,0x751f90f324075f91,0x240750a0f153d240,0x8e1324075b8e23d3,0x4075f923d324075b,0x51d2706751a0f132,0xd206615920b96613,0x75194d240871378,0x2401ad710b30d324,0x7512a0f3240751aa,0x401ad758b159209c,0x7512afd4087512c2,0xf3240751e2d3206,0x7514a0f32407513a,0xf32407514c3c240,0x75fad137407515a,0x24078e7516a0f324,20923]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 56 [0xd262640190301903,0x6badc26107a32674,0x4d284d2120126ba2,0xd0e9da4d94d00d28,0x92bb4d20d082d110,0x69030d602]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0x32407517a0f32407,0x513d137407518a0f,0x8a240671320ebd66,0x40751274020d78b1,0x4cd5d240751c8e32,0x39751abd2408751,0x73d9a0f7564d134,0x17b260d406975124,0xbd0751e2d3b8d407,0x3ea70a9670951327,0x20d751fbd240671,0x240b9aa0f75f9124,0x206751eb0c240751,0x124073d9975127e3,0x2075124073d57e75,0xc20ca6758b90d159,0x407513209bd97514,0x2ed7a240751d8e32,0x4075157d7a240751,0x130a9bc6651eb7a2,0xe246512409920d7,346898]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 56 [0xc4df9d3b10c4d186,0x6d4d40d5f2de2dd9,0xd5291c2360d050d,0x62902380d6ce4d17,0x8f4d090f4d013d62,0xd205d0ad3232327c,3169562]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 32 [0xd0d675135a2c0d07,0x7189c9206651c920,0xd3d240751c920996,0x7590d13fa20751c9,0x409975183d24077e,0x4d513294075183d2,0xd04dd7194d32066b,0xe93270a9675134da,0x2441d071abd32066,0xa0f51329407552d3,0x3a07134920a1d67b,0x5124000d75132f2d,0x1c7095132919078c,0x13a8d40709512940,0x713bfd26a067533d,0xfc675124020de8e,0x713fa203967f9132,0xca0f40713240bbd6,0x75132092d675132,0xad0a967513f8e294,0x67e939a24067132b,0x1324017e]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 50 [0xd3c09310102ad010,0x990d520d093ad15,0x9560d094ad1d2d5,0xa8c0db0d5a0d4091,0x89b2d25d80dd0d5c,0x20e4d3935d01c2d2]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x14 : List (List Nat) := decS stop_W 32 [0xb2e6757ad327407,0x67132759d0675324,0xcfd69671c4d24069,0x71391d2039671320,0x2fd6701d1320fc6,0x7139a200a67135a2,0x408bd7159320b6d6,0x5132da0f4075aa32,0x40d06975133b7067,0x17b2a0d0697517b2,0xf67517b2404bd75,0x20796986751320ea,0x9b7095137c0d971,0x18a3241d06713274,0x6e5ed75132064e67,0x1349d3d407513203,0x34d7535a240ab75,0x35a240e9d7095132,0xa0f60951c920d975,0x5132018d751c940f,0x67514c61d40ca709,0x1327009d]
set_option maxHeartbeats 0 in
theorem stop_I6x14 : LevelN true stop_T 6 stop_D6x14 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 22 [0xfb65d55d45d2125,0xd0314d209a0d0229,4186]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x15 : List (List Nat) := decS stop_W 32 [0x7b240751324009e7,0x753d2d240ab7513c,0xd40ab7513ce2d240,0x951329028d7513b8,0x99712ed320a9670,0x20a9e3d675e97a24,0x6750b0fe93240713,0xa9a2d6713241d08,0x67513290a967132,0x2402b0f751321b0f,0x67132081dd967513,0x2980d4075329404a,0xa67132ea0fc67513,0x70d240b961320fb2,0x2067095132900a71,0x324190bbd7513d3d,0xa32067130395b661,0x70fd1aa320671a1a,0x3b0f71323a0a1d39,0x7a20a99967513240,0xd2475e93240a2d71,85889804]
set_option maxHeartbeats 0 in
theorem stop_I6x15 : LevelN true stop_T 6 stop_D6x15 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 46 [0x7195d70d385d275d,0x341c0d0160d01739,0x406ade0d016a5d80,0xd0f0d0f0db5d2da0,0xd149c5d00d4f0d01,835]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x16 : List (List Nat) := decS stop_W 32 [0x404b0f7132709b67,0x6754d13240675132,0x132940671a132940,0x7513294019e768d,0x5a203967535afa24,0x2067135a202a6713,0x51324029e751356d,0x240fb751308e2407,0x75132940fc7517a,0xcf6d240751339e24,0xd6709513705b7513,0x159eb2067513206b,0xd2067133b202a675,0x751314d2407513d2,0x8e240751325b0f40,0x6713406cd967513f,0x207dd675136b0f20,0xe07513db209c7513,0x7b0f2407513db233,0xb675132029e67513,85434895]
set_option maxHeartbeats 0 in
theorem stop_I6x16 : LevelN true stop_T 6 stop_D6x16 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 30 [0x5dea11d9941a7ad1,0xf5d8ad2070e9e5dd,0xd016d89606d9ad49,0x26a269c26]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x17 : List (List Nat) := decS stop_W 32 [0xf2067501d35a2067,0x93d3202a675138b0,0x49e75e935a24071,0x7519a240fb751324,0x240fb75132409b0f,0x2dd13c3e2407510c,0xd2407513240ab0f7,0x3d7e24075bb0f183,0x59e751345d206751,0x513b7d2067513240,0xdb0f7513cb0f2407,0x10b3207967513240,0xe4075bcd3d2d2407,0x5bb39a2407513269,0x240cb7517aea4087,0x75e9324017d71e93,0x20a967f0d1320a96,0x714c320a967152d3,0x402bd710b32006e6,0x7513db2a0d075137,0x2ac40751351d2940,7827]
set_option maxHeartbeats 0 in
theorem stop_I6x17 : LevelN true stop_T 6 stop_D6x17 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 32 [0x6de0d31d21d4b549,0xd76f5daad146d6b3,0xda0d5173a3906dba,0x655b641d1090150]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x18 : List (List Nat) := decS stop_W 32 [0xdc70675159ea0867,0x6751323a0f3d7513,0x37c29407132079cb,0xaad7132409b99751,0xe93da7407513406c,0xc2071320a96ad675,0x371d20d96751e93c,0x223e06712020d651,0x671eb0f324067513,0xc32067196d39a20,0xb7512c2d0b961a6e,0xfc996709512099f,0xe71326a40b0d7132,0xd2407132402fd16,0x13240cb50d710c37,0x324071326a4050d7,0x33bdc7e4075fedaa,0x70675133bd740751,0x75124079e6129d32,0x40dcd75137ce4e40,0xe93275d40753203d,5]
set_option maxHeartbeats 0 in
theorem stop_I6x18 : LevelN true stop_T 6 stop_D6x18 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 32 [0xa151ddb601254791,0x1d040d8a25d52d08,0x36d61df940cad015,4200705]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x19 : List (List Nat) := decS stop_W 32 [0xa406713fb0f24067,0x717a20a9867136be,0x32294075e9326a40,0xe7132f2d402a75e9,0x9e2940713240cbc5,0x513290c0f4075138,0x1c0f751324099e7,0x717a32ac40751324,0xa05b670951345d20,0x671895920867513e,0x9aa32407159320cb,0x2075132402c0f75e,0x3a0a3d6709513b7d,0x3d71323a0cb67132,0xda4043d71324190f,0x6713ea0a94a67513,0x2709ba97e9326a40,0xcb71326a05ed6713,0x2403c0f71324e4d0,0x651240b94c0f7513,0xd7d40b96512940b9,81]
set_option maxHeartbeats 0 in
theorem stop_I6x19 : LevelN true stop_T 6 stop_D6x19 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 30 [0xa06dad856d601394,0x6d366d4171d02046,0x401901903eaaa6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x20 : List (List Nat) := decS stop_W 32 [0x98d6515c0f26a407,0x951356d207512940,0xdd9751349043d670,0x32406c0f75124073,0x2075177d24099751,0x1d6d3246095f91c9,0xa675132407c0f75,0x712ac40b961326a0,0xd40b965132408c0f,0x75132079a1d71260,0xd2d20718932004d6,0x951e2d320709513,0x41908719a2419087,0x7ba14c24190710c2,0x9031d7132419036d,0x1329419039713741,0x4048e7513a5e7407,0x2465129401c65132,0x1eb7a24067511cd3,0xf2d4071d8e324067,0x51e6d324618932]
set_option maxHeartbeats 0 in
theorem stop_I6x20 : LevelN true stop_T 6 stop_D6x20 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 47 [0xb93e5d54d76d376d,0xdfadeada90da61d4,0x4086d3086d05bc16,0x5c96d6965100bd03,0xbd1bd25cca81d96d,0xbd5bd91d24bd3bd2,6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x21 : List (List Nat) := decS stop_W 32 [0x400a7539a24ad407,0x590d1c920651356d,0xf24075139c0f2407,0x132940e5d7513ac0,0x20871351d20d9675,0x1320bc0f670951aa,0xd206713205b2a675,0x9513dc7071593ce,0x20796709512c2087,0x51ccd7a2407144d3,0x9d96751c4d7a2407,0x13209bd967e9320a,0xdb206713209b4a67,0x671240b999671893,0xb9ead671240b9e0d,0x134025dcc0f71240,0xd07539a2409dd75,0xa55d24075196d32a,0x7513403934d7539,0xc0f32407539a5a24,0x7513ec0f240751d,0x51aac924]
set_option maxHeartbeats 0 in
theorem stop_I6x21 : LevelN true stop_T 6 stop_D6x21 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 30 [0x6d0186b5107bd034,0x145b6d8bd12a6d14,0x3a1d2aea21212]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x22 : List (List Nat) := decS stop_W 32 [0xf240713fae3e2067,0x158daa2407513fc0,0xb997132ea0f4d675,0x329400d0f7513209,0x967517a63d408751,0x9240998713263d0a,0x6751e9240dbd75e,0x1371d206713269e4,0x967132401d0f67f9,0x2402d0f6713db206,0xd97f9132081d6713,0xb39a2407514039b9,0xe0751323d0f40750,0xd9a24075196d3225,0x75195d9a24075138,0x35a20671a135a206,0xd7ba135a20672dd1,0x20d0d75102d340a6,0x4d0fc924070951c9,0xfd70951c92099751,0x7d40ab75124d3407,0x132ea072d675326]
set_option maxHeartbeats 0 in
theorem stop_I6x22 : LevelN true stop_T 6 stop_D6x22 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 29 [0x4a0189bdd6dc6d51,0xd162d6cacbbd2abd,0x38b8c72d03e6d211,0x7994d5a4d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x23 : List (List Nat) := decS stop_W 32 [0x324075132405d0f7,0x17b2406967516d0f,0x24067132004d6967,0x33d1340dfd733d13,0x967515ad363d4075,0xf7d324067132940a,0x74067193e3240671,0x6764d13240674b13,0x2d32406774d13240,0x9e75137d0f240711,0x1340b3e75136b40a,0x574d13409fd7564d,0x86d7510b3409fd7,0x39a24b9e75112d34,0x407554d134940751,0x9d0f24075138d0f2,0x7513ad0f2407513,0x592406709513d3d2,0xe751c9e3405b78b1,0x20cbca67513240d9,0x2407513240e9e713,5324702]
set_option maxHeartbeats 0 in
theorem stop_I6x23 : LevelN true stop_T 6 stop_D6x23 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 17 [0xb1d4c71d49bf6d62,0x4dc5dc1d01a91d53,9940]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x24 : List (List Nat) := decS stop_W 32 [0xf24078c13240cb7,0x751cd0f3406513bd,0xf3406513240dd0f,0x678b17a2406751ed,0x3fd2067fd0f13240,0x751f1d40d4087513,0x240ae75132400e0f,0x7139a4920675139a,0x240b0d710c349206,0x75136a405b7139a,0xb6d50d751321e0f4,0x75f913209b713240,0x90e0d7132419082d,0x132419035d713241,0x6ad713294190d9d7,0x4d24099751340a5d,0x7132402e0f6757a8,0xd24075139a3e0f40,0x130d240b96189391,0xd44e751324e0f407,0x325e0f40713240b6,0x95133b70751]
set_option maxHeartbeats 0 in
theorem stop_I6x24 : LevelN true stop_T 6 stop_D6x24 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 23 [0xd049342904019019,0xd6c0d01de0da1d31,0x7d10cbd2f6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x25 : List (List Nat) := decS stop_W 32 [0x6a40717b24190697,0x5132f2d07978c132,0xe0f40751374015e7,0x71da406986751326,0xa5d8712406946d6,0x384d240e3d7517a4,0x740751e9fbd24075,0xde924099742de932,0x87132407e0f675f0,0x34030e7510c4086d,0x9713208e0f6654b1,0x5dd24071391d2406,0xca751c9294065f91,0x240892d709514c20,0x406513ea40a5d751,0x120a9998675e9329,0xd07513cc9e0f207,0x2d240fb7513294c,0xbd751c94039d9751,0xc294190709513206,0x65f91240bed7513,0x5188d294]
set_option maxHeartbeats 0 in
theorem stop_I6x25 : LevelN true stop_T 6 stop_D6x25 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 40 [0x17d49353d22b4292,0xfaebddbdd1d127d5,0x37adafbd037d227d,0xa499a201cd0cd390,0x347d95d2cda5d285]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x26 : List (List Nat) := decS stop_W 32 [0x2d66513294ae0f07,0x511aeaa324712087,0x99a4e717b206966,0x75137c4dad075124,0x991ed7132409bd9,0xd9714920b9665124,0x419010d65183d240,0x6709513290a9712,0x5148d2407ba14c24,0xe758b12409ed7ba,0xd1240b975326a403,0x71a51340be0f7554,0xc2d0668d51340d9d,0x5d513294075188e2,0xf75193dc940d97f,0x9240d0651c9240ce,0xd0751aa240b9751c,0xd3243a0751aa32c0,0x7095132092d75f7,0x374190733d132419,0x764d132419074b1,0x74d132419]
set_option maxHeartbeats 0 in
theorem stop_I6x26 : LevelN true stop_T 6 stop_D6x26 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 50 [0x20d0e1d017993d28,0x9257d2090e1d0e1d,0x9067d067d01057d2,0x4cd30309403cd8cc,0xd105cd0c1d1c80,41015090]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x27 : List (List Nat) := decS stop_W 32 [0x29407112d3241907,0x20a95fd67de0f513,0x3d675e93db270713,0x371d270671320a94,0xfb66512ae240b971,0x535a24040e712069,0x4190753fa2403ae7,0x78b15920668b1592,0x3b039661326a3a06,0xed671314e2706713,0x20a966e671320a9d,0x2a71a51366d40713,0x24015d7134991d20,0x51370d294075102d,0xd075124d240d0d7,0xd13241907513fa28,0x8671e932072d678a,0x513705b67515905b,0x1d707159320a1d67,0x12c40a6d87095136,0x41907123a0698675,10146098]
set_option maxHeartbeats 0 in
theorem stop_I6x27 : LevelN true stop_T 6 stop_D6x27 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 43 [0x40d021db97156cd8,0x7d31d077d025983d,0x42d4902907cd0297,0xd3171087d0b087d0,0x1b5d3a15d3c037]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x28 : List (List Nat) := decS stop_W 32 [0x82d709132941907,0x404fdaad7533d124,0xd751bb3a8d407513,0x4069675f0d1240e3,0xf913209ba97f0d12,0xc9d20661382e2066,0xed67f91240b96713,0x371d29407189320a,0xe0d75124ad408751,0x1240e0d7564d1240,0x5112d24035d7574d,0xfc6709513492907,0x751c97405b717a32,0xc240751d3d240d0d,0x1e932004d77cd514,0xee0f7f912401c675,0x13290a9665e93240,0x294071320cb62d67,0x4fe0f065d75134ae,0x7189391d2067513,0xf0f324075135ae24,0x9599d1c9207510]
set_option maxHeartbeats 0 in
theorem stop_I6x28 : LevelN true stop_T 6 stop_D6x28 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 58 [0xd5997dd0d281d9b,0xd4d08cd10a7d13ad,0xea2127cb09cd010a,0x4a0d1db7d380d8ac,0xb09a7d03dca13c1d,0x9c7d09e9d7dc7da,0xb5e7dacd8d7d5090,3501]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x29 : List (List Nat) := decS stop_W 32 [0x2039675aa3fa2407,0xe75136ae24071aa3,0x320396751aa3247a,0xe78c1240698712c,0x41901c751e2d3401,0x675130cd2467f912,0x374043d71ea40698,0x75131f0f24075e9,0x963d0670951376d2,0x67512099fb675134,0x69fb67144d34920,0xd671893fa2067124,0xd513db2075120849,0x3d7138ed207967a4,0x135bd2075132079f,0x751240ab68e7095,0x4190b970951314d2,0x5fad134ed407f912,0x202bd6613208ae66,0xf6718935a206713,0xc924034d7513202f,81]
set_option maxHeartbeats 0 in
theorem stop_I6x29 : LevelN true stop_T 6 stop_D6x29 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 38 [0x62fca9f7df1d4ec3,0x1204a779135d81d2,0xbcd008d15997daa5,0xda2d018d1b6d008d,0xcc41d018]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x30 : List (List Nat) := decS stop_W 32 [0x5d24075aa3240ab7,0x513b74000d75aa34,0x4d2407518a7b2067,0x751da40998718931,0x932407512409946d,0x6712740b967144de,0x2099e6751329028d,0xd975132034d67513,0x9403f0f7514940b9,0x6751d6dc92465134,0x3267d4075132900a,0x8675e9aa320675e9,0x32018d675159e1d0,0xf0f751378d740751,0x7b2069751361d404,0x71e9320f4d670951,0x74190713203d4190,0x713266d4190713ec,0x82d8713297d4190,0x75bb324017d75124,0xbd290751f3e24099,610609]
set_option maxHeartbeats 0 in
theorem stop_I6x30 : LevelN true stop_T 6 stop_D6x30 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 34 [0x56d47d31210428d3,0x9038dccd03c92a57,0xd025b7a3dcd38d0a,0x5921f3d2910]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x31 : List (List Nat) := decS stop_W 32 [0xe3d874b13ea4067,0x75e9384d24075124,0x9a24071384d20a96,0x975e932940675e93,0xf2940713209ba99,0x651c920d9675135f,0xa24000d751c9cc20,0x75136f0f400a751f,0xc4d206716dd32406,0x6710b59320675159,0x89592067159326a0,0x87130d24082a78b1,0xdd0d7513ed240,0x75124000d2a75124,0x70796751207900d6,0x9670b32079668932,0x274190b975137c0d,0xe0d7124190b99971,0x90b9ead7124190b9,0x71355d2419071241,0x405fd7517f0f3240,387378]
set_option maxHeartbeats 0 in
theorem stop_I6x31 : LevelN true stop_T 6 stop_D6x31 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 34 [0x18ecd6ab80148d5,0xd01d403030fcd39a,0x8d258d12129c30f1,43525]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x32 : List (List Nat) := decS stop_W 32 [0x10d75f0d18a2407,0x112deb240754b174,0xd75131bd4028d75,0x10d2a75124010de,0x407130ad20665124,0xf5a240710b370d2,0x751c99ae2407518f,0x29400a751c99a240,0x6651aae3240751c9,0x94d327407159eb20,0xa407519f0f324075,0x1aa85d24075aa326,0x26a40713c7d20665,0x75bb3203d4075bb3,0xf324071d5d32706,0x71a512940b9751af,0xf32407510b24010d,0x51cf0f3240751bf0,0x8d75188d294028d7,0xd3206668d5129409,0xf0f74b1349066177,85140493]
set_option maxHeartbeats 0 in
theorem stop_I6x32 : LevelN true stop_T 6 stop_D6x32 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 56 [0xd45dfa55d3517d36,0x5934df974d00dd02,0xdec21dd2065d30fb,0x6dd6d03f1d2b4d90,0x1050d1c3d1b02ddc,0xddd1d0b7d32341d0,0xcc04dde7df961d03]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x33 : List (List Nat) := decS stop_W 32 [0x6dd97513fa407fd7,0x153d240d9751324c,0x72d6751324050e75,0x709512000d613270,0x3d4067513240ae69,0x7513240ef0f71320,0x93db207517a3cc20,0x406713ec7406751e,0x13297d406713266d,0x2069671355d24067,0x975108dc9406135a,0xd4004e7523d3240d,0x67513247ae6513d3,0xdc403ae71326a0ca,0x6974b1323a067513,0x329190678c17b240,0xe7513b8d4190751,0x326a4067513da405,0x67132ff0f406701d,0x294039671374031d,0x513ec40bae713]
set_option maxHeartbeats 0 in
theorem stop_I6x33 : LevelN true stop_T 6 stop_D6x33 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 37 [0x5dd00990d10df7d5,0xdda1d5eb21066a40,0x5d4c2a9519a95306,0x145985d095a29bb7,137]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x34 : List (List Nat) := decS stop_W 32 [0x4b9e650b3240bae7,0x751c94940d975132,0x40a3e7132006d2a6,0x8ad132406751356d,0xbd4d7511ae593247,0x133b4040e713240c,0x7bd06712079b9665,0xd67513c294065132,0xad132406713240f3,0x1f06709132940679,0x1f1324067513200,0x7e67132081d99671,0x40b9a3dd9713240e,0xd751366d4063e751,0x2015d7513201fdee,0x65135a6b40709513,0x1320d0d71c920396,0x67513294026d7095,0xf13240671eb323a0,0x6757a2404a997201,0x10c24086719a2408]
set_option maxHeartbeats 0 in
theorem stop_I6x34 : LevelN true stop_T 6 stop_D6x34 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 55 [0xd212128d73040190,0xab0d7dd568d21268,0x12ca09230d030d5,0x78d101ebe6d3b1d,0xdc8dd64d9a078dbc,0x4143a6d2fcba8]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x35 : List (List Nat) := decS stop_W 32 [0x3e671324036d67,0x5132940301f71324,0x5d0718924010d67,0x3294401f07513294,0x407095102d320751,0x124d32075501f132,0x75601f132407095,0x2cd3246095f913c2,0x40713294190a9751,0x13db2067513da63d,0x1d742d13db2067ba,0xc20b965701f13403,0x75801f134039751c,0x9d27d75901f13240,0x13240a01f753240e,0x5920751b01f24065,0xc01faa34070958b1,0x660fd10ed3240751,0x71d2099671add320,0xd9d671f2e3206613,0x124020dd97132940,0x519a240b975]
set_option maxHeartbeats 0 in
theorem stop_I6x35 : LevelN true stop_T 6 stop_D6x35 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 55 [0xb0d0ba8add999dd2,0xd209edddddcddbdd,0x8d303403088d3088,0x290303098d3fdd09,0xa0900ed7b092d07d,0x51de9101ed017c00,48]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x36 : List (List Nat) := decS stop_W 32 [0xd0cfd751d01f2406,0x391d2069675132a0,0xc927071c92ac4061,0x75124018dca70951,0xf4d6751bdd7b240,0x751340ab10e71327,0x1320f9d75132709b,0x6713241d04a67095,0x27081d671327032e,0x1f671327079d6713,0x124010d6613240e0,0x86d75326acad407,0x1320fcd9675136a4,0x69675135a40a6d7,0x6132408dd6713fa2,0x4092d7b2d124079e,0x1324082d6751e2d2,0x40a5d751374050e7,0x6713240e0d675137,0x6b740b971324035d,0x513294081d751]
set_option maxHeartbeats 0 in
theorem stop_I6x36 : LevelN true stop_T 6 stop_D6x36 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 47 [0x304031932ed01930,0x11b01303ed363d20,0xa8d2a8d48d201212,0xd404ed073521dbb2,0x11d99b1d70]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x37 : List (List Nat) := decS stop_W 2 [0x40cae751e6d24b96,332585]
set_option maxHeartbeats 0 in
theorem stop_I6x37 : LevelN true stop_T 6 stop_D6x37 := levelStep_fast (nl := 195) (nx := stop_X5) (decH stop_P6 10 [0xdb8d5ed291d2b8d2,0xd5d996e]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := (((((stop_D6x0 ++ stop_D6x1) ++ (stop_D6x2 ++ stop_D6x3)) ++ ((stop_D6x4 ++ stop_D6x5) ++ (stop_D6x6 ++ (stop_D6x7 ++ stop_D6x8)))) ++ (((stop_D6x9 ++ stop_D6x10) ++ (stop_D6x11 ++ (stop_D6x12 ++ stop_D6x13))) ++ ((stop_D6x14 ++ stop_D6x15) ++ (stop_D6x16 ++ (stop_D6x17 ++ stop_D6x18))))) ++ ((((stop_D6x19 ++ stop_D6x20) ++ (stop_D6x21 ++ stop_D6x22)) ++ ((stop_D6x23 ++ stop_D6x24) ++ (stop_D6x25 ++ (stop_D6x26 ++ stop_D6x27)))) ++ (((stop_D6x28 ++ stop_D6x29) ++ (stop_D6x30 ++ (stop_D6x31 ++ stop_D6x32))) ++ ((stop_D6x33 ++ stop_D6x34) ++ (stop_D6x35 ++ (stop_D6x36 ++ stop_D6x37))))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x0 stop_I6x1) (LevelN_append stop_I6x2 stop_I6x3)) (LevelN_append (LevelN_append stop_I6x4 stop_I6x5) (LevelN_append stop_I6x6 (LevelN_append stop_I6x7 stop_I6x8)))) (LevelN_append (LevelN_append (LevelN_append stop_I6x9 stop_I6x10) (LevelN_append stop_I6x11 (LevelN_append stop_I6x12 stop_I6x13))) (LevelN_append (LevelN_append stop_I6x14 stop_I6x15) (LevelN_append stop_I6x16 (LevelN_append stop_I6x17 stop_I6x18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x19 stop_I6x20) (LevelN_append stop_I6x21 stop_I6x22)) (LevelN_append (LevelN_append stop_I6x23 stop_I6x24) (LevelN_append stop_I6x25 (LevelN_append stop_I6x26 stop_I6x27)))) (LevelN_append (LevelN_append (LevelN_append stop_I6x28 stop_I6x29) (LevelN_append stop_I6x30 (LevelN_append stop_I6x31 stop_I6x32))) (LevelN_append (LevelN_append stop_I6x33 stop_I6x34) (LevelN_append stop_I6x35 (LevelN_append stop_I6x36 stop_I6x37))))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 1186 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[2,1,0,4,3,5,6,13,7,9,11,8,16,14,15,10],[18,17,12,21,20,25,24,22,19,35,32,36,33,54,43,37],[42,80,69,1171,49,46,1090,44,1162,79,83,1011,1088,74,1076,23],[2056,1119,129,1443,1988,1740,2074,1880,1491,1091,1843,1730,1957,1340,1430,2068],[1524,1999,1388,1336,1977,1146,1395,2029,112,1222,974,1393,157,939,961,152],[1114,1747,108,1780,2007,924,1782,2010,925,117,1913,993,1794,1683,1885,1797],[1705,1890,1807,1684,2077,1808,1685,2078,1415,938,76,1026,1574,1422,81,1717],[1030,2073,897,1785,1342,1385,1189,1144,77,1519,133,1720,1987,1632,1810,1617],[1815,1194,1992,1433,1791,1407,1351,2011,1600,1756,989,2048,1604,1481,1924,1749],[1911,127,1211,104,125,119,1362,1623,1625,1317,1932,561,1353,1130,2070,903],[2012,1360,105,1379,1504,1191,1411,1347,1964,1083,1676,2015,1677,2016,2062,2063],[2038,954,1951,1901,1696,1357,1573,956,957,1368,1975,2014,970,1435,1129,1606],[1414,1224,1416,1396,1417,911,1419,1420,1514,1713,1691,2071,1906,1062,1429,1346],[1140,953,1662,1474,1376,1525,1031,1108,937,1997,1862,968,1963,2031,1614,1588],[1213,1559,1982,1560,1983,1593,1135,1595,951,655,1841,1768,1656,1968,1570,1544],[1629,1256,1715,86,1576,1427,1934,1581,1774,965,1273,1033,1557,1324,1585,1043],[940,945,1818,1206,411,1310,1120,1216,908,1555,1556,1558,2017,103,1926,1973],[1580,1235,1364,85,1242,1569,2054,1059,1473,1875,1786,1212,1960,966,1215,1882],[106,1778,1914,1197,1037,1673,1741,1944,1137,1017,1182,1243,1466,1304,1467,982],[1006,1439,1316,931,1019,1040,1041,1198,1611,1384,1737,1994,1865,909,1045,1850],[1802,1535,1049,1054,1318,1842,1020,1716,1832,1306,1520,1903,1936,1303,1270,1905],[1380,1307,1742,1008,978,1854,2040,893,1578,1858,1065,1998,1077,1295,1942,1035],[1640,2066,134,1161,1263,1264,1402,1904,1693,1271,1292,1793,1331,1762,1462,998],[1834,1199,1766,1170,1370,1231,1214,1480,2079,2053,1811,1218,992,1148,1392,1046],[2060,2058,1305,1682,1605,1406,446,1156,1139,879,1771,1659,1772,904,1478,2044],[1068,1970,1697,1860,1732,2027,159,1637,1229,2032,1758,1643,1290,1500,1112,1671],[321,1915,1589,375,1743,1371,1547,1363,1460,1087,1872,1190,1412,1616,195,1483],[1612,2002,2009,1724,1702,1507,1348,1869,1497,1976,1830,1941,445,1447,1372,1315],[1124,1826,1829,1879,1635,1701,1007,960,268,1180,298,1428,995,1562,1551,969],[1365,433,1337,1425,1609,1389,1817,1809,1839,1837,1355,1912,1575,1787,409,1674],[1789,1528,1891,425,1387,1490,802,1773,1219,1868,1596,1566,345,1398,1401,1902],[2019,1698,1995,1752,923,1458,1285,449,440,1155,323,1692,1463,1735,2055,1897],[1070,1723,1672,617,226,1920,560,1476,1654,1154,1923,428,429,263,147,1160],[1624,1449,1121,1232,913,1323,907,1482,1464,438,1485,1510,1343,1487,920,1488],[2061,1172,1714,1950,1543,1225,1195,122,861,743,1859,1128,926,928,930,959],[1658,1399,1022,1063,1067,1069,291,211,1688,1800,1801,1086,1201,1686,2046,1328],[1350,611,1779,674,975,1175,653,823,868,1455,1100,758,1106,231,166,204],[374,648,1301,558,1176,824,1177,1783,838,1178,798,1517,1453,1523,1329,790],[236,289,2059,1475,1846,1526,205,206,1863,210,1583,1607,1704,1042,1366,422],[1248,332,1722,1394,1918,1967,605,1446,1013,2008,1597,1927,1539,1418,131,828],[126,1230,710,912,1939,2043,1553,1099,246,1726,914,1554,1276,293,1058,1509],[1719,1893,1765,1465,915,1506,1505,2045,464,1247,1151,471,1710,331,2018,1207],[1159,2020,369,1056,1057,1055,569,810,1098,1145,1066,1205,1814,934,1636,1552],[222,1561,1147,1241,1699,1567,1437,1153,1436,1805,818,1877,1935,1499,128,1881],[1105,439,1344,1470,1883,1965,1884,1966,980,1916,1917,1157,1251,27,1577,1518],[1029,981,1798,1240,1125,1126,1244,1174,1838,1440,1825,1320,2030,1185,1529,1133],[1530,1187,1799,1895,1136,1590,1591,1349,318,1299,1313,746,1375,1813,163,1183],[1563,1639,1309,1421,1093,1495,1267,1687,1345,949,1784,1990,1857,1266,1958,1217],[1179,1909,1792,1795,906,1853,405,1404,1223,1739,2065,143,1874,1679,1937,1496],[1755,1844,1164,1888,1382,1332,2076,1409,1200,1775,1397,1928,2052,503,720,1700],[1383,1078,1246,1308,921,1288,1469,1003,329,1725,793,1101,1072,1980,1981,1227],[1228,1261,1265,1322,933,963,1907,1044,1311,454,461,2021,2004,1009,952,2023],[1010,2025,1018,889,983,1143,1226,713,1790,1378,1234,1109,1996,1757,1921,1641],[1152,1642,1922,299,1759,1644,1618,1489,1760,1645,1761,1646,1444,1750,1452,1210],[1024,1461,1670,1367,1531,1601,1203,1424,1294,1887,1075,1074,1186,1508,1073,2080],[1150,1484,943,1158,518,1627,1314,580,585,1025,1278,1060,1703,1283,1445,1286],[1004,922,695,650,1492,568,877,865,1681,1272,750,1330,1028,1845,1236,1479],[1678,1448,1494,550,549,1754,1694,251,1358,1359,1940,1864,1840,1092,1582,919],[1803,2051,1821,728,1665,935,257,916,942,487,917,426,941,473,361,816],[701,988,250,1851,1718,218,1708,1894,447,486,1369,613,1442,1441,973,1352],[1781,1141,1824,1102,1027,1847,237,203,1733,1459,1181,1849,1861,436,1736,399],[418,1804,1297,538,1123,899,844,1876,854,1426,208,1835,1080,430,382,1727],[1521,1502,1763,1079,1532,1202,1014,801,1516,1548,1579,2042,175,238,1550,1477],[1764,1707,1001,402,1192,681,850,1374,742,1233,448,1565,1886,1945,673,1546],[1738,835,1571,1149,2034,1866,1620,2006,1594,615,130,827,1321,1471,1403,900],[902,220,1503,1038,170,1039,410,1413,1889,2013,832,1753,719,1468,1326,1132],[1047,2050,621,867,1204,272,267,229,1584,1962,463,372,1541,896,297,1788],[874,884,256,322,28,891,1034,2036,1511,337,607,1220,514,1898,1899,1734],[214,1745,1493,2037,1956,677,1910,1586,1587,482,1338,1608,1000,474,586,1931],[183,1540,1527,155,1822,1104,1107,1873,576,1209,2047,537,1856,1776,1777,820],[1892,1325,385,509,271,459,573,1631,807,403,892,249,1289,1954,1955,259],[1167,1113,1334,557,846,1472,1354,468,1400,435,442,663,553,856,870,113],[635,830,805,715,207,162,456,312,815,254,668,414,976,583,1390,417],[31,1744,660,671,536,30,1269,766,1993,1274,685,1769,511,2039,1572,1257],[552,826,1971,1812,1094,1095,1096,1097,774,1377,437,1287,1513,1729,641,603],[845,984,765,176,225,1431,1052,977,1012,1598,548,895,735,708,1277,1238],[1434,441,2033,2035,359,1655,672,1254,525,1989,584,596,1770,863,712,1165],[191,184,1275,1166,253,1293,1831,1237,1036,216,1816,416,476,470,950,1173],[1064,709,1974,1361,2075,1979,944,1081,1082,451,1438,357,1827,1456,749,1279],[1282,1486,971,1005,339,1984,1117,1118,391,2005,354,927,842,797,408,325],[575,1751,795,265,1245,219,684,649,547,1071,1053,1680,1633,1991,444,1689],[809,1454,1501,1908,266,279,179,1833,1296,1221,196,1925,556,822,1522,1339],[776,1356,783,158,967,1961,693,662,1298,2049,510,1255,1391,467,1533,93],[1262,1142,848,727,730,453,1138,1250,652,656,1626,665,1253,508,591,593],[598,1630,1260,871,796,771,247,1978,213,1333,1638,1239,215,496,327,324],[1711,1721,319,1649,1806,377,378,1650,389,1652,1249,910,599,507,1016,721],[1103,245,1208,1122,1089,1929,1423,174,1281,1085,588,1196,232,194,347,1168],[1169,1985,1592,1312,962,753,1450,1657,901,1695,2064,1896,1050,1300,1867,690],[692,528,1952,535,542,1002,1051,530,540,541,1268,986,1549,1280,1819,643],[687,979,1252,501,804,745,703,762,281,240,260,1405,1796,905,1410,1048],[947,524,521,1373,574,782,1457,1084,1647,303,882,887,734,1878,328,121],[1870,1731,2041,1603,1432,1127,886,991,2000,400,406,335,1648,1534,608,737],[760,770,666,1599,851,1948,1728,1327,1512,1855,654,659,667,1545,554,1900],[932,876,859,872,739,700,235,996,1564,1669,212,2001,401,918,419,301],[1943,1568,383,1946,386,680,533,1661,1919,421,494,334,1653,1622,594,707],[997,1651,1675,1690,1621,1748,623,1302,1291,669,562,1660,786,864,2003,1134],[1193,1767,587,1061,788,490,688,885,990,292,1341,273,647,1823,1628,515],[516,705,1381,2057,285,1386,2024,834,858,1664,164,1619,531,532,2026,1498],[1852,1284,1188,78,847,1542,1015,597,1131,773,1666,283,262,276,1451,1319],[1032,1848,182,1746,2022,2082,1949,1538,274,1115,1116,1537,278,1712,1930,1828],[1938,1634,1663,985,172,1668,811,1163,201,948,311,751,2072,634,696,544],[898,500,888,733,779,243,498,636,1871,1969,578,725,699,2028,1667,478],[1947,1820,2069,144,706,1959,999,1408,1706,1972,26,946,1335,1986,609,620],[1021,994,1836,2067,1515,987,716,1613,1615,1953,1602,1258,929,1023,785,936],[1110,1184,1111,1610,465,645,955,1259,958,841,780,964,457,972,2081,1536],[800,185,178,1933,767,1709]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0xa24081a5135a2408,0x5135a24082dd5135,0xa8518ac92407ba,0xa6967599d1c924,0xa08513404a5b7132,0x3243a08513dd3243,0xade517b3240851eb,0x7c4075132740f4d8,0x13240ab4dd855c13,0x4a851e93240a9d85,0x9322b40851e93240,0x9685132c5d06751e,0x327402a681327403,0x40671326a4039681,0x8710c324067139a2,0x3274032e8516b240,0xd842d513240cb851,0x24036d8513274081,0x513274079d81a513,0xd3240755c326a407,0x75177d32407515d,0x54b13494]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 233 [0xce6ce1342f2b0e4d,0x10209cef4d528ce7,0x5d101010101442f,0x35d025d80202015d,0x1025d55d45d025d,0xe103901010101039,0x885d75d32965d3ac,0x9043907b59bce242,0xa5d190c9095d080c,0x519dce5b5d19cce5,0xe74712ece195ca19,0xde60542f0de15fc,0xd5d8b59c5d061de0,0x6ae5d22de6910d24,0xde737824806df5d2,0x64de335d16d642f3,0x92097826d7375de,0x446d7266de27236d,0x39010742f0107097,0x3217de2359232103,0x92428de156d23592,0x5842f143913966d6,0xd699de02930942f0,0x9bdeade06a42f076,0xde96d04b42f086d6,668]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x3240751c927400a8,0xb7512405b87516dd,0xbde324075132b405,0x3a08189320ca6751,0x133b7407518a3dc4,0x24078c518a324085,0x13240ab4a851cde3,0xd081324042e69685,0x3740398518a324e4,0xba51374031d81a51,0x35a24075329404a6,0x69855c1c9240755c,0x3dde2407513fa240,0x6d8b4d1324039751,0xd3d2407513240992,0x407513240b9d7513,0x13240fde7513ede2,0xd240751352e24075,0x8513262e40751387,0x2e240754b13243a0,0x51380e403975137]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 244 [0xa6d0230ede101dde,0xb101019b10c42f01,0x51616fde5fde0109,0x95d0c9095d043951,0x50ee79270c9d42f0,0x2f1412730ee78272,0x15f42f1c6db6d4e4,0xc9043949949941ee,0x195195190c9052f0,0x591092ee99599828,0x152f15120d301591,0x352f10252f151541,0xee01fa452f010410,0x84955dd6d552f523,0x9e6d652ff9519519,0x6d69020752f02084,0xf6ee695ee30d4eef,0x52f8ee7ee107d852,0xd9063901828a52f9,0x90d99ee06390b52f,0xd90239069c52f023,0xe0490d902390d52f,0x9bee049069e52fae,0x10103f52f0c92b0c,0xcee117d062f32913,0x2591259141413914]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x401ee75132400ee7,0x68517a2409975132,0x382e24071324082a,0x7dd7513c9d240751,0x51326a408513cc20,0x407ba51326a4081a,0x32940d9d75132ee2,0x7ba513297d40851,0x34ee24075133ee24,0x2a67134920396751,0x51391d2407134920,0x15d7f5d51327408,0x7513240d0d751324,0x89324075132405ee,0x85132408dd711d1,0x6ee2407a1e513274,0x67130d32402a7513,0x37ee240751361d20,0x24075132408ee751,0x513240a2e751392e,0x5133b4087]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 283 [0xdee0403910104390,0x70103dee10109a01,0xee09709740d29eee,0xc5d46d3fee27d71e,0x90190fe2162f50d2,0xfe2390237d262f01,0x81360d019082fe01,0xd3fe147d360d1323,0x67d5901049057d70,0x9180d462f77d362f,0x4057d180d5fe4fe5,0x121662f2124562f1,0x608fe7fe0206fe2,0xfe297d10d08fe87d,0xafe536d26525afe9,0x6290dbbb7da7dab2,0xde7dd7dc7d694262,0x69bfe18d08d262f7,0xdfe020a0d1dfecfe,0x20d0d12a1c0db0d,0x151efe51f0de0d2a,0x1d12121762f51efe,0x28d801d181296290,0x139109ee19862f41,0x828952ffe01fa010,0x4904938d89289ffe,0x490208000f0248d0,0x2390da8023901010,0x193b100f0490d90,0x101021200f12200f,0x10103962f010]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x9324075132409ee7,0xc8513a7d24078c18,0x7c20675189320799,0xee75132aee407513,0xf91320a98513240b,0xd7cee51327408095,0x3240e3d751324082,0x25d653240b2e651,0xd7513dee24071324,0x324035d7513240e0,0x2407513eee240751,0x5130fe2407513fee,0x402fe65131fe2407,0xca8513c2e2407532,0xa240ecd85135a240,0x98513240e9d75135,0xfe2407f5d5132409,0x513fa24006d85133,0xd00a7b2d132400a7,0x132c2d00a7513280,0x5132404fe75]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 273 [0xa62f03903b802390,0x300f020972792742,0x904952760d9da0d9,0x62f20858d0811d04,0xf03c903c9c62f03b,0xf069029069029400,0xf21da90cba920400,0x31d1931979379500,0x41d500f792979379,0x51975600f51d79db,0x7600f7671d761d19,0x168d45159159181d,0xa091209159124259,0x1d0a1391d1293290,0xd129329700f1b1da,0x1e1dd1d700f13c1,0xa010413910104091,0x490101040109101a,0x69151209069d62f0,0x104904900969209,0x2f13ae62f78d3101,0x929629800f4f1df6,0xf876d072ff91951,0xf15900f69088d880,0xa00f4f1d15151172,0x151a00f15b00f151,0xe00fd00f060c00f5,0xf141f00f060c00f,0x10f241f00f142401,0x121110f121]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x7d240751345d2407,0x7513240cbca8513b,0x743a0798513dc408,0x67513273a068532,0x13240d2e7b2d1324,0x90a9851327190685,0x513240f9d7132741,0x40f3d75132405fe7,0x6d7513da40875132,0xda2406fe85132404,0x2067517a24087513,0x75132c2d067513db,0x24089c85132407fe,0x40751374031d7513,0x132021d61a0dd132,0xe71a51340399981a,0x324c0d085132408f,0xd751329403975f91,0x409dd6985132409d,0x9851355d24075132,0x51355d2406]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 286 [0x839310f210f1272f,0x4000f410f1372f82,0x1098d2930293828,0x2942910103472f01,0xdb8da8d23a2510f1,0x610f827142610fc8,0xf151710f7482726,0x4a5094a5d8d4a571,0x95198929810f4a42,0x8d910f810f895891,0x90572fd90439089e,0x194194194bd90403,0x19dad94f8d672fd9,0xfb10fa10f4b1929,0x2d3d10f0d909dc1,0xe10f19d0693d10f0,0xf10f3e10f06929d3,0x29029020f412d1a0,0x93120f40d090097,0xf7320f220f3020f3,0x2d6772f59081d420,0x20f64296872f39d2,0xd69d59d49d6863a5,0xf2715282620f206,0x9249149782827562,0xf79d0720f1902124,0x9d21820f1972f820,0x25912140392199d8,0x3293249249149121,0xf32d59920f329329,0x91a72f920f42da20,0x195194912b9da9d5,0x9dc9d76749767497,0xfb20f429429b72fd,0xe9d141c20]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0x65d7513240b3d9c8,0x5132409fe7513240,0x2406985124069fb7,0x75130ad24075135a,0x1c9320751356d240,0x4075f91c92407095,0x1340bc0a755c3fa2,0xa320751e2e324075,0x85159eb24070951a,0x32407513b7d240ca,0x75132401ad751afe,0x24004d709512c320,0xd75133b40397513,0x13c7d24075132400,0x3240751add324075,0x7513d2d240751bdd,0x3c241908513c2408,0x75132ad24075f91,0xd324190851e2d324,0x51314d2419085152,0x514c3241908]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 350 [0x41410b4559559559,0xf41412140b141242,0x20f06069f9d02d20,0x600ad00ad060202d,0x62ad1ad00ade20f0,0xadc72f51030ff20f,0xf86d72f4ad130f13,0x6de72f0419419230,0xf330f5ad1f72f088,0x530f01828082f430,0x82f2e0d027ad6ad0,0x139ad18ad6ad3121,0x82f15121512a1213,0x30f015382f151542,0xf0630f0101010106,0xad79aad121212730,0x482f36767986794b,0x138830f38dadcad3,0x98951951984978d3,0x3930f10101930f84,0x2795ead79582f010,0x9194198949279279,0x3989449649894968,0xafad04039a30f064,0x639010309a101019,0x2682f0f9bceb30f0,0xe9c30f06782f0190,0x89029890882f0e90,0x41929192952d0890,0x29e30f01958dd30f,0xd982f0c90c90c919,0x9049049f30f0190b,0x2d62d08903f30f08,0x140f0439040f0f97,0x82f069029a82f069,0x2f191bd240f8929b,0x89e82fd82f5195c8,0x9099f82f089582d,0x89340f50919d8d0,0x93bd89992bd]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0x240d985134190bc7,0x85f9e932407513da,0x20a96751e9324069,0x68132740cb681e93,0x340bc67132403999,0x32407136b2406751,0x87519a2408751f2e,0x510c24087513ec40,0x4003e751324036d7,0x81a1324025d75132,0xe24071a513240e0d,0x7513240cfe7513bf,0x24010d751324010d,0xe75132403ad75189,0x274026d851324013,0xd75132065d0a7513,0x13401b7512400ad1,0xa8513274089d854b,0x3dc740751326a40c,0xd6751327402e0851,85139460]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 317 [0x4089070440f0440f,0x29092f4540f1a890,0x9192f740f7640f3,0xa92a92d9d840f737,0xeb26eba2d92d2092,0x5bd4bd940f5b2d09,0x27bd6bdc2da40fa9,0xbd8bd09d2db40f59,0xbd51abdfb32e1d39,0x5457bbd45bbd475b,0x2fd40fc40f387cbd,0x9fbdebd36dbd329,0x3e40f23392f3c20f,0x6d0cd4f40f1f40f2,0x101051150f050f2,0x12121250f013492f,0x50f146d1cd4250f2,0xcd2cd59129429593,0x50f10102960450f3,0xf515120912550f04,0x9a010139100a1650,0x92fd904cd0639010,0x131bd904cd063905,0xf401b01b01301b10,0x50f015cd850f0750,0x139013950f10139,0xaa50f0139101692f,0x9410c69b50f540f1,0xfa414924c50f1414,0x1d50f154141d50f1,0xe50f854141e50f54,0x69aee5929792f594,0xd329329b9e2df50f,0xd7cd21892f060f6c,0xb59160f12992f1a8,0x20269260fbee5902,0xa92f8cd549360f26,0xf560f460f249262,102]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0xd07975132c0d0797,0x91327419085132e4,0x24085124190d1d70,0x51240998851bb8a3,0x740751327401c809,0x85132f2d407513da,0x3240685132740dfe,0x513223e40790d189,0x5d0851327433e08,0x132741dd08513274,0xad40751327409c85,0x1324ad4069851324,0x86751592740ca85,0x513274072d851592,0xfe407513274012e8,0x9851320ab675132e,0x6cd980951320a99,0x7513203d40751324,0xd324067513275d40,0x85132740d4081b5,0x3ec7407513274a0d,81]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 254 [0x4934934932349349,0xc10f49cd7492497,0x4089070760f0760f,0x36951d4994994890,0x960f59860ff8d359,0xfc92fb92f291a793,0xd06906909002da60,0xf510f19291929ac,0xbd92fbcdf91929b6,0x2f2dec60f1965293,0xf80cf92f695b1ae9,0xd18098611de610a2,0x329329d60f5929f2,0x2420e60f591a2f29,0x792a2f82f60fca59,0xf792979679194196,0xddcd399ccd792070,0x90297170f30fcdec,0xd371dd00dd170f32,0xf50d03d2c0301c2d,0xc370fe9270f593a2,0xa2f3470f594a2f53,0x284c1bd549213135,0xf4bfea9202828249,0x3dd670f419419570,0xd6a2fd9090770f19,0x912d0d90d900904d,0xd7a2f01901929192,0xf8a2f38870f00929,0x192970f35dd83870,0xf59aa2f2799a2f4,0x1f5d6dd21ba2f2a7,1231407]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0xd40751326a40fcd8,0x513297d407513266,0x24065f913240e5d8,0x5000f1324071ffe3,0x9039998124190b96,0x85cdd13240713241,0x40698851240a9998,0x24a0d0698851240d,0xb98ba514c240751,0xb55d24081a5f9124,0x751c94924075136,0x2400a851c9100f24,0x15932ea0685124d3,0xb85132e1d4050d85,0xb32407515932b405,0x51322b07968522d0,0x4190751321909968,0x9132409968136b2,0x240685f0d1324068,0x514c3240685152d3,0x200f858b1324068,0x2c349240858b1324,81]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 225 [0x970dea2f17ddda2f,0xfb70f329329fa2f3,0x91b2f8dd0b2f1c70,0x141e70fd70f42942,0xf032d2b2f690f70f,0x3d134b2f131613b2,0x213d2180f080f321,0x2fbdd1d1dadd39dd,0xd07675195197575b,0xf0b9032b9cdd0223,0xe2de60fddd3bd6b2,0x6989982ee996999,0x280f1391fdd0edd1,0x31380f3233d32339,0x102480f0207b2f02,0x42580f010ed08b2f,0x9459443d2680ffcd,0x21212129b2f14145,0x9094c0a9456780f4,0xf21ed04040ab2f0a,0x2eda9db329a90b20,0x980fa40f729880f7,0x9929bb2f99a80f09,0x9b93ed296b80f6b,0x929bcde2d99a60f8,0x75ed2964edc80f79,0x9790d80f809ddd,0xf131067ed0986ed,232]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0xa2408517a3492068,0x3240e5d99851593f,0x968513200a996851,0x3300f40651593203,0x798513207921d751,0x20799c7513240ddd,0x809513db2708513,0xda2408095132f1d4,0x813da20a967517a3,0x4099681e93240396,0x6813209ba965e932,0x240b96618932404a,0x2406136b24069681,0x5124039b9751400f,0x240b975f91240b97,0x51324c0d0998510b,0x40697510c3240398,0x10c3ec24085123cd,0xd07513492c1e075,0x349269d07513492c,0x85132400ad0d851,0x51893fa24]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 229 [0x253d8ed090f0f80f,0x290fe6d690190f10,0xdbedaed9ed2f0d01,0x492109109020b9ca,0x4968949381492491,0x9535195194954975,0x93dedb9390fced51,0x200900900900931,0x490feed009020602,0x42590ffed492d0a9,0x92970fd29690f42,0x90f790f0cb2f27bd,0x2092451a90f990f8,0x92d90fc90f3b90f,0x854fd33fd2fd1fd2,0x81592b95fde90f25,0x903fe10200900901,0xa131f90f63d0200,0xfd6fd312f90f2131,0x100a0912108fd17,0xf349349090101209,0xd5125109509010a0,0x1010db2fafd1019f,0xb2f11a0f020eb2f0,0xfd2bfd12a101010f,92]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0xca75130d32e1d408,0x24190edd8514c240,0x851324190a2d8513,0x401c7f9132419039,0x15ad7a324085f912,0xe3d8517a32403985,0x24069868517a3240,0x408589327402a851,0xc3240851d7d39a2,0x513497400a851fdd,0x7db0d8513240fb68,0x76d2400a85132402,0x8515930d32068513,0x5b50d85189592408,0x1593240cb8513240,0x2408510b59324085,0x8959240851590ed3,0xa4d5132404a858b1,0x74068513c3240ab8,0x17a32406ad809132,0x42e6757ad1324075,0x7518a240b9713240,0x54b18a340]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 214 [0x2a0f419dfd419404,0xd4a0f699963a0f99,0xedefd996992a0fe2,0x90c2f06095c99694,0xfa9db70f3100901,0x95a0f6793793795a,0x96a0f373dffd7937,0x9ded38a0f097a0f7,0x19b9000eb99a0f1,0x1009990371d72ed2,0xd01c2f1050f51509,0x629aa0fd7d3291af,0x4dde15252521ad63,0x990103d79d313062,0x2f404946ba0f2990,0xe20eca0f09910e2c,0x4c2f2da0f3c2f430,0xe50e40e749994749,0xa08970e151569060,0x80e29009d44a2944,0x755c2fea0f193090,0x930947429429fa0f,0x323096c2f3830930,0x1401013910101039,0x1010401390]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0xb98513db24062d8,0x5127406981a51274,0x8537d13280d408ba,0x5a24085134920d96,0x858ad13240751893,0x59320851593240ab,0x51240872d7095189,0xd24085132405b2a8,0x43e1324075159345,0xb407985124000d65,0x3260d407985133b2,0x7132419082a8ba1,0xc3241907139a2419,0xaad859ad13240710,0x2bad406851bb3240,0x68513ea74068513,0xd5d32066513d1324,0xed68f913240a9681,0x240a1d3975132401,0x240854b132406813,0x2cad40398510b893,0x5124010d6513]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 246 [0xf429969090e8de1,0x3d02a0e84242690b,0x201cdec0eb0e66c8,0xf62962917c2f020,0xe3b0f89712b0f1b,0x4b0f40e0e020703d,0x5e92c040e0e0e0e0,0x1e1f0e21528c2f,0x419a19c2f0104391,0xa11e1019a01ac2f0,0x17b0f6b0f5b0f409,0x1cd02324148b0f10,0x980cd8956878bc2f,0x928901cd892cc2f8,0x921e9b0f479dc2f8,0xf19479297941941,0xfb2d8609ec2f5bab,0x31e11a29809b9fc2,0x7529bb0f50941e29,0x97290d2f7457295,0x51ecb0f20a91d2f2,0x2361ee40f2a960a9,0x83db0f301971e323,0x295141eb0f3db0f3,0x24250948fb0fb986,0x312d2f31b81e0b0f,0xf30c0f031cee31b0,0xcd11b31311c0ffb0,5]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0x34d811d51349207,0xc9201b0a75134924,0xa6811d13200a651,0x1e95932068513270,0x6a4081a159320675,0x3243a01ad8515932,0xd8518a3240d4d851,0xb23a07513243a0a3,0x7513243a0cb8513d,0x79698513280d3a0,0x3241902a813260d4,0x709513406cd9818a,0x3da4068095132940,0x8515ad324068518a,0xa327408513ea4086,0x406813270a967517,0x13492708144d8932,0x71a1370d2407095,0x92401b7ba1370d24,0x8851c924079751c,0x924190885159243a,0x513dc43a088515]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 230 [0x50f10141512c0f15,0xd2f121291e02010c,0x80f52b1ea1ea0e13,0xf3232a2d3c0f7078,0xe320e6d1ec1e34d2,0xf4c0f15d2ff1ee1,0x9599502e16c0f85c,0x7c0f1496496d2f49,0x122d8c0f617d2f7c,0x8d93d826288d2f26,0x62329c0f3629d2fc,0xd19457012e232669,0x79bc0fac0fad2fa3,0x79cbe9cb8c32e22e,0xcc0f79bd2f42e193,0x94b9529198c77a0f,0xd09299952e029459,0xcd1940d772e62efc,0xec0fdc0f197cd2fb,0xeeedb2dfc0f2790f,0xd0f204a4bd82e41,0x3c51e8b92e26d2d0,0x909c5eda94aa2e7b,0x2f019b2e2820a90a,0xd2f2d0f1d0f020dd,0xf2321391e32020e,0x4d0f3132391e133d,0x13b9013234d0f323,798227]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0xa0696751323a0868,0x137c240500f81323,0xf9d8513c3274085,0x2ed3240685132419,0x2d685e9327406851,0x57d3240685132706,0x696851eb32406851,0xd5d327408139a240,0xb9751324e4d08851,0x4b18937408512740,0xb971a51240d1d75,0x136b2402a855c124,0x2400a851c9274075,0x1324190d98513d3d,0x2d809f913240681a,0x40e3d685132401c8,0x8513240a2d685132,0x240d96855c327406,0x8ba132404a681a13,0x406968f913240396,0x2f1d40696813240d,0x5132441d04a813]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 224 [0x7792b3dd2e05dd20,0x727cebd82825d0f2,0x2d47ab3d72755d0f,0x9890192bd0340f45,0x80ee8d090696d0f1,0x97d0f2909929099,0x4bd296931ee2e293,0xbd29d0f68d0f1909,0x9829602930ad0f9,0xcad30900e39a0f8,0xcd0f51e2bd0f8098,0xd0f0190dd0f19323,0xf1f2efd2f01fd0fe,0x1023fd9dd1241fd0,0x14539151aa513910,0x13910e2faa039015,0x2411e2f109101014,0xe10202e2fa1e03e1,0xadd123e005d07d13,0x6933e73d38ca9329,0xf29c2d686869343e,0xc3d6940d02d193e2,0xfa0f55959c809296,0xd53e83dd5d24168d,0x8b9d32c70fac404f,0x19019063e09b9583,7594384]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x6b404a754b134087,0x65132405d0998513,0x59322b085132065d,0x7522d1240b970951,0x3d07968518a33b40,0x5f9132190685132c,0x74190398513209b6,0x68132741902a8132,0x2403968517a24099,0x851240d1d6701d13,0xb9e0d8590d132740,0x349400a998513240,0xd851370d24099851,0x72d665f91324026,0x4075153e32407132,0x13ed3240758b1592,0x6968095132707985,0x3241909985132079,0xc809513270a98091,0xad9685600f132406,0xcdd1324068532404,0x51371d2409985]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 227 [0x1010134e2f01010,0x10b2932910403901,0xbed0e0f310b1524,0x213131e0f131e0f3,0x9460101013902e0f,0x2090bca9e8d072da,0x9b3ea3e93e83e009,0x83e0f6dd5823e190,0xd3dc3e09290fd729,0x5d3e7425e0f44e0f,0x575d3e7d3e747151,0x5e2f4192474e3e54,0x92076d69013f3e69,0xf697e0f6e2f6e0f9,0xf63e3d7e2f6938e0,0xa928a43d5204e8e2,0xf68a9e0f604ea2d,0xa5a953c2c8a04eae,0x9ae2f51519e2f158,0x24ed0e14e0290296,0xf02902969134e6ed,0x89289be2fce0fbe0,0x6d4289519519de0f,0x41d244e83b10f41b,0x68d515ada44a054e,0x69037d68ee0f6869,0xfe0f64e]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0xb9878cd12406987,0x9851240d40875124,0x700f6554d132403,0x5f9132405d081324,0xc63e751240b9a3d7,0xd13240b3d851340b,0x758b132409c8590,0xd32407513c2e269d,0x75102d3240751e7,0xc92408751800f324,0x40751900f3240751,0x24d3240751fa91e2,0x24085123d3240751,0x1aa2408758ad1893,0x40751345d2405b85,0x7d3206751a00f32,0x40875173e3240751,0x5b00f132407512c2,0x419081ab2d132407,0x7517b32067517b32,0x19092d85f913c240,332580]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 290 [0x1010101013ce2f10,0xf0f101300f0f010,0x4e31f0f31f0f3130,0x941793695070f357,0x14392f0f32932910,0x3f0f40390390de2f,0x95403901ee2f0439,0xe7677ed51951951,0xe2f1010104904905,0xf0f1525614f0f61f,0xf0f6f0f78d10f2f5,0x2f8289cea0d1f2f7,0x88d3f2f01901922f,0x4f2f101010101012,0x6f2f21215f2f0101,0x9f0f8f0f17f2f212,0x901949828d0d8f2f,0xff6d9f2f84e0c01,0xaf0f1af0f126ee8e,0xcf0fbf0f2ddbad41,0x9af2f414df0f1541,0x7354927941941927,0x5195194975385349,0x121ef0f27497f50f,0xfd2eead1ef0f212,0xf1067419419495ff,0x1f712e0f01040bf2,0x8cd7101f94e32900,0x4e767357a4ecf2f3,0x29df2f753853b4e4,0xf89201f08972dc4e,0x8908929890890301,311440]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x190851324dad0ab8,0x12401c8751e2d324,0x4070951324ed4085,0xf0d132407533d132,0x240713240a999685,0x1f7d3240751c00f3,0x2408ba513db24085,0x83e2740842d513db,0x4075193e32407513,0x513cc202a754b137,0x240698564d132407,0x510bb1e2407510b3,0xc2d07510b3240b98,0x1d00f324071a5132,0x32407574d1324075,0x51340bca3e75112d,0x320675135a2400a8,0x85135a240685193d,0x92407514924099fb,0x132740e5d85193dc,0x4088189593240685,85301922]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 247 [0x2f8970e1bdcce595,0x93793d4e363890ef,0x3d4e3f951d3d4e30,0xf379ff2f21d29479,0x3193003f19e4e401,0x90931d79203f103f,0x501f7297f4e303f7,0x709d9d61d7519519,0x3f091209232354e,0x1f817c0f4294294,0xf05e3230249d816,0x9f2d1945c2701fd6,0x2960503f1701f01,0x25e15e4603f1801f,0xa01f2901f18703f1,0x28a01f121803f621,0xfb01f329329903f1,0xfb03f35ea03f1c01,0x3e01091091209d01,0x1f01040c03f100af,0xd03f5151209151e0,0xf1011ff01f329329,0x9060f1f03f91de03,0x3f1211f111f32932,0x13f0139057dc1d01,0xd380f10390101011,0xf0313f060213f3f1,0x311fe7d12ab064f0,0x1f014413f3138262,0x611f511f01513f41,0x313f3d24e62069]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0xf324075108d32407,0x7513270ca6851e00,0x740d4d8513dd3240,0x68189323a0675132,0x3b2406851324cd40,0x7513bf00f2407513,0x3c320751010f3240,0x8095139a24080951,0xa403968513da7406,0x81897a324068132e,0x2d4068501d327406,0x3240a1d39685132f,0x32407518a3ec4071,0x519a240698851fdd,0xb9e0d751240b9997,0x51240b9ead751240,0x9c0e751240b932d7,0xb324016d851240b,0xe751326a405ed851,0x7d3240751340bcb3,0x858b90d13240851d,0x5135ac3e240]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 301 [0x9139cf0f15139139,0x9139151391513913,0xd2711f9951fa3913,0x1098d2b94ed45e48,0xa100f593b2010139,0x3f27792793d222dc,0x942cc17d72827561,0xb946515142965945,0x139713f139286b0f,0x9151fa3913913915,0x2c4e0813f01fa013,0x811f7097296204d0,0x9eed29e2e55e1929,0x5e911f14d2725dc0,0x982e29ca155e2976,0x3908286fc0f86190,0x1043910101010401,0x31275e1310a1024d,0x85e75e3175e12151,0x12031312320a195e,0xc90f080f0a31310a,0xd913f1231a5e0a13,0x80fa5e131a5e028f,0xe01f200901d90f1,0x90a010100900901,0xd109121090109121,0x390b11fa11f29470,0x1439139140390104,0x40e139139139150f,0xb0e13aa13f76b5e0,0x8cec5e1c13f2b13f,5]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 32 [0x240851370d5a2408,0xae3e240851349d3e,0xb4d513240d98513f,0x4190851326a400a8,0x953e3240851f6d32,0x751593ed32408515,0x23a04a8518a3dc40,0x95132190d9809513,0x4075132740110f80,0x18a3da40751f3e32,0xd4068515ad324075,0x1326ed4068513275,0x2a68132740a9685,0x51326a406818a324,0xcd40685132294068,0x518a32409c851325,0x4e75f91324081d8,0x3243a0fb851340bc,0xd8513492027d6851,0x6d2a8513240d9b0,0x51c9fa2407513240,0xa0685132404a50d8,85500707]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 198 [0xbfd2c5e1525253a6,0xd13f45a02025c11f,0x3e11f4d5e1d11fda,0x1010139020230c7d,0x93ee5e0f11f41010,0x1f3d9363e13f3f2d,0x690439034ddd9002,0xf0439a80f0690690,0x121f195b29069f13,0xb59809490f296b5d,0x321f296221f59295,0x12ab3232329cd809,0x598098296421ff5e,0x9e3d521f5929023f,0x6e16e06e296640f6,0x9b9d36e20d809b92,0x9959980955955955,0x93621f46e9923235,0x3ae80f1039101013,0xbb82028525252602,0x10202a101012123f,8135956]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x19 : List (List Nat) := decS stop_W 32 [0x93207981320f4d66,0x1bb3241907590d18,0x6ad6855c13406c7,0x681371d206651324,0x4017d6857ad13240,0xd66132081d665132,0x13240b3d68132079,0xf40651314e274085,0x324081d998132210,0x40854b132409c851,0xc924039751370d27,0x2d751c9240d0d751,0xc924099751c92403,0x2a8515924086851,0x893240815930d324,0x5132408d4d8524e1,0x90a9851320794a68,0x4190a9998f913241,0x713274190cb8132,0x3da408685fad1324,0x86851324046d6851,85434944]
set_option maxHeartbeats 0 in
theorem stop_I7x19 : LevelN true stop_T 7 stop_D7x19 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 270 [0x14d34d0256e223f6,0x6b30f056eeba9202,0xa90a97b056e2c30f,0x41d401f32323f725,0x904cd043960d9039,0x62423f244d36290d,0x821f721f266e92e0,0x8921f664e76e00fe,0x8098629fce141094,0x3e56d30926262092,0x92626209286e46e5,0x9519a90a966d0a90,0x3f0d0f8580951951,0x141486e993231652,0x219750f78a21f254,0xf10d00f20b21f020,0x6e096e20b21f0d11,0xf2a02031312312aa,0xe21f13131d21fc21,0x10e21f1010010f20,0x1512a131312f21f0,0x31319ed7adf21f12,0x190197012329099,0x923a953510031f19,0x901950919a923eca,0x6623f0f9131f043,0xeecd30ced1929019,0x31f303ded19329b6,0x9b952eced29331f2,0xc6eb9092]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x20 : List (List Nat) := decS stop_W 32 [0xa9d968513d132407,0x132404a696851320,0x3240751371d27408,0x324034e2a85310f1,0x7513240cb62d851,0xc404a2a855c0b324,0x4075134025d6513e,0xf1324075410f132,0x854b1610f2407551,0x9240851324086d2a,0x5149240b97517a34,0xad0d81324039b0d7,0x93fa240851c92400,0x85f91c92400a851c,0xcd0a751c92400a99,0x6dd32ac40751320a,0x9d6751593da20681,0x32403950d7513204,0xed851aa324050d81,0x3dc2408518932407,0x751243a06988512c,0x40e8d71324039e8d,1274594]
set_option maxHeartbeats 0 in
theorem stop_I7x20 : LevelN true stop_T 7 stop_D7x20 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 230 [0x723f0f9431f04390,0x20293e019029029,0x694531f92e7d6e53,0x4b51aa043910631f,0x399bd2831f731f52,0x3f0120915823f141,0x439100912090192,0x139139141391aa01,0x4139a23f1391aa39,0x9151aa391391391,0x1fd7d3aa0fb93192,0x1fd20202931f093,0x2021d0f016cee6e,0xd1a31fb31f02a31f,0x15d05d101312a0e,0xc31f010c31f012a1,0xecd1023a6d0ede10,0x6b23f420231fb920,0x7d31f5676765d31f,0xc0f3e31f3232741c,0x31f26f6e787e31f6,0x1f202e131c2e206f,0x4141f4b3d174e004,0x3f1414141141f141,21053890]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x21 : List (List Nat) := decS stop_W 32 [0x407988c5133b2408,0x517b324085138ed2,0x40678c513240888c,0x51bb32406c81bb32,0xcd670950bd132408,0x613240b96751320a,0x2409ed85132710f0,0xf91349400a851893,0x24085139a4924085,0x93240d0d8510c349,0x9853fa24032d751c,0x200a6709513200ad,0x751810f24061893,0x3240398515929cd4,0x51aa324044e851aa,0x398515932407ed8,0x17b240697512c324,0xc67513c324092d85,0x1bb3240398132401,0x6751bb324082d85,0x2403990e7144d324,0x1a51240b999813]
set_option maxHeartbeats 0 in
theorem stop_I7x21 : LevelN true stop_T 7 stop_D7x21 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 256 [0x12341f241f741454,0x41f145341f141414,0x319387385d07e734,0x609262541f17e319,0x1979dbe4e3626262,0xe69329641f427e79,0x567537e67537e533,0x1d3630930937437e,0x995e7fd32c1e309b,0xd07d313b5e021615,0x20f1d23f3ad16d5a,0x10136d741f8130fe,0x941f47e0e23f841f,0x212121a41f010ed2,0x1f02157eb2e2a41f,0x1f77ecfd0867e0b4,0x41241491615920b4,0x3f41830fc41f6141,0x6e887e5c0f1f1ef2,0x9c0f049f90d41f2f,0x97e033f65d31ace2,0x2051f3f41fe41f31,0x7ea7e94ee41f6923,0x970e23231b4e44eb,0x309db36309309306,0x151fc7e7973d3236,0xf09251f2827931d3,0xe4551f28451f2351,0x1250951212133f65,16845321]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x22 : List (List Nat) := decS stop_W 32 [0xad81a51240b9e0d8,0xd294071a51240b9e,0x1893240aed85131b,0x21d751391d20675,0x1349205d07513492,0x9c7513910f24075,0x51354e2407513492,0x7ed75f913200a68,0x51341e4039751324,0x7939678c51327408,0xc71320792a671320,0x3240a1d713241901,0x967513240a10f751,0xc1320a96718a320a,0x2bd71320a999675,0x851324064e751324,0x21d7513280d40d9,0x122b40b9751374e2,0xed7513b10f24071a,0x3c10f24075132409,0xd07513d10f240751,0x513492a0]
set_option maxHeartbeats 0 in
theorem stop_I7x22 : LevelN true stop_T 7 stop_D7x22 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 319 [0xf54d591fddedd31,0x2e233f154d651fac,0x1f60101077d333f4,0xf7fe290d25751fa2,0xf26533fd7e8ed433,0x51633f151951f851,0x2833f020733f5151,0xa33f02020933f690,0x8ad12121b33fb0e0,0x2a51f216ee7e8ee0,0x2526252f91951926,0x20391010239a51f5,0x51fca5219b51f260,0xe08e3f7e36460f3c,0x78927f7e32fad3f7,0xb28e18e727418e62,0x1d323d51f318e27b,0x909809ffd32d51f4,0x98f5e48e38e00e6,0x5198709858e2bed5,0x8e0e51f097509719,0x6020061ff51f026,0xa93ed0a90061f78e,0x261f921f02161f0,0xa0a90261f02060a9,0x61fc2da92a9e3e08,0x2a9607bdc3ea90f3,0xe88ea90a99c88ea9,0x9023da988ea9fb64,0x2390c33f6902390a,0x813461fdd0f0cb0f,0x42520f3461f13093,0x24914921491195a2,0x49650f0200910090,0x3561f0c9d33f0c90,0x490793561f32979,0x2e33f0104906012d,0xf20f020]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x23 : List (List Nat) := decS stop_W 32 [0xb0e751349a0e407,0x7513fa2067513494,0xaa3240809513205b,0x75133bd24075108d,0xdc2067513240e10f,0x8513dd2c32408513,0xc3d08513262e43a0,0x7b324068513260d4,0xb9751324092d751,0xad1bb32408132419,0x997517a32ea4085f,0x9e93240685e93240,0xa970dd13240675f,0x2d18932407513294,0xf240751374e24074,0x132020f407513f10,0x19085135a243a085,0xf913492085135a24,0x206751320fb67095,0x851376d24075135a,0x324085f91370d240,0xf5d5f91]
set_option maxHeartbeats 0 in
theorem stop_I7x23 : LevelN true stop_T 7 stop_D7x23 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 280 [0x10101212121f33f,0x98e254920101043f,0x55d28c11ff0d9f0f,0x10f020661f77ecfd,0xf0f404a8e0661f42,0x9470f049143f141b,0x3f3761f0c9243f0c,0x49023761f3236934,0x2e3120803a02a8d0,0x893861f419419410,0x9961f3b7e6296329,0x8908982d19019892,0xd062d894c04d961f,0xfd303013da1d3013,0x19443f79a61f85e6,0x2e09b9990b980e29,0x3d29c61f7b61f995,0x3b8e7c61f097097c,0x9e61f6bd297d61f,0x4875f61f4748f61f,0x43f5979cb071f748,0xec071f89ece977d5,0xe93e9d8ec8e71ecb,0x9121491491091209,0xc9052d0c9049024,0xff9d153a1614643f,0xd099330fe8e52171,0xc0d0271f06090f8e,0xa7d2adf8e0271f08,0x6571f471fd7e371f,0xc0d7f0f97de4d03a,0xe4adf4d8671f7ce,0x8a0e09e1743fb7dc,0x90999de0771f9982,0x71f69364d20843f6,0x693943f8]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x24 : List (List Nat) := decS stop_W 32 [0xc9206522d1c92407,0x85132120f4070951,0xe24075130daa3240,0x513280d0ca751384,0xb20675133b243a08,0x513240794bd85133,0x40798513207962d7,0x5135bd2407589327,0x407975132220f407,0x8513294e40750b32,0x797513240d07969,0xa0d0796985132a0d,0x8513240a4e75132,0x241908513d2d2419,0x51314d240709f913,0xb3240851bb327408,0x1d1320a967533d1b,0x1ed751b4e3240680,0xf1e1324067513240,0xd2408144d8932407,0x3240320f75f91371,0x1a51340bc751]
set_option maxHeartbeats 0 in
theorem stop_I7x24 : LevelN true stop_T 7 stop_D7x24 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 270 [0xf2132313a43f13,0x1f0257e03e0530fb,0x1020b43f02c21f97,0x3c43f1319e752757,0xf32323232381711f,0x71f02911e1423d43,0xdc6d0e43f06b71fa,0x8728e080297b0ffa,0xdca54924912185d7,0x780fc71f1f43f474,0x3d71f2323053f468,0x153f029e23d71f32,0x89497f41f8282020,0x1f38737495497549,0x90bd0293e71f7805,0xdf71f0c903e71f0c,0x90a5d081f195c58,0xd181fffd322e61e0,0x8d281f19291929f2,0x2b253f2bdc95c95d,0x19263e0f381f5195,0x453f353f19131f46,0xd2092a92a9231d79,0x82e092a96a92a9d3,0xf51f295a95321fa9,0x1f069553f3481f46,0x53f78681f581f048,0x81f7484875681f86,0x798781f798287957,0x3f981f693881f76e,0x4934932349349375,0x10104039101]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x25 : List (List Nat) := decS stop_W 32 [0xb3d7513240420f7,0x13240520f7513494,0x2407599d1c924075,0x51d240d985f0e1c9,0x651f6d324068513,0x3240c4e7620f1324,0x811d1324069711d1,0x2406bd7515932706,0x7512c243a088513,0x132406975132d4e4,0x81893260d407988c,0x4043d85137c240d9,0xf91320a96751e932,0x1324065132061e67,0x6513db240698720f,0x2407dd7513820f20,0x81a5f91340398513,0x324081a564d13240,0x13240bed71a574d1,0x9998513240920f75,0x240fcd9851eb2403,0x513c32401b8513]
set_option maxHeartbeats 0 in
theorem stop_I7x25 : LevelN true stop_T 7 stop_D7x25 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 257 [0x5249249891901949,0x2a81f5151853f51,0x12953fa81f060206,0x53f9ad1b81f971f3,0x12b53f121512a13a,0x39e1902020212a10,0x912826263203c81f,0x2184d121284d1215,0x21d81f1212d81f21,0x3c49e710e2e81f61,0xe0f1f81f8681f81f,0x2c53f1c2e49091f0,0x91f2486d53f65df9,0x217e72191f372321,0xfdce17090511f676,0x6bda9990f391f291,0xac76e491fee0fa92,0x491f2a92a96a90a9,0xbda90d8ea926e0a9,0x7559e6759e6e53fc,0x999299097459e56,0x859df53f381a70f3,0x131360d161063f12,0x8dd47d360d132938,0x13fdd135e31035e1,0x3836969e3591ff3e,0x9349691f3591f329,0x1f6c531f13493234,0x203c7d0e1]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x26 : List (List Nat) := decS stop_W 32 [0x190854b1893401b8,0x9593206718959324,0x8751e9593240818,0x32406bd8515926cd,0x851361d74075159,0xcd41908513dc743a,0x513c324079851324,0x41908517a3207968,0x32ea0a9675132e4e,0x986751e97a324081,0x813240cb2a71320a,0x4e4d08513274c0d0,0x1326a4c0d0851327,0x99851326a4f4e085,0xd2402a8095134920,0x5134929407134970,0x402a7132ac408dd7,0x517a32401b8132ac,0xed2408512401bb97,0xaa0ed3240851593c,0x851361d740ca851,0x43a08512ca20f324,5321322]
set_option maxHeartbeats 0 in
theorem stop_I7x26 : LevelN true stop_T 7 stop_D7x26 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 239 [0xf79451f0614e7151,0xe60e7274003d7163,0x1f707f4e27604034,0x363f1303263f1379,0x412463f148d79e21,0x70001f4594594291,0xc57214d78cd101f0,0x920202509891f595,0x934d43ddc26dc20,0x91fa9b2d44d7d0f0,0x2ed89e41e62e68e9,0xa91f44d0299e0fd7,0x99c0a9e602c6e62e,0x90a9eb9e2c0a9e0a,0xf28b91f93d123d0a,0x59294231a3232563,0x48246a4242b91f09,0x251c9e0b0d29c91f,0x63f06ee8e121663f,0xd42dd91f64d771f7,0x2128d801d8126201,0x1f12e91f1212e91f,0x319f91f2b930b9c8,0xa1f23213d9e3d9e,0x941a1f99313d9e13,0x3f7aad863fba0f09,0x2a1f19e7a63f196,0x62982693a0f99299,0xe9e2964]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x27 : List (List Nat) := decS stop_W 32 [0x796813260d402a7,0x17a3240798518932,0x324085124079b975,0x132294190851e989,0xa406851bb3240885,0x75e9327407518a3e,0x3db24081324016d6,0x851327405e085189,0x34d75134991d206,0x134954e240851324,0x6851340390ad985,0x2c5d087515932e1d,0x6751324018d75159,0x51324088132039ca,0x3d851324015e7a4d,0x240ded709513240f,0x675132e1e067513,0x85136b74071eb324,0xb9d975136b74069,0x754b13404a75124,0x913200a8095135a2,2399]
set_option maxHeartbeats 0 in
theorem stop_I7x27 : LevelN true stop_T 7 stop_D7x27 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 272 [0x3a1f892895823a1f,0x89b9861f25279289,0x5a1f23234a1f32b9,0x9b63f82fd234a1f3,0x9069201f32d6a1f5,0x19319319a9df9e00,0xf29ca0968e2951d3,0xcc3dc80f78d0f7a1,0x57b40f098a1f5090,0x1f83c63f291f9a1f,0xfcc3aa1f36a383aa,0xacd284248169df60,0x9ba1f469591a5929,0xca1f5251ca1f6262,0xa1ae101ae0aeb2e1,0xdd3029b994da6e5,0xf1010d63f1010136,0xfdcd1da1f5251da1,0x323832323e81fea1,0x19fa1f6cd3fa1f32,0x902904390b1f0190,0x4296d0f0390e63f6,0x29192971b1f09d19,0x96f63f71b1f76719,0x874687296073f675,0xdad3173f2ae32b1f,0x4273fe1dabd375d6,0xf2e18373f1fbd1ed,0x212413ae1473f015,0x1e6e3ae3f0f13ae0,0x10101063d4fdadd,0xf0f0573f10104039,0xe7ee06ad63a6b0d6,74]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x28 : List (List Nat) := decS stop_W 32 [0x3b207095107d3207,0x809517b320709513,0x17d85135bd24079,0x13240b3d80951324,0x408518a240868095,0x240b20f754b10b32,0x75149240d1d7513,0xe5dd9851c20f324,0x75153d3240751324,0x395b7590d13200a,0x85159c4d24075134,0x32740809513270ca,0xc51324c3d08a4d51,0x713260d40792a88,0x32401c85132d20f4,0x517a3263d4085189,0x4ab97513db27068,0x75122b40b975124,0x94028d751e20f324,0x5139a2425e085132,0x6985139a240eed8,0x35e324075196d324,81]
set_option maxHeartbeats 0 in
theorem stop_I7x28 : LevelN true stop_T 7 stop_D7x28 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 254 [0xb6d0773f023673f3,0x873f3404025b0f04,0x9137303793a7e793,0x951953b1f148e62,0x1391306990995195,0x90570fd906394b1f,0xb1f1415b1f1d9063,0xa73f02973f515415,0x3697b1f7a6b1f069,0x6d69325ee7e0f349,0x6bfd9b1f08b1f2f,0x639039060208b1f,0xf3135ae040394c0f,0x9351349316ae3b73,0x21928c0f3efd79e2,0x3093241941941945,0x9369c7e3093238,0x220f029b93ab1f73,0xd05e297a1f198a0f,0x10101010390d2d8b,0x200900901403910,0x101049010102bb1f,0xdd73fc73f154d590,0xd59f73f7aee73f67,0xfc9d61cb1fbc0f54,0x35deeb1f29629db1,0x9695bd0f6935fb1f,0x89519519ed0f8924,0x28928949]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x29 : List (List Nat) := decS stop_W 32 [0xf324075132006d67,0x51030f3240751f20,0x3206751130f32407,0x75145e3240751c9,0x30f324075185d324,0x39751329400a7512,0xa324190811d13240,0x675155e3206751a,0x15932021d751aa32,0x240751330f324075,0x51593209c751fed3,0x20ca751430f32407,0x7512c32067513cc,0x132403975165e324,0xd4075138d324078c,0x2419039d9851327b,0x4080951326a40813,0x322940809513203d,0x8513530f24070951,0x5e4080951325cd40,0x1384d24070951327,5]
set_option maxHeartbeats 0 in
theorem stop_I7x29 : LevelN true stop_T 7 stop_D7x29 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 324 [0x603a00c1f60083f,0x3103183f1bb00c1f,0x3f010103283f1031,0xd8ad01c1f0202038,0xd13208f0d45d029e,0x323103a4d483f3a4,0x1321349349103131,0x12c1f2020583f023,0xc1f32d9ad15d683f,0x4ae62c1f4c1fe3d3,0x414591414594116e,0x490490523b0f7271,0xf707206783f0490,0xed1e02dd7883f63c,0x1786c1f5c1f06787,0x323983f321491492,0x192a83f2369330e2,0x79d7492027275195,0x9319279b83f27270,0xf132323232327931,0x97e20d2e74923c83,0x31f749787c1f2727,0x1f27274975195190,0x93238c1f328ae38c,0x9d83f09793097930,0x29199aef11f89298,0xc7e294192cd68919,0xb41942946a151f14,0x8e2933dd9c1f27e4,0x4d19e83f31934aee,0xbc1f36a0f69ac1f6,0x19093f3bc1ff83f3,0x1951957909793093,0xc1f194b419295195,0x75195197297193fc,0x70971d420f]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x30 : List (List Nat) := decS stop_W 32 [0x29406721e1324067,0x24074b1324067513,0x730f3240751630f3,0x21d75195d3240751,0x830f32407513cc20,0xd40751385e240751,0x1930f324075132ca,0xd085139a240d4085,0x49270685139a24a0,0x4075193d24087513,0xf9132408513a30f2,0x8513240d00a7b4d5,0xa324081a51aa3240,0x1323a039670fd51a,0x82d809513240a2d8,0x3240a5d809513240,0x6710b324067517a,0x8b1324067147d324,0x441d0851324020d7,0x51b30f3206518a32,0x30f206513c30f246,20797]
set_option maxHeartbeats 0 in
theorem stop_I7x30 : LevelN true stop_T 7 stop_D7x30 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 286 [0x875393f8293f7598,0xf5989bcdc1f70986,0xc740fe61f77ae493,0x7cb1f651fdc1f798,0x20dd8ec8e71e8cbc,0xd1ffc1f385feec1f,0x5e3617d96d3593f0,0x93f130912091c0f2,0x2130913093138136,0x3493493212592159,0x3f3fc3132369793f,0x6993f1309313fc89,0x5669ea93ff929529,0x7261313b93f13529,0x29fb1fc9d767ccd6,0x9318b10d020ae198,0xd93f0103c93f3132,0x23c1f0693ad06029,0x1f3eeaae0601d1f0,0x30e2d1f1d1e0601d,0x2822a1f5c1fe93f4,0x75d282323d1feb0f,0x297e33d1fe9ecc7c,0xb69329f93f319293,0xea0f0320f19b909d,0x264d1f20e2bae092,0x9b1d011f329ecae,0xf009747604070090,0x724e00a3f65e7911,0xd78747dae604034e,0xf20b4d06937d02b4,0x9499fe0f981f0721,0x11a3f1e95d1f78e9,0x181591591815918]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x31 : List (List Nat) := decS stop_W 32 [0x24069851348d2407,0x36b24a0d0851348d,0xd85139a24095e851,0x206967510c324086,0x709513fa2071349,0x408bd711d1e2e324,0x709513dc2075132,0x9320798513e30f24,0x71a1320796709518,0x40f30f7ba1320796,0xa8513a5e24075132,0x322b408517a32404,0x87516b406987517a,0xb3240851f1d4069,0x139a2401fd8574d1,0xe7510c3240040f85,0x5a20685132c2d013,0x8189349206751349,0x73d65134976d240,0x71893240b0d75124,0x32ac4075893fa240,0x5137405b711d1]
set_option maxHeartbeats 0 in
theorem stop_I7x31 : LevelN true stop_T 7 stop_D7x31 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 267 [0x1f6d1f6296292a3f,0x399599590e90e17d,0xf16b3a3f258d1f25,0x350f10915e9d4a3,0x6dbd09d1f0851f31,0xf4ad2ad09d1f16d0,0x730f2e0d8f0f55a3,0x98929ad1f1212121,0x1f898ad1f8891951,0x6027cd06a3f08bd,0x270c92b0c9043902,0x3cd1f36323cd1f23,0xd1f289229ecae2fd,0x2732dd1f2623270d,0x1f38632983ed1f37,0x3f009860f04390ed,0x1713137fd1f0697a,0x3b9ad0f20e1f27d3,0xae0eae0eae019b90,0xcdd1e1f1015fd0e,0x8a3f163e01e1f101,0xf71aa3f6b9a3f91d,0x23212eb1f3ccdba3,0xf154ca3f1412e1f4,0x1f0951f6025412e1,0x20c0e696d0da3f35,0x3fea3f32c4d99499,0x23e1f3cfe2c4d2fa,0x1b3f02020b3f020,0xe1f12125902077e2,0x8e44e1f13e12b3f4,5327338]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x32 : List (List Nat) := decS stop_W 32 [0x31d7189324050d7,0x5124099868132419,0x2140f06124069867,0xa671593203967513,0x32240f4071593202,0x190813241906c751,0x3274190842d13274,0x67ba1327419081a1,0x240b969713240a1d,0xe7512340f40b9751,0xd1e039751240b9b5,0x37d1324c0d081324,0xbc75132740b0d85,0x61351d2066513494,0x40849d7132440f40,0xd8515924082a8512,0x24050d8513274050,0x3243a0a6d8189593,0x7513243a016d851,0x2079698590d1323a,0x13240abedd809513,0x95f913219085]
set_option maxHeartbeats 0 in
theorem stop_I7x32 : LevelN true stop_T 7 stop_D7x32 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 290 [0x5e1f27423b3f7927,0x40405e1fd70f040,0x19d81d799581f89d,0x3023d00d1cb8e799,0x70fae309372eb6e0,0xd63e5fd2c3030fae,0x7d4db3d0fae26d00,0x1f036e1f29959259,0x37e1fe1e36dad37e,0x8e1f27892787e5ae,0xab50d78e1f726274,0x369f1e34b3f72f0e,0xf670f0209e1f3630,0xd2cd5590be0209e1,0x948289d0203bd9d,0xed6b3f5b3f2ae282,0xc51f6e1f26fe09f,0x9009024d102009,0x202ae1f020ae1f02,0xbe320be1f017b3f0,0xe32be23238b3f131,0x4595b90f231be31b,0x15251a5252424242,0x249201019b3f1010,0xde7e028239eb1e08,0x313ce1ffa31659ae,0x99311c3ce1f13135,0xab3f38d50d2de0f3,0x91ce0f607ca0f259,0xbb3fcc4964963144,0x7e78279262792794,0xf0c4e19de1f825a,0x32ea3e91]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x33 : List (List Nat) := decS stop_W 32 [0xd406c851327406c8,0x5f912401c8513203,0x968513240a9d6809,0xe9327408132ea406,0xa6813240a9d96851,0x324099685f932404,0x406513240bc681a1,0x32740c5e8132540f,0xb75640f1240b9751,0x5a2404a70951320f,0x68513dc5a240853,0x30d2408851895932,0x5159240850d85159,0x404a751aa32405b8,0x3dc43a04a851361d,0x75132404ad4d851,0x3260d408518a7b24,0x5132004d7968517b,0x798685132ea07968,0x75137c40d9751320,0x3241907513294190,0x513da404a684b1]
set_option maxHeartbeats 0 in
theorem stop_I7x33 : LevelN true stop_T 7 stop_D7x33 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 202 [0xf3f945a4695aee1f,0xd40f43d45173dcc0,0x291939d72e25c40f,0x4be719431f3be095,0xd32120d010124242,0x5451515195e86eb1,0x91a592acd16cb3f4,0x100f1f0fe1f25695,0xd01f1f0130f1f10,0x51606c9e01f1f06b,0x7941415db3f15151,0xb9dfd3b9320b96ed,0x10101401e1f3d320,0xf131951951410390,0x85be73131a4e3eb3,0x4da71fb71f6212e3,0x2c97ad4d1c030243,0x911de5e7a8fb3fc9,0x7d1c3f597bc0c3fc,0xee9ec301f040f896,0x2f1f089ecbc32e22,0xe040402c3f0894fe,0x42951920c0f15]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x34 : List (List Nat) := decS stop_W 32 [0x40f68513240a5d68,0x2404a99685132407,0x2a8132404a2a6853,0xc24082a8513ec408,0xa851326a402a8510,0x36d398513ec7402,0x1324c0d0d9851324,0x1d751324e4d04a85,0x6a4035d813240392,0x513266d403985132,0x408513297d4031d8,0x3ad2a851899bd32,0x513492065d751324,0x2402a85d5e132407,0x35a240b0d85193d3,0x4a751c9240d9751,0x51c922b40751c924,0xaca685133bfa2408,0x5e5e132407513204,0x79851324079f5e8,0x2d3240ab8510b324,0x75132419dad0851e,0x1eb324190]
set_option maxHeartbeats 0 in
theorem stop_I7x34 : LevelN true stop_T 7 stop_D7x34 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 186 [0x929b9b61f529b95,0x7d101429515145b9,0xfd29fd1bb2417072,0x4494495121518219,0x9142424142951449,0xd010138dd1c1d015,0x1410b54afd17677e,0xb4c3f52133c3f135,0x2602023a2815f0fa,0x205c3f12413f1f10,0xf6be57e133d3f1f0,0x1010101010a6e411,0x207c3f0106c3f10,0xf1f1410101024f1f,0xe2137238c3f30345,0xc3f82d89cae1247b,0x1f889298929ac3f9,0xbdd3838bc3f3196f,3357]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x35 : List (List Nat) := decS stop_W 32 [0x40d9718932ea4068,0x152d3240a985e932,0x2408514c3240a985,0x324006e81a554d13,0x8513ec26a408510b,0x9240681349240696,0x5135a24039818934,0x4015d85124099fb7,0x35a24016e85135a2,0x7d85135a2402a851,0x13240751370d2402,0x51593205b685840f,0xa03981a130d32407,0xb8932408513280d3,0x85133b2402a851b,0x13240751bb3239d4,0x8513da2740850bd,0x324088513da275d4,0x75f91320a96851e9,0x280d4085326a404a,0x7518a240fb75f913,0x9f1d407513496b40,20788]
set_option maxHeartbeats 0 in
theorem stop_I7x35 : LevelN true stop_T 7 stop_D7x35 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 206 [0x1ffc1f80d1f34d25,0xf09cc3f7ca72977f,0xed5d1f69252577f1,0x95ed2020e9cd0f53,0xd1f247be28f1f14e,0xadb92308d3913914,0xdc3f01a0f64218d1,0x30d13130d3197d3b,0xd01f8ec9e30d031,0x282b7d589f1f251a,0xec3f0af1f696020,0xf461dd1a1f2b9202,0x582da0f2be020fc3,0x68b0f128e0d3f521,0x181f3791d3f14141,0xf79297931931933e,0x1901906901a0bf1,0x3eb8e81d71907c3d,0x3914141020c8e20a,0x932d3f691f693214,0x101010cf1f3a20f9,0xd043d3f01010cf1f,0x14d3f51030f029db,333077]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x36 : List (List Nat) := decS stop_W 32 [0xd0d8513fa240398,0x515932708513fa24,0x651aa3240b6d809,0x13940f4065133bd4,0x398512c324026e85,0x7900d7513240a2e,0x8512419099885124,0x409985132406cdcd,0xd713209b66513da2,0x3935d851240a9d1,0x5d513240d9851324,0xf851324099b0d8f,0x2400a8513fa240a4,0x8132ac40ca751aa3,0x324068132401b696,0x9d8132009d6651aa,0x4079696851327400,0x8513294e40798132,0x20a9d985132740ab,0x5132740f3d809513,0xd40685132406c998,0xe989324068513263,1]
set_option maxHeartbeats 0 in
theorem stop_I7x36 : LevelN true stop_T 7 stop_D7x36 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 201 [0x198eda5d3f52e00f,0xfa8e79ea1f31d0d0,0x3f0c9249d41f06c1,0x791215912c90c96d,0x1f11e39a3287c1f2,0x690df1f3139a3024,0xc1f1cc1f314b062d,0x69019d6929d002d9,0xd3f7d3f20920f10f,0xfe51fad3f099d3f8,0xfef1f161fec0fa91,0x2f0361f391fff1,0x1e3e040002f0e940,0x2023e1f695aee1f,0x14190f1f3d525212,0x3bd3f13132323232,0x1f1012538102f532,0x4928282492826279,0xd202069a90a9b8d0,0xf52592b9b7e389b8,0x93d94a9028259140,0x90f0b959021f4ddd,0x93202ff80f0b9593,0x272eb7251f302fb]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x37 : List (List Nat) := decS stop_W 32 [0x2406851324022e68,0x2d132740681898a3,0x740681a132740684,0x5132f1d4068ba132,0x49240851340a9bc7,0x102d3492408510b3,0x6975f913240fc85,0x53fa2404a751c924,0x3206618932401b68,0x90d189320ca8129d,0xb40f65158d24065,0x9518a323a085324,0xa0698513240d3a07,0x2760d408513240d3,0x8818932407968513,0x132409b6513240ab,0x24190710b3241907,0x78b13241907147d3,0x1324080951240d1d,0xbb324ed4080959ad,0x3d851e9324039851,0x51e93240e]
set_option maxHeartbeats 0 in
theorem stop_I7x37 : LevelN true stop_T 7 stop_D7x37 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 219 [0xa1f59dae45451515,0x56d235987de205e8,0xd66d249d993fd3cd,0x559599d550f2b9dd,0xe9040402f083559,0xf2bbaecbd040402f,0x908be13122d0fcd3,0x502f042dacdd3f6,0x2f0602f1020aae2,0xed3f15151045d205,0xe820492482b0f515,0x20282a90820a9045,0xd3f89089260f0249,0x426949269141492f,0x2792792794620e3f,0x91e3f56925274e79,0x1901901926289521,0x1e4be9cd349262d0,0x1df01f022e3f54e6,0x704e3f020203e3fa,0x702f3890890614e0,0x93779353793702f3,0x19a61f42621e1942,0xe709195421ff5e75,400793]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x38 : List (List Nat) := decS stop_W 32 [0x39d985132f2d7408,0xe934920681a51340,0x65135a2402fd851,0x1351d24085183d24,0x68518a32079685f9,0x37c2408513207939,0x513240ab19d85f91,0x24075132ad240ab8,0x339d40d985c40f13,0x851e93da24080951,0x40396851320a9996,0x613259d06637d132,0xc3fd20751320d40f,0x71a51329407513c,0x2740fc868d513294,0x97513274051e8513,0xa2079685132004d7,0x951327062d8513d,0xb324085327404a68,0x26a4036e85e40f10,0xf40f147d32408513,0x240854b124010d75,0x524e8b13]
set_option maxHeartbeats 0 in
theorem stop_I7x38 : LevelN true stop_T 7 stop_D7x38 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 198 [0x802f563d15691a29,0x1f216292d571fd7e,0xf611f02499f1f067,0x7e9926e3f5e3f7b1,0x8e4a4e520204c1fe,0x13697e3f6a1f3255,0xf89190de1f158515,0x938193639e3f38e3,0x7519e2e902f55a32,0x6a802020b3e7b5d5,0x9e5d362626209242,0x82861a02f149a93a,0xf0f36ef9e599be61,0xe3f18621fe3d64d2,0xc1f2f1f598fdedda,0xdce3f7ae42ebe3fe,0x2fee3fde3f180d80,0xf593da59c02f8bb0,0x896262369d02f300,0x61511935894fe3f6,0xf297dd0f3f212425,0xf48ae81e2f3f11f3,0x3901039020202a11,0x5e01014b1f0901f4,123]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x39 : List (List Nat) := decS stop_W 32 [0x798095134920d98,0x5132700a8513fa24,0x88513267d406809,0x23a04a680951323a,0x85132d4e40398513,0x90d9685133b74079,0x13240ab92d851321,0x907091324190d985,0x13240d96813ec241,0x9981af9132406809,0x320fc66513280d40,0x6e751370d240d981,0x32405b6851c92404,0x56e85159405b8751,0x3240a6d851aa3240,0x51b5d3243a08512c,0x71e685136b243a08,0x1241906987513240,0x4a813241904a2a8,0xbb322b40851bb324,0xd851bb32404fd851,0x40696809513240aa,81314]
set_option maxHeartbeats 0 in
theorem stop_I7x39 : LevelN true stop_T 7 stop_D7x39 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 210 [0x1203e09e1491909e,0x51ead32862e02f15,0x909ae14141252cc,0xb0f38982d0a911d0,0xdd0203f3f0be4be9,0xa3da921e4294a986,0xc01f7fd36e46e321,0xbe4f3f6996969e32,0x2dd3d20253ddc02a,0x230f6ade0260abe9,0x202fbac6c8b0abe,0x10aae20f02f07a19,0x12f20f02f05f3f,0x39b3465826599599,0xd6f3f1dd39b3139b,0xf1491401e17f3faa,0xdd26328f3f313ff0,0x1512ebd9f3f42145,0xb90bbe0bbe020545,0x5890b90bbe0cd040,0xe798261941941941,0xab0f427e193b1f48,0x6e523641f1979479,53607323]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x40 : List (List Nat) := decS stop_W 32 [0x43d685132405fd68,0x371d240d98513240,0xd7513240a9a2d851,0x40fb15d8512408a3,0x7513240fb2a85132,0x4d0a851c9240050f,0x3e1d403975132403,0xd751378d240751,0x19019dd98513b240,0x1a13241909985134,0xded6851150f32407,0x1324066e68513240,0x6e408518aeb24075,0x5133fd2407513277,0xa9985135a240fb8,0x320390a670951320,0x5b67132ac43a071,0x85132e1d40685132,0x2404a85133b20796,0x13260d079688c513,0x7980951322b07985,0x3219099851326a40,2385]
set_option maxHeartbeats 0 in
theorem stop_I7x40 : LevelN true stop_T 7 stop_D7x40 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 227 [0x1f098529cbe15129,0x929759902f729799,0x2f690f940f802f70,0x99c020112f66eb0,0x8be1303910101339,0x12fa7d841f47e020,0x312f10212f101302,0x639014591414594,0x69af3f02270f9e0f,0xf1f1ee0439010390,0xbf3f85e0a1d7a015,0x861903cf3fd93d93,0x512f645295412f86,0x31f4010104013910,0xe61a02f1921d4198,0xe0d8be018298619b,0xe0dbe802020127ad,0xdbed5e0dbe98e96,0x18ef3f21df3f294d,0x6680f0580f212612,0x2f08310f0290612f,0x9459f0e5ae49e061,0xfdf1f74646065945,0x8e5c71f614142441,0x88ae1a30f2932935,0xb3e04d08e293]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x41 : List (List Nat) := decS stop_W 32 [0x41d06617a320a967,0x98513274086e8132,0x5d402a851322940a,0x71a513cc2075132c,0xb240997ba513cc20,0x40751c92405b751e,0x270796843eb2d132,0xcb81893207967513,0x7419069851324079,0x4081326a41907132,0x3270a96851e98a32,0xd40851240f8d8751,0x32759d4085132780,0x4085124039d1d751,0x6a80d4081a5139a2,0x8d0e513492075132,0xf240751349400ad9,0x13240fc998513250,0x92407513d3e24075,0x75183d324075159c,0x40ab1b8513cc200a,20786]
set_option maxHeartbeats 0 in
theorem stop_I7x41 : LevelN true stop_T 7 stop_D7x41 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 281 [0xd8a28a53d20928a2,0xd0202fc6e8a09214,0x2da9712fc3e8a244,0x96812f1fe2ff3f2c,0x2d273ea2eb9e78ea,0x6e42d881f592020d,0x5098c5d004f00902,0x101bb1f514515591,0x31912f102020104f,0x131abdbdd912f81,0xa12f0df0f104a12f,0x1040204f113e040,0xc6d6212b60f1304f,0xf89660f74debe27b,0x65475b12f7279551,0x526262774d4b12f2,0x56d1f99ebe5b51f1,0x11f486a87dd891ed,0x99599501f799d1d1,0x1aa020283e7b80f5,0xd0c12f10104c12f,0x9323e5d194242410,0xd151453915143916,0xa181e42424d01f24,0x4f51533d141404f6,0xfbbde86d69515150,0x6547e704ff92604f,0x231f3d323804f328,0x32290ff70f323493,0xf1f14d12f23e6d69,0x2414141d12f14244,0x82e12ff7d896]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x42 : List (List Nat) := decS stop_W 32 [0x1b6985136b401b7,0x159e1d40875136b4,0x24070951361d2075,0x3240ab798513350f,0x7513240d2e79851,0xb32401c8095137c2,0x4085144d3240751b,0x27406968513da2ea,0xa2407513cc206713,0x75188d3240758b18,0x324075196e32021d,0x51450f32407519bd,0x9240751c945e2407,0x1c92400ad985189c,0x324075130d240875,0x513550f24075194d,0x9c3d085158d32407,0x134c3d0397513241,0xf32407513c320675,0x1893274190851650,0x9d96851bb3240698,1254403]
set_option maxHeartbeats 0 in
theorem stop_I7x42 : LevelN true stop_T 7 stop_D7x42 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 279 [0x54f12f485141f12f,0x10dd3904f3131351,0xf0279e0a04f3dfd,0x12962121b04f241,0x92d30f02e5e0c04f,0x9279827950943e37,0x5290979097951951,0xfbd87d1f3c429429,0x282152022f27259d,0x2022f2ece1210e1f,0x10282829be47d68,0x90101dae010d04f1,0x4914921212149124,0x19519720f7492121,0x4d3212e04f274975,0xf014f03a4df04f3a,0x114f031032a3480,0xf0202067e29b1f02,0x22f0122f0133d312,0xdbd1f089040f9041,0xe9ae0f86e9214f38,0xe9370f4194194b0f,0x902132313314f138,0x9419419408908904,0x490494145914145,0xf0222f0284c0872d,0x14f029890222f414,0x81f0890890290195,0x811f7977915e5213,0x94d6c243cd]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x43 : List (List Nat) := decS stop_W 32 [0xb9d9851abd32407,0x5196e324071a5124,0x65d651750f32407,0x851349240ab85134,0x5a24085134974039,0x349240e9d85102d3,0xb8513240d926d851,0x3204a68513243a05,0x5189593209c85159,0xca75132404a89d8,0x13dc404a7590d132,0x23a0851340850f65,0xb3207968590d1893,0xd751e93207968517,0x40ddd698513240dd,0x5132401fd6985132,0x4dd75137cd2d2408,0x37c4190d98513240,0xc8095157d3240851,0xda404a751322b401,0xd7513ea404a68513,0x32bad408513240a5,20969]
set_option maxHeartbeats 0 in
theorem stop_I7x43 : LevelN true stop_T 7 stop_D7x43 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 216 [0x22fe9812f2e9614f,0x2e92e92e93193193,0x1491214963d18f1f,0xb2369714f3493212,0xd2120b2814f13120,0xd1afbe171f895f9,0xe252a0d914f11ae1,0x4f422fbf1faf1fc5,0x1449184e69522fa1,0x31050e76074076ae,0x123b14f32323231,0x2521215910390101,0xf27eb27360f30ce6,0x9309319319838622,0x9093622f30982982,0x999509c14f7309f,0x52d043906907a07,0xf02931911d5c9039,0x22f238e3038e3722,0x6903901a06943937,0x9043989e09295290,0xc0f04390d14f6900,0xf14f2939d09e14fd,0x1822f3be09cbe57]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x44 : List (List Nat) := decS stop_W 32 [0x40675f0d1e932408,0x85136b240681326a,0xe240684b18932406,0x51327441d0851381,0x4a9c8513246fd4a7,0x34956d2408513240,0x4067132ac400a751,0x51e932401b8132ac,0x2068515955e32068,0x1324056e75159aa3,0x40851fed59324085,0x950f751361db7d2,0x8513240a6d751324,0x3d068a4d518a3240,0x5132407fd751324c,0x4079851e93240798,0x37c240ab851bdd32,0xa9d75132404fd751,0x7a384d2408513240,0xd651897a3240851,0x8a3ec402a8512402,0x51fdd32402a851]
set_option maxHeartbeats 0 in
theorem stop_I7x44 : LevelN true stop_T 7 stop_D7x44 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 249 [0xd5e0f809d61f61d7,0x22f46a590f4e0ffe,0xde1ed5e87db11f69,0xe1d211f408ee9e6c,0x2548098629599499,0x451414850f78751f,0xa5e9a2e592fe5659,0x539ea5ea5ea5ea5e,0xa22f515ad31515ea,0x515a22f153d0f151,0x2f91f15262b22f21,0x26262b22fc22f121,0x2f757128d8a6d26,0xd22f262614c22f2e,0x2010124f024f3906,0xf6e78f4e70391010,0x3903910101394141,0x2990101391010201,0x9464296594594595,0x9649010139101013,0x196f1f030905be4,0x4039da04390a5d89,0x7039012d04390d90,0x979d80f71dfee709,0x24f224f32b4d090b,0xf3631f821f2b4d23,22094098]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x45 : List (List Nat) := decS stop_W 32 [0x2404a751324034e7,0x513248fd4a75185d,0x2404a7513ec404a7,0x750b32404a75195d,0x4095e7513240a50f,0xd8516b240b975132,0x2402a851eb324035,0x196d39a240851eb3,0x9fd754b132402a85,0xa6e0c32408513240,0x206751324086d751,0xba134920671a1349,0xad96851351d27408,0x3267d41908513200,0x6813241901b69851,0xd3274085159322b0,0x85129d3274085130,0x7969809513273a0,0x2419079698517b24,0x19085137c2740813,0x27bd419080951327,0x513406cd97513]
set_option maxHeartbeats 0 in
theorem stop_I7x45 : LevelN true stop_T 7 stop_D7x45 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 261 [0x130e22f1013e22f,0x103910101010101,0xa4ba4ba4ba4ba4ba,0x4039010101ba439b,0x3910101010101010,0x1439141414101040,0x9040391010439014,0x10100904009424f3,0xf0f2e43903904039,0xf10a0f311ce01280,0xcd10698294de3db1,0x401391010439095,0x9043908926de3201,0x2020104013910100,0x6e4d83d0524f0120,0x624f0202bae1fd0,0x10202b1e19206f4d,0xd194d39e6be020ae,0x8d35f22f25e12ff7,0x9724f08904091f60,0xcd4632345e890201,0xce12e07e69a10f67,0x1f6b1f7a7094e730,0xd9509199ae83e528,0x5ad95a2d945a824f,10735806]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x46 : List (List Nat) := decS stop_W 32 [0xd9681893da24068,0x1320a9d9675e9324,0x2402a81320a94a67,0x1324a0d04a8513db,0x2065112d326a4085,0x134940d9811d1349,0x85134926a4081a5,0x24018d8b4d513274,0x7cd5132740851593,0x3968a4d18932407,0x13240a3d6717a324,0x132740813240cb67,0x8513c6e27408b6e5,0x1d4a75132405d0d9,0x13203921d6513403,0x9324085134039bc7,0x134991d2075d5e18,0x15d85f9134920685,0xd2402a751349240,0xd851324073d7137,0x3246fd65f913240b,0x5124d3fa240851]
set_option maxHeartbeats 0 in
theorem stop_I7x46 : LevelN true stop_T 7 stop_D7x46 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 239 [0x2f5bd09296929452,0x25bd890fef1fa941,0xea94aa92cea965a9,0x95a92cea96c66e2c,0x689eff1f02512f0a,0x73e03ce4a03ce020,0x4f409422d0a903ce,0x1d15151509806d92,0xbe161612c0fa24fc,0xf43b87de6e7a83df,0xdcd10202b31f8b24,0xd24fc24f31934a0f,0x232ae2b1f53d7272,0x32f8e24f3302f23,0x4f7c3032f601f383,0x8132f3be93d598f2,0x5132f6a8801f0986,0x1f09ebec8d98d10e,0x29d0f1921d09873,0x10107a2942942902,0x5980403901039010,0x1043901015918591,0xe0690d090d024039,0x32f12ac430f06e9f,0x2232f82941f82522,0x4d06988d02c4d128,0x202900f871f020c,0xf12ea2ea2492d91f,13684788]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x47 : List (List Nat) := decS stop_W 32 [0x50f7b4d513240998,0x51324c6d6513240b,0x41901b85153d2406,0x75159240b9718932,0x40b9d6515932c0d0,0x65e5e18932408513,0x1387d4065132d6e4,0x406985132afd4075,0x3240796985132afd,0x71893241907988c1,0x796988132079696,0x5bcd137c24085124,0x3240851314d27408,0x514c32408095152d,0x4085f9132406c809,0x3d1324080958b132,0x85f913da24080953,0x32407513d1e93240,0x554d1324075c50f1,0xe6e07513240d50f7,0x1324e6e069851324,0x51349fa24085]
set_option maxHeartbeats 0 in
theorem stop_I7x47 : LevelN true stop_T 7 stop_D7x47 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 211 [0x134f69020332f020,0xfa50f049020332f0,0xf04924ee6e0f422,0xd2334f234f522fb5,0x323432f3451b0f18,0x312d1f3c1e23432f,0xf2c41f3234932be2,0x2f2434fd90d92532,0x32f160f0492d9253,0x30f0c92492632f06,0x19279534f2c90c9e,0x7e32041f79279195,0x3589560f36727870,0xce54ce7234ce356,0x3103d4d74ce2b4e7,0x81f891fd4d017e10,0x49942945c955c690,0x9960f7929efd634f,0xac1f0734f6bf8d39,0x34f379709ab1fd0e,0x4f521f3e4e43e798,0x4f79a1f822f36993,0x313b34f1372919a3,0xe429429fbe5910aa,0x2f1212732f1d5d23,0xd142414c34f21273,241]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x48 : List (List Nat) := decS stop_W 32 [0x9968501d13492068,0xe934924085134920,0x5d240651c9206651,0x998523d32406518,0x240e50f751351d24,0xf6f50f132406513,0x13240c4e75132406,0xbd698513240bbd75,0x5937405b8513240b,0x60f8513160f40651,0x40f6e75107d32402,0xe8513cc23a075132,0x404bd7517b3240f5,0x4065132407e65132,0x85138d2406513a7d,0x240ab85137c24099,0xaf913241908518a3,0xbc7095124069881,0x1d13da2408095134,0x3d68189324086850,0x320360f61893240b,81]
set_option maxHeartbeats 0 in
theorem stop_I7x48 : LevelN true stop_T 7 stop_D7x48 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 221 [0xd252d3d5371f471f,0x6e7d195fbf8e20c0,0xa1e01c1f27311f67,0xd21fb81f096e26be,0x3213124967e012f2,0x4f84e0c0492d34f1,0xaed990202f34fe3,0xf0d6d6902020832f,0x9121044f12020832,0x2184d121284d1615,0x932f129629932f21,0x2159124102ff22f1,0x219519279a32f321,0xf20b1f792a32f279,0x5be1373212121144,0xf272193192b32f37,0x35ce2092541f7b32,0x20925ce235cec02f,0x3209d90d9770f0d9,0x244f79309379d02f,0x95f71fc900bdc909,0x9b01f6fd3f9e9959,0x353793c32f3c32fb,0x21f5221f55e23779,0x4500d03d30255b11,43600261]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x49 : List (List Nat) := decS stop_W 32 [0x40698751324017e7,0x751320460f61b5d2,0xd24069751324098d,0x406513248fd651c4,0x51324025d75195d2,0x40b97510b3240398,0x5189240b975185e2,0xa408510b3240e0d8,0xd3240398513bfd26,0x132f1d40d4085112,0x985132f1d4a0d085,0x2ac407513240cfd6,0x8ba132ac4071a13,0x5920875132e1d419,0x895930d324080951,0x4078c18932407981,0x3260d4071a13260d,0xc670951320ab7ba1,0x1e932ea408132406,0x41d08813ec240675,0x512406982a851324,0x51324081dd98]
set_option maxHeartbeats 0 in
theorem stop_I7x49 : LevelN true stop_T 7 stop_D7x49 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 259 [0x8d32f8129329d32f,0x4f1313131381970f,0x1209299592591334,0x903e32f091209109,0x1d6e0e32f1010100,0x101209ba09ba2090,0x9151209444f1009,0xc0570d1515095151,0xf30fc544f0fc010f,0x900900a0be1f644,0x91f191d009009020,0x2531ce1829922f3c,0x9559559cdd351935,0xe90f028d1f309955,0x10a1f51515145591,0x5945941020744f10,0x793f32f323f32f34,0xf673b93b9353bad,0xf020844f076867be,0x2f2020944f7be5a1,0x2042f204d240f504,0xd32363093dd36309,0xb0f09cbe757129a3,0x2363230930931e1b,0xf1901901936af5d3,0x242409101b9e0322,343577]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x50 : List (List Nat) := decS stop_W 22 [0xea0681324025d397,0x324069b0d7513492,0xb6d85139a2400a81,0x32408bd851593240,0x90d1895932085159,0x2b4075133b404a75,0x324190a9d985133b,0x696851384d240681,0xccd3240681e93240,0x4068189327406851,0x3240f8d6751c4d32,0x240681324031d671,0x8b1893240685139a,0x6a408513db240cb8,0x139a6b240851eb32,5]
set_option maxHeartbeats 0 in
theorem stop_I7x50 : LevelN true stop_T 7 stop_D7x50 := levelStep_fast (nl := 1186) (nx := stop_X6) (decH stop_P7 163 [0xdc24259141455951,0x42f741f02142f020,0x5d1602fd6da44f01,0x1f0d22f696696153,0x1720340e19e892f3,0x4b44f10103901010,0x2999e7a942515161,0x723de3a2d709712f,0x9010120f107980f2,0x4d7b269d12c60f3b,0xae010fd1f1025e87,0x8242f8c44f3d6e76,0xd75242f7878484,0x2309e70f36309309,0x40f6b36b0999d323,0x1f48060e80982968,0xcefe1f58bd5b45ba,0xe9d24d1311]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := (((((stop_D7x0 ++ (stop_D7x1 ++ stop_D7x2)) ++ (stop_D7x3 ++ (stop_D7x4 ++ stop_D7x5))) ++ ((stop_D7x6 ++ (stop_D7x7 ++ stop_D7x8)) ++ (stop_D7x9 ++ (stop_D7x10 ++ stop_D7x11)))) ++ (((stop_D7x12 ++ (stop_D7x13 ++ stop_D7x14)) ++ (stop_D7x15 ++ (stop_D7x16 ++ stop_D7x17))) ++ ((stop_D7x18 ++ (stop_D7x19 ++ stop_D7x20)) ++ ((stop_D7x21 ++ stop_D7x22) ++ (stop_D7x23 ++ stop_D7x24))))) ++ ((((stop_D7x25 ++ (stop_D7x26 ++ stop_D7x27)) ++ (stop_D7x28 ++ (stop_D7x29 ++ stop_D7x30))) ++ ((stop_D7x31 ++ (stop_D7x32 ++ stop_D7x33)) ++ ((stop_D7x34 ++ stop_D7x35) ++ (stop_D7x36 ++ stop_D7x37)))) ++ (((stop_D7x38 ++ (stop_D7x39 ++ stop_D7x40)) ++ (stop_D7x41 ++ (stop_D7x42 ++ stop_D7x43))) ++ ((stop_D7x44 ++ (stop_D7x45 ++ stop_D7x46)) ++ ((stop_D7x47 ++ stop_D7x48) ++ (stop_D7x49 ++ stop_D7x50))))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 (LevelN_append stop_I7x1 stop_I7x2)) (LevelN_append stop_I7x3 (LevelN_append stop_I7x4 stop_I7x5))) (LevelN_append (LevelN_append stop_I7x6 (LevelN_append stop_I7x7 stop_I7x8)) (LevelN_append stop_I7x9 (LevelN_append stop_I7x10 stop_I7x11)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x12 (LevelN_append stop_I7x13 stop_I7x14)) (LevelN_append stop_I7x15 (LevelN_append stop_I7x16 stop_I7x17))) (LevelN_append (LevelN_append stop_I7x18 (LevelN_append stop_I7x19 stop_I7x20)) (LevelN_append (LevelN_append stop_I7x21 stop_I7x22) (LevelN_append stop_I7x23 stop_I7x24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x25 (LevelN_append stop_I7x26 stop_I7x27)) (LevelN_append stop_I7x28 (LevelN_append stop_I7x29 stop_I7x30))) (LevelN_append (LevelN_append stop_I7x31 (LevelN_append stop_I7x32 stop_I7x33)) (LevelN_append (LevelN_append stop_I7x34 stop_I7x35) (LevelN_append stop_I7x36 stop_I7x37)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x38 (LevelN_append stop_I7x39 stop_I7x40)) (LevelN_append stop_I7x41 (LevelN_append stop_I7x42 stop_I7x43))) (LevelN_append (LevelN_append stop_I7x44 (LevelN_append stop_I7x45 stop_I7x46)) (LevelN_append (LevelN_append stop_I7x47 stop_I7x48) (LevelN_append stop_I7x49 stop_I7x50))))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 1622 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[0,1,2,6,7,4,10,3,9,5,14,13,15,18,17,12],[8,20,22,11,27,28,29,34,30,31,19,16,38,40,39,41],[71,45,50,47,56,60,51,58,55,65,52,59,57,53,1871,62],[67,2181,64,70,61,66,48,63,75,73,26,1378,1657,2146,942,1251],[1391,2237,2246,1353,1530,2327,1765,2114,1049,1139,1991,136,1230,2233,1580,1334],[1278,1227,1362,1176,1531,68,2157,2076,1799,1178,1934,2036,1033,72,1243,2139],[1029,2506,1721,1034,1372,1145,2153,1000,1434,2004,1290,1291,1505,1770,2512,1825],[2160,118,156,921,978,1112,984,1116,1220,1878,1337,2180,2226,1943,1258,1156],[2384,1018,950,1142,148,1804,1727,1141,1364,2251,1919,1187,1948,2064,1528,2081],[1119,907,1561,132,1249,1438,1445,1975,1501,1365,105,2134,2090,2235,2135,154],[1664,137,124,2282,1863,2286,102,904,1444,2098,1504,938,1296,2080,2025,1914],[1586,2093,1439,1731,934,1131,1446,2102,2220,2082,2462,2510,1201,1338,1374,97],[2498,1870,1253,2353,975,2394,2434,2354,1894,976,120,2432,2092,980,1780,2288],[1036,2330,2491,1487,2331,1001,1130,1931,2084,1932,2085,997,1210,2343,2340,1460],[1310,1311,2485,1525,1140,1235,1944,2297,1645,1144,1433,1967,979,2322,1671,2504],[1450,150,1685,1952,2458,1221,1412,1879,1573,1003,968,1205,2473,1105,1007,2190],[1961,2315,2482,1809,1443,1776,1849,2272,2044,2222,2252,1008,944,1168,2024,2206],[1175,1792,1611,1509,1270,1454,1274,2043,1715,1960,2158,1341,2349,1281,145,1950],[2459,2336,1215,829,2198,1188,837,1189,1926,1927,1877,1408,1371,2208,2058,1160],[1595,2069,2073,2405,1730,2415,2270,2145,1585,2155,1483,1482,1349,1621,1527,2051],[1707,2149,1313,1566,2170,1265,900,1219,1300,2119,1620,1491,1675,686,2199,759],[1956,2120,1336,413,1415,2127,1622,1923,1987,1095,1043,1541,2495,2362,1901,1902],[2366,460,2417,1226,1924,1031,2342,135,1234,1239,1257,1900,1484,138,2194,2147],[1285,1030,2219,1490,2225,1303,914,915,2377,1333,424,1980,1743,964,2358,2364],[309,2171,1988,1790,1588,415,1342,902,1314,2416,1539,1529,483,1959,1538,2371],[484,2372,1247,2292,82,1606,806,2012,2295,258,1370,1287,1339,1340,2046,2376],[1834,2205,1615,1762,1616,1123,1355,1356,2319,1126,2239,2253,570,2356,2268,1305],[1369,139,2344,831,1002,1749,141,2284,2359,2010,2395,2150,412,469,2279,2063],[2211,392,1659,142,812,233,228,242,488,1162,480,458,1969,80,2390,1996],[305,146,935,1481,2324,2457,1086,2369,2017,1455,2308,1859,2463,2515,1883,1004],[1478,1703,1048,1005,1627,1058,1184,1498,1059,2278,1658,1185,2433,2115,1660,1913],[1661,1499,1939,1500,1553,2398,2065,2499,1917,1186,1895,1635,2009,1066,2049,947],[1216,1918,1584,1945,1503,1562,1921,702,1670,1117,1898,1640,1028,1118,1968,1567],[960,908,1124,1929,103,1953,1508,1146,2368,2422,2078,1486,1038,2040,1128,1090],[2301,2425,2060,1419,1930,2083,1134,922,1102,1250,1326,1418,1135,924,1165,943],[1046,1546,2418,2329,2298,1599,350,353,1922,2513,2389,1633,367,1634,2156,2493],[1459,1100,1152,2023,638,873,1778,1733,2243,931,2164,1440,1397,1970,2262,1971],[717,2071,2072,2240,1256,2490,2103,2075,939,1015,1791,1435,945,897,2026,899],[1061,1254,2030,1793,1400,1794,1448,1672,1351,992,936,2505,1076,2037,1405,1795],[1644,1406,1976,1593,2121,1083,1407,1766,1982,1089,2038,1574,2249,2435,2316,1732],[2224,2042,1958,1769,2018,911,912,2111,1091,1649,1092,495,326,1237,1027,1293],[2221,2385,1744,314,1797,1512,320,1347,1518,1600,1462,1428,1429,1465,1466,969],[1006,1698,1798,1515,2483,1753,744,1758,1735,2381,2361,1218,1737,1447,2101,2488],[2489,1761,1625,1994,333,1150,1151,1788,1787,1718,2378,1477,1288,1760,2207,2223],[1850,1492,2306,925,1751,1833,1852,1493,2212,2132,1052,1854,1494,602,974,977],[1551,1231,282,1263,1191,2461,1689,1456,1358,825,1556,1065,1873,2118,1067,1648],[2492,1171,1979,1741,1768,1301,1271,2302,1957,407,1650,1716,1858,1962,1096,1692],[1729,1519,1327,1348,2232,1172,1236,1563,1946,1350,1174,1404,1569,1811,1571,2414],[2487,1195,1452,2271,384,1938,1747,1211,1990,642,1656,1557,1524,2401,2439,1023],[1523,860,862,2407,1070,2186,1807,1589,729,1259,1526,986,741,2244,1781,1810],[1241,2382,781,2035,1294,905,1592,294,2456,1955,2466,1308,2314,1309,566,946],[1558,1114,1754,2148,1075,1763,2325,1983,2107,181,2125,1297,177,2172,2299,1618],[2300,2173,443,1576,1359,1651,1045,1345,340,1802,2108,2062,1328,2229,1385,1057],[149,1240,1471,1386,564,2446,1920,2360,736,2167,1312,1709,1402,224,1082,657],[2031,1232,563,2122,2189,1242,434,1299,1180,1771,1360,1136,1653,1422,1555,1502],[1393,1521,949,1022,1613,769,1643,1352,1196,2126,1560,2137,1197,1534,1453,1984],[2176,1224,1322,1357,963,1199,1619,2309,1495,1248,2254,1330,1701,2379,1476,1755],[803,1074,252,1764,2013,1678,227,1264,2248,1451,1354,1377,1163,1379,1164,1907],[919,1908,1461,1099,388,1252,2128,2460,2087,1665,973,1021,115,2034,2094,1403],[2169,2420,2019,1088,2421,1181,2020,2088,1238,2105,1881,1800,1544,1425,2106,1882],[1367,2423,1182,1473,1750,1217,1668,2486,1814,2138,1320,1543,1321,2016,1786,2216],[2347,565,1662,929,1331,2355,1636,1069,1302,1319,1816,1042,1094,1423,1607,1306],[1552,1307,1646,1159,1536,1041,913,2509,1149,2210,1885,2494,2310,1344,640,2200],[2357,1728,2266,1738,1857,1995,1545,928,1115,958,1277,2508,1203,1097,1343,1323],[917,2213,1609,286,2204,2179,1937,1013,1941,1702,987,1973,2365,1713,1981,1329],[1047,670,529,1632,2047,2048,1581,1060,866,1565,1736,1974,264,1177,1266,1742],[1286,1093,2370,1198,489,567,144,2161,559,1064,1666,840,2242,2241,1706,1680],[1682,1681,2363,1711,1295,1513,1577,1202,1514,394,631,1966,2027,2183,626,1283],[1284,2068,153,1739,2203,2291,1292,2373,1382,1496,1696,1166,1206,1426,1427,1207],[2227,2045,2159,2129,2228,151,808,982,255,994,1712,1506,996,1193,1316,1532],[627,2217,2283,2163,2201,903,932,2450,791,161,1411,1767,704,2095,2287,1905],[1906,2333,2214,2215,1843,349,2285,1774,2261,2006,2097,1194,1127,1687,2104,1273],[1324,1808,2511,2469,2500,2514,2230,1868,1869,2518,1582,1267,918,1101,1209,629],[1874,2091,1813,1596,165,2250,2312,2168,2307,1346,2345,1891,624,590,592,1838],[1173,2059,1674,2484,2202,284,277,2197,1436,1789,1817,1818,2475,571,2007,777],[290,234,239,1785,572,2234,2008,114,2318,1972,2267,1325,1989,1745,2428,338],[1746,1992,2231,2517,916,1212,485,1694,1652,2516,2388,2496,2274,2472,1208,1726],[2086,2335,644,1940,1663,2436,2260,784,2100,2099,296,937,479,481,761,1213],[1121,1051,2503,2290,1122,941,1214,1829,1846,1812,1376,1572,1614,2406,1875,287],[2152,1540,1977,280,1835,817,1777,2033,1837,2209,1510,612,1520,1363,2396,2277],[2067,2070,1844,1949,1617,1507,1125,658,747,711,198,315,352,366,2005,1841],[462,300,304,307,2374,2391,1806,1298,661,526,543,545,1222,167,724,492],[390,2479,358,2480,360,625,2383,833,651,1388,722,223,1304,1598,1693,839],[1104,601,604,1773,1605,2393,1803,1828,1020,2400,1394,2050,1475,2066,953,1840],[1639,1073,959,230,999,1485,1373,1954,1147,1039,2041,1148,1040,1133,920,923],[330,1103,1684,1009,1010,1999,1155,1110,1951,2123,1084,909,1409,2014,1085,2154],[302,1719,2130,1016,2280,1389,2028,1472,898,2029,2116,723,1442,2448,1449,2188],[1077,1262,2326,906,2451,288,1317,1035,2175,2424,2304,2426,1537,1714,910,2305],[1414,2112,1417,1578,1925,1421,972,930,983,1669,1899,1080,1993,1890,1889,1748],[2477,1468,2141,1153,2375,1431,1997,757,1796,1676,1489,1986,1332,951,1318,2177],[1375,1161,1604,1109,2002,2320,792,1158,1673,1550,633,2429,2258,981,1479,1366],[1928,1480,1368,714,989,2449,2151,1710,270,2109,1268,1511,1245,2427,466,364],[849,2380,1779,1642,957,998,2015,1410,1690,336,1170,2056,991,1535,1488,497],[551,2402,1832,1667,738,954,1842,718,756,961,1677,2074,1679,1432,1497,1469],[1384,933,1897,740,491,1860,387,2140,2022,1467,1909,1430,2476,355,2142,1548],[2144,1183,2350,2281,2502,2386,2387,313,1867,2346,1233,814,1457,2113,1129,691],[527,1608,539,1775,1610,241,295,1275,1691,477,966,2273,344,1549,1108,2143],[1280,940,1246,450,1132,534,1699,2497,600,555,732,2321,1026,755,1683,2296],[1081,1315,927,1062,1872,2442,1587,1704,1942,985,1071,1289,2453,995,2454,1190],[1847,2455,1272,2178,1179,1717,1963,1915,689,2441,1157,2445,2444,2294,1192,2293],[1106,2182,1826,1113,1705,1896,2218,1978,1120,2136,1740,472,1624,316,1722,1424],[1723,379,1724,1866,368,1912,1111,1396,1255,775,1087,2419,1686,1398,1025,778],[2245,2191,2409,2011,209,1815,1223,1244,1880,2303,2332,1856,1225,967,2131,1720],[2196,2000,2185,843,1947,244,1782,2269,1594,2077,1783,1037,475,1623,1098,452],[348,380,381,1821,2348,1822,1910,1228,1470,1892,1823,370,2351,1911,1229,1893],[2352,2440,493,1886,2464,455,2465,308,1167,1055,2481,1056,199,1392,2238,2117],[948,852,853,1734,1708,988,990,1845,1851,1855,2255,1935,1936,1383,1463,1965],[1464,2474,546,1387,2367,1848,2192,1784,2193,2501,1568,1542,2337,1380,2478,676],[683,664,2397,1916,1390,869,2447,952,2408,1399,1261,1416,2468,1559,1752,2195],[1772,2021,306,2001,2431,2430,93,2313,1063,1437,2259,1700,2184,1522,1169,2162],[2413,2412,1044,970,630,1143,1819,1050,2276,1725,1579,1655,1824,1014,1279,901],[1554,1024,2247,1032,1903,1601,1602,2443,1068,993,2452,855,1839,1516,2057,1570],[2328,962,628,639,2317,1836,2061,1200,646,2392,2003,606,926,1017,1830,1583],[1637,1441,2165,1757,1876,1590,2052,698,1641,2166,2323,1759,2055,787,2110,1647],[1533,1269,2174,1688,1413,1597,423,1884,2334,965,1827,2264,1078,1079,169,343],[2311,2338,346,1517,1381,398,1547,679,2089,726,1591,1564,1612,1861,2339,2341],[1801,1629,1260,1756,395,1603,1820,2133,971,140,1282,173,2124,632,697,1474],[2236,1019,2399,1831,2437,2403,1805,2404,1395,2438,955,1401,2410,956,2411,2289],[2265,2096,171,1575,2039,1904,1335,1853,341,2256,1626,2275,1654,1864,1695,1628],[1697,1630,2257,1631,894,2187,2263,1638,2053,2054,1072,1420,1964,1887,1888,2467],[1204,2470,1862,2471,1361,1865,1998,1154,1011,1107,1137,1138,1012,1053,1054,2079],[1985,2507,2032,1458,1933,1276]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x243a085193d32407,0x518a3241908518a3,0x1324088189324067,0xad9755c3274071a5,0x51f6d32407532404,0x4c1d081a1322b407,0x1349243a08513492,0x2067513492419085,0x7513240b0d751349,0x324050d7513fa240,0x40751324039ca851,0x513240e8d7513dc2,0x241908513280e407,0x75132406c755c13,0xd51327408513da24,0x74081a5132740842,0x134039b1d7ba5132,0x5be75137c2419085,0x513240a2d7513240,0x4090e75132406be7,20786]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 825 [0xb935bf9f1d3fd2f3,0xe2f3f93f9371713,0x1e2f02d109303431,0x10f5de5da8e98e1,0xd7103112db8e0971,0x22e2f222d0116d06,0xe592692026d20289,0x59d8e259273202c8,0xe8e0408a36d24202,0x4e2f3e2f2909ef8e,0x56d08a46d2905e2f,0xda6d96d86d76d66d,0x2d43403c6d4029b6,0x7df6de6d29d6d03,0x42d39e29e19e417d,0xd459e49e37d2927d,0xa212121212102952,0x912c212121539120,0x9e63963947d70963,0x3969e16396396396,0x2f157d7091391391,0x89e379e10131316e,0x2f1099e103914101,0x107017b9e14a9e7e,0x107171c9e7167d17,0x9e1508e2f0171710,0x13ce9e310303010d,0xe1f9e23a029e2f03,0x2591ae20202020a,0xfa977d2a903a0232,0x2ae2ce2fbe2fae2,0x7d2023a34ae3ae02,0x5aef1db7da7d97d8,0x232462d8ae7ae6ae,0xde7dd7dc7d272d43,0xb018d0208d066df7,0xee2f0606de2f0406,0x2bae0aae9ae2018d,0x17bfaeeae0daecae,0x100be134c017b28d,0xa3be12be1be4c010,0xe038d4be13fe2f1b,0xd2f2f1f2f0f2f15b,0x144f2f043f2f048,0x2d09be18be7be6be,0xf0290890a95f2f08,0xbe29abe89082d6f2,0x7f2f5dbe089cbe0b,0xebe5050505050450,0x5ebe50ce150fbe5,0x137010701ea0558d,0xe12ce1ce071ea107,0xd717068d4ce3cea8,0x371fa5ce18f2f2f5,0x92d010120147042,0x606092d06019f2f,0x903903933966ce01,0x9639439039639063,0xce2292af2f267ce3,0xbf2f25920259218,0x2599ce2e92592732,0xf2f26203020b2024,0x626df2f88d2678dc,0xb420242ff2fef2f,0xce23030203232320,0xebce2bce298d00ba,0xde20fceecedce2cc,0x232070206b201de0,0xde20270702072370,0x7de6de5de4de3de2,0x103f6003fa8d2620,0x24b8d2303f62203f,0xe391209de8de2420,0x8d403fcdebde10ad,0x14a2da2d503fd8dc,0x2dddef8de8d10739,0xde603f140edec2db,0x9703f1ee0ee5c5cf,0x3ee19d09d6902ee6,0x66965ee4eee2dd2d,0x69803f2690692069,0x4866c6c7ee6ee696,0x9d192816908488ee,0xee219aee9ee2a922,0x802420259903f24b,0x6397939339181810,0xdf2d639439839639,0x8108163923d13d03,0xe86086848ca08181,1742]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x40f8d75132407be7,0xd751323cd4075132,0x32a0e40751324031,0x2407513240b0e751,0x75132408be7513ec,0xd3240ca851592408,0xd751324009d75107,0x13240ab751324019,0xa24075139be24075,0x75107d324075135,0x517b324075133b24,0x324085f913241908,0x751e9324070951bb,0x240abe7513240a3d,0x17d7513240cb7513,0xa513240398513240,0x32d81a5132409981,0x3240c0e81a513240,0x8ba5132403981a51,0xcd408d8d51324039,0xba51323]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 891 [0xe468608681a03f08,0x6461b03f479434de,0xd652d461091dee64,0x1010101013396433,0x373707eee39d1014,0x3fc03f149d70a07,0x700a70707eee10ad,0xe7ee10a0fefee070,0x3933910090a071f,0x439039639062fe39,0x1013fe1639039639,0x104fe13fe101413,0x7137037010701ca1,0x7fe16fe5fe071010,0x69d717059d9fe8fe,0x14719aafe1e03f2,0x10bfe01ca12019a7,0xbfe101040401040,0xfedfe5195cfe0101,0xa8c7c5b51956519e,0x5cfe569569565694,0x9da9d99d89d579d6,0x69100f000f5bffeb,0xf200f569569565,0xf500f400f43d563,0x6519d9d6c9d53d60,0x5195195195195195,0x40404060700f0519,0x800f0700f0404040,0x39104099299900f2,0x141010391b101013,0xfa9f03f069c5902b,0x3fe9d213f113f013,0x613f513f413f5931,0xf0ae02b4040f9d,0xf9c059059b00fa,0xfd00fc8e590adc,0x45904059404f00fe,0x3f179813f131713f,0xc11adfa1fa141491,0x1ae313c010f31303,0xa5ce17ae210f110f,0xf2ad310f10a13f1e,0xfc13fb13f510f410,0xf13f4e13f33add13,0xf610f14123f023f0,0x5223f910f810f710,0x5156b10fa10f0606,0x6505164ad51323f,0x12321ba64423f045,0x32ba15ad53230213,0x10f2e10fd10fc10f,0x20f6ad120f1020ff,0xad21a1523f320f22,0xbe1823f723f623f7,0x24202024202127b3,0x20f6358ad420f121,0xf820f720f620f55,0x6923f517ad515692,0x23f45a20f6365151,0xacc23f64b23f050a,0x59c20f63db20f189,0x3fd23f590592d20f,0xaad9ad359099bce2,0x20f59e20f259bcac,0x42cadbad030f592f,0x303030380359059,0x30f0130ff23f5dad,0x330f049ead033f52,0x430f0ebfad049049,0xcc029029630f530f,0x30f730f29cc02903,0xf333f233fa9133f8,0xf930fb8d533f433,0xd30fc30fb30f29a3,0xf733f633f29e30f0,0xf0040ff30f0bd833,0xf4290dc2904dc140,0x140a4c9479434240,0x722d0a7240f933f4,0x940a418b0a73d471,0x941b33f791a33f33,0x8479434340f41413,0xf49a4141c33f414,0xf540f440f109134,0x14141840f4740f64,0x131791a40f1940f4,0xfb40f41a40f1814,0x781bd127282141c4,0xd2bd20a2824ec5c2,0xd10141510d40f13b,0xbd6bdd40f105bd4b,0x1f40f93d83de40f7,0xf018150f050ffcfc,0x81810350f8181250,0x8181018181450f81,0x1550f8181810183b,0x8282692650f62028,0x8750f1410828282,0x2120a21202818181,42179880]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0xb3d7ba51324031d8,0x85132ac407513240,0x24cd4075132740ca,0xd98513260d407513,0x240394a851324039,0x4075132740698513,0x751322940751326a,0x92400a851325cd40,0x51349240c8d85134,0x1324075134924068,0x851322b407985bbe,0x2400a8501d132406,0x85132ea40685f913,0x89324085f9132406,0x8513492c1d0754b1,0x50d811d5132401b,0x22d1324085159324,0x988c5132407981a5,0x240b1d8095132406,0x1324c0d039851893,0x2a8518932402a85,84984612]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 906 [0x82692d33f620282,0x1791339128286ee2,0xf950f41850f39418,0x31404341b141a50,0x8bd43431010311b,0x1f33f4141e33f414,0x4141b50f41419bd4,0x43f69569d50fc50f,0xdf50fe50f6906900,0x60fe2d060fa3d600,0xd690569d50f691,0x696696260fbbdabd,0x3933969669540f0,0x9460f3360f639339,0x3d63963943903963,0x35930304046434b,0x9143f434b3d59059,0x942b459459243f4a,0x594660f259560f25,0xde343f1860f760f4,0xfc3d3909010739f,0xbd391eca60fd3d96,0x821242ec1ebddbdc,0xa212121212121212,0x7212a12fbd121272,0x3dc60fa3db60f212,0x9543f443f69d60fe,0x6cf60fe60f694690,0x690070f69b60f696,0x96690906961cd0cd,0x3f79643f9a6c6966,0xf13943f79843f374,0xf0ce370f270f170,0xf770f670f4570f47,0x43fcaafe1970f870,0xdd43fc43fb43f18a,0xda70f14ca10d142c,0xd14650f19a1bdfb,0xfb70f39793933941,0xe70fd70fe20f6c70,0x639439839639f70f,0x180f080f393cd639,0x280f463979393396,0x639439839639380f,0xf94cd51520d56439,0x51350520d0528d15,0x511ad5040d30d50,0xf01580f3101480f,0x10903a0101010148,0xf101780f0680f30,0x303030303a03043,0x210f880f32970303,0xe43f56d5cd030329,0xf43f1980f6404060,0x220fa80f1317053f,0xf103171980f14040,0x801077cd6cd10b80,0xeb290290291c80f0,0x5a2902902903ae80,0xf153f29e80fd80f0,0x8a029029f80f0253,0xf190f50d1090f029,0xd453f353f1010290,0x90f490ff3d390f63,0xf19cd8cd31050d10,0xd79810109590fc70,0xf181690f04d86b04,0x77d793a77d798790,0xf29a90f8990f890f,0xcd8653fbcdacd553,0xfd90fc90fb90f6ac,0xff8ef90fccd8e90,0xf29f3d8de159ac0a,0xf29792979f30f1a0,0xa0fd960d853f753,0x29792979299cdc7d,0xddcd60dac2a0f293,0x3a0fe70f0ddfcdec,0xf42dd1dd5a0f4a0f,0x7a0f2da2298296a0,0x2419e953f208a0f7,0x13dda53f2629a0f4,0xfb53f167d121270d,0xd03910910ba0faa0,0xd0103940114d014d,0x9043089697089082,0xf8903082d0c53f2,0x89070da0f3ca0f60,0x50fa0f303293ea0f,0xb0f5150505d53f1,0x3f52b0f011b0f510,0xf3b0f35dd3150e5,0xdd403030295b0f4b,0x701705a03030305,0xc7b0ff53f0296b0f,0x8b0f7404084029c,0xd909889049b0f494,0x4090697ddd96dd0,0x2020890490ab0fd9,0x202812020350f20,0xf5450535bb0f5202,0xb0f505050db0fcb0,0x5056a054050505b,0x43dd108610908054,0x1eb0f080609680d,0x3f8dd1fb0f608606,0x60606006]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x1d0398d0e5132407,0x132400a99851324c,0x1d85132400a32d85,0x324039851593240b,0x7515932402a85159,0x51324070951320ca,0x98513243a0398a4d,0x32401c8513241909,0x851b5d3240880951,0x790a85132401b0a,0x55c132400a851324,0x4079685132401b68,0x9818932419075132,0x32404a809513240d,0x80951322b4080951,0x932408855c132406,0xb3d851240d1d6518,0x1893240851893240,0x1b75132400a8858b,0x159327408132ac40,0x19088513243a0885,332580]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 893 [0x40101ba0f0163f10,0xf71363f263f0101,0xc0f171711c0f70c,0x8d9dd10171717171,0xadd101091310add4,0xf24d3c0f2c0f90d1,0xd1add5c0f93d4c0,0xd101463f0cddbdd9,0x101ddd016c0f01dd,0x1ddd09be107c0f10,0x3f131018c0f01010,0x101018c0f0663f56,0xfac0f5359c0f5010,0x763f54535451abc0,0xddedd59c0f5370f1,0x15ec0f0dc0fcc0ff,0x170fc0f05cbe0545,0xc0f6963f863f0306,0xf02d1d9d60ed060f,0x62d0f01d0f600d0,0xfa10f034d0f03d0f,0x490549abd5493d0,0xd0fb8e490a63f049,0x63f0a907d0f6d0f5,0xb8d0fc63f049049b,0x3fd63f09d0f04909,0xf1bd0fad0f0405e6,0xf0470f34d22dcd0,0x105010dd0f1509d,0xd590259ed0f011ed,0x92f2d593590f9d2e,0x9a0ded0f59059425,0x9b0d5924dfd0f698,0xd59b0da0d4ed3ed9,0x35058596ed6bd25e,0x535854958549ead5,0x9330f8580e0f5850,0x218212121217ed84,0x1e0f218b21539121,0xe0f119119c9e1191,0xf01011911910192,0x951501019131193e,0x195054c1564e0f51,0xf219519519505195,0x4be1216e0f2125e0,0x125e0f12ba212792,0xf2b92127e0f72797,0xf17190f9e30218e0,0x31930530f10109e0,0xae0f2932989e303a,0x3030319038bd030,0xbe0f386d8ed0703,0x30cc1010ce0f1719,0x9720fde0fd10f319,0x303030319030308,0x63f4e6d9ed070303,0xdaed204594648a4f,0xf2ced590434590be,0x94fe0f259ded4ee0,0x4937490f0f49045,0x3f490494049c0d49,0xfedeed0f0f173f07,0x99e0dd0d1fd0fd49,0x4d1f0fa949749e0d,0xd2949fce2f0fece4,0x5c0d535053f0f5d0,0x3f0f51505088d540,0xb14f0f5495092fd5,0x6cd03fd09034085a,0xf04b40f49455f0f4,0xf7f0f01090146f0,0x291091099f0f018f,0x373f273f29792979,0x979297929099f0f7,0x4fd09709af0f2932,0x298929729ab47d29,0x2129829cf0f4bf0f,0x1421473f21212121,0x2df0f52c9d573f12,0x212133d21ef0f17d,0xf001f1ff0f6ff0f6,0xfbf0f101f9ce68e0,0x916401f301f1201,0x91da091091091091,0xf501f09109673f10,0x91091409139e601,0x1f2801f701f2091,0x42649e205fda01f9,0xf51515151f926262,0x25b01f12517c5b01,0x133914b14d339121,0x6fd00d690369773f,0x96973f873f6937fd,0xfc01f69669440f06,0x2de01f600d696d01,0x73f1f01f1e3dabed,0x1f011f01030b73fa,0x1f211f3ce111f1f0,0x5179d54d5d0f2531,0x2411fafd19fd8fd,0x9f2d23202a9c73f2,0x1f2892411f242025,0x589d2d00f5928951,0xcfdbfd5ed2592]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0xd088518a3240e0e8,0x4924027d8513246c,0xd8518a32400a8513,0x190ab85132419019,0x8518a32406851324,0xa2400a8518932740,0x8513240390a8513f,0xd079851324039c8d,0x13da2406851324c3,0x996851324039685,0x51324032d6851324,0x9b1d851898a32408,0x3240692a85132406,0x75f0e132400a851,0x132401b8b4d51324,0x7ba5132401b81a5,0x51323a077cd51324,0x798cbe513240709,0x5132407981a51324,0x69870951321907ba,0x37d1324039851240,0x51340bc65]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 856 [0x1f97dfd17f9712a7,0x71710971712a1097,0xc539515151535151,0x611f1212efe52517,0x31611f0901fa3131,0x7811f711f31318ae,0x1b9737dfd171911f,0x9717171911f1097,0xd219bb2197171b91,0xf1219219420259ef,0x19024b11f2192a11,0x3f59d73f09efd059,0xaee0ad190402ede7,0x4059059c11fa11f,0x9e11f6909d11f04,0xd69798969b90f2de,0x73f790979a8d09ff,0x11f7730f2912d69f,0x979f1d093798909d,0xe0970900e16d3790,0xff0d89729f0d8910,0x73d4787464d29f11,0x21f1083f120e07d,0x84d221f121f74d10,0x413b70d27dded30e,0x21f9a0f141321f01,0xf19128d1980d80d4,0x9119721f1621f521,0xf109109101911901,0x42020b20199dd183,0xe120a821f20240e2,0x1f0240e24921f25b,0x20240e2270f12a2,0x383f283f1cbd250e,0x7ceb21f10160e14,0xf701010160e1060e,0xb0f7171371ba7c21,0x71c21f17171d21f4,0xd08071e21f717171,0xf02f21f0a904d04,0x1f03a20208031fc8,0x1fe11f331f231f13,0xffd297631f531f43,0x6a07070e583f483f,0x806f0f4e8e731f0,0xe30f1010831f109,0xf29429931f404084,0x480e0edd0984870,0xe297929794040404,0xde159a0da0e0bd90,0x1fb31f29a31f93d9,0x29a0ed901d040fc3,0x64d13d2994d32979,0xdd7da0e2982952d4,0xc0eb0e01da0d29cd,0x1e7bdf0ee0ed0e,0x9029109080d31f29,0xfe31f2911e02982,0x294040290988a038,0xf7091091683f1090,0x1041f09107d09f31,0x409121e091141f09,0x91091091c9091091,0x1009809181810910,0x8010918098109109,0x1241f40846061090,0x1191196031e60860,0x90197b119119341f,0x41f20783f0101911,0xf20b04921f0541f4,0x83f883f064c0f390,0x19bd01010391069,0x41f0101010391c0f,0xb50f010101741f16,0x101741fa83f0101,0x5060fd90b83f0101,0x3f0d9c83f0a90549,0x41f1ce0e83f049d8,0xfd41e8fd06d49038,0x6060f83f04904902,0x505941f56093f010,0x1f193f50535660f0,0xa41f5650551e0594,0xd41f0651c41fb41f,0x5760fe41f061216,0x60d41f393f293f03,0x41f48606050161e0,0xe2151f8c00f051ff,0xc284edaad281fd71,0x6981e8b282aa11d2,0x28251f2626962692,0x1f351f281e1e0f28,0x51f651f551f53d45,0xf951f633d851f8b7,0xe6afd6926981ea51,0x9b1ea1e7ddbfd291,0x1f4b51f431e62626,0x1f19a14141cb0fc5,0x4d4141d51f4710b5,0x3f693f593f1493fa,0xfe51f030f6a4d79,16064346]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0x2407522d132400a8,0x5129d324075130d3,0x32407522d1324068,0x78cd51324075152d,0xe5132407514c3240,0x2407ebe5132407db,0x75147d32407510b3,0x970d240858b13240,0x515930d324085134,0x240809513239d408,0x3274062d80951893,0x24075157d3240751,0x751327400a851eb3,0x3274068095159320,0x2a851322b402a851,0x3492408513201e40,0x8ba5134924081a51,0x11e8d8d51349240,0xa13241907513243a,0x40868ba132419071,0x51324fbe075132]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 816 [0x61f119061f119119,0x101191191190191,0x4e93030361f261f,0xf4500fe943430304,0x1f0959e01f4a9893,0xd0f993f4594e9446,0x42561f01a0a93f02,0x9924042992160f40,0x1f29029171904040,0xa290290290319066,0x2970761f460f305,0x697969369b93fc1e,0x961ff11f861fd8e6,0x9086469869669669,0x8aa8c98c948c981c,0x3260f69d93f1c93f,0xfb61fa61f6697969,0x5ee669669d61fc61,0xa98a986086469869,0xe61f13b810818648,0xf03e93f010f61f10,0x1fb41f1b0f103f93,0x271f1171f071f0c4,0xd1e371f140a3f1da,0x3f2a3f1a3f3bd13b,0xda70d471f05bd3a,0xf061204a3f1070d1,0x71f571f0632035a3,0x2649d216a3f21266,0x71f6121701f60606,0x2798a3f37a3f7927,0x9e971f871ffe0f23,0x3f2121e2126141f5,0xa2323e1e2646469a,0xa71f2aa3f1202323,0x361fb71f2323711f,0xfe9f1e389f1e3e93,0x723c71f769769400,0x3ba3f5902e0e93e9,0xd0fe71f30359d71f,0xdad5850535053581,0xf581f0f50b58549,0x422e04012e098113,0x45871f40901950f5,0x21d4d31f04f71f01,0xf32e13b4d398a010,0x1b4d39da3fd8dca3,0x3f1281f0181f081f,0x81f5f0f4179131ea,0xf5142e1411a1413,0xf35795357950abc,0x1f931f5481f451cd,0xa1510a850a52e58,0x3f1fa3f54681f0a4,0x1f781f1410a2cd0b,0x1f30d981f1b3f188,0xc2d441fc4db81fa8,0xe30d1071881fc81f,0xdd92b3f109072e62,0x3fd7496fdd81f399,0x934e81f3d93d9370,0x1dfb389349012e3d,0x4b3f3b3f397941d3,0x1f39bcdd8d795b3f,0x9d90fc2d5de4de53,0x6e80fd4de2df81f2,0xd51da30f930f091f,0x9291f191f379fbc0,0xd7fd72e87d3181f7,0x2e51d31d92e82ebb,0x13dc61f29c2eb2ea,0xf4391f8cde4ab61d,0x2ef8d61d47d29840,0x80e2e27d1cd19dd,0x491f101810750f1,0x10101ca108010101,0x206b3f210101018,0xff2e23591fa7d02,0x3202bb20691f2141,0x3f21e61f791f2f92,0x1610f2e7d020207b,0x23208b3f20891f2,0x4fe2fe101019b3f2,0x101313bb3fab3f0,0x11901191ea191191,0xf010191019119119,0x2403ee8d20a90cb3,0xfa91f991f06bdbad,0x9d2590590db3f071,0x71f04059fee02590,0x9279fb3f2eb3fa95,0x431fa9213ea9acd7,0xb91f89a9c90f3de2,0x3e5830f2954dc91f,0xd89792d91f32791,0xf45854e91f2913df,0xdb9d89a9d213ef91,0xf0d8933e25223e9f,0x7db1ea1ee0e89529,0x10101039143e1]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0x1d07985132441d07,0x13243a01b851324c,0x798513241901b85,0x324190798513243a,0xa2a8521e13240751,0x54b1324075132404,0x40696751329cd407,0x4085132c5d407132,0x9cd40ca851893492,0x7513240794a85132,0x240a9d985132ea40,0x8513240a94a8513,0x8a324081a518a324,0x1324039b1d731e51,0x40ca85324032d2a7,0x51351d2407513492,0x1e240751361d2407,0x4085137c24075134,0x13240fc71a55c132,0xce7513492406985,0x5132401ce7513240]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 865 [0xc3f0a91c3f00c3f0,0x1a1f990a1f030992,0x9904a1f3a1f2a1f,0x1f5050161f55a1f5,0x191191050505055a,0x96a1f0101191580f,0x3019119101911911,0x3279e303680f0319,0xf1719040307a1f59,0x7030a00f10108a1,0x615ad3619aed53e,0x71d0601961719619,0xf23661f031930676,0x5a1903023520f9a1,0x309c1010aa1f170,0x9393c3fced63e07,0x846ba1f479434639,0xe414101064394394,0xdda1f1ca1f7e4d73,0x14f4d1073e10959,0xda109193e83e73e1,0xb1f57fa1f1ea1f21,0xe0f2377923279710,0xf041f229e1b1f7e,0x124242a3e421f1ef,0x5c3f2121e21a4c3f,0x123b271f7c3f6c3f,0x123b2423dd1da182,0x41010b3e10101339,0xc3ed99c3f8c3f101,0x29089f90f731f040,0xd343d3e40c3e2b1f,0x73d4b1f3b1f48905,0xb1f2952d40895b1f,0xef7d5cd0c3e7b1f6,0x9ed29f3e0898ede3,0x14e291cdb1e8904e,0x9d91f3f9313ac3f3,0x3431bc3f3f93793f,0x8b1f12f97171f938,0x1f203232120cc3f2,0x850fea1f66d56d9b,0x212810f3dc3f2324,0x95f95192120fae24,0x19519519b3e51951,0x1515015195195195,0x5151515157951535,0x516ad5ab1f515151,0x15ab1f1509bb1f51,0x101cb101339124e5,0x799099101414b010,0x990c99079934e994,0xcb1fa949e0d34e40,0x81d34e5981d99d3d,0x979964e54e44ee0d,0x27274e2420202429,0x24a1f9927274e20c,0x12a129984e27274e,0xe091091c91709109,0x91c909109109194,0x9170910912a10914,0xf10a09194e0910a0,0x107039db1fa9eec3,0x860868eb1f68139,0xfc3f505050569505,0xb00d3f056010f505,0x1fc81f2404fb1f0c,0x490f20404040400c,0xf910f901d3f05c0f,0x91c1f4d0f0710f91,0x3ff9702c1ff50f1f,0x704094ad713d3f2d,0x131014d3f1009f94,0x20bb1410b21f1010,0x702072370232070,0x215d229df41f0bb7,0xf4c1f8ce23c1f15d,0x3f26d215d24245c1,0xf627d3f6d3f15d5d,0x20f242024e9d28d3,0x9212712a120fd0fb,0x1f216c1f21301f2c,0x212da207c1f2137,0x369d3f3038c1f312,0x2d438c1f34ad3f36,0x2445d35dd3d25d27,0xc1f2ac1f02329c1f,0x1bd3f232324cc1fb,0x5cd21209c1f2dc1f,0x21710fec1f21af7d,0x311ccd3f391eae24,0xf41ed3f011add3f1,0x4b0103913139fd3,1053585]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 32 [0x240ca851324049d7,0x13dc243a0851361d,0x9069751324051e75,0x751e932406813241,0x240acd75132402ce,0x98d8d58932407513,0x92404a851349240d,0x75134922b4085134,0x2403ce709513200a,0x85132401b698513,0x79698522d132419,0x671a132406751324,0xa5132b407ba13240,0x4ce751324061e71,0xa7513240fb751324,0x1d132406513201b0,0x9ca85132401bca81,0x1324011e75132407,0x207967b2d1324065,0x75bcd13241908513,0x51320a96]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 767 [0x363610e3f36fc1f3,0xd694d3fc1f343036,0x5695050506717143,0xe50f50519505050,0x90d1f1190561e3f5,0xf98e019101971911,0xfe5d12d1f1d1f111,0xf09b3e3f8033c2e3,0x3f06e3fa95e3f4e3,0x809b01a498e3f7e,0x1f4049054955d549,0xf4e94d1f434e943d,0x904e948943d1f5d1,0xfde963e590e953e0,0x31f798e909590cdb,0xe8298296d1f790f0,0xe795aa4e7d1f794a,0x3f9e3fbcd8d1f8a4,0xd1f9d1f091f70eae,0x1f1a0f90ebe3f29a,0x46d88a46d2b1f8c3,0xf41ce3f8131bd1f1,0xd1f3131bd1f13de3,0xd1f34383613ba36c,0x1716af0f367e0f3c,0x1eb1f84848460867,0x981fee3f1071dd1f,0x7deed40d1dd1f090,0xae44ded1ff2e40d9,0x279212121212d3da,0x212121b4e1212321,0xe103131fe3f22ad1,0x91091091009109c4,0xe1f0e1f030fd1f00,0xfed62e2fd1f1be1,0x12e1f10bdd8cd201,0xf131f3f410f3f013,0x143f3f2f3f1312e1,0xe1f3e1f1050d4e14,0x15e1f01091d4e104,0x108ed53e101d4e4,0x590be0f590591719,0x59700959360f0590,0xf5f3f4f3f3405940,0xf005e3f4ee4e46f3,0x1718e1f07e1f36e1,0xf69e1f1091605e60,0x1fae1f06b0f40a20,0xed6dd63e6005e4be,0xb0106091e04e15e9,0xe1f51e25ea7d0804,0xd1dd506a35ef8d5c,0x9171fee1fde1f07b,0x61e089e7d0808908,0xe045e2919d89fe1f,0xee84048671f0890f,0x7f3f360f1f381698,0xf3630f1f3438361,0x1011f1f16717162a,0xd101011f1f101416,0x8f3f3f902f91f965,0x42020249f3f213ad,0xe9ef93f912f9165d,0x95ae880f2f1f3231,0xec1f3f1ff92155ef,0x1faa0faf3f4f1f12,0x7f1f0106f1f1315f,0x1f065e314b15f1f1,0x5e01031010314b7f,0x9f951cf3fbf3f017,0x1951951951951951,0x51951958f1f05015,0x5195195195195196,0x1951951950519519,0x1010394101013391,0xe346261f319f1f10,0x3fef3f64df3f16c1,0x90f231f05a004fff,0xa30a4e29029af1f9,0x21f62de10fbf1f35,0x302994d820fcf1fe,0xe295a485e3032d4,0x1e07cd24e92e23e0,0x15e61e02995e80e5,0x9029b5ef6da5e04e,0x2b5905905919ee1,0x594059400959104f,0x8040408151f05940,0xeecd240454eb2e2,4210764]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x8 : List (List Nat) := decS stop_W 32 [0x9132408513db2407,0x71a510b324081a5f,0x280d40751325ce40,0x7ba5147d32408513,0x32c2d06513259d40,0x1b85132c2d40751,0x8932407985189324,0x19085132743a0851,0x134c1d01b7513274,0xb43a085132405b75,0x851324071e751322,0x3240ca8095132408,0x206517a324075189,0xc8513cc2407513cc,0x400ad98518932409,0x8513267d4075132,0x79c8d7512c3243a,0x408513c324075324,0x13239d4070951327,0xd3240713240a9675,20949]
set_option maxHeartbeats 0 in
theorem stop_I8x8 : LevelN true stop_T 8 stop_D8x8 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 892 [0x291fdf1f313204f3,0xa304f31371717931,0x70f2ee13834313f,0xd510404fef1f021f,0xff3d75dff1f1ddba,0xd91d102f080f1002,0x4f1014302f202f91,0x1212108105604f50,0x2f84bd704f13bd8,0x4f0181602f502f4,0x301010301030108,0xfbea21f385d30101,0x4f3630b3034bd0f,0x2f53031b436a04f9,0x2f585d054960f70,0x28202824040902f8,0x2f030b04f0302826,0x6030303030303a0,0x2f09950599b02f5,0xf1611e346c04f31c,0xf3136c02f364250,0x6d04f3111e34366c,0xd02f167171630343,0x1409f04fe04f1091,0x101d02f4091e02f0,0xf7a0f186daed3030,0x10916f02f1010fa1,0xf090ebdccc30936,0x2f409112f012f07b,0x12f312f0212f30f0,0xa5ee6d22eced6034,0xf6060630e7171f6d,0x1d1f1010fa3c1014,0xd4d6d0f74d71d4ce,0x1d1010df1f13900f,0x41d1640f082e41e7,0x14f114f3909fb31d,0x39efd032e09314f2,0xa3d512f59c4d3c1f,0x30300ca1de00f74d,0x1f59a1d31d71ec5e,0x9612f0bde09f2da6,0xd5ee8d0959095940,0x2f69e5eded0cd09d,0x69069712f6906971,0x812fb93091b995d0,0x4f414f1f5e09b94a,0x5d40900900940951,0x1912fb931b930919,0xb12fa12fd81f3093,0xfc12fd01f1000fb9,0xf109b9dc0f09d12,0x10714f101614f00d,0x2f101010e12f1010,0x1f12f101413101f1,0x35022f1761f30913,0x5a9505454903d505,0x99d5022f814f5050,0x897dd06e549528fd,0xf058949222f122f5,0x4f914f0601090322,0xf060322f060409a1,0x65151b6d522f422,0x9e0f780f0b14f606,0xce0f29089089089,0xd14fa9c14fc91f89,0xf024ff14fe14fa8d,0x1f0722f622f29f81,0xf124f890b31f8983,0xf8900bd324f29224,0x2f116e31db290822,0x431524f424f31492,0x3491f14a22f126e3,0x2fb22f3116e313db,0x340103126e3431e1,0x303431724f624f31,0xf1090c22f0101401,0xa0dc290340290824,0xf040d22f09c22f08,0x1f601f8a0f404312,0x2f924f14040429a0,0x136e090107136ee2,0x1fc3d032ff22f40d,0x40d136e0c1fa5d54,0x101a24fcbd46efed,0x10141ae0f7a1f313,0x1961961910d1f19,0x24fe5d1211f60196,0x9319132f3060619b,0xe98a1f20c24f061,0xf0e9aa1f590e90e9,0x2a92511fe956e051,0x59512fd24f2a926d,0xe24f24d20fe90e92,0xd2042e9f9df24f59,0xe7081f03232f70c0,0x6e41eabd6fd62e66,0xd0cb1d51d71ec5e7,0x9404703db61f49b1,0xf034f0a90c8ddada,0xda9749749234f134,0x2f332fd2d49cceb2,0xdb133951dfb55d43,0x2f01014101013101,0x3030319030301953,0xdcd44ea2e5303030,0x299632f0334f0b0e,0x93299732f434f0a9,0x99534f09]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x9 : List (List Nat) := decS stop_W 32 [0xd3240751ccd32407,0x75132b40b1d751c4,0xce32407516ce3240,0x6985139a2407517,0x510c324075139a24,0xa6985132408ce7,0x951324039851324,0x32d809513240998,0x19ce324070951324,0x404a851b5d324075,0x85136b2407518932,0x1e24075136b24069,0xe7513240ace75138,0x1e2400a7513240e0,0x4a8513240e5d7519,0x9322b40851593240,0xa67513240bce7515,0x513240d4d751320c,0xdcd8095132406c8,0x1324062d70951324,0x513cc22b075]
set_option maxHeartbeats 0 in
theorem stop_I8x9 : LevelN true stop_T 8 stop_D8x9 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 728 [0xe91f52131791634f,0x832f1734f1814161,0x2f161932f5213179,0x8181811c181814a3,0x10101010131834f1,0x141013101934f11a,0xb32fdc1f186e1010,0x9c34f3b34f79a34f,0x9b0f5d1f463d34f7,0x34fe34f17b1fc32f,0x2f1a51f696e044ff,0x32f486e4646464d3,0x6e64641042ff32fe,0x916b1f4f4e144f08,0x4f46464951f60910,0x344f06061142f024,0x42f242f063444f03,0x4f69d544f1442f63,0xf1606542f0744f64,0x2101642f10101642,0xf02a6e2024844f20,0x202a6e2b32f12742,0x2a6e26be121a842f,0x4954545852e3e020,0x85058942f585770f,0x9b42f6a81a42f585,0x9449503d49354904,0x2f4905b6eead4904,0x4ed3ed49bddc6eb4,0x6e49c1d99c1d01d,0x1d89491de83d695,0x80f7490493049849,0x49098c42f0490492,0x1944f04904909010,0x414b44f179a44f13,0x5011f4794345c44f,0x410a4840af91f451,0x9109d44f4140a41,0x9180914091091091,0xf709e44f10910910,0x91a3e09137d09d42,0x4e1fbc1f7d6e0910,0x7e42fc9377973779,0x4b1ff42f74d1f471,0x52ff60f1751fc94,0xc9aa152fc9471c94,0xc996e717054ff44f,0xf72d6e2241f14c91,0x6e2042f121242252,0x3b1f154f203e1f2d,0x4f11d21ae60f651f,0x74179131354f2125,0x1352f1418141e31f,0x452f0101352f1010,0x52f454f0104a0f90,0xb90f90552f010104,0x10552f721f0104a,0x554f0bb190b901b9,0x2019754f0606654f,0x515024d63dc3dc4d,0x15351f5e56832f51,0x56e6e5854f151515,0x1bbe509151c12f51,0x10652f103131954f,0xb54fa54f13f6e3fd,0x41010d12f752f17,0x196196191c54f194,0x1908908906060190,0x9561fb10f0891c1f,0x958d007e29bbd891,0x4f0a9d54f19b6d08,0xd12d29190eb029e5,0x5850290e4dd4d54,0x85a9585f54f49535,0xf58582f0f5850535,0x9304998d8852f230,0xb049049064f74904,0x52f0103490490389,0xf191193190490498,0x190197b191191164,0xd39101010952f191,0x1414141cbb5]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x10 : List (List Nat) := decS stop_W 32 [0x1d407513cc22b408,0x713241903975132e,0x9240fb813241902a,0x2a751240b965134,0x8513269d06589324,0x3a04a85132404a0a,0x8095132079751324,0x1904a851324190d9,0x80951320a9751324,0x2404a68513240d96,0x851322b400a8513,0x240e8d65159aa324,0x406851324c3d0713,0x51324082a851322b,0x7402a85132740398,0x851326a403985132,0x492408518a349240,0x7f5d513240755c13,0x3240a98a1e513240,0x75b2d1324075f91,0x31e51324]
set_option maxHeartbeats 0 in
theorem stop_I8x10 : LevelN true stop_T 8 stop_D8x10 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 813 [0x414141014b5d1039,0x52f3a52f13101339,0x4c52f4cc0f14101b,0xf670f481f404341b,0x20727204146a4c52,0xedcaddbdd5e27070,0x4242f5fe0d52f06,0xcfd36d590590d52f,0x117e51565d83ee5e,0xf251e52f32565d25,0x2c364f264f0aaf52,0x4f564fc9464f152f,0xc9011d864f764f66,0xf0b0f641f791f0aa,0x1f1eeee1fa91fa41,0xbd262f162f062f6c,0x6080648450f362f2,0x61a64f0964f4209,0x62f2321279264016,0x1238d121562f2124,0x1212462f12121212,0x34d131013101662f,0x9768d2d1f1662f10,0x27e2fd71e4d7d0f0,0x620fc10f3762f31,0xd54976e5762f6343,0x4922e36dd049506c,0x862f5935a3493490,0xd59030c64fb64f59,0x1d862f4095905941,0x5c1f4c1fbeea929d,0xfd9981d59b11fc3d,0x59095981dd1d1fd0,0x21202962f2dbd03e,0xf2024241d2030e9d,0x9272f00f12ab2962,0x287a040408083e25,0xa0c1de1d20e0db1d,0x92979e64fd64f297,0x6dea959d1d37e297,0xd0db30f9d1f29a5d,0x29a62f32937e2949,0xba1f429829fb2979,0xdd1d2946e97d37e,0x35e57d64e54e44ed,0x791f64f790979ebd,0x1f109abb8d0970e1,0x622f1e90f7de0963,0x909ab7c30fe4dc5d,0x932f297962d30937,0x87842d47fb61d64d,0x4e27e07ee6e09ab4,0x757d61d2984e0972,0xe37d14e45ef0e0dd,0x10c62f101b62f093,0xe101b62f10d62f10,0x36e62f1010101016,0xf317171200f6f62f,0x6074f002e3636072,0x74f092dea0fd71f3,0x133916103092d611,0xe0f39a1f13141010,0x90942f4080172f1d,0x80d30f1010722f10,0x47cd0f6e09026e40,0x4c40f29429381f40,0x374f274f1040406a,0x1272f554d47e1010,0x2442ffb0f8fe372f,0x47e40108b1f147e1,0x91231e43ecfd1d9d,0xf472f25d702fc4d3,0xe1073915c572f474,0x72f5c140d2ed5e57,0x1772f55db02fd4d6,0x9fe872f10109a10d,0x5e10ef1f1672f80d,0x480d1940f410e2ee,0x1bd41db0f972f49a,0xf470709a4141a72f,0x47467e574f171b72,0x9717171674f1741,0x917973755e17171,0x72f7121774f17171,0x212ea2310f12123c,0x874f021001f2f923,0xd75d200b44db2d20,0x4fa74f974f060683,0x49d2dd90c74f06b7,0x74fe74fd74f0a905,0xdd72f049084f0d9f,0x959935de72f1d9e1,0xd72f59bc09909939,0xdecddcde1dbc5990,0xf995f72f99f70ffc,0x309f1f990992f51,0x4f46c1e434043463,0xa81086412b0f4118,0x1284f8aa8aa8180]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x11 : List (List Nat) := decS stop_W 32 [0x7404a75132403988,0x39742d5132407532,0x5132406981a51340,0xb981a51b1e24071a,0x132ac4061a513240,0x240d985132740cb8,0x1a5132404a81a513,0x2b408ba5132404a8,0xa51322b4081a5132,0x99851324039b1d8b,0x240392a851324039,0x6851c932400a8513,0xec2402a851324069,0x851324c1d0698513,0xc924065f91349240,0x798513243a069851,0xa3240a98518a3240,0x755c13240a98518,0x324cce07513246cd,0x39851324dce0751,0x324ece07522d1324,81]
set_option maxHeartbeats 0 in
theorem stop_I8x11 : LevelN true stop_T 8 stop_D8x11 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 690 [0x2392121212121c92,0x121512391218b215,0x61d7091391613912,0x384f818148181081,0x2081c848183b321f,0x82d32f12028fc91d,0x81471f11d21a2082,0x2f8aa8c980a81c90,0x252821214bd58140,0x502f82c9050f202f,0x313e0f318bd341b1,0x149bd1316a1f8f1f,0x2e39584f1414484f,0x8a2d784f77e684f3,0xf612f281f082f391,0xf14010739a2d1391,0xe03ef2e39572f884,0x282fa5d44d182f35,0x212062f382fecec1,0x2821242121212121,0x162f21212722a121,0xd2121212121d1e21,0x5e2984f121282149,0x101811fe212c5d54,0x481482f81810922f,0xa22f20281262f81,0x1091482f2820a212,0x1009809109109109,0x1009100910918109,0x151087e2cd67e145,0x5d902f24d87e1014,0x681f682f1fc582f4,0x9080fc101e6ed87e,0xf408404010542f10,0xa54040810d141781,0xa505521f15b95054,0xd1502c0f190f5054,0x896909080d94059d,0x2f4040840140f290,0x98c32f2940782ff4,0x4a1e8940415e0890,0x10eb0f1080404040,0x2f372f882f080090,0xda84f8dd1da1f87,0x4fb84f1982f01041,0x1982f10101414c8,0x1050d1d84f010101,0xfb70f50d1c7d97e5,0x2f315f84fe84fa82,0x109135dcae75db8,0xb98c2e0f4cd04a1,0xc82f1e1f4e0f061f,0xb81f812f7c094fb9,0xd62f562f032f6e0f,0x94f294f194f821f0,0x82f694f594f494f3,0x4f794f0e82f7c0fd,0xf1092ff82f040489,0x90e82f06022de42,0x50afd6f3e0606061,0x1920f51f10f5192f,0x9292f5151537ad5,0x515100e515192f15,0x692320269272392f,0xe27392f21a1f992,0x2492f299961f2991,0x492f202992329927,0x201f2d5d2994fd27,0x4ab919b919319299,0x910994f19119b919,0xf190b901b9019b91,0x601960196191a94,0x592f710101b94f16,0x92f171c94f714717,0x11916ce01417175,4497]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x12 : List (List Nat) := decS stop_W 32 [0x4d1e0751324c1e07,0x851324c0d075132,0x4e4d07590d189324,0x675132469d075132,0x3d8a32408513200a,0x985132c5d4088519,0x2400a7513280d403,0x85132401b39851c9,0x79b1d85132401b2a,0x1324079398513240,0x9998513240792a85,0x518a24087513240a,0x2406971a51240b97,0x751349400a7ba51,0xc513240711d51324,0x7981a5159324088,0x5132740a98513274,0x407985132ac401b8,0x3260d407985133b2,0xa988513240798851,0x512409987513240]
set_option maxHeartbeats 0 in
theorem stop_I8x12 : LevelN true stop_T 8 stop_D8x12 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 752 [0x72f019619319ea19,0x191193196060196c,0x10e94f191191d94f,0x96b1901db1f01019,0x4f196196f94f1931,0x5792fac0f692f00a,0x2f892f50a60f472f,0x422f992f09a7e058,0xf7c6d212fa92f404,0x49901f4091091501,0x21d4041a4f5fd494,0x4f1948ac6d449049,0x5919593a4f19a92a,0x92f59b92f0192b19,0x590ca1f772f272fc,0x2f01961914a4f190,0xcb06060196191d9,0xec82fe92f03a1901,0x46e72e219fb1f2b,0x6de3e0cdd9cd250e,0x1b9710971712a177,0x10917171b955e75b,0xe539515157951515,0x54585d521215b2df,0x585d54972fc51f50,0xa454515a4f54ad0f,0x41f0b94cd04a0456,0x81f26f1f04a621f3,0x9707a4f6a4ff22fa,0x7409175e01739173,0x108a4f101717391,0x10101b7e1010b7e,0x4f9a4f101b7ec50f,0x1c7e0101c7e13aa,0x4ba4f54501010c7e,0xf1792f535d7e535,0x172f320f5d7e557,0xe515d7e545f92f05,0xe7e0302b9c095e80,0x6e7e60617b92f030,0xf0a2f06f4d420f1,0x45996b5e060e7e86,0x3d995990f7e99099,0xc1df7e9909949952,0xb0d9945d1a2f69d9,0xeb0ec1db0df7e59,0x139199508e99d0ec,0xb1f0d7095b13911a,0x8c9da4fca4f2088,0xf2bd8b9e382f20ee,0x966c08684550f602,0x3020d3020d039d80,0x1090d50d5303020d,0x140175e014dd04b,0x1e02fea4f015e1f,0x292f2905dd01fa4f,0x92f0bb1f3a2f2a2f,0x9ae1f0290b4f0a9f,0x290eb012f1b4f02,0x51a50525e052b4f5,0x5461f0515a2f4a2f,0xa2f15f61f3503b4f,0xf7a2f13137b4c16,0xf55d3a2f84d71d12,0x52f1031316a2f560,0x1740f092e76e71d9,0xf0397c0db1d0c30e,0xd8a2f390377e74b4,0x1f84de3d732f9925,0x1d70700c41da1d3a,0xf99c2eb2ea2eb1da,0x799799202723dd61,0x31339114d0103391,0x3b0f5ad51535ba51,0x7a2fbf1f515ba509,0x4f514c5b4f56a80f,0x21f09303b3d3506b,0xb3d30303599a2f3d,0x17185e35935a85e3,0x1f739c590e4e7b4f,0x150a2f112fbe1fe4,0x515151513518b4f5,0x5143d51020f5aa2f,0x3e515aa2f1522a2f,0x18e3202023291e12,0xd21a5218e29923d5,0x3e2518e22a1f9953,0x8e128e16108e2993,0xe5ed128e33d43d12,0x1608ee0e06]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x13 : List (List Nat) := decS stop_W 32 [0x324081a518932408,0x51fce32407ba5189,0x3a085159324c1d08,0x5932419085159324,0xa96651593206751,0x75189324c1d08132,0x134920751349201b,0x40751370d2407095,0x513401b0a751c932,0x2c3240751aa32407,0x90851893243a0851,0x13241907513c3241,0xd240751bb3240709,0x751324006d751371,0x404aca85132400de,0x751322b40ca85132,0x8a32408513240f4d,0x78cd513240880951,0x4aecd85132e1e40,0x751321de40751324,0x51322b021d]
set_option maxHeartbeats 0 in
theorem stop_I8x13 : LevelN true stop_T 8 stop_D8x13 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 788 [0xd2128362f2620282,0x4f28262820282170,0x1410101011a1019b,0x71010171ab4f1717,0x71901710717171b9,0x79d6019601961961,0x7089190619912f31,0xb00f5908930e969,0x70093a52f89de903,0xbed303593ba2fe90,0x89890f131f0ca2f0,0xd1f290e9cb4fbb4f,0xda2fb9d89ca2f307,0x97fdb12fea2ff1d3,0xddedd25e0f6ee6e2,0xd3293fa2ff62f89f,0xe05d4389304f1e94,0xdb4f0290ed0a6d38,0xfa90f331f07aeb4f,0xa8d1fd80f048e0b2,0x48e072d31b2f037,0x3032d3005d3632f,0xe33e10e48e7a0a1f,0xefcd84e64e4fdc2,0xc4f0c4f101fb4f1d,0xb2f1010101014091,0x31312b2f65e4dd12,0x13eed66e2032c4f1,0xe23db34110f2f1f3,0xe1e33a32023c6e97,0x32404db43432e1e0,0x2f204bb434303020,0x63c4f4691fed1f3b,0x4b2fb82f24c4f464,0xb91204a5b2f4891f,0xe1f0510b90b908c,0x1b9327cdfdb9e92f,0x3c0f290fb90b920,0x6c4f15c4f2842fb9,0x2f3191024204248d,0xf31e62f01193196b,0xb2fe81fba2f367b2,0xf7c4f1300f6fa2f8,0xf5a2ff5e9c4f8c4,0x4f0bc4f4ac4f36ec,0xd9e0ec4f64dc4fcc,0x1f69b2f841f06061,0x4f0d4ff5dfc4f131,0x42d4f606dd0f01d,0x610904d4f0643d4f,0x48d0f060409b21d0,0xf1d6d06ab2fa92f0,0x6e1926060634d0b1,0x92c11f5925921925,0x2022ed5924c20f21,0xfdc5e5532f31904,0xbb2f33ed9ad5ace3,0x49034930309bcb2f,0xb2f0349349034930,0x4f222fdb2f49fadc,0x8d4f7d4f6d4fa95d,0xf0f49432f88d9d4f,0xad4f49a42f08f0f4,0xab0f0b6ecd4fbd4f,0x4f049021d490421d,0xb1f8a2f231b2f0dd,0xe4ffd4fed4f060c,0xb2f301a2fe72f206,0x303fa311e4f3ba3e,0x12121262d3eb2f34,0x41391b41db339f4d,0xf5fb2f4ad5157951,0x5151c5d5091512c1,0x107e5fb2f1515151,0x10102e4f1010c2f0,0x10b22f1010c2f10,0x3a93e4f31c2f3101,0x31c2f34303994e4f,0xf549929984d232d4,0x4950906d505355e4,0x5695054549861f5,0x158949db2f78d505,0x1539124212121212,0x66e4f312c21251f2,0x379339a62f363393,0x3267397396383436,0x68d212b4e7e4f2a2,0x12121238d1218e4f,0x131319e4f3122a12,0x5d391be4f81ae4f4,0x14158e413941dbb]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x14 : List (List Nat) := decS stop_W 32 [0x39751322b4021d8,0x51324081d71322b4,0x4079d75f1e132407,0x885132402de75132,0x495a240851349240,0x9851895932408513,0x3240398517b32407,0x8518a32402a8518a,0x4016d755c1324039,0x5132404afcd85132,0x4a6985f932404a7,0x51eb324039851324,0xd132407513240bc7,0x5b8513201e407590,0x243a079751593240,0xa9971324190a9753,0x851329406532404,0x5c13240851349274,0x71a13240b1d7095,0x9240b1d8513243de,0x513492403985134]
set_option maxHeartbeats 0 in
theorem stop_I8x14 : LevelN true stop_T 8 stop_D8x14 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 718 [0xb5d103901310390,0x391411c439168e01,0x30302c2f0158e68e,0x2c2f04b030303030,0x282fede5ce1f030,0x91ce4f0f40f002f5,0xf466a0f479434610,0x30303c2f0641de4,0x3c2f01a03030303,0x92994ee299fe1f03,0xc2f06030304c2f09,0x515b951516060604,0x1215b5125ee4f151,0x1ad21216ae313fa2,0x31202317efe4f123,0x4f5c2fa71f31e52f,0xd22f0992f306060f,0x8e96d12ebed36c2f,0x71091091c9d6a6d3,0x2e771f801f60671,0xf2f4f1f4f5fd3409,0xf0409e71f63093f4,0x8ad5606009dbefa0,0xa2f5b0f565653565,0x9e1f6cf1f5658ad9,0x952e172a09e4e05,0x910912a10914098,0x2d7c2f0910910917,0xdd7fe882f1c92f71,0x17c2f109101069d8,0x1094020e36d1002d,0x1242a70f121272a2,0x20a2127212a12ca2,0x8c2f4cee2421401f,0xa414f4f4da479434,0x42d45134d58c2f49,0xe5f4f2a242415415,0xe1216f4f259d72b4,0x2a121212121212d1,0x5219c2f19c2f1272,0x96e0914093cd10dd,0x2f091bc2f509ac2f,0x9109109109109105,0x9ac2f10916a32f10,0x5242e210916114e0,0xf2542e2a72f12124,0x31791a4d267e1682,0x90fa82f1a4d18141,0xc2f102f14a0f7095,0x2f522fdc2f3a7e3c,0xf3a9549121f534ab,0x58f4f34950547f4,0x364340a7e039b34,0x141010101013393,0x4f15151a8c595d51,0xa2f595d5af4f059f,0xf752f5c01f3100fe,0x9319da0f50951072,0x7a0190519319361,0x81da1d207a190303,0x178e178e161b0dbc,0xbf4f161f0e52178e,0xff20f6df4fcf4f39,0x393cdf72f3a0fec2,0x71005f16ff4fef4f,0xf105f87d66e30d10,0xb2f57e30d1090e22,0x5205f525d9aeb2d3,0xe515495095350549,0xf505449101f5d9dc,0x1015294950549305,0x1405f181818181c8,0x9109109109101cb0,0x91505f1091c62f0,0x372fc2f091091091,0xf126b2320692f72,0xf57eb7d27fc2f217,0xbae2421510]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x15 : List (List Nat) := decS stop_W 32 [0x402a851349240998,0x34924032d8513492,0x26d7513240ecd751,0x1d132401b7513240,0x2e0751324089d71,0x522d3243a0751324,0x401c7095f9132408,0x518a3240a3d85132,0x44de0750dd132407,0xd6513245de075132,0x1324021d75132021,0x1dd075132405d075,0x75132409c751324,0x9240b0d8513246de,0x85159240ca75134,0x4072d7515932e1d4,0x6751324012e75132,0x1324022e70913240,0x274085132407de75,0x751328de407513db,0x513240fcd]
set_option maxHeartbeats 0 in
theorem stop_I8x15 : LevelN true stop_T 8 stop_D8x15 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 689 [0x133ad17e13100d2f,0xc6e90d10d2f10109,0x2f3f1ff52f90dd7d,0x1d2f045ddae83d4b,0x5f605f030901090,0x101d2f00901142f7,0x910f4f1f02d108d0,0xf1015b2f0b71ff4d,0x13091d92f01312d2,0x912d2f1091805f09,0x905f190910910910,0xb05fa05f19ea19ea,0x1010190197b191a1,0x5f06b06bc05f190,0x15ff05f0606e05fd,0x93df3da5dc2d2190,0x391b14d165e33910,0x890a9115f1901313,0x9e2d8919215f0290,0x2b315f190890c5d2,0x15fa9515f415f190,0xb01a59815f715f06,0xf61905925974d202,0xe915f60619619132,0x495490490498cd97,0xd99e1d60daad9ad3,0x5ec2f49d70f549e1,0x490de75d69e51f49,0x5f4904943d2f0e0f,0xf60d894905b15fa1,0x15f5a95d935d94d2,0xb6ed15f0d9a978dc,0xd2fd90d9e15f5495,0xedbb2f05050d9354,0xf5495332f122fd97,0x1fd903d2fd9507f0,0xe109c972a09490f7,0x10912a1091c90952,0x91f15f1098b1709,0xda46cf0f47943461,0x9a91931967c1f414,0x606019619a901961,0xc4e1cb119101191,0xcb0125f1010025f1,0x910140158e499e01,0x91191225f1911931,0x2f191c4e190325f1,0xe010b80f19119165,0x25f19319bb190168,0x591f0525f1961964,0xfff1f50182fdde5,0x9e919a9625f190e4,0x9019e90725f19591,0x825f190e92593eee,0x19291929925f19a9,0xf6c2f9b1f19019eb,0x1fdf0ff31f290412,0xa25f190290d42f22,0x2060601960196191,0xd20202423023a020,0x11f5c2f230202018,0x31963b3e19023208,0x171710307600d319,0x1b91da2f7171b25f,0x37ffe17171b97179,0xf3ca0f7c71f17171,0x93d5d3a9c25f35d2,0x5d435d2f34d25f39,0x5d4799e3d53dd5d0,0x5fa9f25fe25f194d,0x19135f0590e9003,0x987a0e90959a3de9,0xd51d57a37937937,0x7ed801d60d598d8d,0x141317916d2f1fad,0x8164d70916d2f18,0x32f1b4d391818181,0x2fade179b4d191f2,0x77e335fc8d235f08,0x35f133911c435f39,0x1a735f14635f1795,0xf8ca08ca835f8141,0x1083b81a1a35f935,2072]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x16 : List (List Nat) := decS stop_W 22 [0x3240398513240b97,0x75132409de75f91,0x40d40698513240d4,0x9851324a0d075132,0xf1d40751324a0d06,0x5132f1d406985132,0x400a85132c1d00a7,0x5159324068515932,0x321906751323a067,0x6d8517a32406851,0x494c1d075132404a,0x67518932400a8513,0x1893240681324039,0x4a16d8132402a675,5321280]
set_option maxHeartbeats 0 in
theorem stop_I8x16 : LevelN true stop_T 8 stop_D8x16 := levelStep_fast (nl := 1622) (nx := stop_X7) (decH stop_P8 611 [0xc945c905353505aa,0x9c35f5155bdb35f0,0xc904a2fc95aac90c,0xec9de1f991f05050,0xf302fc950c912c94,0x7d2f10211dc90150,0x1d892f35d802f63d,0x2fe35fd35f141519,0x180f12ddcad5107d,0x35f08101491dcc2f,0x388e36860868681f,0x3a934092f3d9742f,0xd9349145f3d9045f,0x497c60f451fd9303,0x540488e404d94047,0x8ee32f494d948d2f,0xe46e1ff82fd90948,0x49245fd9690969d3,0x4351fd989d3e4f4e,0x198919a9345f19d9,0x989ac1f0445f1929,0x2f29d60f8908e1f1,0x403049d2f40890bc,0xf32f2940ad2f252f,0xf29089690909d2f0,0x47e1f08909890545,0xf17913390551f890,0x4181782f8b0f4cc1,0xf8d2f09bd2f09141,0x10910914091c9ad2,0xb1f091091091bd2f,0x9851f109181c915,0xcd2f690690cd2f01,0x151a8c5190690690,0x2f5195195050be15,0xe93089697190517b,0x30319030630f290,0xb52fa9d893030303,0x938b2f89070a12f3,0xe1902906096d3032,0xd29800f05a9b2f2c,0x91ed027e82e9fd16,0xe29d487ad6df3e02,0x48d1d31d27a0ad56,0xff21f0848a0dac2,0x2ae806d1f2908969,0x90b2faf1f0890890,0xfacdffd645fb91f8,0x90a31f89dd2f0745,0x9e89090e29845f8,0x2ad16ad212a27920,0x67d0122a12121212,0x2ed2f01306b2f30,0x420945f2026d82f2,0x2ed2f8be7be2612,0x2020276d0dc2f202,0x406ac45fb45fa45f,0xf050dd2f51ccd510,0x34535456aad1ff80,0x42d73d581f50572d,0xd56a970fb72fd51f,0x51ed058dfdd50eb7,0x1e2ddebdd2e95e50,0xf4010822f1090800,0x4038e0980dc10c42,0xa50f1b1f404a5e0,0x60404040489971f4,0x42f6fea02f080290,0x9b5e0ed08d0808a3,0x28293ee2e43e20e2,0x21212fbd12a3e72a,0x12722a1212121]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := ((((stop_D8x0 ++ stop_D8x1) ++ (stop_D8x2 ++ stop_D8x3)) ++ ((stop_D8x4 ++ stop_D8x5) ++ (stop_D8x6 ++ stop_D8x7))) ++ (((stop_D8x8 ++ stop_D8x9) ++ (stop_D8x10 ++ stop_D8x11)) ++ ((stop_D8x12 ++ stop_D8x13) ++ (stop_D8x14 ++ (stop_D8x15 ++ stop_D8x16)))))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I8x0 stop_I8x1) (LevelN_append stop_I8x2 stop_I8x3)) (LevelN_append (LevelN_append stop_I8x4 stop_I8x5) (LevelN_append stop_I8x6 stop_I8x7))) (LevelN_append (LevelN_append (LevelN_append stop_I8x8 stop_I8x9) (LevelN_append stop_I8x10 stop_I8x11)) (LevelN_append (LevelN_append stop_I8x12 stop_I8x13) (LevelN_append stop_I8x14 (LevelN_append stop_I8x15 stop_I8x16)))))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 534 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[10,0,1,6,7,19,29,31,27,20,34,28,1403,1230,87,89],[100,1298,92,1187,1373,91,954,1252,1346,84,991,1223,1250,111,95,1322],[1166,1093,1367,102,1368,973,1301,30,98,1418,1422,1399,1300,109,1244,1120],[1245,1124,1193,1134,926,951,1405,1204,96,927,90,1207,1117,950,1358,1210],[1121,1404,930,1411,1212,1408,101,107,1278,1119,1407,897,1205,1248,110,99],[1335,1334,94,1338,1401,88,1380,1381,1383,1374,1384,1402,1323,1133,1077,1000],[1049,1227,1331,1053,1339,1170,1181,1372,1012,1013,1014,1195,1386,1196,988,1072],[1197,1057,1385,1136,1060,986,1279,678,1351,1020,937,1023,1310,1024,1087,1311],[901,1249,1312,1054,1016,1238,1375,997,1294,1263,1109,923,1042,989,994,1376],[1034,1292,998,913,1002,1035,1295,1219,1038,1427,1355,1239,1357,967,968,1410],[1264,958,959,1265,362,1377,995,1003,1039,1297,1369,955,1378,1293,999,1296],[1220,1429,1356,1240,1096,1079,1043,1110,371,1379,996,1040,956,1371,1076,1022],[964,1164,1305,1165,1078,1306,902,921,922,969,1032,1242,1028,898,1273,899],[1031,1274,1107,1041,1006,1326,1144,1146,1091,1092,1009,1046,1047,1135,1162,1090],[1007,1147,1179,1094,1010,1150,1103,977,1051,1052,1137,1163,1183,1152,1320,1275],[1105,1106,1246,1270,979,947,981,1360,1154,906,1425,983,1111,907,974,908],[975,909,1243,1130,1131,1132,1081,1082,1118,1101,1083,1008,917,1015,1116,1419],[1287,1176,1225,1233,1194,1426,754,1420,1319,1211,1421,1231,1232,1237,1138,1139],[1267,1099,1428,900,1316,1317,1318,1208,1209,1304,1353,1269,1321,1226,1168,1272],[1329,1228,1229,1085,1086,1125,1011,1171,1200,1313,1314,1129,1258,1259,1261,905],[1140,1253,1260,1262,731,1336,1337,342,11,903,1361,356,1071,1182,1213,918],[1004,1387,948,1332,1214,789,965,1169,1247,1149,915,1235,1289,1100,1026,1276],[1185,1340,1062,1005,1199,1156,1282,1188,1189,1290,1157,990,1283,1362,1075,1055],[1241,970,1159,1285,1268,935,1080,1365,992,1192,1161,1160,1286,1224,1203,972],[1406,1153,1073,1215,1063,920,1251,1257,952,675,1280,1288,1025,1127,1061,1198],[1108,925,1388,904,1177,984,1382,1302,1145,1307,1021,963,1256,1308,945,1036],[1236,1354,946,987,1303,1309,966,1333,1088,1184,1089,393,1277,1141,971,1370],[1363,1056,1348,929,1221,1143,1352,943,1027,1069,1324,1398,910,682,1281,1128],[1017,1389,928,1266,1291,1325,1271,1206,1044,1033,911,1045,1112,1114,916,1050],[976,1037,919,980,1104,1423,1172,978,1126,949,813,1400,1218,1366,1167,1234],[1327,1070,1058,985,912,1315,1142,993,936,1123,914,1084,1148,1178,1328,1001],[939,924,1115,1029,940,1330,1180,1151,1030,941,1284,1364,1175,1396,982,1097],[1018,962,1019,1068,1394,1347,1254,1255,1409,1299,1222,1155,1066,957,351,1395],[1349,960,931,961,932,1158,1067,365,1397,1350,933,934,1122,1113,1102,1098],[938,944,1048,1059,1341,1390,1064,1095,1342,1343,1424,1391,1186,1430,1065,1359],[942,1217,1174,1216,1173,1345,1393,1344,1392,1074,953,1413,1412,1415,1414,1202],[1201,1417,1416,1191,1190]]
def stop_D9 : List (List Nat) := decS stop_W 32 [0xd132407095132407,0xb1d751324087522,0x9751324039751324,0x5132402a75132409,0x32740751324032d7,0x401b7518a3240751,0xa975132407975132,0x75f9132407513240,0x5c13240751349240,0x40c8d75132400a75,0x2407513240675132,0x751324c1d0751593,0x13241907513243a0,0x1324075189324075,0x2407ba51324071a5,0x7513240ca7d8d513,0x132404a7513240d9,0x24069751322b4075,1299]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 534) (nx := stop_X8) (decH stop_P9 1460 [0x1d31341d131d314b,0x81d31371d1661d15,0x649594939a1d91d1,0xdf1de1dd1dc1db1d,0xb40e30e22d112d02,0x42d32d660e50e6b5,0xd80e70e67b1652d1,0x8b10a0e90e72d162,0x2d32c0e396910b0e,0xb2d3a2d07992d08,0xe0d2dc2d2e0ed0e,0xb2e2d221e11e01ef,0x561e51eab41e31e9,0xe81ecb71e20bb289,0x2d2e2db1ea1edb91,0xd33d223d13d503df,0x289563d53dc1d43,0x3da3d93d583d73d2,0x6bc1e1eb299c3d2b,0xdbe1e202fba92d1e,0x1cb91f1e20200c20,0xd2121e3d21d3d299,0xd14d04db91a921f3,0x2c4c9244d34d1224,0xd932e22e3c12e02e,0x74c452e42e741ce9,0x482e72e04062e5c4,0xd74d64d54dc9fbf9,0xdd2db4da4d94d784,0xdf4d22de4d4d4dc4,0xd35d25d83d15d705,0xd04de9d9f9455d45,0x485d75d65d724d14,0xb7c6c0b5d0a5d95d,0x5dc5d2b5dac9c8cb,0x3d06df5d42de5d0d,0xc10a075d26d216d9,0x2eb2e0ca2e8b92eb,0x3ef2e0e2ed2eccc,0xd10a01dc2a1a0ac1,0xd166d01056d46d36,0xda6dc3d96d086d76,0x1ad6d10a5d1c6db6,0x23e13e0f6de6d02a,0x6ddc63e53e43e33e,0x27d72d4017d07d2f,0xfc2ece6d04237d40,0xd00da3e93e83e73e,0x7d87d77d67d57d47,0xe20c7db7dd1da7d9,0x3e10d24a3a20bbb3,0xd020f3ee3e0cd3ec,0x8df7d25de7d3a2d7,0x8d28d204ea6d18d0,0xd34e20d24e14e253,0x1d68d58d48d44e30,0x98d20289588d78db,0x4e8c2054e289515d,0xd4c94e84e40d74e6,0x7a250d6a35a96da8,0xd20aba4e20260d,0xd4ec4e70db4e2020,0x5e15e05e6bf4ee4e,0xdb8d6a37a25a35e2,0xd32f8de8d32d8dc8,0xd39d84d29d219d09,0xe00d307946d59d49,0xe075e65e80d55e45,0x90d9a8a07c395e85,0xec5e8bb5ea5ea0d3,0x89d3079d369d79d5,0xd81d3a9d99d09a8a,0xd97d33d58d0c9db9,0xadd4df3df9de9dd9,0xb4915966d2ad1ad0,0xf5e13c3e5e170d34,0xd3aa1b0d306e1aa3,0x9c0dba16e10301a0,0xba13131313131315,0x88daa5ad4ad3ad49,0x48ad7ad6adc7d63d,0x6e414106d9adaa41,0xd46e36e0badaad22,0x6eead9addad32dca,0x5dfad286e76e66e5,0xbd0bd50da6e96e06,0xa6a5a6a3daca2bd1,0x1d6bd5bd4bd3bd3e,0xdeadafaca8bd7bd3,0xbdabd9bd47df2d28,0xd364dd3ddbdcbdb,0x3e6ed6eeac6eb6e2,0x5b17e07e80d3f6e0,0xc5daadea3c37e27e,0xd36d1cd0cdfbdebd,0x57e02cd9bd247e07,0xd6ad4cde1d3cd67e,0xe05035d5cd204ad7,0x60d0b1fa97e87e77,0xeb7ea7e8150ddaca,0xd15e7e830d1d7ec7,0xc118e08e010f7ed0,0xa0b1fa38ee0d28e2,0x86cdd8dc8db8ddac,0x8d87cd41d79d82d1,0x9cd8cd2cd57d03d3,0xd1d5dbad874d1acd,0x90d0dcd017dccdbc,0xdcd78e68e58e48e0,0xc4d120199d025bd1,0xe88eeb1c0d1b1690,0xc8e09b8ea8ee0d98,0xe8ebc109f0d1d8e,0x1694b39109ef8e01,0xdecd19d7cd8bd7bd,0x9db2d1dd1090ddfc,0xad4ad3ad391bc9db,0xd4cdb7d53d78d095,0xdf4d5dd14dd3dd2d,0xdd6dd1f5ddad0905,0x27d86dadd9dd8dd7,0xcdd2b56cd3bdd19e,0x5fcdecd51dddd303,0xeab20d339e29e13d,0xdfddedd067d59e49,0x9e69e2b594de3d0e,0x9e7b99e89e7c3037,0xd56d01edb0db9ea,0x9e2025a7a2fa0b16,0x1dd9e2020fc209bc,0x1bd0bdf9eebe9e10,0xd2121bdd7a20b2bd,0x3ed2ed1254d12169,0xd1ae0aefc10190d2,0x15ae4ae03ae2aed0,0x6ae11d1799a8a06c,0xd0cddf8d4bd7aebc,0x8d01dd71d19a8a92,0x4d15ed4ed87d23d4,0x1b1c0d07ed6ed10b,0xae2c9ae8ae01d169,0x21d1daecae19baea,0xefae010eae11d119,0xdd09d6bd159ba10b,0xa1d91da9da2d119d,0xda7d43d68d19ba1b,0x4d4aed149ed8ed3c,0xed4bed1e5dcad19e,0xcd3eddc476d1dedc,0xd4eed1ed059dccd0,0xd4be3be2be1be11,0xd62dded42ad07eda,0x10d4b3da8d0add9d,0x8d5c8be7be6be5be,0x9be044d0fd4fed01,0xa2a1a41fd09c4abe,0xddbd11c2a1a2fd00,0xedf9dc2d1290ed29,0x9cbee0d5bbbe5dda,0x3fd5cde7d73d98d2,0x9b917fd6fd5fd4fd,0x6dfad29e9c9d9e9d,0x940d15dbe298fd12,0xfd1ce0cefbeebe2,0xcecc103ce2ce37d1,0x9debd15ceb999104,0xce6ddbed10ad0153,0xfd0f7d57cef0d7b6,0xd9ce8ce85d1afd9,0xfd3b3b5bceacedb4,0xece0ac1dcecce011,0x120de0fce1021cd1,0xa2fd2de1de095d,0x30d4de3de9b15bfd,0x7de06c12b56de5de,0xadef0d9de21d18de,0xd012b5e8d3bd1bfd,0xfd077d50dd61d189,0xfd01eed5a4d1dfdc,0xdedde0eccdebde0e,0xed08cdabdffdefde,0xffd00e7ad2ddf1d8,0x2d0dfde4a045d3fd,0xee202ee80d1ee0ee,0xe25c4eeec3a208c3,0xbbd24a7eecc6ee5e,0xdd9d4edcfdedd9cd,0xa20208ad3dd02d9e,0xdead55d4fd200e03,0xfbb6dfed10e9fd16,0xbeeaee9ee8ee01d2,0xd70dfeeeeedeecee,0x9d5eddfdfddacdcb,0x20299a924dd12d4e,0xfe202010d20cb0fe,0x7fd6fd5fd2c9f941,0xec6d24afd2f94a9,0xfeb0d3fe2fe21d42,0xfe4c7fe6fecb5fe4,0xfeafe09c43b59fe8,0x49dbcdfbd2ed20eb,0xd52dced41ad06ed5,0x10e008da3d58dd7d,0xd6d043b534d8fd4]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 32 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[26,917,911,913,907,19,916,924,918,898,914,908,919,897,915,909],[906,899,905,912,925,926,927,921,900,901,910,902,922,928,920,923],[903,904]]
def stop_D10 : List (List Nat) := decS stop_W 1 [85140486]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 32) (nx := stop_X9) (decH stop_P10 34 [0x9291909876543210,0x9a99989796959493,0xa2a1a0af9e9d9c9b,0x8a7a6a5a4a3]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 18446456732670702114
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [5, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [9, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 18) (p2 := 22) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130318__k13
theorem PEqualNP.Outside.V_meta_130318__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446456732670702114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446456732670702114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130318__k13.upper, PEqualNP.Outside.V_meta_130318__k13.lower⟩
