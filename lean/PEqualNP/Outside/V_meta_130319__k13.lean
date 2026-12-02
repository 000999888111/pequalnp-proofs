import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130319__k13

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

def s1_T : Nat := 0x7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64]
def s1_QM : List Nat := [1,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c0,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a,0x5050505050505050,0x3030303030303030,0xc0c0c0c0c0c0c0c,0x2222222222222222,0x4444444444444444,0xcececececececece],[0x8a8a8a8a8a8a8a8a,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xb0b0b0b0b0b0b0b0,0xa2a2a2a2a2a2a2a2,0xf4f4f4f4f4f4f4f4,0xdcdcdcdcdcdcdcdc,0xc4c4c4c4c4c4c4c4,0xbabababababababa]]
def s1_P2 : List (List Nat) := []
def s1_D2 : List (List Nat) := decS s1_W 15 [0x3891032179326903,0x321b9320a939910,0x910321d9341331c9,0x320a0356032f903e,0x2873211a]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 0) (nx := []) (decH s1_P2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 15 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[11,14,7,0,12,10,4,13,1,5,8,2,3,9,6]]
def s1_D3 : List (List Nat) := decS s1_W 12 [0x1019421009421034,0x2104210294421042,0x1074210394216045,0x594210494281042,33]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 15) (nx := s1_X2) (decH s1_P3 17 [0x9111909008765432,93623186]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
def s1_X3 := toC16 s1_D3
set_option maxHeartbeats 0 in
theorem s1_N3 : 12 = s1_D3.length := by decide +kernel
def s1_P4 : List (List Nat) := [[8,9,10,11,0,3,1,2,6,5,7,4]]
def s1_D4 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_I4 : LevelN true s1_T 4 s1_D4 := levelStep_fast (nl := 12) (nx := s1_X3) (decH s1_P4 12 [0x291909876543210]) s1_cfg s1_I3 s1_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_I4 (by decide +kernel)
def s2_T : Nat := 0x3ffe3ffe3ffe3ffe
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s2_y0 : SliceProp true s2_R s2_T (0x5555555555555555,5,[1,2,3],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_y0,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]
def s2_QM : List Nat := [1,16384,32768]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 13 3 8 0x1249249249 0x7fffffffff s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s2_P5 : List (List Nat) := [[0]]
def s2_D5 : List (List Nat) := decS s2_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s2_I5 : LevelN true s2_T 5 s2_D5 := levelStep_fast (nl := 0) (nx := []) (decH s2_P5 1 [0]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_I5 (by decide +kernel)
def s3_T : Nat := 0xbffebffebffebffe
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s3_y0 : SliceProp true s3_R s3_T (0x5555555555555555,5,[1,2,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_y0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,15],[0,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,32768]
def s3_QM : List Nat := [1,16384]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 3 14 2 4 89478485 0xfffffff s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s3_P5 : List (List Nat) := [[0]]
def s3_D5 : List (List Nat) := decS s3_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s3_I5 : LevelN true s3_T 5 s3_D5 := levelStep_fast (nl := 0) (nx := []) (decH s3_P5 1 [0]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_I5 (by decide +kernel)
def s4_T : Nat := 0x8ffffffa8ffffffa
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,29,31),(2,0,4),(3,0,8),(4,0,16)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0x4444444444444444,5,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s4_y0 : SliceProp true s4_R s4_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_y1 : SliceProp true s4_R s4_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_y2 : SliceProp true s4_R s4_T (0x4444444444444444,5,[2,3,4],false) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_y0,s4_y1,s4_y2,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(2,1,2),(1,4,3)]),(1,[(3,1,3),(1,4,2)]),(1,[(3,2,3),(1,4,1)]),(1,[(2,1,3),(1,4,2)]),(1,[(3,2,3),(3,4,1)]),(1,[(3,1,2),(3,4,3)]),(1,[(0,1,3),(1,1,3)]),(1,[(2,1,2),(3,4,3)]),(1,[(2,1,3),(3,4,2)]),(1,[(0,2,3),(1,2,3)]),(1,[(3,1,3),(3,4,2)]),(0,[(1,2,3)]),(0,[(3,2,3),(3,4,1)]),(0,[(3,2,3),(1,4,1)]),(0,[(1,1,3)]),(0,[(0,2,3)]),(0,[(0,2,3),(1,2,3)]),(0,[(0,1,3),(1,1,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(0,[(3,2,3),(1,4,0)]),(1,[(3,2,3),(1,4,0)]),(2,[(3,1,2),(3,3,0)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(2,[(3,1,2)]),(0,[(3,2,3)]),(2,[(3,1,2),(1,3,0)]),(2,[(0,0,2),(1,0,2)]),(2,[(0,1,2)]),(2,[(1,0,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[3,2],[2,3],[2],[2,3,2],[3]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,31],[0,2,28,29,30])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x80000000]
def s4_QM : List Nat := [1,4,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 34 34 31 27 5 32 0x421084210842108421084210842108421 0x7fffffffffffffffffffffffffffffffff s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xfffff0f0fffff0f0,0xff000000ff0000,0xff000000ff000000,0xf0fff0f0f0fff0f0,0xaaffaaaaaaffaaaa,0xf0f00000f0f00000,0xff000000ff00,0xf0f00000f0f0,0xf000f0f0f000f0f0,0xff000f00ff000f00,0xf0000000f0000000],[0xffffff00ffffff00,0xfffffff0fffffff0,0xf0f000f0f0f000f0,0xf000f000f000f000,0xff00f000ff00f0,0xf0f0f000f0f0f0,0xaaffaafaaaffaafa,0xf0ff0f00f0ff0f0,0xf0000000f0000,0xf0000000f000000,0xf000f000f000f00,0xff00f000ff00f000,0xfff0f0f0fff0f0f0,0xfff00f00fff00f0,0xaaafaaaaaaafaaaa,0xffff0f00ffff0f00],[0xaaaaffaaaaaaffaa,0xf0f0fff0f0f0fff0,0xafaaafaaafaaafaa,0xafaaaaaaafaaaaaa,0xaafafafaaafafafa,0xf0ff0000f0ff0000,0xffff0000ffff00,0xf0ff00f0f0ff00f0,0xff0ffff0ff0ffff0,0xafaffafaafaffafa,0xf0000f00f0000f00]]
def s4_P3 : List (List Nat) := []
def s4_D3 : List (List Nat) := decS s4_W 9 [0x90145980142ea014,0x96901421900b4fa1,0x942190d9451b0148,0x299009459300]
set_option maxHeartbeats 0 in
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep_fast (nl := 0) (nx := []) (decH s4_P3 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_X3 := toC16 s4_D3
set_option maxHeartbeats 0 in
theorem s4_N3 : 9 = s4_D3.length := by decide +kernel
def s4_P4 : List (List Nat) := [[34,40,41,35,42,38,61,37,36,39]]
def s4_D4 : List (List Nat) := decS s4_W 28 [0x542014a589219015,0x7a56a7301542305a,0x309a5478a0154730,0x55930154230aa547,0x5793690155299015,0xba54230d95428009,0x1b9528ca0154230,0x301da55930165219,0x79301c9529901652,0x521901e952801295,0x9528013954249009,0x95230093955a9012,0x230092955201e]
set_option maxHeartbeats 0 in
theorem s4_I4 : LevelN true s4_T 4 s4_D4 := levelStep_fast (nl := 9) (nx := s4_X3) (decH s4_P4 16 [0x923870604320115,4]) s4_cfg s4_I3 s4_N3 rfl (by decide +kernel)
def s4_X4 := toC16 s4_D4
set_option maxHeartbeats 0 in
theorem s4_N4 : 28 = s4_D4.length := by decide +kernel
def s4_P5 : List (List Nat) := [[5,16,1,0,15,23,24,25,31,2,20,128,57,3,7,34],[49,12,179,54,8,11,58,78,174,59,178,61,51,56,70,45],[137,55,60,72,44,36,4,9,42,38,39,48,41,13,40,37],[170,43,6,183,35,96,19,147,50,52,93,30,46,47,10,53],[118,104,192]]
def s4_D5 : List (List Nat) := decS s4_W 25 [0x6423690165219015,0x65230139642301f9,0xa64280154730129,0x296473011a642301,0x164234901652301,0x30164230095542a9,0x16679273016422a,0x6296230163964249,0x8016642830162301,0x301c9642301b9642,0x4230164230096642,0x24901543a2301689,4]
set_option maxHeartbeats 0 in
theorem s4_I5 : LevelN true s4_T 5 s4_D5 := levelStep_fast (nl := 28) (nx := s4_X4) (decH s4_P5 139 [0x8a7a298198198198,0xaba29aa09279699a,0x891b0bfaeada023c,0xa999392b01010101,0x7b6bc95bb94b233b,0x9ab9b59459d9498b,0x5656565f9d9bb29e,0x89db0922a1a0acb6,0x90afbeb5a0474a3a,0x91c0101a92a0c3a3,0x933c995912c6ab93,0x6c5cc9234c794904,0xc69f9091a4a6a563,0xae98c74747470927,2501]) s4_cfg s4_I4 s4_N4 rfl (by decide +kernel)
def s4_X5 := toC16 s4_D5
set_option maxHeartbeats 0 in
theorem s4_N5 : 25 = s4_D5.length := by decide +kernel
def s4_P6 : List (List Nat) := [[28,18,33,32,29,163,17,62,37,137,144,38,55,45,115,52],[51,39,36,48,43,58,14,167,74,91,49,50,175,44,142,122],[97,34,27,42,46,56,161,53,26,35,57,54,40,94,41,166],[21,22,47,172,109]]
def s4_D6 : List (List Nat) := decS s4_W 3 [0x1654230164230166,272176]
set_option maxHeartbeats 0 in
theorem s4_I6 : LevelN true s4_T 6 s4_D6 := levelStep_fast (nl := 25) (nx := s4_X5) (decH s4_P6 83 [0x9989796959449390,0x404015d97c9b9a9,0x3a2a751a0af9e904,0xa6a5a4a262626262,0xbaaa19099a0988a7,0x31313138faeadaca,0x195b4b3b2b1b0b31,0x9bbab9b8b57b296b,82]) s4_cfg s4_I5 s4_N5 rfl (by decide +kernel)
def s4_X6 := toC16 s4_D6
set_option maxHeartbeats 0 in
theorem s4_N6 : 3 = s4_D6.length := by decide +kernel
def s4_P7 : List (List Nat) := [[0,1,39,50,46,37,45,35,40,43,36,44,49,34]]
def s4_D7 : List (List Nat) := decS s4_W 1 [4337685]
set_option maxHeartbeats 0 in
theorem s4_I7 : LevelN true s4_T 7 s4_D7 := levelStep_fast (nl := 3) (nx := s4_X6) (decH s4_P7 19 [0x987654320101010,0x49392919]) s4_cfg s4_I6 s4_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_I7 (by decide +kernel)
def s5_T : Nat := 0x2afc2afc2afc2afc
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s5_y0 : SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_y0,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64,128,512,2048,8192]
def s5_QM : List Nat := [1,2,256,1024,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s5_P5 : List (List Nat) := [[0]]
def s5_D5 : List (List Nat) := decS s5_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s5_I5 : LevelN true s5_T 5 s5_D5 := levelStep_fast (nl := 0) (nx := []) (decH s5_P5 1 [0]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_I5 (by decide +kernel)
def s6_T : Nat := 0xacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P2 : List (List Nat) := []
def s6_D2 : List (List Nat) := decS s6_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := levelStep_fast (nl := 0) (nx := []) (decH s6_P2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_I2 (by decide +kernel)
def s7_T : Nat := 0xaaacaaacaaacaaac
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s7_y0 : SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_y0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s7_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P3 : List (List Nat) := [[0]]
def s7_D3 : List (List Nat) := decS s7_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P3 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_I3 (by decide +kernel)
def s8_T : Nat := 0x8fa08fa08fa08fa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,2048]
def s8_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P3 : List (List Nat) := []
def s8_D3 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_I3 : LevelN true s8_T 3 s8_D3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_I3 (by decide +kernel)
def s9_T : Nat := 0x2e2e2e2e2e2e2e2e
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32]
def s9_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s9_P2 : List (List Nat) := []
def s9_D2 : List (List Nat) := decS s9_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s9_I2 : LevelN true s9_T 2 s9_D2 := levelStep_fast (nl := 0) (nx := []) (decH s9_P2 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_I2 (by decide +kernel)
def s10_T : Nat := 0x8aaabbb88aaabbb8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xff00ff00ff00ff,4,[0,2,1,4],false),(0xf0f00000f0f,3,[0,3,1],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true),(0xff000000ff,3,[0,2,1],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true),(0xf000f000f000f000,3,[4,1,0],true)]
set_option maxHeartbeats 0 in
theorem s10_y0 : SliceProp true s10_R s10_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y1 : SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y2 : SliceProp true s10_R s10_T (0xff00ff00ff00ff,4,[0,2,1,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y3 : SliceProp true s10_R s10_T (0xf0f00000f0f,3,[0,3,1],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y4 : SliceProp true s10_R s10_T (0xff00ff00ff00ff00,4,[4,2,1,0],true) := mkSlice (w := 8) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y5 : SliceProp true s10_R s10_T (0xff000000ff,3,[0,2,1],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y6 : SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y7 : SliceProp true s10_R s10_T (0xf000f000f000f000,3,[4,1,0],true) := mkSlice (w := 12) s10_B s9_B s9_L (by decide +kernel)
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_y0,s10_y1,s10_y2,s10_y3,s10_y4,s10_y5,s10_y6,s10_y7,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[]),(4,[]),(2,[]),(7,[]),(1,[]),(6,[]),(0,[(3,1,3)]),(0,[(3,2,3)]),(0,[(0,2,3)]),(0,[(2,1,3),(3,4,2)]),(1,[(3,1,3)]),(0,[(3,2,3),(3,4,1)]),(0,[(3,1,3),(1,4,2)]),(0,[(3,1,3),(3,4,2)]),(1,[(0,2,3)]),(0,[(1,2,3)]),(1,[(2,2,3)]),(0,[]),(0,[(2,2,3)]),(0,[(2,2,3),(1,4,1)]),(0,[(3,2,3),(1,4,1)]),(0,[(2,2,3),(3,4,1)]),(1,[(3,2,3)]),(1,[(3,1,2)]),(1,[(0,1,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[(1,1,2),(0,1,2)]),(0,[(1,1,2),(0,1,2)]),(1,[(1,1,2)]),(0,[(1,1,2)]),(1,[(2,1,2)]),(0,[(2,1,3),(1,4,2)]),(0,[(3,1,2)]),(1,[(0,1,3)]),(0,[(0,1,3)]),(1,[(1,1,3)]),(0,[(1,1,3)]),(1,[(2,1,3)]),(0,[(2,1,3)]),(1,[(2,1,3),(1,4,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,7,8,9,11,12,13,15,17,19,21,23,25,27,31],[0,1,2,6,10,14,16,18,20,22,24,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,128,256,512,2048,4096,8192,32768,131072,524288,2097152,8388608,33554432,0x8000000,0x80000000]
def s10_QM : List Nat := [1,2,4,64,1024,16384,65536,262144,1048576,4194304,16777216,67108864,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 42 42 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0,0xf000f000f000f000,0xff000000ff0000,0xf000f000f000f00,0xf0f00000f0f0,0xf0f00000f0f0000,0xfffff0f0fffff0f0,0xff000000ff000000,0xf000f000f000f0,0xf0f00000f0f00000,0xffffff00ffffff00],[0xff000000ff00,0xf000ff00f000ff00,0xfff00000fff0,0xff00fff0ff00fff0,0xf000f0f0f000f0f0,0xccffccccccffcccc,0xcfcfcccccfcfcccc,0xff000f00ff000f00,0xff0fff00ff0fff00,0xf0f0fff0f0f0fff0,0xf0f000f0f0f000f0,0xf0fff0f0f0fff0f0]]
def s10_P5 : List (List Nat) := [[0,4,1,2,6,3,14,41,33,12,8,7,28,29,10,13],[20,22,21]]
def s10_D5 : List (List Nat) := decS s10_W 12 [0x5143209961389205,0x90514b92051a9320,0x56205143d905143c,0x51f932051e932051,0x205141a205140a20,5162]
set_option maxHeartbeats 0 in
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := levelStep_fast (nl := 0) (nx := []) (decH s10_P5 58 [0x103087020160151,0x101019210100921,0x5903049390102921,0x489217912692304,39203]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_X5 := toC16 s10_D5
set_option maxHeartbeats 0 in
theorem s10_N5 : 12 = s10_D5.length := by decide +kernel
def s10_P6 : List (List Nat) := [[0,1,4,2,3,8,24,34,39,40,7,32,27,48,17,19],[23,46,53,45,44,49,11,47,50,42,37,38,15,9,30,31],[43,35,36,16,25,26,51,52]]
def s10_D6 : List (List Nat) := decS s10_W 12 [0x9614320861432076,0x614320196143200,0x9614393206291432,0x2061543206143204,0x2066914320614359,0x143207961436]
set_option maxHeartbeats 0 in
theorem s10_I6 : LevelN true s10_T 6 s10_D6 := levelStep_fast (nl := 12) (nx := s10_X5) (decH s10_P6 134 [0x521a999218951791,0x801017613171612,0x100980c910b93009,0x200af920e9190d90,0x130102a1a021920,0x3039029040404a3a,0x49306a5a03039290,0x10109a08a07a3031,0xca0ba121aa21212,0xda21691591049404,0x10169591ea01]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_X6 := toC16 s10_D6
set_option maxHeartbeats 0 in
theorem s10_N6 : 12 = s10_D6.length := by decide +kernel
def s10_P7 : List (List Nat) := [[5,18,52,49,48,43,50,46,44,45,47,51,53,42]]
def s10_D7 : List (List Nat) := decS s10_W 1 [1323525]
set_option maxHeartbeats 0 in
theorem s10_I7 : LevelN true s10_T 7 s10_D7 := levelStep_fast (nl := 12) (nx := s10_X6) (decH s10_P7 14 [0x9291909876543210,1171]) s10_cfg s10_I6 s10_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_I7 (by decide +kernel)
def s11_T : Nat := 0x88fa88fa88fa88fa
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s11_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P3 : List (List Nat) := []
def s11_D3 : List (List Nat) := decS s11_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s11_I3 : LevelN true s11_T 3 s11_D3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P3 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_I3 (by decide +kernel)
def s12_T : Nat := 0xaaabbb80aaabbb8
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x3333333333333333,6,[0,2,3,4],false),(0xf0f00000f0f,3,[0,3,1],false),(0xff000000ff,3,[0,2,1],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y1 : SliceProp true s12_R s12_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y2 : SliceProp true s12_R s12_T (0xf0f00000f0f,3,[0,3,1],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y3 : SliceProp true s12_R s12_T (0xff000000ff,3,[0,2,1],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y4 : SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[4,2,1,0],true) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y5 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true) := mkSlice (w := 4) s12_B s11_B s11_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,s12_y1,s12_y2,s12_y3,s12_y4,s12_y5,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(4,[]),(1,[]),(0,[]),(0,[(1,0,3)]),(1,[(3,1,3)]),(5,[]),(1,[(2,2,3)]),(1,[(2,1,3)]),(1,[(3,2,3)]),(1,[(1,1,3)]),(0,[(2,1,2)]),(0,[(1,1,3)]),(1,[(0,1,3)]),(0,[(0,1,3)]),(1,[(3,1,2)]),(0,[(3,1,2)]),(1,[(2,1,2)]),(0,[(3,2,3)]),(0,[(2,1,3)]),(0,[(2,1,3),(1,4,2)]),(1,[(2,1,3),(3,4,2)]),(0,[(3,1,3)]),(1,[(3,1,3),(3,4,2)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(0,[(2,2,3)]),(0,[(2,2,3),(1,4,1)]),(1,[(2,2,3),(3,4,1)]),(0,[(1,0,3),(2,2,3)]),(1,[(0,0,3)]),(0,[(1,0,3),(0,1,3)]),(0,[(0,1,3),(1,0,1),(1,5,3)]),(0,[(1,0,3),(2,1,3)]),(0,[(1,0,3),(2,1,3),(3,5,2)]),(0,[(1,0,1),(1,4,3)]),(0,[(1,0,3),(2,4,1),(1,2,5)]),(0,[(1,0,3),(2,4,1)]),(0,[(1,0,3),(0,2,3)]),(0,[(0,2,3),(1,0,2),(1,5,3)]),(1,[(1,1,2)]),(0,[(1,0,3),(2,2,3),(3,5,1)]),(0,[(1,0,2),(1,4,3)]),(0,[(1,0,3),(2,4,2),(1,1,5)]),(0,[(1,0,3),(2,4,2)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(0,[(1,1,2),(0,1,2)]),(1,[(0,1,2),(1,1,2)]),(0,[(1,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,7,8,9,11,12,13,15,17,19,21,23,25,27],[0,1,2,6,10,14,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,256,512,2048,4096,8192,32768,131072,524288,2097152,8388608,33554432,0x8000000]
def s12_QM : List Nat := [1,2,4,64,1024,16384,65536,262144,1048576,4194304,16777216,67108864,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 51 51 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffccccffffcccc,0xcccccccccccccccc,0xaaaa8888aaaa8888,0xf0f00000f0f0,0xff000000ff000000,0xff000000ff00,0xf0f00000f0f00000,0xfff0fff0fff0fff0,0xff000f00ff000f00,0xf0f000f0f0f000f0,0xf000f000f000f000,0xfff00000fff0],[0xffffffccffffffcc,0xfffffcfcfffffcfc,0xff00cc00ff00cc,0xf0f0c0c0f0f0c0c,0xf000f000f000f00,0xf0f00000f0f0000,0xff000000ff0000,0xfffff0f0fffff0f0,0xf000f000f000f0,0xffffff00ffffff00,0xff00fff0ff00fff0,0xcfcfcccccfcfcccc,0xff0fff00ff0fff00,0xf0f0fff0f0f0fff0,0xf0fff0f0f0fff0f0,0xf000ff00f000ff00],[0xffccccccffcccccc,0xf000f0f0f000f0f0,0xfcfcccccfcfccccc,0xccffccccccffcccc,0xaaaaa8a8aaaaa8a8,0xaaaaaa88aaaaaa88,0xf0fff0fcf0fff0fc,0xff0fff0cff0fff0c,0xffffcc00ffffcc,0xf0ffcfc0f0ffcfc]]
def s12_P3 : List (List Nat) := []
def s12_D3 : List (List Nat) := decS s12_W 4 [0xfa4424964439164,0x4200b441]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_X3 := toC16 s12_D3
set_option maxHeartbeats 0 in
theorem s12_N3 : 4 = s12_D3.length := by decide +kernel
def s12_P4 : List (List Nat) := [[51,52,0,54,53,35,42,44,33,40,1,37]]
def s12_D4 : List (List Nat) := decS s12_W 15 [0x9044391044321ba5,0x2106954321ca5424,0x5432da0542119654,0x1905421675421609,0x9909579481058942,0x420a975428165410,71213317]
set_option maxHeartbeats 0 in
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep_fast (nl := 4) (nx := s12_X3) (decH s12_P4 17 [0x3244093801726150,10521]) s12_cfg s12_I3 s12_N3 rfl (by decide +kernel)
def s12_X4 := toC16 s12_D4
set_option maxHeartbeats 0 in
theorem s12_N4 : 15 = s12_D4.length := by decide +kernel
def s12_P5 : List (List Nat) := [[0,1,2,3,5,55,31,56,59,63,58,52,53,61,30,62],[60,34,64,21,22,28,29,39,10,43,54,8,24,36,51,9],[57,45,48,49,65,38,32,6]]
def s12_D5 : List (List Nat) := decS s12_W 24 [0x531a150532150696,0x21063212a0543216,0xa150533915054329,0x3249505324a50533,0x106428105325a505,0x95316a50579432,0x2107589432106421,0x2959505432109964,0x43210a9637a21053,0x5328a5054211905,0x321aa05329a1]
set_option maxHeartbeats 0 in
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := levelStep_fast (nl := 15) (nx := s12_X4) (decH s12_P5 107 [0x98746020a901521,0x1c91290b95010619,0x9f910109e9390d90,0x5913a2a4941a0a14,0x6910119591313901,0x29108906a7945a4a,0xa137a99010889030,0x31ba020aa9a0698,0x791ea107da099ca,8210]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_X5 := toC16 s12_D5
set_option maxHeartbeats 0 in
theorem s12_N5 : 24 = s12_D5.length := by decide +kernel
def s12_P6 : List (List Nat) := [[0,1,2,17,16,20,9,66,6,26,61,68,27,8,64,10],[55,71,12,18,14,52,56,23,54,57,63,25,69,46,47,7],[58,59,19,74,60,72,5,53,65,70,62,67,3,13,11,50],[41,51,15,73]]
def s12_D6 : List (List Nat) := decS s12_W 13 [0x6321507632150b96,0x6328150632150c9,0x9632150096321595,0x150643210532150d,0x150632150f96e932,0x1506321195063292,2610]
set_option maxHeartbeats 0 in
theorem s12_I6 : LevelN true s12_T 6 s12_D6 := levelStep_fast (nl := 24) (nx := s12_X5) (decH s12_P6 160 [0x6050101431214131,0x90170650d910c920,0xa01081a0a10f980e,0x4a10191093a10912,0xa1491392910105a0,0x591493918a017a6,0x202caba0aa6909a1,0x891790eada02069,0x3b2b1b591190bfa7,0x90990120105b04b0,0x7b6b020a9299020a,0x9b08b2021292079,0x212101890b9ab0b9,18948385]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_X6 := toC16 s12_D6
set_option maxHeartbeats 0 in
theorem s12_N6 : 13 = s12_D6.length := by decide +kernel
def s12_P7 : List (List Nat) := [[4,3,58,55,61,60,51,62,59,52,53,54,63,56,57]]
def s12_D7 : List (List Nat) := decS s12_W 1 [3282181]
set_option maxHeartbeats 0 in
theorem s12_I7 : LevelN true s12_T 7 s12_D7 := levelStep_fast (nl := 13) (nx := s12_X6) (decH s12_P7 15 [0x9291909876543210,365715]) s12_cfg s12_I6 s12_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_I7 (by decide +kernel)
def s13_T : Nat := 0xaba0aba0aba0aba
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,128,512,2048]
def s13_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P3 : List (List Nat) := []
def s13_D3 : List (List Nat) := decS s13_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s13_I3 : LevelN true s13_T 3 s13_D3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_I3 (by decide +kernel)
def s14_T : Nat := 0x888f8a00888f8a
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[4,3,2,1],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0xffff0000ffff,4,[0,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y1 : SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,4,[4,3,2,1],true) := mkSlice (w := 1) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y2 : SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y3 : SliceProp true s14_R s14_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false) := mkSlice (w := 2) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y4 : SliceProp true s14_R s14_T (0xffff0000ffff,4,[0,1,3,2],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,s14_y1,s14_y2,s14_y3,s14_y4,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(4,[]),(3,[]),(2,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,7,8,9,10,11,15,19,23],[0,2,4,5,6,12,13,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,128,256,512,1024,2048,32768,524288,8388608]
def s14_QM : List Nat := [1,4,16,32,64,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 5 5 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfffff0f0fffff0f0,0x8888888888888888,0xaaaa0000aaaa,0xaa00aa00aa00aa,0xcccc0000cccc,0x2222222222222222,0xff000000ff00,0xf0f00000f0f0,0xa0a0a0a0a0a0a0a,0xccccc0c0ccccc0c0,0xf8f8f8f8f8f8f8f8],[0xff005500ff005500,0xff00ffaaff00ffaa,0xaa00aa00aa00aa00,0xf000f000f000f00,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xc0ccc0ccc0ccc0cc,0xa0aaa0aaa0aaa0aa,0x7070707070707070,0xf0fcf0fcf0fcf0fc,0xffff00ccffff00cc,0x3333303033333030,0x7777707077777070,0x88888a8a88888a8a],[0xffff7070ffff7070]]
def s14_P3 : List (List Nat) := []
def s14_D3 : List (List Nat) := decS s14_W 6 [0x15a428946450674,0x3147a01645206a42,1401]
set_option maxHeartbeats 0 in
theorem s14_I3 : LevelN true s14_T 3 s14_D3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_X3 := toC16 s14_D3
set_option maxHeartbeats 0 in
theorem s14_N3 : 6 = s14_D3.length := by decide +kernel
def s14_P4 : List (List Nat) := [[5,6,10,9,7,8]]
def s14_D4 : List (List Nat) := decS s14_W 21 [0x85204f9155205915,0x6916520430a52046,0x2794315206931520,0x19552016520161a5,0x2a31520459155201,0x55031753a0431520,0x675204649552014a,0x8943152016395204,0x503129550310952]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 6) (nx := s14_X3) (decH s14_P4 9 [0x101500432]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
def s14_X4 := toC16 s14_D4
set_option maxHeartbeats 0 in
theorem s14_N4 : 21 = s14_D4.length := by decide +kernel
def s14_P5 : List (List Nat) := [[2,0,3,7,13,14,18,24,25,4,1,20,21,22,5,19],[8,6,16,17,9,12,10,15,23,11]]
def s14_D5 : List (List Nat) := decS s14_W 17 [0x5204318620431996,0x91620431a9652031,0x9620431c962043b,0x4316620416520431,0x431296204119520,0x6520431620313952,0x1620431762043149,0xe92043162d9043]
set_option maxHeartbeats 0 in
theorem s14_I5 : LevelN true s14_T 5 s14_D5 := levelStep_fast (nl := 21) (nx := s14_X4) (decH s14_P5 43 [0x7910986959760543,0x1c9b91970a999892,0x211909d949439329,0x390af929e9249085,6]) s14_cfg s14_I4 s14_N4 rfl (by decide +kernel)
def s14_X5 := toC16 s14_D5
set_option maxHeartbeats 0 in
theorem s14_N5 : 17 = s14_D5.length := by decide +kernel
def s14_P6 : List (List Nat) := [[3,0,2,13,12,14,18,5,6,19,9,10,11,20,8,17],[7,16,21,15]]
def s14_D6 : List (List Nat) := decS s14_W 1 [2114325]
set_option maxHeartbeats 0 in
theorem s14_I6 : LevelN true s14_T 6 s14_D6 := levelStep_fast (nl := 17) (nx := s14_X5) (decH s14_P6 27 [0x9009128761015043,0x9796959493902291,11114792]) s14_cfg s14_I5 s14_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_I6 (by decide +kernel)
def s15_T : Nat := 0xeeefff00eeefff0
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,0,8),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s15_y0 : SliceProp true s15_R s15_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_y0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,1,2,3,16,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,0x8000000]
def s15_QM : List Nat := [1,2,4,8,65536,1048576,16777216,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s15_P6 : List (List Nat) := [[0]]
def s15_D6 : List (List Nat) := decS s15_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s15_I6 : LevelN true s15_T 6 s15_D6 := levelStep_fast (nl := 0) (nx := []) (decH s15_P6 1 [0]) s15_cfg (LevelN_nil true s15_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_I6 (by decide +kernel)
def s16_T : Nat := 0xaafcaafcaafcaafc
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s16_y0 : SliceProp true s16_R s16_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_y0,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,256,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P3 : List (List Nat) := [[0]]
def s16_D3 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P3 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_I3 (by decide +kernel)
def s17_T : Nat := 0xeeeefff0eeeefff0
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,0,8),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x3333333333333333,4,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,16,20,24,28])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,0x8000000,0x20000000,0x40000000,0x80000000]
def s17_QM : List Nat := [1,2,4,8,65536,1048576,16777216,0x10000000]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 24 8 256 0x10101010101010101010101010101010101010101010101 0xffffffffffffffffffffffffffffffffffffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s17_P4 : List (List Nat) := [[0]]
def s17_D4 : List (List Nat) := decS s17_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s17_I4 : LevelN true s17_T 4 s17_D4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P4 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_I4 (by decide +kernel)
def s18_T : Nat := 0x88fafafa88fafafa
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,17,25),(4,9,25)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s18_B s11_B s11_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,8,10,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,0x8000000,0x80000000]
def s18_QM : List Nat := [1,4,256,1024,65536,262144,16777216,33554432,67108864,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s18_P4 : List (List Nat) := [[0]]
def s18_D4 : List (List Nat) := decS s18_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s18_I4 : LevelN true s18_T 4 s18_D4 := levelStep_fast (nl := 0) (nx := []) (decH s18_P4 1 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_I4 (by decide +kernel)
def stop_T : Nat := 0xffff3ffc2aaa3bb8
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[4,5,1,2,3],false),(0x5555555555555555,8,[5,4,2,3,1],false),(0xffffffff,8,[0,4,2,3,1],false),(0xf0f0f0f0f0f0f0f0,7,[1,3,0,4,5],true),(0xff00ff00ff00ff00,7,[1,2,0,4,5],true),(0xaaaaaaaa,6,[4,1,2,3],false),(0xaaaa00000000,5,[1,2,3],false),(43690,5,[1,2,3],false),(0xaaaaaaaa00000000,6,[4,1,2,3],false),(0x555500005555,6,[5,2,3,1],false),(65535,6,[0,2,3,1],false),(0x555500000000,5,[1,2,3],false),(0xffff0000ffff,7,[0,5,2,3,1],false),(0x5555555500000000,6,[4,1,2,3],false),(0x3333333333333333,5,[0,5,2,3,4],false),(50529027,3,[0,3,4],false),(255,3,[0,2,1],false),(3342387,3,[0,2,4],false),(3855,3,[0,3,1],false),(0x5000500050005000,3,[1,4,5],true),(0xcccccccccccccccc,5,[5,4,0,2,3],false),(0xcc00cc00cc00cc00,4,[5,4,0,2],false),(0xc0c0c0c0c0c0c0c0,4,[5,4,0,3],false),(0x50500000505,3,[5,3,1],false),(0x11001100110011,3,[5,2,4],false),(0x101010101010101,3,[5,3,4],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[4,5,1,2,3],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0x5555555555555555,8,[5,4,2,3,1],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0xffffffff,8,[0,4,2,3,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[1,3,0,4,5],true) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[1,2,0,4,5],true) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xaaaaaaaa,6,[4,1,2,3],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0xaaaa00000000,5,[1,2,3],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (43690,5,[1,2,3],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[4,1,2,3],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0x555500005555,6,[5,2,3,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (65535,6,[0,2,3,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0x555500000000,5,[1,2,3],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xffff0000ffff,7,[0,5,2,3,1],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0x5555555500000000,6,[4,1,2,3],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0x3333333333333333,5,[0,5,2,3,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (255,3,[0,2,1],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (3855,3,[0,3,1],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (0x5000500050005000,3,[1,4,5],true) := mkSlice (w := 12) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0xcccccccccccccccc,5,[5,4,0,2,3],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,4,[5,4,0,2],false) := mkSlice (w := 10) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[5,4,0,3],false) := mkSlice (w := 6) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (0x50500000505,3,[5,3,1],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (0x11001100110011,3,[5,2,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0x101010101010101,3,[5,3,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(15,[]),(24,[]),(22,[]),(21,[]),(18,[]),(17,[]),(16,[]),(19,[]),(23,[]),(3,[]),(4,[]),(6,[]),(25,[]),(8,[]),(10,[]),(9,[]),(12,[]),(2,[]),(14,[]),(1,[]),(20,[]),(13,[]),(6,[(2,0,1)]),(4,[(0,0,1)]),(3,[(1,2,4)]),(3,[(2,0,3)]),(3,[(0,0,1)]),(6,[(2,0,2)]),(0,[]),(6,[(1,1,2)]),(5,[]),(6,[(0,0,2)]),(6,[(0,0,1)]),(10,[(3,2,3)]),(4,[(2,0,3)]),(6,[(1,0,1)]),(6,[(1,0,2)]),(3,[(2,0,1)]),(6,[(3,0,1)]),(6,[(3,0,2)]),(4,[(1,2,4)]),(6,[(0,1,2)]),(7,[]),(4,[(2,1,3)]),(4,[(2,0,1)]),(6,[(3,1,2)]),(6,[(2,1,2)]),(3,[(2,1,3)]),(3,[(2,2,4)]),(4,[(1,2,4),(0,0,1)]),(4,[(2,2,4)]),(2,[(2,3,4),(3,5,2)]),(2,[(2,2,4),(3,5,3)]),(6,[(3,0,2),(1,3,1)]),(6,[(2,0,1),(3,3,2)]),(6,[(3,0,1),(1,3,2)]),(2,[(0,2,4),(1,1,4),(0,0,6)]),(6,[(3,0,1),(3,3,2)]),(6,[(3,0,2),(3,3,1)]),(11,[]),(6,[(2,0,2),(3,3,1)]),(6,[(2,0,2),(1,3,1)]),(6,[(2,0,1),(1,3,2)]),(8,[(3,1,3)]),(6,[(0,1,2),(1,1,2)]),(4,[(1,2,4),(2,3,4)]),(4,[(0,0,3)]),(4,[(2,3,4)]),(8,[(3,1,2)]),(2,[(2,3,4),(1,5,2)]),(2,[(2,2,4),(1,5,3)]),(3,[(1,2,4),(2,3,4)]),(2,[(3,2,4),(1,5,1)]),(3,[(2,3,4)]),(2,[(2,2,4)]),(8,[(3,1,2),(3,4,3)]),(4,[(1,3,4)]),(2,[(1,2,3)]),(2,[(2,3,4)]),(3,[(0,0,3)]),(2,[(3,3,4),(1,5,1)]),(0,[(3,2,3),(3,5,4)]),(4,[(0,1,3)]),(2,[(0,2,3)]),(3,[(1,3,4)]),(4,[(1,2,4),(2,1,4)]),(6,[(0,0,1),(1,0,1)]),(2,[(0,3,4)]),(2,[(0,2,4)]),(4,[(2,1,4)]),(3,[(0,1,3)]),(3,[(2,1,4)]),(0,[(0,3,4),(3,5,2),(1,0,6)]),(8,[(1,1,2)]),(3,[(1,2,4),(2,0,4)]),(3,[(1,2,4),(2,0,1)]),(3,[(1,2,4),(2,1,4)]),(4,[(2,2,4),(0,0,1)]),(0,[(0,2,4),(3,5,3)]),(1,[(2,2,4),(3,5,3)]),(3,[(1,2,4),(0,0,1)]),(6,[(0,0,2),(1,0,2)]),(0,[(3,2,4),(3,5,3)]),(8,[(1,1,3)]),(6,[(3,1,2),(3,3,0)]),(6,[(2,1,2),(3,3,0)]),(1,[(2,3,4),(3,5,2)]),(1,[(3,2,4),(1,5,1)]),(3,[(2,0,4)]),(0,[(3,2,3)]),(4,[(2,0,3),(0,0,1)]),(0,[(2,2,3),(3,5,4)]),(3,[(1,2,4),(2,0,4),(3,6,3)]),(4,[(1,2,4),(2,0,1)]),(4,[(1,2,4),(2,0,4)]),(0,[(2,2,3),(1,5,0)]),(2,[(3,3,4),(3,5,2)]),(0,[(3,2,3),(1,5,4)]),(3,[(2,2,4),(0,0,1)]),(0,[(2,2,4),(1,5,0)]),(2,[(3,2,4),(3,5,3)]),(0,[(0,3,4),(0,5,2)]),(0,[(3,2,3),(0,2,3)]),(0,[(3,2,4),(1,5,3)]),(1,[(1,1,4)]),(0,[(3,2,3),(1,5,4),(2,2,3)]),(3,[(0,0,1),(2,0,3)]),(0,[(2,2,4),(1,5,3)]),(1,[(1,1,4),(3,1,2)]),(3,[(2,0,4),(3,5,3)]),(1,[(2,3,4),(1,5,2)]),(10,[(3,1,3)]),(0,[(0,3,4),(1,3,4)]),(1,[(2,2,4),(1,5,3)]),(0,[(0,3,4)]),(8,[(0,1,3),(1,1,3)]),(0,[(3,2,4),(1,5,0)]),(8,[(2,2,3),(1,4,1)]),(4,[(2,0,4)]),(2,[(1,3,4)]),(1,[(3,2,4),(3,5,3)]),(8,[(3,2,3),(1,4,1)]),(2,[(1,2,4)]),(8,[(2,2,3),(3,4,1)]),(0,[(1,3,4),(0,3,4),(0,6,2)]),(6,[(2,1,2),(1,3,0)]),(8,[(0,1,2),(1,1,2)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(1,[(0,2,4)]),(6,[(3,1,2),(1,3,0)]),(8,[(3,2,3),(3,4,1)]),(3,[(2,0,4),(1,5,3)]),(9,[(3,1,3)]),(0,[(3,2,3),(1,5,0)]),(0,[(3,2,3),(1,5,4),(0,2,3)]),(0,[(3,2,3),(3,3,4)]),(0,[(2,2,3),(3,5,4),(3,2,3),(1,6,7)]),(9,[(0,2,3)]),(0,[(3,2,4),(1,5,3),(0,2,4)]),(1,[(0,3,4)]),(2,[(1,2,3),(2,5,1)]),(0,[(0,3,4),(3,5,2)]),(0,[(1,3,4)]),(2,[(0,2,4),(1,1,4)]),(7,[(0,0,1)]),(0,[(0,2,3),(2,2,4),(1,6,0)]),(0,[(0,2,4)]),(2,[(0,2,3),(1,2,3)]),(0,[(3,2,4)]),(0,[(2,3,4),(1,5,2)]),(0,[(2,3,4),(3,5,2)]),(0,[(2,3,4)]),(0,[(3,3,4),(1,5,2)]),(0,[(3,3,4),(3,5,2)]),(0,[(3,3,4)]),(0,[(2,2,3)]),(1,[(2,3,4),(1,5,1)]),(1,[(2,3,4)]),(1,[(0,2,3)]),(5,[(0,2,3)]),(7,[(3,0,1)]),(1,[(0,2,3),(1,2,3)]),(2,[(3,2,4),(1,5,3)]),(7,[(3,0,2)]),(0,[(0,2,3)]),(2,[(3,3,4)]),(0,[(1,2,3),(0,2,3)]),(9,[(3,1,3),(3,4,2)]),(7,[(0,0,2)]),(2,[(3,2,4)]),(0,[(2,3,4),(0,2,3)]),(1,[(2,2,4)]),(1,[(3,2,4),(1,5,3)]),(7,[(3,0,1),(3,3,2)]),(1,[(1,2,3),(2,5,1)]),(1,[(3,2,3),(1,5,1)]),(0,[(0,2,3),(3,5,4)]),(4,[(3,0,1)]),(1,[(3,2,4)]),(0,[(1,3,4),(0,2,3)]),(1,[(0,2,4),(2,2,4),(1,6,3)]),(0,[(1,2,3)]),(1,[(3,3,4)]),(1,[(1,3,4)]),(1,[(1,2,4)]),(0,[(1,2,4)]),(0,[(3,2,4),(0,3,4)]),(0,[(3,2,4),(3,5,3),(1,0,2)]),(2,[(2,3,4),(3,5,2),(1,1,4)]),(0,[(3,2,3),(2,2,3)]),(0,[(3,2,4),(2,2,4)]),(0,[(2,2,4)]),(1,[(3,2,4),(3,5,3),(3,1,2)]),(0,[(0,3,4),(2,5,2)]),(0,[(2,2,3),(1,5,0),(0,2,4)]),(2,[(2,2,4),(3,5,3),(1,1,4)]),(0,[(1,3,4),(0,2,4)]),(0,[(3,2,4),(0,2,4)]),(0,[(3,2,4),(2,3,4)]),(0,[(2,2,3),(1,5,4)]),(2,[(1,1,4),(1,2,5)]),(11,[(3,0,2)]),(2,[(1,1,4),(3,2,5),(1,3,6)]),(2,[(1,1,4),(1,3,5)]),(1,[(0,2,4),(1,2,4),(3,5,6)]),(1,[(1,1,4),(3,1,2),(3,0,5)]),(7,[(3,0,2),(3,3,1)]),(0,[(1,3,4),(0,3,4),(3,6,2)]),(0,[(0,3,4),(1,3,4),(2,6,2)]),(0,[(1,3,4),(0,5,2)]),(1,[(3,1,4)]),(0,[(1,3,4),(2,5,2)]),(2,[(2,2,4),(1,1,4),(0,0,6)]),(13,[(0,2,3)]),(7,[(1,0,1)]),(5,[(3,2,3),(3,4,1)]),(2,[(0,2,4),(1,5,1)]),(4,[(2,0,4),(3,5,3)]),(1,[(0,3,4),(1,1,4)]),(0,[(0,2,4),(1,3,4),(3,5,6)]),(1,[(3,2,4),(3,1,2)]),(3,[(2,1,3),(1,5,4)]),(0,[(1,2,3),(0,3,4),(2,5,6)]),(1,[(1,2,4),(2,5,1)]),(1,[(2,3,4),(1,5,2),(1,1,4)]),(1,[(2,3,4),(1,1,4)]),(2,[(0,2,4),(1,1,4),(1,2,6),(3,5,7)]),(0,[(0,2,3),(2,2,4)]),(0,[(0,2,3),(1,2,3),(3,5,6)]),(2,[(0,2,4),(1,1,4),(1,2,6)]),(1,[(2,3,4),(1,5,1),(1,1,4)]),(1,[(0,3,4),(0,5,2)]),(1,[(0,2,4),(1,2,3),(3,5,6)]),(2,[(1,1,4)]),(2,[(2,3,4),(1,1,4)]),(2,[(1,1,4),(1,2,3),(2,6,4)]),(1,[(3,2,4),(3,5,3),(2,2,4)]),(2,[(1,1,4),(1,2,3)]),(2,[(1,1,4),(3,2,5)]),(2,[(1,1,4),(0,5,0)]),(2,[(1,2,4),(1,5,3)]),(0,[(0,3,4),(1,5,2)]),(0,[(1,2,3),(0,5,4)]),(2,[(1,2,3),(2,5,4)]),(2,[(3,1,2),(1,5,3)]),(2,[(3,1,3),(1,5,2)]),(2,[(0,3,4),(1,1,4),(0,0,6)]),(4,[(1,2,4),(2,0,4),(3,6,3)]),(2,[(2,2,4),(1,1,4),(3,2,6)]),(2,[(2,2,4),(3,5,3),(1,1,4),(0,0,7)]),(1,[(0,3,4),(1,3,4),(3,5,6)]),(2,[(0,3,4),(1,1,4)]),(5,[(3,2,3)]),(1,[(0,3,4),(1,2,3),(3,5,6)]),(0,[(2,3,4),(2,2,3)]),(5,[(0,2,3),(1,2,3)]),(1,[(3,2,3)]),(1,[(1,2,3)]),(0,[(3,3,4),(1,5,0)]),(0,[(0,3,4),(1,3,4),(3,5,6)]),(5,[(1,2,3)]),(1,[(0,2,4),(1,2,4)]),(5,[(2,2,3)]),(5,[(2,2,3),(1,4,1)]),(5,[(2,2,3),(3,4,1)]),(5,[(3,2,3),(1,4,1)]),(0,[(1,2,3),(0,3,4)]),(1,[(2,2,3)]),(0,[(2,3,4),(1,5,0)]),(1,[(1,1,4),(1,2,3),(2,6,1)]),(10,[(1,1,2)]),(1,[(1,1,4),(1,2,3)]),(1,[(1,3,4),(1,1,4)]),(1,[(3,1,2),(1,3,5)]),(0,[(0,3,4),(1,3,4),(3,5,6),(1,0,7)]),(1,[(1,1,4),(0,5,0)]),(1,[(1,2,3),(2,5,4)]),(1,[(3,1,4),(1,2,3)]),(3,[(0,1,4)]),(0,[(0,3,4),(1,3,4),(2,6,2),(1,0,7)]),(1,[(1,1,4),(3,2,5),(1,3,6)]),(1,[(1,1,4),(1,2,5)]),(0,[(3,2,4),(1,5,0),(0,3,4)]),(0,[(1,3,4),(2,5,2),(1,0,6)]),(3,[(0,0,4)]),(1,[(1,1,4),(3,2,3),(3,1,2)]),(1,[(1,1,4),(3,2,3)]),(1,[(3,3,4),(1,1,4)]),(1,[(1,1,4),(3,2,3),(1,6,1)]),(1,[(3,1,2),(2,3,5)]),(1,[(1,1,4),(2,3,5),(1,2,6)]),(5,[(2,1,2),(3,4,3)]),(5,[(2,1,2),(1,4,0)]),(5,[(2,1,2)]),(5,[(3,1,2),(1,4,3)]),(5,[(3,1,2),(1,4,0)]),(1,[(0,3,4),(1,3,4)]),(7,[(0,0,2),(1,0,2)]),(5,[(2,1,2),(1,4,3)]),(5,[(2,2,3),(1,4,0)]),(2,[(1,1,4),(1,3,5),(0,0,6)]),(14,[(1,0,1),(1,2,3)]),(3,[(1,2,4),(0,0,1),(2,5,6)]),(12,[(1,0,1)]),(1,[(1,2,4),(0,2,3),(2,5,6)]),(1,[(3,2,4),(3,5,3),(2,2,4),(1,6,7)]),(1,[(3,2,4),(3,5,3),(2,2,3)]),(1,[(0,2,3),(1,2,3),(3,5,6)]),(3,[(1,2,4),(0,0,4)]),(3,[(1,2,4),(0,1,4)]),(5,[(0,1,2),(1,1,2)]),(5,[(1,1,2)]),(0,[(2,2,3),(3,2,3),(1,6,0)]),(1,[(1,2,4),(3,1,4)]),(1,[(1,2,4),(3,1,3)]),(1,[(3,2,4),(1,5,3),(1,1,4)]),(0,[(2,2,3),(3,5,4),(3,2,3)]),(0,[(2,2,3),(3,5,4),(3,2,3),(1,7,0)]),(1,[(3,2,4),(3,5,3),(1,1,4)]),(0,[(2,2,3),(3,5,4),(2,3,4),(1,7,0)]),(0,[(2,2,3),(3,5,4),(2,3,4)]),(1,[(3,2,4),(1,5,1),(1,1,4)]),(0,[(2,2,3),(2,3,4),(1,6,0)]),(0,[(3,2,3),(1,5,4),(3,3,4)]),(0,[(3,2,3),(1,5,0),(3,3,4)]),(4,[(2,0,4),(1,5,3)]),(3,[(0,0,1),(1,5,2)]),(7,[(2,0,1),(1,3,2)]),(7,[(3,0,2),(1,3,1)]),(7,[(2,0,2)]),(7,[(2,0,2),(3,3,1)]),(1,[(0,2,4),(2,2,4)]),(0,[(0,2,3),(3,2,3),(1,6,0)]),(3,[(0,0,1),(3,5,2),(1,4,6)]),(1,[(0,3,4),(0,5,2),(1,2,3)]),(3,[(0,0,1),(3,5,2)]),(1,[(1,1,3)]),(1,[(0,2,4),(3,5,3)]),(0,[(0,2,3),(3,5,4),(1,0,6)]),(0,[(1,2,3),(3,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[2]],[3,4,5,7,8,9,11,12,13,17,19,21,23,25,27,29,34,35,36,37,38,39,40,41,42,43,44,45,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[0,1,2,6,10,14,15,16,18,20,22,24,26,28,30,31,32,33,46,47])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,32,128,256,512,2048,4096,8192,131072,524288,2097152,8388608,33554432,0x8000000,0x20000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM : List Nat := [1,2,4,64,1024,16384,32768,65536,262144,1048576,4194304,16777216,67108864,0x10000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000000,0x800000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 361 361 1048575 44 20 1048576 0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xffffffff00000000,0xcccccccccccccccc,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffccccffffcccc,0xffffffffaaaaaaaa,0xf000f000f000f000,0xf0f00000f0f0,0x3030303030303030,0xc0c0c0c0c0c0c0c0,0xaaaaaaaa,0xcc00cc00cc00cc00,0xcccc0000cccc,0xfff0fff0fff0fff0],[0xcf00cf00cf00cf00,0xffff0cccffff0ccc,0xff000000ff00,0xffff0c0cffff0c0c,0x3300330033003300,0xf300f300f300f300,0xffff0000,0xff30ff30ff30ff30,0xc0c0c0c0c0c0c0c,0xf000f000f000f0,0xffffcccc,0xccc0ccc0ccc0ccc,0xfcfcfcfcfcfcfcfc,0xffffff00ffffff00,0xffff3030ffff3030,0x3330333033303330],[0xfff00000fff0,0xc000c000c000c000,0xf000f000f000f00,0xcc00cc00cc00cc,0xffffccccaaaa8888,0xffffffffffff0000,0xcccccccc,0xffccffccffccffcc,0x5555444455554444,0x3333000033330000,0xc0f0c0f0c0f0c0f0,0xff000f00ff000f00,0xf330f330f330f330,0x303000003030,0xffff0ccc,0xf0f00000f0f00000],[0xffff000033330000,0xc0c0f0f0c0c0f0f0,0xcccc0c0ccccc0c0c,0xf030f030f030f030,0xf0f0f0f0,0xf0f03030f0f03030,0x3f003f003f003f00,0xccccfcfcccccfcfc,0xffff00f0ffff00f0,0xf0000000f000,0xcccc0000cccc0000,0xf0f0c0c0f0f0c0c,0xff00cc00ff00cc00,0xffffcccc00000000,0xffff3300ffff3300,0xf0f0c0c0f0f0c0c0],[0xfffff0f0fffff0f0,0xaaaa8888aaaa8888,0xc0c00000c0c0,0xff0cff0cff0cff0c,0xffff0000ffffcccc,0xffff00ccffff00cc,0x33f033f033f033f0,0xffff3330ffff3330,0xff00cf00ff00cf00,0x5555044455550444,0xffffffffcccccccc,0xff00cc00ff00cc,0x3000300030003000,0xfcccfcccfcccfccc,0xcc0ccc0ccc0ccc0c,0xf000f300f000f300],[0xcfcf0000cfcf0000,0xfffff000fffff000,0xccfcccfcccfcccfc,0x3c3c3c3c3c3c3c3c,0xfff0ccc0fff0ccc,0xffffc0c0ffffc0c0,0x330000003300,0xff00ff00,0xf000f0f0f000f0f0,0xfcfc0000fcfc,0xff00fff0ff00fff0,0xf0f000f0f0f000f0,0xf3f0f3f0f3f0f3f0,0xf3330000f3330000,0xffffffff30303030,0xccffccccccffcccc],[0xcc00cccccc00cccc,0xff00ff000000ff00,0xcccccccc0000cccc,0xf00ff000f00ff00,0xff00ff30ff00ff30,0xff00ff000f000f00,0xccc0ccc0ccc0ccc0,0xff00ff0033003300,0xff003300ff003300,0xccccfffcccccfffc,0xff000000ff0000,0xf0f0f0f030303030,0x3333330033333300,0x3030ff303030ff30,0xffffff0cffffff0c,0xcfc0cfc0cfc0cfc],[0x333000003330,0xff00ff00ff00ff0,0xfffffcfcfffffcfc,0xf0f0f0f00000f0f0,0xf3000000f300,0xf0f0f3f0f0f0f3f0,0xffffffccffffffcc,0x33003300ffff3300,0xfff0fff00000fff0,0x3f303f303f303f30,0xf3300000f330,0xf0f0f000f0f0f000,0xfcfcccccfcfccccc,0xc0ccccc0c0ccccc,0xffff0f00ffff0f00,0xffffcc00ffffcc00],[0xff300000ff30,0xffffffff00003030,0xcccc000ccccc000c,0xf000f030f000f030,0xfff00000fff0000,0xff00ff00cc00cc00,0x3030f0f03030f0f0,0xcccccccc0c0c0c0c,0xcf000000cf00,0xff000c00ff000c,0xffcc0000ffcc,0xc0ccc0ccc0ccc0cc,0xccccffccccccffcc,0x3300ff003300ff00,0xcfffcccccfffcccc,0xcfcccfcccfcccfcc],[0xffffffff33303330,0xff000c00ff000c00,0xff0fff0cff0fff0c,0xff33ff00ff33ff00,0xccccccccffffcccc,0xfc00fc00fc00fc00,0xc0c0c0f0c0c0c0f0,0xf000c000f000c000,0xcccc00cccccc00cc,0xfff03330fff03330,0x33ff00cc33ff00cc,0x33003300f3f0f3f0,0x3300f3f03300f3f0,0xfff0fc00fff0fc,0xffff0ccc00000000,0xaaaa0888aaaa0888],[0xfffffffff0f0f0f0,0xf0f0fcfcf0f0fcfc,0xf000f000,0xffffffffff00ff00,0x3f3f00003f3f0000,0xcc000000cc00,0xf3f30000f3f30000,0x3030000030300000,0xcccccc00cccccc00,0xfff0fff033303330,0xc000f000c000f000,0x30f030f030f030f0,0xffffcc0cffffcc0c,0xf0f0c0f0f0f0c0f0,0xcc00ff00cc00ff00,0xf000f00cf00cf00],[0xf333f000f333f000,0xcf00cf00,0xccc00000ccc0,0x3300f3003300f300,0x3300333033003330,0xaaaa8a8aaaaa8a8a,0xffffcfcf00000000,0x33303330ffff3330,0xfcc0fcc0fcc0fcc,0xffff0ff0ffff0ff0,0xffffffff2aaa2aaa,0xc300c300c300c300,0x3fff3fff2aaa2aaa,0xffff00cc33ff00cc,0xffff0cccaaaa0888,0xccccccccfcfcfcfc],[0xffc0ffc0ffc0ffc0,0x30303030,0xc0c00000c0c00000,0xf0000000f0000000,0xff330000ff330000,0xffffffff33003300,0xf0f0f0f000f000f0,0xf000f0f0f000f0,0xffff3f00ffff3f00,0x3f3f0c0c3f3f0c0c,0x3030fcfc3030fcfc,0xf0fff000f0fff0,0xcccf0000cccf0000,0xfffff300fffff300,0xfff0ccc0fff0ccc0,0xffffccc0ffffccc0],[0xc000c0c0c000c0c0,0x3000303030003030,0x3333cccc3333cccc,0xc000ccccc000cccc,0xaaaababaaaaababa,0xffffffff0000f000,0xffc0cc00ffc0cc,0xffff3c3cffff3c3c,0xf033f000f033f0,0xf300f3f0f300f3f0,0xc000f030c000f030,0xf0fcf0fcf0fcf0fc,0x3fff0ccc3fff0ccc,0x3ff03ff03ff03ff0,0xf000f330f000f330,0xcccfffc0cccfffc],[0xfffffffff000f000,0x30003000300030,0xc0c0c0c0,0xc000c000c000c0,0xf0000000f0,0x3f000f003f000f00,0xf300f300,0xcff00000cff0000,0x30f0303030f03030,0xf00cf000f00cf00,0xf000f00ffff0f00,0xf000f0000000f000,0xf0c0f0c0f0c0f0c0,0xcf000f00cf000f00,0xfffffcccfffffccc,0xffffcfccffffcfcc],[0xccccc0c0ccccc0c0,0xffffcf00ffffcf00,0xcc0c0000cc0c,0xc0cfcfc0c0cfcfc,0xff30ff30,0xccc0c0c0ccc0c0c,0xfcccfcfcfcccfcfc,0xc0f0c0c0c0f0c0c0,0xf0f0fff0f0f0fff0,0xffc0fff0ffc0fff0,0xffff0c0c,0xc0c0c0cff0cff0c,0xc0c0c0cffff0c0c,0xccff0000ccff0000,0x3330fff03330fff0,0xfcfc00fcfcfc00fc],[0xf0f0f0f0f000f000,0x3000ff003000ff00,0x3030003030300030,0xf0ffc0ccf0ffc0cc,0xf000f000c000c000,0x33003300f300f300,0x3333303033333030,0xffcccfccffcccfcc,0xff003f00ff003f00,0xff000300ff000300,0xc0cff0c0c0cff0c,0xcc00ccc0ccc0cc,0xcc00cccccc00cc,0xf000f00030003000,0xccc0fff0ccc0fff0,0xfff0fff0ff30ff30],[0xc0c0ffc0c0c0ffc0,0xcc00cc000c000c00,0xcc00cc000000cc00,0xffffccfcffffccfc,0xf0fcccc0f0fcccc,0xfff0fff0ccc0ccc,0xfff0fff0f0f0fff0,0xccc0cc00ccc0cc,0xeaaaeaaaeaaaeaaa,0x2aaa2aaa2aaa2aaa,0xffff00003f3f0000,0xaaaa0aaaaaaa0aaa,0xcccc0ccccccc0ccc,0xffff0fff00000000,0xccc0cccffff0ccc,0x33303330fff03330],[0xcc00ccc0cc00ccc0,0xf0f3c3c0f0f3c3c,0xffffccffaaaa88aa,0xffff33f0ffff33f0,0xf000f0ffff00f0,0xcc00cf00cc00cf00,0xfff0fff00ff00ff0,0xf000fff0f000fff0,0xffffffff33f033f0,0xff000000ff0,0xffffffff0ff00ff0,0xfff00ff0fff00ff0,0x3f3f3c3c3f3f3c3c,0xff30ff303f303f30,0xff30ff303030ff30,0xff0fcc0cff0fcc0c],[0xcffccffccffccffc,0xff330c00ff330c00,0xffff0cfcffff0cfc,0xffff0c0c00ff000c,0xff000ff0ff000ff0,0xf0fff0fcf0fff0fc,0xffffffff0000f300,0xfff30c00fff30c,0xcc0fff00cc0fff0,0xf330f330,0xfffff0fcf3fff0fc,0xffff0ccc55550444,0xd555c444d555c444,0xffffffffc0c0c0c0,0xff00ff00f000f000,0xcc000000cc],[0x3333333330303030,0xccccccccc0c0c0c0,0xf0fff0f0f0fff0f0,0xcf00ff00cf00ff00,0xf3f3f300f3f3f300,0xf3f03300f3f03300,0xccfc00f0ccfc00f0,0xfcfc3030fcfc3030,0x30ff303030ff3030,0xffccffcccfcccfcc,0xc0f0c0c0c0f0c0c,0x30303030f0f03030,0xffccffccccccffcc,0xfcfcfc00fcfcfc00,0xff33cc00ff33cc00,0xfcf0cc00fcf0cc00],[0xff00f000ff00f000,0xff3fff00ff3fff00,0xfcf0fcfcfcf0fcfc,0xff00ffccff00ffcc,0xcc00cc00fc00fc00,0xcc00cc00ff00cc00,0x33ff330033ff3300,0xffccffcc0f0c0f0c,0xffccffcc0000ffcc,0xfff0f000fff0f00,0xffffc000ffffc000,0xfffffc00fffffc00,0xffff3000ffff3000,0x30ff000030ff0000,0xffffffffcf00cf00,0xc000f000c000f0],[0xc0ffc0c0c0ffc0c0,0xc0c0c0c0ffc0ffc0,0xc0c0c0c0ffffc0c0,0xfc30fc30fc30fc30,0xfcfcfcfcfc00fc00,0xcff0c0c0cff0c0c,0xf3f3f3f0f3f3f3f0,0x3030300030303000,0x3333003033330030,0xff00ff00ff30ff30,0x3030303030003000,0xcfcfcfcfcf00cf00,0xf0fc00ccf0fc00cc,0x3300330003000300,0x3300330000003300,0xf0fff0ffc0ccc0cc],[0xf000f0ccfcccfc,0x3333300033333000,0x3f3f3f003f3f3f00,0x30fc30fc30fc30fc,0xf0ccfc00f0ccfc,0x3f330f003f330f00,0x303030f0303030f0,0xfcfcfcccfcfcfccc,0xf0cffcc0f0cffcc,0xf000f030f030f0,0xccfc0000ccfc,0xf3003300f3003300,0xffccffccfcccfccc,0xff00c000ff00c000,0xf3000000f3000000,0xff003000ff003000],[0xcfcfcf00cfcfcf00,0xff33ff33f030f030,0xcf000000cf000000,0xc0c00000c0c,0xccc00000ccc,0xfccc0000fccc,0xf0f0f030f0f0f030,0xfc00cc00fc00cc00,0xc0c0ccc0c0c0ccc,0xf000fcccf000fccc,0xffffff30ffffff30,0xf3f3f0f0f3f3f0f0,0xfcfffcfcfcfffcfc,0xfffffffff300f300,0xff00fffcff00fffc,0xffff0000ffffc0c0],[0xc0c000c0c0c000c0,0xccccc000ccccc000,0xffff00c0ffff00c0,0xc0c0c000c0c0c000,0xcccc00c0cccc00c0,0xf0f0f0fcf0f0f0fc,0xfff0fff0ccc0ccc0,0xc000ff00c000ff00,0xfcccf000fcccf000,0x3333f0f03333f0f0,0xfc00fcfcfc00fcfc,0x33ff33ff30f030f0,0x300330003003300,0xcfccffcccfccffcc,0x330033003f003f00,0xf003f000f003f00],[0xfff0ff30fff0ff30,0xff30ff00ff30ff00,0xff00ff00cf00cf00,0xffffffffffff0c0c,0xc00cc000c00cc00,0xcc00cc00c000c000,0xff30fff0ff30fff0,0xf000f000fcccfccc,0xc0cc00ccc0cc00cc,0xcc00fc00cc00fc00,0xcc00cc00cf00cf00,0xcc00cc0ccc0ccc,0xc0000000c000,0xff3f0000ff3f0000,0x3f0000003f00,0xfc000000fc00],[0x300000003000,0x3000f0003000f000,0xf0003000f0003000,0xaaaafaaaaaaafaaa,0xccccfcccccccfccc,0xf000f000fffff000,0xc000c0c0c000c0c,0x3f00fff03f00fff0,0xff303f30ff303f30,0xf000f00cfcccfcc,0x33003300ff003300,0x303050507070,0x3330fffc3330fffc,0xf3f3c0c0f3f3c0c0,0x33ff000c33ff000c,0xc0c0f3f0c0c0f3f0],[0xc0f0c0f0f0f0c0f0,0xf0ff00ccf0ff00cc,0xffff3f0cffff3f0c,0xc0c3c3c0c0c3c3c,0xaaaab8b8aaaab8b8,0xff3cff3cff3cff3c,0xf00fff00f00fff0,0xf3c0f3c0f3c0f3c0,0xf0ccf000f0ccf0,0xf00cfcc0f00cfcc,0xf0f0c0c0a0a0808,0x3f0c3f0c3f0c3f0c,0x33cc33cc33cc33cc,0xc000f0f0c000f0f0,0xc0ccf0fcc0ccf0fc,0xf0ffcfc0f0ffcfc],[0x3f003f303f003f30,0xcfcf3030cfcf3030,0xcccc00008888,0x30303030ff30ff30,0xcc0f0000cc0f0000,0xfff033f0fff033f0,0xff00cc00aa008800,0xf333f300f333f300,0xff30cf00ff30cf00,0xff33cf00ff33cf00,0xfcffccccfcffcccc,0x3f30ff303f30ff30,0xffff30fcffff30fc,0xfffffcfc00003030,0xfcfcfcfc00fc00fc,0xfcfcfcfc0000fcfc],[0xffff0c0cffffcccc,0xffff0c0cffffff0c,0xff000000ff000000,0xc0f00000c0f00000,0xcf30cf30cf30cf30,0xffff0fffaaaa0aaa,0x3fcc3fcc3fcc3fcc,0xcccccc00cccccc,0xff003f30ff003f30,0xcf00ff30cf00ff30,0xc0f00000c0f0,0x3300ffffffcc,0xf000f00ff000f00,0xcfcf00cccfcf00cc,0x330033003300330,0xf0f03c3cf0f03c3c],[0xffff0000ffff000,0xffff00ccffff0ccc,0xffff00ccffffc0cc,0xf3ff00ccf3ff00cc,0xc3c30000c3c30000,0xf3030000f3030000,0x3f3fcccc3f3fcccc,0x3333c0c03333c0c0,0x3f3fc0c03f3fc0c0,0x5555774455557744,0xff0fff00ff0fff0,0xcccc3c3ccccc3c3c,0xffffffccffaaff88,0xff00f300ff00f300,0x3ccc3ccc3ccc3ccc,0xffffffffffff0ccc],[0xffffffccaaaaaa88,0x3fc03fc03fc03fc0,0xcff0cff0cff0cff0,0xffff0c00ffff0c,0xff00cf00af008f00,0xf000f300f500f700,0xf003f300f003f30,0xff0fff0cff0aff08,0xffff0c0cffff0808,0x33ff33cc33ff33cc,0xf3300000f3300000,0xcffc0000cffc,0xfff30000fff300,0xf0fff0c0f0fff0c,0xf0fcc0c0f0fcc0c,0xff33cc00ff33cc],[0xccc0ffc0ccc0ffc,0xffffffff55550444,0xff00ff30ff50ff70,0xaaaa0888,0xfffffcccaaaaa888,0xffffcfccaaaa8a88,0xffff0330ffff0330,0xffffcccfaaaa888a,0xffffffffaaaa0888,0xf000fffffccc,0xffff0cfc,0x3fff33303fff3330,0x3cff30303cff3030,0xcccc333ccccc333c,0x55550444,0xffffffff0000f330]]
def stop_P3 : List (List Nat) := []
def stop_D3 : List (List Nat) := decS stop_W 1 [0x89693fd4]
set_option maxHeartbeats 0 in
theorem stop_I3 : LevelN true stop_T 3 stop_D3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P3 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_X3 := toC16 stop_D3
set_option maxHeartbeats 0 in
theorem stop_N3 : 1 = stop_D3.length := by decide +kernel
def stop_P4 : List (List Nat) := [[361,64]]
def stop_D4x0 : List (List Nat) := decS stop_W 32 [0x8131a50529fa45d5,0xd517d269137d507d,0x898a313d572ab1e2,0x369d5041d1313d50,0xd952fd5415b50891,0x9570259d1575ac91,0xa57281e6d57ec81d,0x5774d23b150ba286,0xba817a571fd47d51,0xab0d5529345d1a50,0xd5089543fd57026,0x893b135b508951b0,0x800d6a58951b35b5,0x1d95723b10fd5089,0xd589836a5b5723b,0x6de23b1350893b10,0xf2d12a557d541d95,0xd589698a35b572,9005450]
set_option maxHeartbeats 0 in
theorem stop_I4x0 : LevelN true stop_T 4 stop_D4x0 := levelStep_fast (nl := 1) (nx := stop_X3) (decH stop_P4 3 [1]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4x1 : List (List Nat) := decS stop_W 2 [0x7d5415b523b135b5,5]
set_option maxHeartbeats 0 in
theorem stop_I4x1 : LevelN true stop_T 4 stop_D4x1 := levelStep_fast (nl := 1) (nx := stop_X3) (decH stop_P4 0 []) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4 : List (List Nat) := (stop_D4x0 ++ stop_D4x1)
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := (LevelN_append stop_I4x0 stop_I4x1)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 34 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[7,0,4,5,2,366,64,385,370,57,6,391,371,392,378,373],[369,363,53,376,394,54,377,374,8,367,365,390,368,1,372,361],[11,157,393,62,3,375,414,416,364,384,389,387,381,386,383,380],[362,382,354,27,22,128,226,395,61,33,268,403,55,247,112,31],[150,323,379,270,398,388,326,29,295]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0x6286a60ba247916,0x3abe60a9413eed67,0x960892836a60a941,0xd26918a575a51f9d,0xd50529fa20d09617,0xfb51f9d960236ab0,0x26981677b531d157,0x4160ba2bbe4160ba,0x6260d19608957d5,0x60d160ba254d1d67,0x60ba24cbe160ba24,0x1d136529320d091a,0x1577bc9415089694,0x7062503d672c922d,0x212a7a608923b136,0x103d670251dbe670,0x67028172d6751d25,0xaed541670260d14b,0xe4160bacc54167a9,762603]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 34) (nx := stop_X4) (decH stop_P5 46 [0x8929b27906915909,0x3993195904046a21,0x97a3b909a9669991,0x89a18a0319354d9c,699064]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x97a3960bafbe5416,0x4160ba2ac4160644,0x7023b16a60ba294d,0x2e919a6702802d16,0xd60658afa096751d,0x9d39950a9f0d13b2,0x39606240ce396061,0x68a37a5062a3db9,0xd137a5658a3091a6,0xd60241d3b136076,0xd2816a6752da941e,0x596023b1ce136774,0x89132a7a6023b36a,0x37a6041d132a7a60,0xa6028132ce608981,0x6893d37a67065297,0x35960660d9b30960,0x89132a13d602802d,0x313d602132afed60,0xec28139608981]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 34) (nx := stop_X4) (decH stop_P5 29 [0x2baf94cb1e9aa2bb,0xae95024db424f9ba,0x1a051a0a520]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0x65d5b60a94133ce6,0x602f2d132a689541,0xb4315d6702691b0d,0x68955d54100d6062,0x91313d672f2d4149,0x2c60541fa4ce602c,0x41fa5ce60521d1fa,0x16ce67241dcd9605,0x6702c2d120d67024,0x7ce7a6513b0d091a,0x960259d137a60213,0x511b25d675a519ad,0xfed602132a13d672,0x281313d6041d132a,0x529d150281369d60,0x160a9529fa09677b,0x747d54158ce08954,0x1369d2a60259d135,0xc39605a2c9139602,0xa95293091a60624d]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 34) (nx := stop_X4) (decH stop_P5 23 [0x5581eb01915982a,0xa0831cca130c3fb]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0x195b60895400d196,0x3672591d1b589543,0x2413eed605a23b1,0x23b13605cab13d96,0x1360ba2531d160ec,0xa577b511b5ca0ec8,0xd254137d60854d37,0xe4160ba2b1d41617,0x64339d9960ba29c,0x1e2daa6706253ed6,0xd1096706817a6724,0x13677b6981570660,0x5415bace6ca05ac9,0x6d8150ba2c941689,0x30fd6023b1395720,0x96023b13d96023b1,0xa449996051fab0d0,0x54160bce2541606b,0xba2fc4160cce2]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 34) (nx := stop_X4) (decH stop_P5 30 [0xcf93c892992ceada,0xa65c161c9a962fa4,0x97c6c70b1061c93]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 32 [0x415b396057d25416,0xd9605c21362d6895,0x705a2c9167251a0d,0x28182d60ba2546a6,0x1a606286a39671ed,0x41320d1a65413d8d,0x281360ec218a362b,0xb1350893b1350dce,0x960ec2132a6041d3,0xa2127d367241f6dd,0x37d5541345d1a605,0x672e91f9d9602691,0x6a39602a3d1d0d39,0x602802d1396023b1,0x8135b68969132a5b,0x5b60ece254168969,0x726912ad96789541,0x23b136028172d396,0xd9689483b95b6ca0,7902529]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 34) (nx := stop_X4) (decH stop_P5 34 [0x12b040697a793a1b,0x8c23289d91503b10,0x2ab94b293b290723,439]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x5 : List (List Nat) := decS stop_W 32 [0x41f8d39670ec2816,0x65d60212a7a39602,0x89836a58955d541,0xb135b606529345d6,0x895400d30d6895a,0x935b6089548a00d6,0x6cc542931a689542,0x94100d6023b70d13,0x6089544900d6089c,0xba24796062b449fa,0x541602ab13e2d606,0x23b38d136fce089,0x82d1a67251f9bdd6,0x555d254165d62813,0x2c9119d9608951b3,0xdab157fdd241dc67,0xd967281dab1572c1,0x6a3d19939672816a,0x8a35b68954135b60,0xe8d2127d368954]
set_option maxHeartbeats 0 in
theorem stop_I5x5 : LevelN true stop_T 5 stop_D5x5 := levelStep_fast (nl := 34) (nx := stop_X4) (decH stop_P5 34 [0x6a4b14a015b4a039,0xfa09ac499cda6bd9,0x7bc8b26b4a7b4194,0x2939715a79]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x6 : List (List Nat) := decS stop_W 32 [0x4130de68954131a6,0xd5b60213b0d7a665,0x2518dd3968954330,0xd2a662b44931a60,0x6817a3960896910,0x7d5136023b1313d6,0x894800db9601fd4,0x8100d67241e2d0a6,0x17a67023b1508969,0x251362d1de60ba54,0x7d8136089698a35,0xd968954100d5b606,0x6028132de67ec541,0x813e6d602c9133de,0xdd81502544de3602,0xb5de672f2d81572d,0x677b5416a6895415,0xc813d96269132a5b,0x1e6d6725415dd60e,29268]
set_option maxHeartbeats 0 in
theorem stop_I5x6 : LevelN true stop_T 5 stop_D5x6 := levelStep_fast (nl := 34) (nx := stop_X4) (decH stop_P5 39 [0xa1cc08a22b49ea8b,0x2a9ecdc70b5b49c,0x397bfc2921a0249,0x5a399a13b962a25a]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x7 : List (List Nat) := decS stop_W 6 [0x2fd5416725416dd6,0x41674d023b136089,0x6725ed5416724ed5,0x725491d6a]
set_option maxHeartbeats 0 in
theorem stop_I5x7 : LevelN true stop_T 5 stop_D5x7 := levelStep_fast (nl := 34) (nx := stop_X4) (decH stop_P5 3 [955299]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := (((stop_D5x0 ++ stop_D5x1) ++ (stop_D5x2 ++ stop_D5x3)) ++ ((stop_D5x4 ++ stop_D5x5) ++ (stop_D5x6 ++ stop_D5x7)))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append (LevelN_append stop_I5x0 stop_I5x1) (LevelN_append stop_I5x2 stop_I5x3)) (LevelN_append (LevelN_append stop_I5x4 stop_I5x5) (LevelN_append stop_I5x6 stop_I5x7)))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 230 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[0,5,2,4,7,6,3,1,8,22,64,54,13,31,57,55],[58,56,27,39,75,45,60,32,11,61,36,29,53,62,41,65],[101,12,46,92,63,71,9,49,25,24,38,95,104,112,37,157],[33,86,150,481,517,94,380,113,97,483,388,400,406,105,30,566],[518,531,229,496,362,476,505,499,85,474,553,399,14,560,405,452],[417,137,144,516,550,379,548,569,621,454,401,564,420,590,409,424],[473,460,110,498,580,673,114,383,475,572,582,394,368,375,774,398],[385,100,521,477,428,372,532,436,557,522,578,418,188,472,155,508],[773,523,511,228,444,446,456,480,520,35,410,558,465,551,125,493],[23,529,370,395,223,396,257,166,363,364,510,369,371,69,403,404],[126,466,497,583,584,575,585,492,685,34,526,506,382,381,448,451],[425,455,714,669,467,537,462,82,463,588,589,701,461,439,216,536],[617,479,616,552,545,376,389,377,484,667,624,539,587,397,412,661],[431,419,779,715,570,541,540,457,458,577,427,504,44,434,438,776],[449,739,524,430,384,413,581,365,415,495,429,596,426,414,146,555],[464,672,490,491,402,226,515,21,93,19,407,408,47,468,367,66],[355,390,242,546,547,542,194,503,507,689,442,96,757,512,556,519],[513,567,528,563,565,722,494,534,571,533,559,760,535,734,525,501],[502,366,576,70,321,391,485,470,373,665,664,135,663,612,611,253],[634,443,601,128,361,459,386,387,613,274,770,143,189,124,630,250],[392,378,393,280,668,271,284,629,233,433,598,440,441,10,269,437],[619,318,777,43,315,633,247,600,538,453,351,549,509,447,486,487],[699,718,489,591,469,488,666,586,636,573,765,435,422,243,568,574],[141,328,347,356,152,327,28,225,761,59,300,471,340,554,527,749],[322,338,692,721,647,793,222,316,42,679,450,764,687,763,320,500],[331,77,374,312,236,151,270,416,349,227,215,543,325,276,478,579],[530,688,544,261,432,411,561,482,696,319,348,421,445,423,129,738],[514,313,562,238,678,256]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0x6a954177062ac417,0xd4170ba2ea541770,0x706294d4177025ab,0x64dda672522d19a6,0xd702c91193967254,0xc54293702513db01,0x96025129335d706c,0x2c913197051308d0,0x52da9414937048d,0x9970a941304db2d7,0xb13aad70a941304d,0x3602479b4d360252,0x13e2d0a70247961d,0xb36028137a597024,0x2815cd3602b1d18,0x95417025491d36a7,0xba253c4177052da,0x199396025162d396,0x6e702816a39602ab,0x492937a70251293e,0xa9a4d4136021]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 107 [0xf0d09109a4d4a14a,0xd4a3b10b3b1a891a,0xc91c912a1c4d4ab4,0xab10d4d9b019b19b,0x202028c0e4d6001d,0x280905d11d7f4d40,0xa3831d2da21d5825,0x9151d741d8282368,0x1d91414144989490,0x1d0ab15d49c1d913,0x40963202acbb6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x54137024791342d7,0x6a7062836a602f6e,0x531d1da6080d2813,0x1e2d67254125d672,0x7e677b5419a67254,0x672541cbd6725410,0xb920d3977254117e,0x7028139901d70624,0x35df9705a2e913f9,0x2e93199a59702513,0xc5413705a518b360,0x70bcea54319705ac,0x1d41370243dcb959,0x9777b541b9608954,0x254127e706ba5419,0x6726cd5422d170ba,0x2fc413967254166d,0x3d702e947935970,0x62ab1399705a2513,0x320d7065413d8d70,404289]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 148 [0x725d2427acbc2876,0x35d3a13acb13a420,0xa945d0a93acb13a1,0xd71d5ba535a90a90,0x54b51c954b15ba21,0xc9101c91c91c91c9,0xa5101ba501ba5101,0x1dda65d55dba501b,0xb4f94075d7391d58,0x5d0135d4b1f9548d,0x89cddba5051ba518,0x11b89fddeddf9ddd,0x59c950515c95c913,0x95d0edd93d976767,0xa1d1ed07]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x9a5970254337e597,0x70fb518b36025eb3,0x4135dd707b54136a,0xdd7025413e6d7025,0x79119e0d70254136,0xcd672ea449da6724,0x6725419cd6725418,0x77b5481672e1d481,0x5413cd6725412cd6,0x3d602513a0dd9772,0x547e13096062530,0x18b360a9541357e7,0x3605c28131970279,0x25177e36025167e,0xc18b3606541345d7,0xda6704a23a81702f,0x70625199a772c941,0x54149672e1d41496,0xaa672e1d41aa677b,7845185]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 119 [0xda5d390398b1d070,0x1eac1d7d5dc5db5,0x10149101d1d02ed1,0x35a313155a05a049,0x9101991991013cc1,0x27f5de1d2e5d9919,0x525206d320203217,0x6d029eb26d16d3ed,0xe1d29129046d2913,0x491491014914901,0xd56d019914ed0149,0x99099166d9915e]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x24dda6706512c097,0x97025103d3967254,0xc918b3602517cd30,0x41370a95461d3602,0xa984d4137063da95,0xb706587e413704a,0xec5413d970895413,0x9396751d25479170,0x6269449397024795,0x197025429fa20d70,0x260d319605a2c913,0xd3606413b0d99706,0x2e9479170269854,0x41367254125db977,0x2ab13b9d9707be9,0x116d364c2460d136,0x70813b3d7a6020bd,0x1d411970ec28136a,0x672581d41197725c,0x658a3096702817a,0x97e254137]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 115 [0xed3b13b13b09f1d0,0x6d409503f5d1fb16,0x9112d02d37404997,0x2e4d222d86d35915,0x217ed42ddc81d32d,0xb6d34243a6d96d67,0x808ed45db916901,0xdd6d0c2c6d8789ed,0x6d23e6d328a52152,0xd1fc07d72ecf6d3b,0x90b3191c62d16a17,0xed81931900d72d31,0x3c5227d52c8a]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0x2c9413702513a7e6,0x370a92521d137089,0x47dd37052d284d41,0x606254335d70a925,0x13b0d1a702541b7e,0x4d70625493d37254,0xe91199a770a95410,0x4791770624796702,0x1770241dcb977062,0x54b90939770ec254,0x51b3608925413706,0x96023aab13997062,0xa95f0d13606c9130,0x9a0960a925cb1370,0x6ca02413dc706493,0x683b9096065c51b3,0x3dd3702b1d418c60,0x606524d309606254,0x5d5417725491db9,0x2c7e13a0d6702]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 112 [0x57437d2904042940,0x9a6d47d10d26839,0x9505120dea1090b1,0x67d5955957d5905,0x77d082dbed590593,0x639539403902d92d,0x1d40202020636363,0x9202025252520201,0xced0120202028286,0x390ba101ba130d1,6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x513f9706529301d6,0x253b6df9097ca05a,0x3597025131cd0970,0x70243dc596062479,0x254129705c24132a,0x4b70ba2541f970ba,0xd251199a7702519a,0xc417706269817751,0x72c1d410a6702693,0x19a3977281d410a6,0x241497a39705a25,0x3a0d70f7d2413aa7,0x23b131960e8d251,0x7e097ca0fb513f97,0x6560d1309706513d,0x109604a2413ecd70,0x49670241dc6702c9,0x6254d1d7725491d,0xd1d977062460d177,0x25e7e13097725490,0x24131adaa70]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 107 [0x5905973a2d60606,0xa4de989206d075d6,0xdeaded0989f0d87d,0xdb2d019bc320dee,0x397d1c2d1901c0b0,0x3139a32a3139a32a,0x7076b0a7d822d59a,0x905050da5d2d81d0,0x2dfedb7d082d2902,0xf95049500fde2d08,0x7d0bf1d2942dc7d0,0x1fd30430e7d291d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0x81fa09706251bfa6,0xd6062450d3997065,0x5854d3096025138d,0x2541770625450d70,0x9772544cd1609dd6,0x2413f8d6065417a3,0x136a606813990970,0x241328dc5d7023b,0x8d99702413f7e997,0x70258d541702413f,0xd254170ba25412c7,0x39672f2d54167068,0x62548afa70644999,0x5129370653db0960,0x7065c91309702f2d,0x414937062449314d,0xa602fc418c60add2,0x659b39a097068137,0xd41360660d130960,0x251308e0974c294]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 138 [0xc679679679279679,0x54f2d08d24cf7d22,0x1a91a92fd1f95454,0x22d18d05a31313a9,0x76b28203d97d640d,0x48d038d28df6d272,0x93930d58d24215d,0x3910989f0de7dc4d,0xd6aca06a78dca68d,0x917b1313fd492a13,0x852a25fd62c24fd4,0x9657a5868d252525,0x840d00d28da23d25,0xa88d28a24219250d,0x2292598df1d233dd,2893]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x29096089254100d7,0x77092d6252977065,0x4118e772ea54a2d1,0x251328e0970ba25,0x49370211d59b2937,0x76251b31a60ec241,0x1382d7ca05c4130a,0xa702b1d132c60628,0x2541bdd670251297,0x12939672541e7d67,0x9602e91f939602e9,0x4135d397024138e3,0x960625490d397025,0x652937a60652930,0xd970a941312db2d7,0x79148e3602e913f9,0x1960654342d99702,0x6065c44936089543,0xc2d49360653d4493,0x30a7025158e36062,0xc7d0231d1]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 130 [0xe93e9309353395c7,0x8b6fd043da8de93,0xfd8fd7fde909ca01,0x2796792ec4209899,0x8d3afd8b8d679679,0x3070d3bfd60d404c,0x39a039a35d8d39a,0xab4043fb053d9a31,0x232380d3dfd01cfd,0x76d250d618d70d23,0x73d437363d0c11d1,0x2525252f8d343e8d,0xefd0602525252525]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0x4cdd3625490d31a6,0x960651368e097062,0x2ddd8136025d4d35,0x813602edd8137a70,0x606ba25419702f2d,0x1378e09772511bda,0xd702509d13097025,0x488e13605a2513a0,0x13dc7025119d3605,0x2413f6dd97fdd024,0x413dc70211b3dc60,0xd70281335d6c7d02,0xa95417007d281382,0x3606ba541597704a,0x2c9134b602ac18b,0xc91309702c9eb136,0x60a92511b370211d,0xf0d791360646b793,0x6a70541fa2c99702,0x802d137a7023b813,2]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 93 [0x580da6363636280d,0x219d13d384809d08,0x910791bffd1b67d8,0xb7d3dc02791085d7,0x8a577d8a60629d02,0x9d060f9890910945,0x528020202020fa03,0xe649d00e8025828,0x220e32471]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x328d7028137a72d7,0x625192c70241f4d,0x8e77024120dd0d77,0x251d4d606ba5419,0x39672dcd581d4177,0xd62449397026918a,0x97026912a3960d2,0xbc91319706529399,0x60209dc913097023,0x9d7d13602c9f0d13,0x3d702c9a2d13602c,0x44931a605470d137,0x970213f6d096d2d2,0x37a0ed70269132ad,0xa670654199970281,0x402d139772529d1d,0xa096062698a36025,0x247913a8e706529f,0x49360654319a1d70,0x241b8e3dc706231d,0x372d6025a3d1fa60,641]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 144 [0xd40e2319fa30e819,0xe59d60e50e42d43,0x131790790f989f97,0x155d80e30fb090d3,0x723683d40ab4047a,0xe295769d0754040,0x7a27a67a267a6509,0xa0d0c19d2040e6d6,0x1010a1b11b134a0e,0x32393d0a10156d0a,0xd2e92323250d3232,0x32d2e922ce92e979,0x9602525252527c1d,0x1c2fa260d42d926d,187]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x1d41370260d134b6,0x8955d5413602c8ef,0x98137089269132a7,0xed0281382d708926,0xd136028137a96d71,0x7028eb1399702802,0x9186d6022ed2b413,0x96062e9413977247,0x218a37a60241cdd3,0xdc9136062533ed60,0x1372e94131a60209,0x25ed54137024ed54,0xc0970654315d0970,0xc413aad970654932,0x97053d413aad9705,0x54165d60659b32c0,0x37a602132a7a6089,0x7028130ed6080d81,0xd247916706253a29,0xa3967cc541da6751,182544]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 147 [0x89dd7d2fa260d42,0xdbb9d3b0d1a9d99d,0x4d9d0b3dc9d4a3d4,0x90c3df9d40e9d819,0xa431d93d62d20ad1,0x69b95b9501539d6d,0x5b38285969043b0e,0xfa6c0e43d250d828,0x7d6269546452d0e2,0xdd6d5021ad817d00,0x7f0eaa788de0e32a,0xd82b3d01e3ad99d4,0x8484283d72d4adc9,0x90305ad034284843,0x109907b10b90b90b,0x5405499099]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0xd13970254172d397,0x65293091a60625a3,0x131a60d2d2449fa6,0x28193d37a725a3d,0x69529771dd541296,0x397726981da67062,0x2546a3970624b90a,0x37a7028182d39606,0xfb2f1d4137062449,0x90970240d8137a70,0x28132a7a702132a9,0x5c541702edd81360,0x417705ad25417706,0x6ad2541770653d5,0x56c170ba25419a77,0x70625c2d177092d2,0xd8e4177062546d17,0x367089254170ba25,0xaa941493702e8e41,0xd60241304db2d704,40440752]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 139 [0x11ed9bb33931395c,0x2e9d9031e421e65d,0x7ac0d3c2e9d3d2e9,0x27a27a27a67a27a2,0x13123d2da2d926d9,0xcb170de1d3131e93,0xd19cb0190cc19e3d,0x35b25b234034ac86,0x424343f9d4c3d41e,0xc9551e391a91a953,0x989c961e9b19bc91,0xe3a59d13a508d8bc,0x49894981e7917971,0x7d5424591e39f3d1,0xad25d2b2d60d4043,6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0x2c94174c2b1d4136,0xd970ba2541b97706,0xa25414b77241b90a,0x13977036d254170b,0x51303dd97026ed54,0xa0d60c9130b09602,0x602f8e413602e913,0x19e479360209e413,0xd370233d4793602,0x269bbd13605c2415,0x412a70bc5490d360,0xa7089541396704a2,0x3a813725429320d1,0x9602541329e705c2,0x460d18c6064315d9,0x36a7025413d8d702,0x895413d970bc541,0x42d70287ed1382d7,0x702541b0d7702541,0x8a31a7725416ad97,25172]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 109 [0x7ad87d2900b02960,0xe2d021da989a9a1e,0x8904dc1eb1e8adca,0x50d1e1644c04c1b,0xd8a8280865630605,0xe42bf95380d07080,0xadc0d8c29ad040e1,0xb67b6bad36761a7a,0xd07da33d47429467,0xb2d13913691694f3,0xadd0d02d341d5b5d,0x2f1e63c2c]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 32 [0x930970529308d096,0x653c2930970652b2,0xc5413702e96c1360,0x70652b43197039ec,0x3091a702541fab0d,0x5b749e2541366581,0x9254135b70895413,0xd296028136ab3d78,0x672559e4167254e3,0x62531d1772569e41,0x2d705a251f939770,0x2541339d70254134,0x5413702c9461d360,0x370a9518b36089a9,0x54bd1b360a9cc541,0xa7065421d1fa706,0x251f9397702434d1,0x370252937a5970fb,0xed54137036da9541,0x3706a9549b370a98,0x79ea9541]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 100 [0xdf7d6aa267605323,0xdadaa76047d23c96,0x147202e39ead09ad,0x4d01004d010313,0xa5fad0ca10fad0ca,0xd1601d7ad3a1eb13,0x975424510616390b,0x2e63636360200900,0x97374525149d22e1,2304]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x14 : List (List Nat) := decS stop_W 32 [0x137052da984d4137,0x999e4137089ea954,0x254342d597052da,0xd31d1360cc518b36,0xb360656b1b3602c3,0x294d418c602533d1,0xfc41360689541370,0x2a7026976d1364c2,0xbea5416026941d13,0x62d7706410a99777,0x1319e9d709ed2513,0x360a925ab13702c9,0xa2e9139a70bce941,0x3997064498c99605,0xa6449309707c6449,0x1bb60651ba9e3604,0x9772e941d9672e94,0xa25481772694149d,0xa59770625464d70b,0x17d25418a6702546,0x611d5293097]
set_option maxHeartbeats 0 in
theorem stop_I6x14 : LevelN true stop_T 6 stop_D6x14 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 129 [0x253202060805df4d,0x82310d0aa74a8023,0x32e4db2bd1bd8282,0xa11a104b011a14ad,0xd442e43bd9a19a11,0x974747262e52e03b,0x5656767496769706,0x2b32b3fc03232532,0x3696a690692b32b3,0xae2d578d0696a63d,0x972e1f93c2d5a895,0x5bd1314bd393131f,10307]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x15 : List (List Nat) := decS stop_W 32 [0x413f3d7024b9e136,0x5ae941373d702e9,0x138bd783d2e94136,0x2413b0d99702e94,0x309606413a1d20d7,0x708130b7a60576d1,0xc1d4816028136ad9,0xd48167028182d672,0x60269fcd18a67281,0x8a32a6026918a0dd,0x3705a25c91370269,0xd156d360a9aed541,0x970269e4d1360231,0x9116d36025402d35,0x3604a2132a097026,0x22ed8136c8d26981,0x4149672c1d414960,0x672c1d41aa67281d,0x2513db77281d41aa,0x702543b6d01d705a,0x5a279139a]
set_option maxHeartbeats 0 in
theorem stop_I6x15 : LevelN true stop_T 6 stop_D6x15 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 112 [0x8a43990784760870,0xc5d231bd8286bd3,0xb0315a1d0d12d0c,0x5a3131382e300ad3,0x7bd3092e090d031,0xd30303a2e5bd07bd,0x212102728bd634e0,0x89bd054327331d8,0x1491491314914908,0x6991bbd31991abd0,96]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x16 : List (List Nat) := decS stop_W 32 [0xc6981360205d8136,0xa674d028136a70b,0x609dd25416702c91,0xc52930960c9e2541,0x932a6064791c3664,0xd783d24791360247,0x7d28136089254165,0x7939670251a0d600,0x13602413d9e60624,0x24793e9e60bc479,0x91a702570d1303d7,0x49b3091a76544930,0x136a95413091a765,0x2838d136a70ec28,0xb1d96751d2e95417,0xa7725ab1bb6725a,0x77b695416705c241,0xd1319706254339d7,0x5a214939a702c970,0x26913ccd60]
set_option maxHeartbeats 0 in
theorem stop_I6x16 : LevelN true stop_T 6 stop_D6x16 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 147 [0xd38d19b2e0192fa0,0x1a91c2e510510114,0x323235a3131a91a9,0x73d8763637323232,0xb8d38eadcbdd2e80,0xbd59e2ee5d103482,0xd07b97021595135d,0xf2e24d676087b957,0xd92d13ed3d03e23c,0x12d34d242ebdec61,0xd9136920d3228dfa,0xd9352d6ad9bbd6a3,0xb018add90d9abd10,0x2a4bcc14b2ab1d4,0x6d2dfa23e27d282a,102425]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x17 : List (List Nat) := decS stop_W 32 [0x918a602bed2b4137,0xd96724791bb67026,0x724791e0d6724791,0x6912a672529d1d96,0x36254293aa1a7702,0x4791373d702c911b,0x9ad9764c24793602,0x25f9e413705a513,0x541d967a9541e0d6,0x3bd6725412bd67a9,0x672698195d672541,0xfb2c9136726981d9,0xae13602c9471d360,0xb7654130c1a70240,0x48135b78954132a5,0x1bd6702e91296895,0x6702e91f967a9541,0x4d10a39702817a39,0xd3605a2c91360243,2921640]
set_option maxHeartbeats 0 in
theorem stop_I6x17 : LevelN true stop_T 6 stop_D6x17 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 194 [0x3ea131fbd90d1ea1,0xb93b9310390d31ea,0x5b9501b93b930cd1,0x2b00a10a00a10ab9,0x72d2b02b0a3d06c,0x25865708c2a3da0d,0xd12cd181cd252525,0x9109151d2cd1098b,0x910910930910900,0x1909ca09ca091091,0x19019fc01909dfc0,0xd0d6aa0d31913d6a,0x575456533e196a3,0xcd53e44d10d43e68,0xd63e5cd44d4cdf93,0x53d3ea354d37cd6c,0x910953d3ea373e3,0x6ceb009ca09109ca,0x1954d63d0eb054d0,0xe140d83d343bb93d,0x3ea2d24201d64d83,22281]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x18 : List (List Nat) := decS stop_W 32 [0x39aaa725c94131a7,0x70bc5450d3605a21,0x481d9772ea5419da,0x3d67065417a772ea,0x8d2512937065293d,0x962d6021293dc60e,0x602127d31960213b,0x5ced1fa62c94131a,0xd725424d31a602,0xea4149d970895481,0x9397725412ad9772,0x2129349d606410a9,0x131a60651b31ae60,0xa653d54131a65c54,0x254132ae62fc4131,0x36a59625c2d131a6,0x41706ba254297028,0xa2695417725e1d3a,0x13ae77206d54160b,0x65a5413977254a2d,0]
set_option maxHeartbeats 0 in
theorem stop_I6x18 : LevelN true stop_T 6 stop_D6x18 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 121 [0x29d1014c074ca3e6,0xcd00d2ab3e70d06a,0xad774d7060602328,0xa296229dc05b70a,0x3b623b0a60a20a62,0x1bcdacdc3e9cd84d,0xdf3d53103a5dccd,0x2a9232323278021a,0x7263a2a9d3e592c9,0x9a8de90758d276bd,0xdc2d2adcdc7d0e98,0xe3d102a012a898c,0x1b3e3e052a1]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x19 : List (List Nat) := decS stop_W 32 [0xd0970acd2541397,0xc544ae1370652932,0x5bd60541dab1360c,0x706541fa0c702813,0xfa9970654f4dfa99,0x65493d37a70cc541,0xd2a708954100d60,0x7911986d70895410,0x97726954191d7724,0x12c4b39706fb5413,0xa602546a59397025,0x53a2931a60218a36,0x836a602c913d3d62,0x97028135ae60240d,0x922d13606253a293,0x3606543a6d09702c,0x2541dbbb70256ae1,0x2ad167254791bb77,0x7774d25416a77254,0x3a0d7025103d1939,0x2c9ab136ca0251]
set_option maxHeartbeats 0 in
theorem stop_I6x19 : LevelN true stop_T 6 stop_D6x19 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 109 [0x232d32316d3905c4,0xf3eaa87387806c0d,0x4eaa14e4aa23d04e,0xfcda9d34eecde8d2,0x1d1ddf90dd44e84d,0xa354e41d0d5d169c,0xec25b02089d4f2d9,0x72027578b628b020,0xad074e0464e5b404,0x4e08a5297036d295,0x14d169cb5a313138,0x740475b701fb]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x20 : List (List Nat) := decS stop_W 32 [0x79359602c990d136,0x6d7ca0ec54137064,0x895416725422d16,0x4d397062c9413977,0x36d2541397062542,0xc941360251b35960,0xd13608ed54136089,0xdeda9541360a9521,0x1373d70a9547dd36,0x624798c60e9470d,0x1d44936089544936,0x3997062b4493606f,0x54137ae6026ed41,0x56c13970287ed136,0x625c2d1397092d2,0x41397062546d1397,0xa360895413608925,0x60bcac4136089548,0xa95cb13607bc9413,0x2e970d139a70]
set_option maxHeartbeats 0 in
theorem stop_I6x20 : LevelN true stop_T 6 stop_D6x20 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 128 [0x6067060702702707,0xaa94edad1010134d,0xb4e29040a4e29aa1,0xd04700dd7181c4e0,0x596847409bd1053c,0x70ecd76d4e86868,0xd03dd760672dd074,0x4e20202023624d1a,0x793a145f4e3af2de,0xd04aa4395c7905e,0x44d143e0d4384d4b,0x20546d074a704a]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x21 : List (List Nat) := decS stop_W 32 [0x9fa0970654793097,0xd60651b399606544,0x8ae5413608954330,0x5162d609ae541360,0x3970624791397702,0xa27913f970626981,0x131a6062519d3605,0xa60652b4eb37cc54,0x954135b625ced131,0xd41197702c911968,0x60bc53a2936725e1,0x5416ada705aae413,0x50dd97702816a672,0x251bae3a0d772541,0x136025cae1362d70,0x955d254137023bc9,0x36a2a602136a2a68,0xd9705454d30c6028,0x9529309772541d1d,0x9ed25813706a]
set_option maxHeartbeats 0 in
theorem stop_I6x21 : LevelN true stop_T 6 stop_D6x21 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 167 [0x1613122c15e3dd58,0x9cd73d425e361616,0xb079907079975cd3,0xb90dbdb935e4dd1e,0x90bb40d4ac345e19,0x63636bad36363dc1,0xa20a620a0568c99,0x5efcd3ad065e55e6,0x64d6c185e2ddf8d7,0x1d1d1d1dd4d95e10,0x1da5e04708b108b0,0x1c92d6c048d0b01b,0x9cd0d09c09cbc14d,0x5e414141414746a1,0xd2774d27395ccbdb,0x5dde9d774d7207eb,0x3279d82034374074,19773]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x22 : List (List Nat) := decS stop_W 32 [0xd36052da9413e0d7,0x5d5dab1360a95471,0xae602570d13a0d70,0x36023b135054293d,0x7b4791360b7d4791,0x91d360247971d360,0x6064493a1d602479,0x206d8136089483b9,0x3b8136023b132a60,0x4139770247959602,0x6294d41397062ac,0x7913604a281301d7,0x6d70647939960cc4,0xa6813097ca02413f,0x13dc705413eae604,0x70628137a70add24,0x9132a606260d1309,0x606941d132a60896,0x941d813608969813,0x2698a8d3606]
set_option maxHeartbeats 0 in
theorem stop_I6x22 : LevelN true stop_T 6 stop_D6x22 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 178 [0x46b181828074051d,0xab46c6b46b46b40,0x40d5e4c5e0202024,0x808f5e080c7c0e5e,0x17b8a1498a180cd0,0x6cd18a41acd41449,0xd4040190190e3d19,0xb3d407dd2bd6ddb9,0x91591c3d40404040,0x744a16e4a06e4a5,0x5a61616161310607,0x936ad81986535a28,0xe0d0402952933d21,0x26e401dd40db6dd4,0xd36e407dd4db4cd0,0x6e40405dd4e0d0bc,0x8404084047cd04]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x23 : List (List Nat) := decS stop_W 32 [0x9359602e94791397,0xe602ab13db602e92,0x54493bcd705413fa,0x813602ab13a1d606,0xca0269132a707b69,0x2c0939775a541d96,0x70205d5413970651,0xc9131970ec254139,0x36027913a0d6ca02,0xfc41b8d683d5a541,0x136d6d2541c6d602,0x218a3dc683d2b1d4,0x10be64c254818c70,0xa6025c2d1fa60254,0xa3d131a702546d1f,0xc4160254137d6254,0x967254e3d196702f,0x693c413977fb541d,0x37a70218a349d602,0x281349d6023c41]
set_option maxHeartbeats 0 in
theorem stop_I6x23 : LevelN true stop_T 6 stop_D6x23 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 81 [0x1495382091d06040,0x8dd7c856e8cc0818,0x2d7c61d98d01b1cd,0x63a239425757606a,0x131310bd14bd2792,0x3059159159313fbd,0x7808203d19a3594d,553858]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x24 : List (List Nat) := decS stop_W 32 [0x28136a7028131be6,0x7025402d396d7ca0,0x2be36025493d372d,0x41602bed41360254,0x41b9aad97751d2e9,0x39703beba2541772,0xd41c6d602410ad0d,0x77251f90ad9702b1,0x99a3970d2dba2541,0x2127d3a0d602e911,0xfc41362ac4131a60,0xfa72511b31a6d6d2,0x460d1fa70254e4d1,0xf9772c941d9d6025,0x94119bad770fb251,0x772e94119e0d772e,0x954139770254172d,0x970258d54139706a,0x921d136068d25413,0xf97ded2c9413602c,0x47d54136ca02e913,0]
set_option maxHeartbeats 0 in
theorem stop_I6x24 : LevelN true stop_T 6 stop_D6x24 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 93 [0x9dd9dd34d7c7387,0xcd71d6906920d069,0x1a891a2ad66e52dc,0x94d4dd1d8d40403d,0xa7d10fb1a89a91a5,0x96279626791624a0,0xd94d52912969d012,0x93169addb9ea69ad,0x986e091c76e3933,0x77b766d077c51570,0x7a6e96e0]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x25 : List (List Nat) := decS stop_W 32 [0x131a64c25413b0d7,0x37024becb1362698,0xd413a6d7ca089541,0x702549b3b6d70211,0xd41d97705a251f9,0x359602fc41367254,0x607bac413602698a,0xbcc9413602c9cb13,0xb8d605a541373d70,0x3d2fc413602b1d41,0x91a7023cc2d1368,0x25435be6541320d,0x12dd66be08954137,0x77062546a74dd254,0x95ab13607be62541,0x6d602e941342d70a,0xd2b1d413602fc41c,0xd1702413e2daa7d6,0x254d1d3977025402,0x8be625418a31a706,9235]
set_option maxHeartbeats 0 in
theorem stop_I6x25 : LevelN true stop_T 6 stop_D6x25 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 67 [0x4d2019c8d2192023,0xb6e4a891d0808dd6,0x106082970290fa70,0xdaa75c0da1d26d2,0xd1adcdc6ebcf931b,0xd6087401abdd1abd,0xcad62d3930d71dc6,6182]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x26 : List (List Nat) := decS stop_W 7 [0x43d602e970d13f97,0x254132a1a7024793,0x131a7254e4d131a7,0x6254132a5b7652b4,42581523]
set_option maxHeartbeats 0 in
theorem stop_I6x26 : LevelN true stop_T 6 stop_D6x26 := levelStep_fast (nl := 230) (nx := stop_X5) (decH stop_P6 18 [0xd230d10d26087d2d,0xdb0d29d9a1d95d24,32985]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := ((((stop_D6x0 ++ (stop_D6x1 ++ stop_D6x2)) ++ (stop_D6x3 ++ (stop_D6x4 ++ stop_D6x5))) ++ ((stop_D6x6 ++ (stop_D6x7 ++ stop_D6x8)) ++ ((stop_D6x9 ++ stop_D6x10) ++ (stop_D6x11 ++ stop_D6x12)))) ++ (((stop_D6x13 ++ (stop_D6x14 ++ stop_D6x15)) ++ ((stop_D6x16 ++ stop_D6x17) ++ (stop_D6x18 ++ stop_D6x19))) ++ ((stop_D6x20 ++ (stop_D6x21 ++ stop_D6x22)) ++ ((stop_D6x23 ++ stop_D6x24) ++ (stop_D6x25 ++ stop_D6x26)))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x0 (LevelN_append stop_I6x1 stop_I6x2)) (LevelN_append stop_I6x3 (LevelN_append stop_I6x4 stop_I6x5))) (LevelN_append (LevelN_append stop_I6x6 (LevelN_append stop_I6x7 stop_I6x8)) (LevelN_append (LevelN_append stop_I6x9 stop_I6x10) (LevelN_append stop_I6x11 stop_I6x12)))) (LevelN_append (LevelN_append (LevelN_append stop_I6x13 (LevelN_append stop_I6x14 stop_I6x15)) (LevelN_append (LevelN_append stop_I6x16 stop_I6x17) (LevelN_append stop_I6x18 stop_I6x19))) (LevelN_append (LevelN_append stop_I6x20 (LevelN_append stop_I6x21 stop_I6x22)) (LevelN_append (LevelN_append stop_I6x23 stop_I6x24) (LevelN_append stop_I6x25 stop_I6x26)))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 839 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[0,2,4,3,1,5,6,8,7,12,22,9,10,11,29,39],[13,32,41,24,31,25,23,36,16,46,27,35,44,17,14,38],[33,40,62,54,19,52,48,34,45,37,26,15,20,47,55,43],[64,72,58,30,21,49,42,65,50,68,57,53,81,66,75,51],[71,18,67,70,605,73,28,94,111,85,260,120,131,117,125,96],[1848,121,505,92,132,1027,842,155,201,2008,107,153,105,158,362,1345],[129,807,1169,240,181,76,99,213,168,794,249,115,232,224,100,420],[1185,187,63,1752,476,487,1209,818,69,118,89,152,183,82,856,243],[229,225,741,985,1009,145,712,1032,828,831,59,930,140,796,662,93],[673,462,509,1098,138,434,789,1780,1073,170,640,95,1138,510,506,162],[732,86,413,230,851,1369,171,881,586,1097,1142,721,923,1041,713,161],[128,656,1170,532,680,77,197,79,1154,235,84,104,906,114,1153,264],[1070,1031,876,337,164,709,361,746,776,715,592,191,387,803,198,1193],[393,872,1147,1669,409,862,849,981,932,833,1006,990,1416,521,986,663],[925,1346,1779,720,1309,1564,606,457,454,456,437,900,591,758,1002,943],[710,1123,435,1357,547,372,1376,694,742,1162,726,1083,1178,468,1561,996],[1150,779,508,491,1135,1455,1167,534,1054,954,573,1191,489,1042,1364,731],[612,1196,927,784,150,1023,466,1343,572,1190,762,863,1062,802,207,840],[753,1115,546,526,512,514,1052,974,180,574,778,560,499,408,1498,173],[141,1103,453,433,455,835,775,723,561,1454,1033,1085,1090,1966,1662,511],[1168,708,545,879,1159,1372,214,658,934,576,563,548,860,953,668,689],[1152,276,389,933,907,908,379,645,909,922,850,782,701,182,395,580],[838,406,995,874,486,381,760,304,1130,1081,994,903,938,914,1174,984],[962,219,947,676,1080,450,536,1066,1857,220,1883,1111,217,1182,1053,484],[896,1075,989,228,911,1104,1938,126,999,1109,522,1157,1012,1045,1633,541],[1039,330,885,1048,942,1116,1028,90,184,108,638,280,122,154,528,529],[1505,764,964,392,966,1077,761,1206,1015,841,444,1087,583,480,820,383],[384,1236,834,368,1227,1149,664,1736,1318,1737,551,441,1661,825,498,375],[590,377,702,634,1370,703,365,549,259,651,1491,569,1253,822,414,1239],[400,798,1708,827,478,755,1071,1072,633,481,939,654,620,1242,980,402],[1274,130,1439,1440,1531,1469,597,391,804,637,464,641,1084,1447,552,1791],[405,1074,424,1485,970,432,1573,550,460,659,642,627,523,452,1049,1575],[386,1124,1706,1471,1261,948,607,743,1194,644,1796,1444,174,1397,517,750],[1008,1738,1105,363,1140,748,602,1846,982,969,124,795,463,826,524,752],[916,1587,245,677,553,1339,1841,209,593,251,136,1807,1195,516,234,496],[733,613,734,1808,556,543,1118,737,1024,614,1177,1119,738,1025,740,1026],[1164,771,1329,684,685,1993,1945,1125,1156,1188,1279,1136,527,765,445,495],[1555,848,853,106,285,611,945,1979,1514,554,1313,770,428,1061,475,557],[1250,792,513,800,783,1393,426,587,963,133,600,1516,1451,565,650,237],[1275,436,502,412,837,1443,681,997,875,571,1674,281,470,1964,1155,639],[1034,1310,1513,814,497,195,1127,581,396,707,113,886,1243,1063,1668,610],[670,728,763,912,442,1284,952,846,1926,768,473,1091,582,895,373,461],[1151,812,1643,568,570,588,1692,1374,1040,469,724,359,369,1496,695,629],[1340,1205,623,544,286,1874,595,744,704,519,754,540,816,1728,815,1107],[873,427,1096,730,788,482,687,648,688,649,718,727,729,706,937,492],[904,503,1108,1431,894,1003,467,193,672,1749,1327,774,836,1588,665,919],[1291,1110,628,1068,780,844,845,893,719,165,350,1822,1050,931,472,859],[973,773,459,91,918,1065,821,747,968,1144,882,364,817,223,1559,1436],[735,575,385,374,809,888,119,485,1975,880,1509,1463,965,1101,1102,1141],[854,855,144,1069,988,1092,1093,1059,1079,1094,1095,1060,864,1726,1433,555],[263,1117,892,1197,891,262,1076,101,465,847,993,1179,438,852,1172,1173],[451,1029,926,700,1018,917,1165,1166,1464,691,1856,1925,275,866,868,1254],[1067,861,148,1784,210,935,902,1019,992,946,1506,977,483,287,843,1000],[1849,972,1100,376,1088,1021,1510,1550,1297,1192,1184,1005,1036,857,793,870],[924,1161,1001,258,525,1112,1186,1176,1145,1114,1131,1189,341,1133,1134,1139],[1113,1132,1175,1187,1181,1730,507,756,421,382,449,431,1631,390,146,371],[936,1014,407,1944,1755,616,1963,1293,1295,1652,1707,238,1711,1532,1457,1806],[329,403,1386,518,781,971,1281,615,630,813,1673,682,690,1437,790,74],[791,1427,603,504,448,103,1676,401,366,367,458,1572,332,1705,339,697],[1985,1007,1394,151,950,1570,1548,1476,139,1888,397,625,598,535,211,1207],[1632,283,604,751,722,901,1326,799,1352,1604,1219,1855,1725,832,956,1483],[1035,1754,957,1623,309,279,1821,958,736,1148,1959,311,1354,1435,1584,961],[1418,1658,1798,883,585,1058,787,490,1198,218,80,357,479,303,823,1936],[626,1089,678,631,1298,1280,1591,632,1271,494,515,579,261,1396,143,388],[123,1619,1536,208,1046,1120,717,1044,584,562,1381,566,567,344,1260,1729],[1837,1456,596,983,1004,671,1290,711,1308,643,1249,488,1654,716,725,542],[306,1793,674,1411,777,1606,1353,830,422,317,1829,1258,116,370,248,135],[667,1244,1401,188,1518,1553,1556,429,1629,1630,635,1265,1420,1278,1324,1494],[967,1438,538,250,661,696,757,609,378,577,102,1879,1719,1146,621,1809],[1603,578,1247,619,1106,1389,622,669,266,537,410,769,1528,559,652,915],[1217,745,819,785,425,1289,1338,899,766,1815,1292,1921,714,404,1390,920],[921,1016,233,159,446,156,998,1977,810,858,594,1624,666,1687,1803,78],[940,692,336,342,269,1442,1210,1246,1333,1474,1616,447,1685,1590,1859,301],[1788,1082,1885,1240,530,1256,1843,1257,200,110,1429,675,346,411,949,1987],[679,471,1423,1316,1237,1238,394,1650,1490,255,1202,1586,1367,1368,1574,1578],[1976,416,589,739,1137,1255,1428,617,1789,1797,1426,1183,1126,890,1782,1283],[1248,398,399,380,1128,1078,1199,1129,865,1377,1598,345,1794,256,1020,618],[1266,418,1795,1826,1941,1482,829,267,887,314,231,889,1671,1889,1163,1414],[1038,439,991,1030,1043,767,2002,501,500,913,811,1751,477,867,1759,898],[1757,1760,869,910,897,1758,1051,1690,941,693,417,660,1057,1086,975,801],[976,1873,646,1814,531,824,1056,290,1445,647,564,1350,871,189,657,1858],[1013,1927,296,558,987,805,443,797,806,1011,601,608,1830,2010,1869,1160],[705,978,1017,1450,683,1180,786,1047,1010,979,928,951,1915,929,808,333],[1541,698,699,177,196,1811,343,1542,1785,1360,1171,960,61,1356,1640,423],[955,944,533,1064,759,430,1099,520,1143,539,1055,1441,440,474,1121,1961],[877,1601,878,1639,772,1022,636,884,686,905,655,599,1272,353,1799,1800],[959,624,1802,1225,1980,749,415,1408,653,1452,1698,1653,97,1158,1037,252],[839,493,2016,1122,419,1720]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0x541f987062541298,0x3762542931a77062,0x1d3a41380253aab1,0x702a4d413f97025e,0x4936a70247931959,0x7025490d35970241,0x8b39a702518b3c9d,0xa70206d541370251,0x546b137025490d3d,0x970251290a3970fb,0x79131970251f90a3,0xd702e9470d137024,0x79130b7024791389,0x24791319f3d8024,0x3197024791319998,0x5a546b137024afd1,0xb9705a2513199a80,0x2546c1fa702518b3,0x1309864c54135970,0x4c254132c704a654,0x8130b702518b34b7,617]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 364 [0xb7d02c7d89b7d190,0x7dd7d55e890a9089,0x5e190a90195a51de,0x893189f7d1891896,0xc21f8975e108d891,0xb800b808018985e1,0x3095ed21f8080800,0x5e1993d839818030,0x934062d70819818a,0xa3d0318d091b0933,0x40204b3d00903093,0x1674961616167496,0x343094b5e5961616,0x59459409c5e40959,0xed5ec3d390c3d593,0xd0807c3d40c3d0e5,0x38d082502506c028,0x3c0580d3d8048d8,0x700b73275202058d,0x5ee3d2772d37368d,0x661d1707006e307f,0x71616e71b71be21f,0x9378d53d0d78d676,0x7070ca3039307433,0x388df3df21f07073,0x16d9163a162b4964,0x931891398d189616,0x83030303db30308,0x1026e1004da8d491,0xe3130d114dab1490,0xd18b30d146e5136,0x497030d13130d13,0x8d7131f031f302b7,0x56e7170305a0490b,0x1712766e17291c8d,47765271]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x9416026954191d38,0x19702c941396702e,0x293db09802e91293,0x9370254cb1370251,0x253a293706253a2,0x9d70cc53a413710d,0xc9413d9702c9413d,0xd702c941312d702,0x513f909802c9413e,0x37025bfd413702ea,0x54dfd137025cfd41,0xd380254cb1399802,0x3a41b9807c2541f5,0x251293b90987025,0x2930970626952937,0xb7d53a4137025eb,0xfd4137253a4131a7,0xd707b53a4137025e,0x41304d702c9413e9,0x2513b9f90980a95,0x3d970252b13f9098,378177]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 332 [0x4d76e04231f80e8d,0x6eac2331f08af8d2,0x40d09dac208a40d8,0x540dac40d96eac8a,0x5619d5a6edaa934d,0xde0d265b6ed3dda,0x121431f23232392f,0x2d182d1750753907,0x9d39d313129dc7d8,0x30303059d531f104,0x529845080808080,0xa01aa6c6e546569d,0x6eaa6aad6e0aacca,0x644d186aa6f6ecce,0x38654d86298679d4,0x546529569d052946,0x868e917e89d8607e,0x6829683a83a86863,0x1096091609dc6829,0x9370760960929616,0xa9280874748407f,0x1f92d599d064d0a9,0x3b9da9d1017e1063,0x54d9dc9d327e174d,0x8080808029707071,0x4072a31359d12a80,0x71d02a037e2a0743,0x4d1862a071d071d0,0x54d862986731f464,0x31f4884d18647e86,0x57e0198494d82988,0x7e1677e0931f67e8,0xe6a31f6961696088,0xb31f66997]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x597c7d02413b90a8,0x256c130a7065418c,0x1d1374c253c41370,0x53d5413d9702542,0x412c870253a41998,0x34b777b541570625,0xd51293097025129,0xb70259b2930970c,0x5461d3f970a95413,0xf97025f0d13f9702,0xa2d13f97025d7d13,0xda702e9413597025,0x25ab1319702e9413,0x87d70247913e5d70,0x7d54131970247913,0x319706543195970b,0x4a281319707b541,0x3b90a7025413ffd7,0x254cb13b980211b,0xb16d37065413d3d7,0xbc54130a702518]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 365 [0x491414b7ec31fa7e,0xd071414144914db4,0x5353535357307301,0x1fa7407429075353,0x526fac7e6d31ffa6,0xd7e22a58a502a0a9,0x8ef7e1921951de7e,0x19f7e18ea9e9d190,0x8ef31f37ee31f28e,0x95a58e0ad48ef9d3,0x95a78e68e2ad1ad7,0x3020d930f90795a7,0x23ad02bc12121210,0x88e1192911922920,0x42119041f419a5e8,0x84d1944d83981819,0x954d803980819818,0x9069d401908094d1,0x90d6e601940141f1,0xea0750d0193098e1,0xea070eaa4d0703b0,0x6eb8ea8e5bb4d05b,0x3930705bb4d05b08,0xe34ad073707a2d30,0x7070ac307016e7c8,0x3073707d8e303930,0x7030305ad304030,0x7070e8e40b8e241f,0x73937397374738e0,0x2392393737373732,0x9f8e10923232ca3,0x90c90910341f1291,0x16ad01010404140c,0x922b09490921010,0x5e00a020909e6096,0xa400a5919ed]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x13a1d802481332d7,0x200e54137025421d,0xd310e70251d4d360,0x25413f9d7025461,0xe5413702541320e7,0x2581d413e7d80230,0x1e3d670247911970,0x3987254191d67254,0x31d139604a254119,0x93802541326d7025,0x54129380f7d25412,0x702541308d7063d2,0x129309702512937a,0x13702541318d7025,0x4aa95413702540e4,0x43197025eb13f970,0x2511b319702540d,0xe541370cc5413197,0xd702560e41370250,0x18b3aa7024149332,0x2531d13d97025]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 402 [0x616161629193d616,0x5157951515150408,0x9e9b79b79b79b751,0x109b717107441f2,0x8670739e0541f171,0x81884d1944d83981,0x32092ca323909819,0x40949e2092439092,0x951515f951515152,0xd208ab2d04641f22,0xc59e050203c0ca7a,0x4d54a04a5493c203,0x958ad0d4d54969ec,0x9e79e04950741f54,0x1f0795a841f59ad4,0x95aa41f5badaad94,0x68795a795a5e8d07,0x99e5daa989eda268,0xa79265da56b9ea9e,0x717123232ca3232b,0x1911930101307171,0x2919119c9e413931,0x4cad191193119119,0xdd9729dadd9e3119,0xed9dc9d3d9e9e1ea,0x20260272302f92f9,0x2a02a043902a0bc,0xfad0ae8080808084,0x4829829191ae8184,0x302ae30f9081980,0xd930297282822903,0xe30393041a030730,0x303030c41fb41f3a,0x41f6f96096363636,0x6161b16396036f9d,0x1f7a3f41fe41f090,0xc2c53b2c7a303005,0x2c4ae6151f2c62cc,183494]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x130ad826954131a7,0x2f1d4130a70254cb,0x31ad7022b4130a70,0x7253a41e0d702541,0x1b91987253a41d97,0x2541b90939870254,0xc1370c0d546b1370,0x702581301d702546,0x3d31970254318d59,0x25471d31970254e,0x6d597025491d3197,0x253c418c7025432,0x399806541320d098,0x2ea53a41802546c1,0xd177025479119870,0x1293990987025490,0x211d513f9098025,0x41319806253199a7,0x25450d3197025e1d,0xb137063d546b1370,0x2542ad137080d546,0x706253c4180]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 301 [0x7473959310bd3159,0x1f0921ea1bd251f0,0x968c3b6fa6209235,0xa25ae6451ffa6fa2,0x2a02a551f60d2a02,0xd52a560d651f60d5,0x1f7c2a02a60dcb60,0x7c27c6ae851f2a75,0x952a7ceb7c62ae4d,0xc0a9592d58a50a,0x7075a51f0da6951f,0x9029039071071710,0x2a0402a7ae2bd02,0x4d30393078ad0704,0x70708ae4073707f,0x7407070d47047aad,0x4343434343434b94,0xaae010189ae0b51f,0x5074717173bd1bae,0x5cb64d0c51f50a90,0xcae050c054bd0b2d,0x6c005de5e0d51f8a,0xd07906c02dae08a0,0xeae08a005d08a005,0xef92faed9f9d905d,0x13be0592be1be00b,0x154145bd4be1727e,0x930705be4b4d4b4d,0x7ba7797806070703,0x96b9577957576bd5,0xbeb96be5b95acb5b,7]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0xb25417725419ada7,0x9706253a4139870f,0x43ad13970253a813,0x80c0d25413598025,0x3c4293806254139c,0x7025f0d129370625,0xd12937025d7d1293,0x253a41314d8025a2,0x13d980253a11b370,0x8062c941370253a8,0x13b2d80a92541399,0x1d02e941370a9254,0x191a70246b791375,0x3706254493725413,0x5424d3702590d11b,0x3706254eb3098062,0x625419b38062549b,0x254137025818b370,0x498705a25417036d,0x62ea5418707c2541,0x707c2541aa870]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 391 [0xa5f51fec5fae51f5,0x5ec161f061f578ef,0xf7bd2fa5ec5fa5fa,0xb0a2620a20dae261,0x20a8be20a20acb2c,0x80229d361f80a24a,0xda838d0864d08080,0x7108080808085808,0xbd31289589719701,0x737076304907058,0x9be074704079461f,0x339408473706079,0x4d53030303030303,0xa134d1561f9cabee,0x1aa16119de7dfc1a,0x5d1299bdbbe131aa,0xbeaa120d01048141,0x941943948abd291c,0x8b198abd2911d193,0x5b0bbd5bebedbe5,0x4ad075b05b05bcbd,0xf316a70760ce7fbe,0x6a311ce6a761f661,0x32ce606363636363,0xb030303030303636,0x861f4ce3ce13ce12,0xe961f13149149161,0x19b61fa61f1045c,0x1981d61921d19019,0x11941930d4190197,0x9390960961901942,0x6ce31d3460963960,0xd303293031d377ce,0x26aa9c61fdbd2331,0x26a25cb26a8ce26a,0x92a966a24a26a9ce,0xe96d61fb968ab96b,0xe95e95ae95e95cb5,0xa225de61f225dace,0x1a025d1a25d21]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0x10abb772541b9da7,0x97725410ad977254,0x410a3980241b9aa3,0xa38062548a370625,0x25eb129370625418,0x3aa80a9254149380,0x925419b380a92541,0xf980a9254139c80a,0xf999098063d25413,0x706254330d702513,0x931959805a247913,0x5a2ea5413802547,0x8b3702513199ad98,0x62531d3b97025149,0x5c5413706251b360,0xb9705c2541359806,0x4ad13d3d806254fa,0xc806254132a80254,0x54e4d13806254130,0x1a805ad254137062,0x625481386254813]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 430 [0x558e69071f5f61f5,0xd695271f05171fec,0xa24a26950569599,0x200d020a2ebd00d0,0xa371f20a200d020a,0xeae20a2471feb200,0xbbce20a8be2ebfbd,0xe5571f0a2eb2ccee,0x771fa9e05671f0dc,0xceece971f871f0a5,0xb71f2a71f0de00af,0x71de720a035d0cd8,0xd274d62c71f621cd,0x7d28c21d71f623c2,0x132de080d71de49f,0x33cd032cd0153010,0x4d2d3434193de030,0x71f44de29434fad3,0x1d194848690d419e,0x33de637145d41948,0x655d76295de3a306,0x736736763749361d,0xd7073f71f734cd2,0x1f462d27437388d7,0xe5181f3c932c9208,0x3030308de7de9c6d,0x655d169de6303030,0x16161616163a1ade,0x281f79b39b7219b2,0x2381fcdebde9b19b,0x1f21581f481f2121,0xcd29b231781f6368,0x1fede2ededdeb3d5,0xe16910ee2fde9b88,0x1697cd312ee6cd1e,0x981f6915a1693169,0x693693bde136963b,0x2473693693691693,0x430365d422be2d13,0xb74ee3b2b993ee01,0xd79909975a9990d3,0xa88cd01430180198,0x84a08083875d798b,0x9131f7d995ee0879,0xf3acd6ee18cd9cd9,0x7801810179971a81,626709]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0x2541370653d54137,0x8092d256c13706ad,0x434d370625460d13,0x6254f4d39980625,0x2d1370623c413998,0x8062546d1370625c,0x359804a2f1d41359,0x89254137080d2541,0x8138089254132a80,0x24149b9397089254,0x9397025449593970,0x253c41397065419,0x1d397025f1d41397,0x25417ad39702541d,0x139702570e413970,0x4a2418a370252b4,0x935980280e412937,0x2a4d412937062542,0xd198025490d29370,0xa54cb13802541344,0x702413b9aad9802e,96618515]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 418 [0xf7eec81f1fa1b81f,0x141fa1618ee61d81,0x14e81ffa15a12916,0x1aee9ee791bcd1ba,0xd14a51491d31bcd3,0x385dccdf81f179bc,0x636091f81093bee1,0x191f5815cee38353,0x93e93e93e91e93e9,0x344943e93e93e91e,0x91f1291fb9539b94,0xfe3feeeeedee12c3,0x5491f1fe312c12c0,0x171691f2c1591f51,0x4fe3fe2fe19b791f,0x891f0104319b19b3,0x868786431991f9b1,0xbaa91f4a0d4a0d47,0x5fe79b91fa0d4a0d,0x74f9dcde2d4676fe,0x8484848480808080,0xf794ac91f8fe7fe0,0x95d4e91f9fe20d91,0x48480808afe65d42,0x68080676998f91f0,0xf996848780bfe868,0x9605699e05ba50a1,0xdb49b90b9505b95b,0xcdecd51a1fcfe505,0x85b949dfe0cd549f,0x950508569b9efe52,0x5affe50a5d079ab6,0x828952895890dd50,0x5fa85fa585858585,0x63676862a1f76fa2,0x121212126d9676d9,0x119897189521212,0x21212121212890c9,0xc44c070170701074,0x1f100f000f517344,0x4a1f200f97e4ae3a,0xa61500f400f300f6,0x629616e]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0xb097092d2541fa7,0x704a24132a705813,0x1d4813702c1d4813,0x702541d1d3d98028,0xc941397702410a99,0x970254114d397025,0x81b939702511bb93,0x980254150d397024,0x71d370211d512930,0xd02c941370253a4,0xf909702513f94b71,0x543b91959805130b,0x3dc602543192a702,0x24139aaad980241,0x909802511b3b9bb8,0x25418c4b7062543b,0xb130b70658130970,0x25f1d4cb138054c,0x24d370254136a598,0x54136ada810d0254,0xd1380254854d3702,2443348]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 364 [0xa3700f12a600f12a,0xaab2a12a12a32a12,0x98286027800f2022,0x18381dd4993d8283,0xbb57b5d5480b2dd8,0xbb57900f57295757,0x593dd01017295757,0xa2520acbc5d4dd2,0x80a20a25a1f520a2,0x5e956d3d8da8da85,0x1f5a00f5fb5e9528,0xda55dd65065f2d6a,0xab00f0606565da05,0xfb0fb0d5db00f0b,0x35fbece0fb05a7ce,0x808086dd7a1f73ad,0x10101010102a8080,0x5d30c903a33cd010,0x90107dd607cad101,0x9780e5d8c00f704c,0x8a1f38dd1b09a1d0,0x9a1d090aa1f9a1f,0xa1f099dda1d09a1d,0xa1f309d00f1ba1db,0x1b3093093add09c,0xea1f015aeda1fbdd,0xf295f00fe00fc7e2,0x3600f76260b1ffa1,0x7bb6a72b1f1b1f37,0xc2d0010f09376adb,0xd010110f0910cdd6,0xa40c9010740707ac,0x104304044c0c94e,0x210f3b1f01010101,0x8282828ddd04310f,0x510f8410f282b286,0x787814b1f28610f2,0x501017878171]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0x1d370254150d3d98,0x1499939702590e47,0x980241aa99397024,0x6b293702ea512930,0x253a43b95980654,0x91370253a43b9da8,0x4a247913708ad247,0x9702a0e543195980,0x254493598062543b,0xb97062531d13707c,0x65c543b9706251b3,0x81fa80623c43b970,0x2541320d1a706254,0x4d37025139a09598,0xa7c2813710d02546,0x370fb254139ad804,0x541c0e3702541b0e,0x1939770625429702,0x7c258139702e941,0x2931970248199397,0xb702e94129370625,6444093]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 381 [0x5b1f9afbd5303032,0xd5b92a8080808080,0xfcdb95b9525b9503,0x151a56b1f25851a,0x12124bc21212177e,0x36363699d710f012,0x3636363636363636,0x1491655d16764636,0xe6ea626816161616,0xf7b1f12c189e19d,0x12c12cade31b9e81,0x2c1f2d5153a8b1f3,0x10f6167ab1f19b1f,0x16161616d91a10f9,0x17cd6910f160ee16,0x1616161616161616,0x198dedd991311cd4,0xdd1c10f3010fb10f,0xcb1f3bb1f131a99f,0xa1385eeb1f1adb1f,0x16fb1f1291a33bd1,0x5154a5151509d10f,0x2967676768786751,0x64343464731bd397,0x5353535353536434,0x5d2a9d8921926253,0x92b7d258925e10ff,0xf0020f0f10f8928,0x2816d2020ca06d12,0x9959928da8282868,0x2220f325252da252,0xd0323232323320f,0xb020d900b0f0de,0x161655d167620d92,0x16161610ed61616]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0x1c370252b1293098,0x2ea518b3702e941,0x13598024130ad0d7,0x541332d5980fb254,0x6d37025eb18b3702,0x548b4d1380269415,0x5d80241328d99702,0x99d0d8024130a99c,0xc0d25417024130a,0x1da7707c2541b987,0x3770258109772548,0x67d293702533d429,0x7025461d29370254,0x1301d80254b4d293,0x2513aad09704a254,0x309802e913199a70,0x2414930980625449,0xd3702413dcb9704a,0x53c46c1380625464,0x3598025132c4b702,0x2d1366d80205d541,0x7b695413702542]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 321 [0xc2024c02721ed636,0x90c1f3e93e931e94,0xbd3935dc5d43ea32,0x1ea64ea0c9e97031,0xd135903030303030,0x81717997591593c8,0x20f420f391991787,0x591c1f4594593975,0x70a3c1f420f2c1f3,0x9258952320aea74b,0x92620f28925cb528,0x92a92a9892620f28,0xd09906968a669626,0x1ad99820f5720f2e,0x909926d509950990,0x1070992996028a29,0x1212121270701070,0x8212121212124212,0x2987e02902bd686,0xc1f171d910290607,0xd5cbde3df3d14144,0x90963634ed116d3e,0x4d4963635ed04d64,0x8e131b1309a1d360,0xf130a7e6c1f5c1ff,0xed12ba20f7c1f920,0xd31c20fb20f6ed16,0x1541414914914961,0xbee1313148c1f7ed,0x8e1d20f31c99c1f3,0x1f4394c9094ac1f1,0x10f71d042ad592bc,0x5971d8ed471d593,89]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0x9da774d0254136a8,0x72541aada7725414,0x541d977080d25417,0x80254b9593977269,0xd413970626954139,0x802ac4130b702540,0x5479370a925413b9,0x9380625449fa7062,0x531d137ca0269414,0x706254137a810d02,0xd413d98065139a09,0x80d269813702540,0x1f90977025129097,0x977025423d177025,0x25419397025419c3,0xb397065415939706,0x2518a3097025419,0x2e94137065293096,0x9705a25479138ca0,0x2449399706543199,0x624493d0d706]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 500 [0x9f20fe20f53b5b2c,0x5f9db99ed5054a5b,0xa5b90b9aed50b950,0x50ad1abed5051a54,0xec1f1a5dc1fcc1f0,0x992575d21a01a505,0x599924a299259952,0x30f7c59eb597ce8d,0xddebced7c130f590,0xb597c36deb7cded3,0x95fc1f056956959e,0x330fb9d230f59056,0xfe8430f46deed0dd,0xf56d8530ffed59e,0x139a080808085923,0xd39a393630f19a29,0xf299a39a19a39a0f,0x912d1f191d1f10d1,0x3636363636361411,0x363632fd3d1f1fd6,0x13b93b931cdb93b9,0x30fb9830f3730fb9,0xbdd63b93b94d1f39,0x5153aa30f5151515,0x59c30f2918cb30f1,0xf294fd3fd5d1fc9d,0xf16d1f5966d39d30,0xa1095ce109129e30,0xfd68d1f5fd17d1ff,0x277927fd0301fa16,0xf787878787f30f8,0x89287878fd829804,0x9f5d20892602cb02,0xfd60190140f08928,0xa699021901901909,0x5252528999269925,0x26a2240f62b1d6a2,0x496a20ecd340f5bd,0x94954950549505db,0x4921901908b19501,0xd2060276d72d9602,0x11ed6dd7897497c2,0x76d289729440f729,0x9540f789789776d7,0x7ad1ff5d9d1f8978,0xd1fbd1f0ed171c2d,0xd2892bae8bd1897c,0xfd2750d2108d89af,0x7432c1d2c1d203bb,0xf34388d734373c9,0xf37492fd34303764,0x636add1f37ecd740,0x26b941db961616b9,0x645eded1f67a6b96,0x617cd60fe16f96b9,23159137]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0xaa99806241493998,0xd02511b37062413,0xf5d3764c54130971,0x7025132a09706254,0xb3d097080d581309,0x9702581309705813,0xb139a098022b8130,0x397702546c17025e,0x54130d397025418a,0x39702ea414939702,0x5412a39702541d0d,0x1397025410c39702,0x25411b37025434d,0xf909706254293aa8,0x5a25413b9806513,0x1493d980258134b7,0x702ea81309702ea4,0x4813998065418c09,0x13706254d1d37062,0x62460d137026956c,0x254132ad980]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 388 [0xb96b94b97ab943b9,0x1a51a461afd1f61,0x108b10503030303,0x1010101010afd101,0xa803636096363636,0x602b60296090803,0xf0280808840f2dd,0x239622b092808261,0x1209239609609209,0x5a25cb0892109109,0x79ab0ab892cfd892,0x86d52025080d0790,0xca506c0dfd079ab2,0x1e1fdce5050e1f20,0x25da569ab5695fb0,0x835d5ab56952e1f,0x40f6fe020d803e1f,0xb299580efd805a29,0xe95ab2992525299a,0xffd5e95e95085e95,0x1210717170717107,0xa40f5035e1f4e1f2,0xf19bd00ebc076d0,0x412c92c9101010b4,0x730739373907c40f,0x6e1f100fd40f5151,0x7e1f6b06b0106b0,0x911d1094098e1f6b,0x91540f0949109db0,0xe40f799799710910,0x12b99574b10ef40f,0x4314912b30dd20e,0xe1f130e3430fcfd1,0xa050f1ae1f4fd179,0xf16ce1fe7ebe1f1a,0xf181431aa1aa150,0x154d20f129350f25,0xe1f21de1faa146e5,0x40e798fe6258080e,1294]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0x8d136a80258eb137,0x252b410939802543,0x1370c0d254139980,0xa254139c80c0d254,0x37051293b5d09704,0x2c94137048d2c941,0x970a92541359804a,0x1319bad802518b3f,0xe941319e0d802e94,0x9702543199959802,0x493d0e7026944935,0x3702e0e541370241,0x813b909702f0e541,0xc1370258d5413702,0x2481301e707c256,0xd130a7068d254137,0x41f4d30a99802434,0xd1604a25419b3802,0x80247913967254a2,0x8139602ea5410939,0x37011e2541370269,0xf7d2541]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 326 [0x60e30303a303a030,0x1628450f1c9126c9,0x1268682715712717,0x50f86862121212bc,0x863a829868686865,0x2963a86868686386,0xf60630f30194145d,0x5b1901088e190650,0x50fac5b5cd905bac,0x50f370e405bac5b7,0xa0addea96d010428,0xe95636361b6950fe,0x1fe95e950105fe1f,0x60959c522959c50f,0x6096296096091f1f,0x530fa50f791bacdd,0x2717914a18c1f931,0x1786398171717171,0x1043141ffeb50f79,0xf3ffd4dd40fd3179,0x3943520f393292f1,0xf79e06348363f1f3,0xf1fc50f98e9be4f1,0xf1f6f1f6bd0795a5,0x7cd50f0795a8f1f7,0xd795a795ae50f7c0,0xf50f5d1d03d5cad1,0x26203d52060f240f,0x880e80880e0da058,0xedaefd86d0b0d80e,0x80160fda0246d090,0xc2badc20a0eda080,0x260f6260f628cf98,0x6717651619f1f67]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x52937025129301d7,0x512930b097092d62,0x13096021e2541370,0x37048d25413702c9,0x791341e7031e2541,0xd970247913bb7024,0x8ad2541370247913,0xe0d7024791312d70,0x470d134b70247913,0x314d805c25413705,0x8062511b37062541,0x1d4137025411c36a,0x2e1d4130a704a2f,0x1395d7080d254137,0x70269813d9702698,0x2b413707c2523d13,0x25f0d178d3704a2,0x1397025f0d13cad7,0x2513db097025464d,0x7913702e98131970,0x65431909751e024]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 393 [0x49d39d360f085d30,0x60fe10f700f185d1,0x9d39d1c93560f134,0xf2175e85d1af1f4,0x86862121212bc1b4,0x15d2ae0e1daa0686,0xaa02963acf1fbf1f,0xfdaae1daae1d0e1d,0x9bdbbe689d0b6e9,0x86868686aa07ddaa,0x376743b73b676296,0xef1f761b7f4ddf1f,0x3b5cb0e272530726,0xc0e5c268ae52ff1f,0xd6363636363625c2,0xe761b7f4dd0e3791,0x6f0e5462154a46e0,0x69249660f2324972,0x96216ea669161ea6,0x17e95394002fe94e,0x102f19b1a00f179b,0x302f9b31202f760f,0x10319b12dde5cd1,0xc904c91402f9b16c,0x60626462b62b603,0xa00a0860f0a5900a,0x42502f13d4678670,0x9c2017b213d401e2,0xe236d7b960f9c7b,0x727b9c27b211e9c5,0x6764a60f67676786,0x3980197370763070,0xf1908094d1954d80,0x5856ed58b60f5b60,0x52aee5ca508c20f,0xed61060676161659,0x7370730d90d90700,0x121e253535353535,0x291c60f1fdbc7229,1184274]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0x93dc7062544932c8,0x254cb3b959802414,0x81370243b90a5970,0x653c46b13806269,0xd13d98065132c097,0x25a2d139a7025464,0x59804a22b4130980,0x5411939870269541,0x98025479139702e9,0x929380211d541093,0xa2c4d413704a2414,0x9f97025c91309704,0x4791326d702e9131,0x3bb802479130a702,0xa244935970254791,0x41370256b11b3704,0x2518b361e70205d5,0x3b3d70bc69541370,0x38028137a6026981,0xf0d137ca025490d1,0x5f0d1388d7025dad,0x70254cb1702]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 375 [0xf31e3830fd2d6363,0x2f091b09702f602,0x930930938dd00938,0xda20f0104c010930,0xd17b141e17902fad,0x1e174d7146da6db0,0x830e101d60f7b175,0x6d12961e3fde60f1,0x1010bd7b1f1d010b,0x109129f60f1a02f4,0xd121d19350fceebc,0xf53511931eb02fe9,0x606fa67ed67edc02,0x5286061e50ffa659,0x71e05c6d59070fa9,0x516d2506d2559559,0x65203d6203d65d1d,0xe368686863136262,0x63a603a1be63a62b,0x89d06e1daae1d629,0xd0270f3170f000e6,0x7307068d81e30450,0x91e5353707307370,0x96ea626b96ea36b9,0x2470f370f0901d20,0xf070f7947946570f,0x770f4c93c9094670,0x24a794a3c93434c9,0x9230922b870f2309,0xda1e4210f23d0945,0xf42510f182590923,0xf82a70f822982970,0xf77b7c70f282b70,0x6d080ff70fe70fd7,0x2fa70fd02f180fb,0x7b77b727b2298fde,0x80fead7a0eb1e7b7,0xe61e3fd480f380f2,0x70f040f27b2d8dc1,0x80808080201201c,0x7e0e303930702a8,0x526a25a25cb02737,6956706]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x1e3704a7c2512938,0x254181e37025417,0xc941380254191e37,0xa92584d41380625,0x3f3d805a25413998,0x41344d0a705a2541,0x13710d0269813702,0xa0254136a80ec254,0x4199802541ead37c,0x25421d177025fad,0x3977025421d19987,0x2ac4139602541db,0x3db0a7025417a397,0x7025413dbbb80241,0xea5413802ac413d9,0x805a254149380a92,0x4939a705a25413aa,0x598062483b970624,0x5f1d4138062543b9,0x9706252b4138062,0x813990970211d813,2]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 359 [0x7f917f9127229262,0x5151547171717171,0x8271717171712751,0xf581583500e36fc,0x743680f51ae82958,0xb07b202020725973,0x7b07b780fd1e0107,0xe1ebae1ebae1e7b0,0x8dc9a80f980f880f,0x80feac9eaf93bea1,0xad80fc80f3beac9b,0x1e2bbc80f264a794,0x67170717107f907f,0xa90259626f02f592,0xa20a2520a25a20a,0xbaab0a60a620a6a9,0x65656c25c6d5d6d5,0x2e580a9e80f0652,0x9a589a09a080809a,0x56df80f0599a09a0,0xfdadad59fb59da59,0xefbda59fedfb012,0x21212121b12fbdaa,0xa01019a12e010c6d,0x49a33d090f9a5399,0x434343c978484848,0x190f112f2c94322e,0x8ee6161d64332e23,0x16161616fd616161,0x5cde916161cdd616,0x3696694695ea5694,0xa6fa4696ea469369,0x92fa56b5212f151f,0x60e229626b0926b0,0xf2762496312f249,69252]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0x5481802413a1d0a7,0x77062541d0d87062,0x947913702e941309,0x70254131973d802e,0x3d43b9764c254319,0x80254b4d3b970253,0x54134b707c625813,0x25f1d85d41384c2,0xd388d7025436a597,0x870a925417025461,0x1b90a7707c2ea541,0x702513a0d1977024,0x470d13802e94134b,0x80254eb319702e95,0x1309802541319a1d,0x20bd518b3706a954,0xd09804130b0a9970,0x412999d702541332,0x8177025419597725,0x62546c1398704a24,0x13706254120d3980,2466276]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 432 [0x9626092092092592,0xa6d995a290f75d09,0x9390f99068a50a90,0x2f695a6cd3feeeee,0x490f69512f569641,0x5b3726b02726b072,0x62d38306db2d5c37,0x5b32d0d373d93d97,0x5c3242e374a2d373,0xf52e42ed97402d3,0x32612f32b1d27359,0xf162b3232323b1d,0xf16bb16bb6162b37,0x7679976161616712,0xab299678016f40f8,0x912f812f323214d2,0x50910915323a12f2,0x943b4cc94cb12f09,0x4c962e71e490ea4c,0xe323932372c972e,0x519551d19a93232d,0x1950ae19a9198b19,0x8b19a9198bcb5cb5,0x92c12f198b690f19,0xe95e92a92cb5e9a,0xd12fcb82e9dd920f,0xfb7ec5de12f0a90,0x12d082ecce082e79,0xf990f890f170f304,0xf7240d7092e30a90,0xf2c8e3b90f232020,0xd37d90f3732acc90,0x707290590fe3d702,0x1a2e443d474f12f3,0x1440f022f091081d,0x9e3159e90f029010,0x2327374c75935910,0x24a2612e6d12e6d3,0x9f90f25122f2d4d5,0x6a0252589252528,0x6a0506a06a0b2e5,0x69968a2c2e1dd66a,0x899969968a629962,0xa89ccd0808920a0f,0xfe322f222f61a0f1,0x2a0f8dfe422f61ac,0x8080b839081a1a0f,0x522f8080]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 32 [0x3a81370bc53a4137,0xd7025b1e413704a2,0x1319f980a954131b,0x4a241493f9805a25,0x32bd7025413c1e70,0x70254133bd702541,0x6c1319705a54130b,0x9702b1d413197025,0x41493598062548c1,0x702531d130b704a2,0x135bd706544bd3b9,0x25d1e1332d70254,0x4149770254119998,0x670254132d7704a2,0x1199a3970a954139,0x7092d62541398025,0x6bd413702518b293,0x70256bd413998025,0x13e0d70253a7bd13,0xa9541312d70a954,0x13e1e70a95413d97,596]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 401 [0x23d710f3a0f02a0,0x838c2e2a023d023d,0x80808483a2bd83a,0x5819cc1951196808,0x198b198bcc4a0f19,0x1e5a0f990f8b198b,0x198363fad6314cd8,0x1982919829819828,0x4294198419819838,0x3951929195622f19,0x198b2722f198b195,0x290273732b8d737,0x930d9073707b90f3,0x822f3737070ca30d,0xf73737376a374937,0x4a22f6ea36363922,0xf63a6b22f163a16,0x61616a10f161616a,0x5905945941459161,0x2c6407a0f4059104,0x616161b63a6d9168,0xf56a58a26a28a0f,0x968ab96268a66a74,0x6a968a6b96b968ab,0x6965a669669629e0,0x6966968a66968a6,0x19f6d580da0a911d,0x9019085850808080,0x89a0fd22f5c22f01,0x5bde22fd2e5fb16d,0xd2460f07d2a07d2a,0x702a07d2a07d08cc,0x3404dc7010701010,0x4580803943033904,0xf54032ff22f5aa0f,0x4d185ca0faa0fba0,0x98494d8298e2e488,0x81901195119dbe81,0x9070198b2690f195,0x7070ca30d930d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x19 : List (List Nat) := decS stop_W 32 [0xd413702523d13197,0x6546b3b9702eac3,0xb137ca02413b90a8,0xd2d254131a70654c,0xd413704a24813598,0x80fb54130b702576,0x3f1e702541d4132a,0x872ea541da702541,0x41193987062541b9,0x7025413199980625,0x2ac4137065129309,0x13710d02ac413706,0xd0a95413706a954,0x19702541319f3d81,0xd2541319702fc413,0x97025413198bd883,0x53192c70202e4131,0xd7025431943d7062,0x1342d99802541342,0x980254139bd70254,0x1312e70254139bd9,596]
set_option maxHeartbeats 0 in
theorem stop_I7x19 : LevelN true stop_T 7 stop_D7x19 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 403 [0x4340370703930390,0x16570f1609604340,0x2f17dbdd16161616,0x91010401f2e01013,0xf31e9bb3e9232f3e,0x6878683e93e91332,0x7f9768787867c967,0xf967f96800f756e6,0x393870f737432f67,0x895d690d2737327,0x7f9737484808da0f,0x2f5737327f937393,0x32f548ee95632f53,0xfe950ec05e9aed7,0x6565a696cd760f81,0x1d0cea0f6958a569,0xddafa0ff50f832fb,0x302d50cb1dda02b1,0xcad1010101053539,0x1e80f1932f101010,0x9a3102ed7d03e19a,0xf9a133d010319a1,0xa32f03030303010b,0x6d51d22d119111d1,0xa481411981dd2d1f,0x1010113e1918b15,0x70535d0d02d0101,0xf30737070ca30393,0x3704923e71b0fc90,0x3070434d90f3402d,0x560f137070ca3039,0xc93340f08e1150f3,0x4070fbe4701b32f1,0x9372d4729743475b,0xf8a0f765b6739373,0x32f3e32fd32f4c32,0x5b747042f47850ff,0x3039307640f43923,0x74343902d3707f9,0x7070ca30ca3]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x20 : List (List Nat) := decS stop_W 32 [0xd13197025422e137,0x25449315d70257b,0xe413702533d44937,0x702541342e702532,0x41398d702541352e,0xd764c25418c7065,0x25abd4137025413b,0xb2a806294d41370,0x2562e4137025413,0x1382e702541372e7,0xa870269414970254,0x25e1d41670625419,0x1293977025416a77,0x7c2512939702695,0x4929380254319597,0x252930959706254,0x92e7026951293d98,0x25413a2e7025413,0x30b70253a41344d8,0x52da95413702c941,0x2479131986d80]
set_option maxHeartbeats 0 in
theorem stop_I7x20 : LevelN true stop_T 7 stop_D7x20 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 458 [0x353535ca35353535,0x6373707039303905,0x30303142f6063639,0x7a03906009063030,0x91457a0397a07a39,0xba4579415654a152,0x954a65242f152915,0x14912b1493149157,0xdb31db4915a49313,0x8491db1db3db1db1,0xd90d829839808f93,0xf81838290f0790c0,0xf27d1e40f342fe60,0x29127d161442f2b0,0x4127d1314542f131,0x3b0f1642f4127d16,0xa3842fd7e742f19a,0xf14b0f1c9319a19,0x2de1942f9a136e4b,0x10140148082dcd12,0xa0101010101010,0x237400a0a42f0a39,0x321b32f932d92f9,0xb0f033e09dd8a37d,0xed06b0f8a33e08a5,0xfa7ee4ceb20f33ec,0x64be5afa2b0f9ee5,0xa58a5b42fa95fdfa,0xa54a5be95e57b0ff,0x2f2ed549bed9ed54,0x7d820fe42fd42fc4,0x5a08a5a9495860f4,0x7967de20f57d880f,0xe43e8a0a9532d67d,0xe8aa932dddd67d71,0xd67d32d8a32da953,0xfda86d5f42f32dde,0x2892daddab9d59a0,0x506a02da2da262da,0x1031012506a070d,0x52f2f9bc202f905,0x130f8b0f35326272,0x61616d9167dc6de7,0x190f01b301b04dc0,0x152f31b303030f9,0xd6650f1aa291aa03,0x7ddaa161aa1c9e93,0xf8184ab0f9b0f86,0x252f819804ca0fbb,368219]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x21 : List (List Nat) := decS stop_W 32 [0x1319705a5413e5d7,0x702549b31970bc54,0x1fa20d7025418c2c,0x97025413b2e70254,0x413c2e70254332d5,0xa70254bbd137025,0x25413d2e707b5413,0x19bb7025e2e41370,0x7254119e0d772541,0x2930987254119d97,0x253a6c1370277d51,0x19751d02e9541380,0x52b41319806541c3,0x91a70cc546b13702,0x2546c131a762543b,0x54b9702c3d4139a7,0xd1370ba254167062,0xe941330d70253a23,0xb13706546b493702,0x2c3d413b970256ba,0x254130a1a70]
set_option maxHeartbeats 0 in
theorem stop_I7x21 : LevelN true stop_T 7 stop_D7x21 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 392 [0x2f06a0660f7b8d07,0xf06a0cb0f40a8e35,0x2970706a0406a452,0x50f3b0f81821d180,0xdb19821d811d21d0,0x52f131a21d818198,0xdb0f1a752f652f35,0x1a3aae1a13852f1a,0x52fea0ea03bea090,0x6ea639e264616e99,0x761616f96f9167dc,0xd1e57575757ba779,0x420968e209259097,0x808032092ca3092,0x63e8ad00c04a0808,0xe91e009d00d00c2,0xfa52f0c0a9200c2b,0xe8a70e560d6a0b52,0x60d560d56af0e5ca,0xaad00cc52f26a56a,0x6eeb264d20ceb0f2,0x20c25a9ce2c0e629,0xcd016210c8defb0f,0xb05b05bcbd73e033,0x2f32737320c0f305,0x480600921e46b4d5,0xde1369369e52f080,0x936936913693693f,0x606893189138cd18,0x96cde2606060bb60,0x6691c0f790f66966,0x6696062f6569f52f,0x65e162f55e2c0f69,0xf462face362f262f,0xf390f4910d49ea0,0x2f662f7b0f562f3c,0xf4910d962f862f76,0xdd62fc62fb62fa62,0x70803a04910d4910,0x9b9030706e30d90,0x4c0f83e607a60b9,0xc0f473973907b901,0x464bb4a30f047075,0x399f62fe62f30a06,0xa313072f0a]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x22 : List (List Nat) := decS stop_W 32 [0x5418025471d3f9d7,0x25129319770d2d62,0x3db7027912931970,0x7026918a3602418a,0xc2513db7024813db,0x13706542997d3707,0x70d13199a8024879,0xe7024149344d7025,0x156d3b97025413f2,0x2d702541325d7024,0x254eb3597025413e,0xd81370269818a370,0x70269132a6026940,0x81330d702698132a,0x37024813a1d70269,0x98130c702698a7d1,0xbd704a2813097026,0x479119398025413c,0xdb702418a3b97025,0x6541c29370241493,0x251326df970]
set_option maxHeartbeats 0 in
theorem stop_I7x22 : LevelN true stop_T 7 stop_D7x22 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 422 [0x73707f4d30393070,0x42d5cb6bee96172f,0xfe942d6c0fe942d5,0xa25020d950290272,0xd916d960302d930c,0x18c0f7c0f761616,0x286d737d9c0f72d9,0xdd92372fd90b53d0,0xdd90296d074d12a3,0x17127291729712ea,0x516161616d916167,0x715757ac0f156ad7,0x5729752957e5d571,0x53953e3dc9472f7,0x94014572f6560546,0xf6a0f154945e904e,0x69169515772f6672,0x872f69069f2d1f2d,0x92d6229692d39690,0x30a72f000f6972f,0xd7d10f0494049009,0xb72fd907041e7b0,0xf8087070d9753d07,0x8093e800b800bbc0,0xbd953d4280f8080,0xfcc0fafe477dc72f,0x4a3e40b40dc0fda0,0xb0efd4b3ea3e4a3e,0x80f0b041414ec0f0,0xf802980850ec3e04,0x1d0f20d0fbfefc0,0x8080802d0f853d08,0x242d72f14d94380f,0x757573975739521,0xb0d743d07e72f43d,0xf2f72f6b4241e42,0x6b7326b4242f1d3d,0x6b26e2dd6766b676,0x60469e6464042946,0x1b06061b5006d58,0x5176060606039606,0xd0f0157156ad7157,0x430082f40d3e44]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x23 : List (List Nat) := decS stop_W 32 [0x79359702e9413bb7,0x3705a25139a70254,0x4813b9702691498a,0x4d70241493a1d702,0x625436a70248134,0x3dbd70624130a998,0x24156d39a706254,0x1366d702541303e7,0x1702541313e70254,0x541493987025c4d4,0x95970247913607c2,0x4c25429370252931,0x8a37024791330d76,0x247913f3d7024791,0x4daa702479139970,0x2543b943d7024134,0x91a70d2d25418c70,0x2523e4137654130,0xe5413702ebd54137,0x17025dad41370233,0x702540d4]
set_option maxHeartbeats 0 in
theorem stop_I7x23 : LevelN true stop_T 7 stop_D7x23 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 366 [0x13d009d27213d072,0xc9652e3e52545352,0x2e8ce282fc97182f,0x7de5d0f332e22ed,0x308dd382f303a03,0x4642914294630303,0x560950960952b616,0x5757297572b583e6,0xed43e1492b12b317,0xf1482f1c93151e3e,0x24b70a582f70a6d0,0x2322b32682f3720a,0xf61462b463232323,0x2092793092614782,0x264882f646229423,0x6505ea030ea30906,0x67d0f67d0f57954a,0x1d3b05ca3c6fb628,0x52d65052d5670d56,0x121252a4d520ca60,0x30712521afd21212,0xe5d0d1d73c7070ba,0x4621470d90470704,0x6216f9462982f646,0xa82f094622fd6464,0x4470f0465390952b,0xdb8483e98d0f8606,0xd499d0f1498bbe98,0x4913ee90f1ad0f9c,0x453bdacdbd0f08d1,0xd515156050295295,0x808080808515191,0x5d5050808080f908,0xfd5cd0f57954a527,839927]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x24 : List (List Nat) := decS stop_W 32 [0x293602541b919398,0x702543e413702e91,0xcd4137025fbd413,0x3702c953e4137025,0x3ad1319702584d41,0xaa70247914937025,0xa5a2541380247913,0x413702563e413704,0x7025473e137025fc,0x30b14d706254498c,0x702413a1daa70541,0x83b92a70283e5413,0x9802413b92a7024,0x419b30b70625132c,0x3980625412939805,0x548a3597062541f9,0x3704ac0d25413802,0x40d413702eac4d41,0x7ca0251319f98025,0x1d13f970254131cd,0x2540d4330d70252]
set_option maxHeartbeats 0 in
theorem stop_I7x24 : LevelN true stop_T 7 stop_D7x24 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 331 [0xf0de0d0da5fb5fb0,0x2d9e0df0de0df0d2,0xf0d24de0d2f0de0d,0xf32d92d90b2120f,0x757572d902a4d022,0x85467573957dc75,0x82f6029684646505,0x390652965f9854b,0x3535353537070393,0xd041b04535353535,0x40d8e63aec82fa2,0x575437c974304304,0x3535353535353757,0x6ca3636363636535,0xb9341d37b9341d63,0x3d82f41d30941d13,0x54143e82f41d341d,0x47a5c0f041543941,0x64280839087a47a0,0x4390f82f460dd0f,0x250f23010300f40b,0x2941930d1921d219,0x29d1900a0f890401,0x2e2092f19890da02,0x719080219f6d19d0,0x5757575192f75749,0x8580b853975796d,0xebfd04ef3e080808,0xb54544b43944b414,0xeabd24e409a45de4,0x8080ba03a4034]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x25 : List (List Nat) := decS stop_W 32 [0x131970254330d597,0x247993e13702e9ab,0x1359702479130970,0x2ea4493597063d54,0x43d702ea4493da70,0x46b1320d80254493,0x97025cb13a3e7065,0x413b3e70254f4d35,0xe702540d48a37025,0xf2d54137025413c3,0x980252b41309802,0xc413098025fbd413,0xd70254132cd7025f,0xe95411980254133c,0x1359770269816702,0x702c9413da702c94,0x5413f97025cb13f9,0x59702479134b70bc,0x4493597063d54493,0x59706254315d7025,0xd4493702f1d4493,596]
set_option maxHeartbeats 0 in
theorem stop_I7x25 : LevelN true stop_T 7 stop_D7x25 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 338 [0xd907270d4b3d2424,0xf41b4673707a2d30,0x26307267392f6292,0xf9340426c60f2027,0xf4ea04014340404,0xd0f0505aed492fed,0x1a606406464494e,0x1a0e0f11a01fd0f,0x87d45d592f41e0f,0x47a40947a47a47a,0x4240c0d90d429439,0xf594043b40422e0f,0xc9c692fcc8b0f030,0x9960f9ccc3b8c3b8,0x7673962599c59cc5,0x1a40943909463636,0x7a4041a43e0f792f,0x257a4892f047a439,0xe253ed2ac73e5b2d,0x3ea9b3e037d20c70,0xb0d26df1d20a6d25,0xb0d01ef1d24e0fa9,0x1db0d36df1db1ea9,0x145e0f04c904b0df,0x290aa0c940640404,0x2f6e0faa4992f0aa,0xf40aa40aa07e0fa9,0x190c94087d45d5e0,0x905a196e0f8e0f40,0x32d1d723c7219401,0x63232ca1b0f29e0f,0x640464494636364,0x7a37a3b92f232b36,0xa3ae0f7a137a37a3,0xf6437a37a3c92f7,0x43434060be]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x26 : List (List Nat) := decS stop_W 32 [0x359702ea54a2d138,0x254139ad7025d3e1,0x139c8025e3e41370,0x52b4eb1380211d54,0xb380252b4134b802,0x54130980211d5419,0x251d4d332d702ebd,0xc9417025413f3e70,0x32a7702479167025,0x6a9254138025429,0x1d493702e946b137,0x702811b3b9702549,0x1d78d37025404e13,0x38702481b9702547,0x12931a704a625429,0x380253a461d37254,0x3f91a7052da92541,0xca02513f90a82541,0x4937014e5a254138,0x2ea524e13704a624,0x13702541325db980,2442445]
set_option maxHeartbeats 0 in
theorem stop_I7x26 : LevelN true stop_T 7 stop_D7x26 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 330 [0x9404cc095109c50f,0x402404043d92f43,0x7643434640434294,0x160101644e01ce0f,0x715fa46bce0f4fa0,0xf03ad54e80de0f8,0x679b0929094141ee,0x43904616d9616291,0x840429c0d90d429,0x5a96a997d5a95a95,0x520d65fc579520d6,0xe92f050fc65fc07e,0xc0fe0fca6b2ef92f,0x3c0f0fca6052d03,0xca03c0b0eca6052d,0x57570b53cca3cc0e,0x11d70b575751f0f7,0xd0743d07198b8c19,0x46404bb4bad64743,0x641460a2f4291606,0x808080808f90864,0x60a9606747074048,0xdd6065dd06060a90,0x32cd18943a8d7675,0x93189a40f59d1891,0xf82a83b2a83b2a88,0xb0f31194680f1a2,0x2f113e19cbe580f1,0xc97664e2f0f1932a,0x304d6363636452e7,0x2de983e9832ce636,0x2ed573a2f10f00ff,22359]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x27 : List (List Nat) := decS stop_W 32 [0x90a702534e461d37,0x70254101d7702512,0x149bb770251f90a7,0xb77254149d977254,0x541aad9772541aab,0x13db770654109772,0xa0253a129380253a,0x49370253af0d137c,0xd5d413aa705d5d41,0xd370254137a59805,0x2548195d7025415c,0x481d97725481bb77,0xa397725c1d416725,0x2541dbd397025416,0x9098021493199a70,0x25423d1380654139,0x1380269c3d413706,0x1d4d37026cd5422d,0x977025119f970254,0x69541da7702e9411,0x254eb293772]
set_option maxHeartbeats 0 in
theorem stop_I7x27 : LevelN true stop_T 7 stop_D7x27 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 456 [0x56c282a83b83b2a8,0xd25252528d525252,0x2a04a02a05cb028,0x7bd574e02a02a0a9,0xe5140f03f0f97d50,0xf5c4d0b903f0fbc,0xd0b9092d0b904f,0x6bad59ad6b90b90,0x9627c6eb6b94a2f6,0x5a2f0b9ced6d40fb,0xa901a05f0f00d01a,0xd07a2f1a00d6a2f0,0x1a01a8a2feb1a000,0xf7ceb6eb1a9a2feb,0x2f1aebba2f2ebaa2,0x501ae00f200febca,0xf5d04905a0a951d0,0xe9d5fd0490491c0f,0xd9356f0f49049049,0xf3e360f3d9353535,0x46042a8080808080,0xf7a7f0f042904606,0x1298c7a07a404da2,0xc1e950ff9e8c8f0f,0x1591593159159159,0x5d5ea2f24a5266e3,0x1e529925252992b,0x2992b5d524a29902,0x9920992a92992a90,0x299900f6d50f6bd2,0x626fa2fe4d40e7fd,0x63e84e59936d6299,0x5f0f4f0f3e0fc4d5,0xd59f0f84e9f0f549,0xab495ebd00d84eb5,0xf20fb5da32dab79,0xeedfb0da57956d98,0x2826a290efbda62e,0x2da20b2f52fb826a,0x22e00b04af0f04da,0x10e5ed0be0143103,0x9907808780997997,0x1b2f59101d1e0590,0x7171707171074747,0x8d50bf0fa4e594e0,0xd0bf0ffb0f50dbdf,0xd0acbbd20cab2d24,0x750f040d3ed02040,0xd59ec59c6d5940d2,0x52ad59b5eec5947,0xc26d47dec59dddec,0x707075947d59e]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x28 : List (List Nat) := decS stop_W 32 [0x2c9413702c913196,0x37ca02c9413744e0,0x4493097a5d02c941,0x97ca02ea48138065,0x549b309706541fa9,0x2d6751d254119706,0x54139901d8025136,0xa704a25431959802,0x654130970654137,0x4132a8065413a1d7,0x6a8028136a6ca025,0x253a8170ec25413,0xa9970253a18a377,0x253a132a7021293,0x9970254e541301d8,0xa2e941370213f90a,0x19851d0247913705,0xab132a702541342d,0x9c70656c13097025,0xfb5413702585d13,0x253a41b9398ca]
set_option maxHeartbeats 0 in
theorem stop_I7x28 : LevelN true stop_T 7 stop_D7x28 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 443 [0x70f2b2f42904a7d4,0x92e43a077d3b2f2,0x4df0f15dcf0f5a0f,0xe4a4ea7d4a7d4a7d,0x7e550f40414140a6,0xa6586858f6e04e54,0x586aa6aa604e17da,0xd2d0ef0f60585868,0xae0f01c2d0730f09,0x2fbd0f0131e06fd6,0xb2fedd5b2f3c1d4b,0x9349db0f7b2f3496,0xc10f49930f38b2f4,0x9081d403499b2f3,0xf02ff0f0490ab2f,0xbbd73e9d0ff60fe3,0xf0200c04a27ad4bd,0x863d00c00c00cbb2,0xdb2fcb2f0293a03a,0x63d863d83a0863d,0x1f3a038d874e63d,0xf0f0101f3a030300,0x9767ae439339abe2,0x2f5a291293201f1c,0xb2f3d9dfedb4e1eb,0x2910403161e3159f,0xf40410101bc01010,0x983ea2e449449fd0,0x62495a490e0f4044,0x91473d4c3e6bb7fe,0x7dfc0f1c2f0c2f42,0xf301f1a3d493e17,0xd40f20f450fb6db8,0xe453e73d473d473,0xec0fbc0fa3d473d9,0x414172e451e12d0f,0x1ef1e0b70ff30f41,0xf93b18deaa80fc91,0x1f574e0301fc93b,0xe4d5c2e0a90a9504,0xd93034d0f030401f,0x902c2f2424253030,0x40480800b800b803,0x1f43a43a4293c2f0,0xf3d7037381e27510,0x207ad5c2d0d3501f,0x2d405c05c05c05c0,0xf803a808023278d7,0x801f2701f9fe601,0x1bc01010480803a8,0x20a20141e0f01010,0x824a20a2620a64e,8]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x29 : List (List Nat) := decS stop_W 32 [0x3a81370654293597,0x37ca05a5413702ea,0x2544959702522d81,0x7ad7702541d1d770,0xa92541397702541,0x197d370625449397,0x70654139c70c0d54,0x293597064e541293,0x25417cd3702585d,0xd129370254174e37,0x25413b901d802521,0x39970a95413b2d70,0x63d5411c370a9541,0x39970654493c5d70,0x25418cd37065449,0x1398d6025419cd37,0x30974c25418c6054,0x7065419b370654eb,0x54184e3707b54813,0xd3705413b3d0c702,2443432]
set_option maxHeartbeats 0 in
theorem stop_I7x29 : LevelN true stop_T 7 stop_D7x29 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 374 [0x14014014014f2e0,0x6a258083a80b83a8,0x424a5d0f26a14e2,0x907439404bb7720f,0x50b960b96060606b,0xa5d07905a05ab50f,0xa5d3dd50a5d20e50,0x8908908905a08950,0x8195195f6d19219,0x9198585195819819,0x330f67a6264c2fb,0x7575b9605c2ffcd6,0x101010291505901f,0xc940104757075070,0x15151515f9515150,0xd070703974070fae,0x104c746c2f707401,0x11d4522d45010296,0x7c2f58534e4b54b5,0xb467e54b54b5458b,0xb5454b58534e4b54,0x8c2f340a01f54b54,0x403404393be0f404,0x3535353935053043,0x4d04353539353535,0x401049649ad0464c,0xdb49101449414943,0x131c4edb31db9c2f,0x10f901010144e0db,0x71404b01f1401010,0x4278ed5757571ad5,0x82410f424c01f242,0x680970f80808080]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x30 : List (List Nat) := decS stop_W 32 [0x70a95416702ac416,0x418a3770254150d7,0x94e54129370277d,0xb1293702549b2937,0x370bc5412937025c,0xc9411c3702541a4e,0x3aa70a9541493702,0xa95419b370a9541,0x913f960a954139c7,0x3702e1d41493702e,0x1d413aa707b54149,0xc707b5413aa702e,0xa708954136065413,0x8954813708954132,0x13da702541b4e370,0x70a954135970a954,0x13f909805a2513f9,0x254318d19704a25,0x3198025c1d413198,0x5c25413802581d41,6]
set_option maxHeartbeats 0 in
theorem stop_I7x30 : LevelN true stop_T 7 stop_D7x30 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 430 [0xf33d9a0d7d9a8aa9,0x3d9a8aa98a03ed01,0xa9003e33d9a090f3,0xd0e01f8b01951d50,0xf8b57e9b0f5a9022,0x22d4a0f8b022dba0,0x526ce58a50522d8b,0xac2f505d5d57954a,0x5dfbd58a0d5df01f,0x5075d957011f575d,0x7297575729575707,0x5f2e757575297575,0x8943a0f089408907,0x2904747074070894,0xc2f4046464bc2f04,0x4ab0f0d2d40dc2fc,0xdec2f4111f04290,0x40480400d2ffc2fc,0x401487d0481d041,0xb77d3a0bd90b024,0xd50d450d450d43a4,0x14143a50d1d2f4f8,0x42d2fbfd03a1414,0x9d04606404bb49ed,0x1a43d2f04606464f,0xd2f4d2f041a04bed,0x7a40ad046d2f7a45,0x45a0c0de2d4047a0,0xd2f8099cd0240edd,0xd098d2fa0d09a0d7,0x9a0d940f09211fa0,0xf489d2fc00f1f0f0,0x980980dcde2dad2,0x848484848098098,0xed2fdd2fcd2fbd2f,0x5dfd2f4701f0d4e4,0xf40400e2f404f99,0x2e2f81e2f04808cc,0xd0f83e2f311fd4e0,0xf04800d0f808080d,0x2424392424244e2,0x4030d05a5e2f404,0x487d04190194e01f,0xc97c919404041941,0xfdbd6e2fcf0f411f,0xd07067e2f14e3511,0xf63e413d48e2f0e6,0xae2feb0f49c479e2,0x69669ea669]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x31 : List (List Nat) := decS stop_W 32 [0x343d70653d254138,0x541d4132a706541,0x3db1970541d48137,0xa70fb2513f970251,0x41314d70213199aa,0x3098065413597065,0x53c4130980652b41,0x38052b4130b09806,0x129bb7ca02540d41,0xa702ac4135977254,0x5c91319702ac413d,0x138080d625413802,0xd4c25413764c2548,0x137025c4e13597d2,0x62548139802d4e54,0xe37062541d0d3980,0xa9254138024129e4,0xf97025ab13f9704a,0x33d4319702590d13,0x19706546b3197025,0x5f4e4137025f0d13,2]
set_option maxHeartbeats 0 in
theorem stop_I7x31 : LevelN true stop_T 7 stop_D7x31 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 368 [0x4fa64166b6fabe2f,0x4490494044944940,0xce2f4c0d95d801f0,0x808048dc0f40840,0xd935d95361d0f808,0x4b3a74b5353611f5,0xd7bdde2f4b711f3a,0xfe2f4ee2f64e348,0xb141432e0d90401b,0x41410f2f41514542,0x9049404494494041,0xbd4010101ed444e4,0x8920367e4e710108,0xe00d08905d4d04a0,0x890a9890a9089012,0xf9a409a404041404,0x9a40d01f1f2f8e0,0x1f43a33a343a439a,0x7997343434354341,0x12fddc4e9967874,0x4d42d991530811f1,0x342d3ab3ab314d31,0x414042f2f342d531,0x303030303f2f4040,0x6d8080626fdd8030,0x4e69f4e996850804,0x6f4e2ee4fefeee9f,0x4861975757692a0f,0xe601f80398080686,0xb807f0f2111f4d,0x340911f406c04808,0x3074ad3749070340,0xa2e217229170ce67,0xe303930390701271,0x5757573707e0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x32 : List (List Nat) := decS stop_W 32 [0xd3997054130b7a7,0xacdfb25413802415,0x3b970252930a5970,0xca02479137023a81,0x79138a5d02479137,0x2813b919751d0254,0x1370611d54130980,0x2698135970652b4,0x813da7052b4130b7,0x269541593980269,0x3a0d7021293db0a7,0xa9584d4137025129,0x54180541305e0970,0x54130b9c7706269,0xd29370254e3d2937,0x2581362d7025471,0x91359702515e4137,0x970247913da70247,0xd83197027918a31,0x9702483b95970254,0x413bcd7024150d3b,101]
set_option maxHeartbeats 0 in
theorem stop_I7x32 : LevelN true stop_T 7 stop_D7x32 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 343 [0x94c359291591594c,0x4539510fd5d8d315,0x74f2f6d0f5252525,0xb3d24240a204b70a,0xf0291029012424,0xc65c601001f01014,0xd535353535365c65,0x904293535353534b,0x500f42940c40f43,0x2f451091096dd841,0x2f5056ef0f21e55f,0xfc90c94ad0f9ae6f,0x72ec996d04010770,0x7b24646c1ec9020,0xa1e7bc5e05e7b05e,0x57b05e07b026d8ed,0x7f2f162e05670f8,0x1018f2f0d907071,0xe4e5450101010101,0x20492bb0f585e4e5,0xe5b0fa9d2e6d0249,0xfa9cfda6d5943e20,0xa9a50fb4e59cb9f2,0xf59a11f59a11f57d,0x75757575b01f73c0,0x72907575779d4d5,0x8af2f2980747074,0xa02a02a848080808,0x1f040403b0402a82,0xf1c0401c025adb1,0x1c01c04fe0fe8ecb,0x424270307d93a2d0,0xbf2f41b04394606,0xf14914941491043,76630348]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x33 : List (List Nat) := decS stop_W 32 [0xd98011d54130b098,0x61dead370254136a,0x7025450d29370254,0xb5d9c702413dba9d,0x2791319f9705413,0xfa597024791386d7,0x7054130b0c706541,0x69813779d0269813,0x702c1d4130a7ca02,0x702c94167025419c,0x25419b7706541597,0x34b705a254139770,0xc0d541309702541,0xa0d6054293b5d597,0x4a25129309802513,0xeb1370253a18b370,0x802c4d4139970254,0x34b702570d1319f9,0x3d254134b702fc41,0x325e702541388d78,0x2541335e702541]
set_option maxHeartbeats 0 in
theorem stop_I7x33 : LevelN true stop_T 7 stop_D7x33 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 391 [0xf2676e3bcf2f6786,0x712711eded679d80,0xd957d97171717171,0x11f17d957575757,0x75901f271df2f717,0x4092e4890f057575,0xf0f546214504cd0b,0x1493149149314960,0x808082425a242423,0xc1dc3e279c0f2082,0x92c1d2c1d2012f1e,0x2525209ebd209590,0xa98925258924a289,0xe0f20d5aae7d5a4e,0xaa9fd97da9fcaa57,0xdaafcaa5c6e20d6,0x49505fc20daae6e2,0x95495495054955a5,0x190a9195015e4954,0xf26a1901901905a0,0x58d2e26a8fa0f511,0x1d32393232ba2792,0xf925212324a27929,0x575ac0f752121212,0x5ef2f3083d12d057,0xd03103f003f0ff2f,0xd83d12d83d12d383,0x203f83d94e12d012,0x3e53035350303030,0x3030a8d673303ff,0x3030f90303030303,0xf6394646f9683030,0x11f768dc9df0fa90,0xfe11f073930d11fc,0xf3232bb727973f11,0x7324a23e2e11f021,0xadc37070ca303930,0xd15291452323232b,1402113]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x34 : List (List Nat) := decS stop_W 32 [0x3b0d802541fad0d7,0x2541372d7062541,0x13ccd7025cb13097,0x254137a96d80254,0x45e137025402d137,0x70254eb139980254,0x41355e7025413a6d,0x30d77025418a7025,0x702541d0d7702541,0x25410c77025412a7,0x13977025434d1770,0x802c9130a60fb254,0x319702e94131973d,0x470d79137025490d,0x3702541309d0d802,0x541365e702544ad1,0xd70275e54cb13802,0x5413c9d70254130a,0x2d6080d541309702,0x254eb39c7028138,0x2fc413097]
set_option maxHeartbeats 0 in
theorem stop_I7x34 : LevelN true stop_T 7 stop_D7x34 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 436 [0x32fedee138d0f693,0x1369ab693691ee69,0x13b10f8249e2d132,0xee811f1403f3110f,0x9313931c91ba1796,0xd3156d57d4a1791c,0x6092092422b092b6,0x199780f808998082,0xf791bad70f8c121f,0x31f98f0f1f80f221,0x17914a1291f931f9,0x15f95151515f70f3,0xe3394f9309341515,0x6406464640429460,0x54a2525616466c14,0x25503f80d580d579,0x6c080d25237d525,0x2dfd06c07920ca5,0x95603f25a95dfd25,0xd5703f6956954a56,0xe5a958a0569569c5,0xd55a57955a211f5f,0xd0803fb3e5050565,0x992525265d40e51d,0x525903f9929924a2,0xe95e950a95e95992,0xae95e94dd5e954a5,0x826200defce48d20,0xf3a29911f3a20a82,0x7d321f64321f4711,0x764364363a6d3d49,0xe501f42ed9d0d72d,0xb6737073729073f5,0xa03f73b70d741b73,0x92292b4922967676,0x1d14626229654624,0x4646229474761460,0x4928261646f91462,0xb03f425e42828282,0x3f2298493e8c03f,0x28f03f28fd8e03fd,0xf44e0f25e2425e4,0x21f09202d60f4216,0x6092092630920924,2]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x35 : List (List Nat) := decS stop_W 32 [0xd1309702549b34b7,0x211d4130c702521,0xd4138022b413b9d7,0x5413e7d702dcd581,0x939770253a129702,0x5a251293702410a9,0x319705a2e9541380,0x95e4131970285e41,0x1a702a4d41319702,0x413b6d098254134b,0x8022b41399098025,0x5417025fad139909,0x80fb251293706ba2,0xe5d70250cd41301d,0xe941387d702e9413,0x13802541c6d4b702,0x3c4132c804a2546c,0xa80541398d597025,0x5413970254193d37,0x970254139c70c0d2,0x5419b370c0d54139,0x269149293702]
set_option maxHeartbeats 0 in
theorem stop_I7x35 : LevelN true stop_T 7 stop_D7x35 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 304 [0x9242f9092421f092,0x2521f6b092f90920,0x1f013f0926b09209,0x439092424113f252,0x94e02409213f2092,0x582d313fc7d082d5,0x2590a282d6ae50a9,0xf20cd5252835dffd,0x20f23611f2c92413,0x7d0d37c9f3d23233,0xca303930734352e,0x70ca30393073707,0x73271b3739373737,0x1bb6a16a513f16a3,0x311ce6a713f613f3,0xbe0929ee0f10954e,0x3ff10f6267390913,0xd15e492c0f913f81,0xb13fa13f6f0f4910,0xd13f4910d28ec13f,0xde13f490f6c0f7be,0x4910d15ef13f4910,0x623a274910d4910d,0xf07032323023f232,0x3f0737079e0f3123,0x307dc737070ca322,0x1f07bb07d11f621f,0x403434313637372,0x1f129821f414904,0x23f52589589180f2,0x7539757525257253,0x1902919501957575,0xf10af0f10d90190,0xe9e10d0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x36 : List (List Nat) := decS stop_W 32 [0x418a370254178d37,0x702c9413b2d702c9,0xa95413702c941399,0x9705a5413097a5e0,0x61d3197025467d31,0x37025413b5e70254,0xcc5413702541c5e,0x1370cc5411c3775d,0xe5413d3d8ca0cc54,0x138025cb813702d5,0x541396d704a254cb,0x5e1370bc54813702,0xa02541d1d380254e,0xf5e370254193d37c,0x70254106e3702541,0x13ecd702b1d41309,0xe70254116e370254,0x5413cad702541326,0x1db7702512919702,0x977025417a770254,0x80d25413]
set_option maxHeartbeats 0 in
theorem stop_I7x36 : LevelN true stop_T 7 stop_D7x36 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 361 [0x34d4fc4747074070,0x41b406464d3e0464,0x4b64b4634d46fc46,0xb464620d423f624e,0x64629624e0629464,0x17d119517d196394,0xc9207195198b8195,0x373707bb02c90272,0x640437327d0e3729,0x42424ba479460429,0x1a01a080801a0242,0x1a47a404340401a0,0xa7a1a7a1a7a1a7a6,0x7439047477a1a7a1,0x41404c976374394,0x98099a1e40994099,0xf04142940410109,0x7a4397a4043904b3,0x64364643434647a4,0x426b0920926b092,0x60f0404394140439,0x353535353535354a,0x4523f1a41a439845,0x4294294f9041a848,0x25235e24808404f9,0x535e25235e5224d5,0xd6d56c579656c5a9,0x6d65d6d12e652565,0xa59a95957d221f0d,0xb0fa9d9e5966d598,0xaa95966d59b4e8a6,0x2828598a59a9b1e8,40]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x37 : List (List Nat) := decS stop_W 32 [0xcd18a702541330d7,0x25418a0dd70254f,0x48a32a70254132a7,0xa3702541336e7025,0x46e5412937025418,0x139c702541356e70,0x2549b39c70c0d54,0x412937025cb139c7,0x702541366e701dd5,0x2ac413702ac411c3,0x2d702c9414937ca0,0x2541304d8025413b,0x59802541376e70a9,0x413f3d702e954319,0x4b705a54134b7025,0x54eb34b702541b8d,0x13602b1d4134b702,0x23c413d0d702fc4,0x811c3702541386e7,0x970254e4d1370269,37503289]
set_option maxHeartbeats 0 in
theorem stop_I7x37 : LevelN true stop_T 7 stop_D7x37 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 348 [0x80d520ca06c08790,0xd27c0f5252525ba,0x525252723f5623f8,0xd00b803908028c0f,0x80800b80f92c0d90,0x79253d85d4e25ba5,0x7524a27925252ba2,0x75d95757575ba779,0x601d167797570750,0xa757ba57ba757571,0x57075f90f075757b,0xa09a09a409a46047,0xb049a399a519a019,0xb4064641b4d3e041,0xb64b46ba46794641,0x1964b46464a67964,0x1f8419291929823f,0x242ba427942ebea0,0xd424a279291d401d,0x62464622944ed762,0x323e245e23245e72,0xe7c11f921f307ba7,0x7ba30ab07790745,0x3923f0621f921f73,0xc73a21f021f0791d,0x3fa23f1c71c71c71,0x1c74307037307b2,0x41fe141c01c07437,0x42424242421464ba,0x724c2427a0f4c24c,0x96146730e5757575,0x624646f]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x38 : List (List Nat) := decS stop_W 32 [0x116d37025496e137,0x70254330d2a70254,0x54a7d1370254130c,0x7080d54130c7080d,0x2dd0c702541a6e0c,0x70254b6e13702541,0x1d130c7025413dd3,0x7c8d254130c70252,0x1d81374dd254130c,0x37c8d25481370252,0x54150d380254c6e1,0x170fb5413097ca02,0x2e94131977025479,0x1999802479129370,0x247911c3702e9413,0x4134b70247935960,0x706254818c8d6d25,0xf5d359765413591a,0x7025450d35970254,0xd137a8025450d3da,0x54137a72d8025402,2]
set_option maxHeartbeats 0 in
theorem stop_I7x38 : LevelN true stop_T 7 stop_D7x38 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 342 [0x4242ba4797575757,0x1f22e0f42c8d4242,0x427942e5d4c23f31,0x75424a27924242ba,0x57ba42ba24c01f75,0x57dc75ab57795757,0x1404b21f57bb5757,0x2c0d90d404010140,0x42794242ba24ee40,0xf42ab424a24242bb,0x4292424279242b21,0xf57575757242942,0x9535359a678673d,0x5626b0920926b26b,0x63c6796ca6252d56,0x3cf0e6ca91e6252d,0xa58d0d90850d03c6,0x50d1d5c058d2020c,0x2734d0d72d252020,0x41c00c0f24270d4,0xc041c461d5adb11f,0x61c0e3e0060fb2e1,0xf72ab721c01c0e3e,0x92f11fa21f323721,0x309181091780d327,0x931491495eec4e14,0xa464046449431314,0xa4ea0f940403404e,0x1f19e31d50931d4,0x3121f31d09531d5f,0xe70f33959295938c,0xf394fdc9c30f59c9,0xf821f366d59c9d30,128]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x39 : List (List Nat) := decS stop_W 11 [0x3097025413a6d098,0x5413db09802523d1,0x937025429343d702,0x471d3f9702590d12,0x9802e94319597025,0x48131a7025479130,0x6e70254d1d359725,0x25471d3d]
set_option maxHeartbeats 0 in
theorem stop_I7x39 : LevelN true stop_T 7 stop_D7x39 := levelStep_fast (nl := 839) (nx := stop_X6) (decH stop_P7 109 [0xf0929de0f654e09,0x9609209239622bff,0x7575749517176175,0x140403a04757575,0x979d839808198014,0x2da4d7019808e2e1,0x91fd63634ed070d6,0xd31991313ee32cd9,0x940414044949910b,0x2e1979d509395094,1659038]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := (((((stop_D7x0 ++ stop_D7x1) ++ (stop_D7x2 ++ (stop_D7x3 ++ stop_D7x4))) ++ ((stop_D7x5 ++ stop_D7x6) ++ (stop_D7x7 ++ (stop_D7x8 ++ stop_D7x9)))) ++ (((stop_D7x10 ++ stop_D7x11) ++ (stop_D7x12 ++ (stop_D7x13 ++ stop_D7x14))) ++ ((stop_D7x15 ++ stop_D7x16) ++ (stop_D7x17 ++ (stop_D7x18 ++ stop_D7x19))))) ++ ((((stop_D7x20 ++ stop_D7x21) ++ (stop_D7x22 ++ (stop_D7x23 ++ stop_D7x24))) ++ ((stop_D7x25 ++ stop_D7x26) ++ (stop_D7x27 ++ (stop_D7x28 ++ stop_D7x29)))) ++ (((stop_D7x30 ++ stop_D7x31) ++ (stop_D7x32 ++ (stop_D7x33 ++ stop_D7x34))) ++ ((stop_D7x35 ++ stop_D7x36) ++ (stop_D7x37 ++ (stop_D7x38 ++ stop_D7x39))))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 stop_I7x1) (LevelN_append stop_I7x2 (LevelN_append stop_I7x3 stop_I7x4))) (LevelN_append (LevelN_append stop_I7x5 stop_I7x6) (LevelN_append stop_I7x7 (LevelN_append stop_I7x8 stop_I7x9)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x10 stop_I7x11) (LevelN_append stop_I7x12 (LevelN_append stop_I7x13 stop_I7x14))) (LevelN_append (LevelN_append stop_I7x15 stop_I7x16) (LevelN_append stop_I7x17 (LevelN_append stop_I7x18 stop_I7x19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x20 stop_I7x21) (LevelN_append stop_I7x22 (LevelN_append stop_I7x23 stop_I7x24))) (LevelN_append (LevelN_append stop_I7x25 stop_I7x26) (LevelN_append stop_I7x27 (LevelN_append stop_I7x28 stop_I7x29)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x30 stop_I7x31) (LevelN_append stop_I7x32 (LevelN_append stop_I7x33 stop_I7x34))) (LevelN_append (LevelN_append stop_I7x35 stop_I7x36) (LevelN_append stop_I7x37 (LevelN_append stop_I7x38 stop_I7x39))))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 1259 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[0,3,1,4,2,8,5,11,10,9,7,6,12,22,41,38],[29,31,35,17,14,23,16,32,13,43,36,25,24,39,19,48],[45,26,47,15,40,27,34,81,33,50,44,46,99,73,83,88],[37,76,89,74,1435,1509,117,107,111,67,79,1580,68,1545,1551,133],[63,109,108,140,66,77,84,90,52,115,134,222,82,72,138,122],[1023,239,2768,163,246,42,170,59,297,20,182,132,171,18,197,21],[2694,78,232,185,252,121,187,142,434,1786,541,398,1361,499,91,158],[147,237,273,1067,70,120,263,193,220,230,281,358,202,1800,829,1511],[2352,1869,2548,1564,584,1270,241,476,176,736,172,180,235,219,1432,254],[1156,1541,2360,244,1441,1548,262,1550,190,210,753,1596,909,2082,1554,961],[608,782,781,987,1116,1937,660,1189,2558,2730,1835,217,764,1582,1567,429],[2372,1276,983,264,377,352,207,1176,2846,1160,1069,1299,287,28,471,275],[1569,1555,195,161,1549,162,1448,971,1574,1594,1068,1597,2160,973,1556,1452],[299,1006,148,620,1007,1487,2239,1275,431,1812,695,1255,1780,787,738,1439],[512,1329,855,1521,1061,1087,968,1610,1207,437,1562,989,558,1673,1221,559],[2354,87,942,1348,179,906,1375,567,899,580,1340,582,845,641,768,2173],[1919,1268,950,862,1604,975,480,632,633,566,882,938,1090,2012,1404,851],[1182,717,149,1858,757,734,1782,1399,1406,1366,1513,2489,2491,486,139,1226],[1228,554,623,1074,481,1994,900,2282,1707,1426,392,618,98,1137,1114,2159],[448,1070,368,791,725,1277,1280,1420,2241,1425,1816,298,1529,1396,1398,758],[627,762,806,760,1242,1243,831,1436,1553,1172,1477,259,2521,1489,1518,1566],[1415,1195,679,2721,925,1380,1469,291,1428,1461,1253,932,1045,955,335,1558],[1603,1451,198,2023,1113,360,1389,1138,2448,1161,1381,1519,1446,1354,1612,1130],[396,1357,168,1703,1093,1730,1467,426,221,1405,1688,265,2849,1522,1071,1206],[1153,1326,1278,1460,1430,719,305,388,1150,258,1464,282,912,1121,2242,826],[492,869,1593,1287,191,1219,972,445,568,1187,1470,1282,446,466,1423,367],[1711,477,872,1862,1327,642,1577,1527,1528,1244,1350,1311,1429,2062,1312,519],[621,509,412,1810,1111,1227,2179,495,2278,433,1973,1974,714,715,1298,435],[687,572,683,386,415,560,436,629,681,128,731,1910,1048,397,837,783],[984,739,1025,811,1809,2371,1154,1214,1920,873,1004,1168,1102,1145,756,1861],[947,2831,1575,774,2835,1504,508,518,1059,969,1249,832,2215,2192,334,418],[2425,655,937,419,2426,656,919,1296,561,562,563,1378,479,536,1307,966],[967,379,741,1392,510,569,382,1143,724,1933,1297,898,1261,841,743,744],[272,2374,1622,160,1620,2410,1024,2024,1658,745,2474,308,2466,484,1621,2411],[746,186,2477,785,1811,1602,666,579,1370,581,2031,772,2027,1371,583,1617],[589,1963,1898,1105,1248,591,1352,575,1899,1449,907,1376,1572,2174,2753,2529],[823,686,1039,513,423,857,813,732,1911,766,1050,538,1265,1741,767,482],[496,1129,634,1393,1041,933,1935,619,450,457,670,2276,1017,1294,1020,1543],[889,1508,2018,1151,2556,1859,1021,375,1022,890,624,395,958,1815,1152,376],[204,1783,1993,1977,600,718,698,893,699,1407,529,2488,2571,700,2468,2028],[1026,438,1614,439,404,405,965,2490,894,403,1874,1896,1659,2132,705,1753],[1754,1793,511,1323,522,921,2277,555,635,2208,577,1057,1773,2001,665,255],[2170,1054,1063,1578,547,1013,721,1030,366,936,896,1672,442,1410,1034,449],[443,1411,2664,2280,636,1512,1734,2285,1056,684,1386,1488,1927,612,892,178],[981,2310,1799,2522,617,2296,1646,307,175,1018,728,1943,2323,1618,644,917],[1239,866,712,646,924,378,822,1443,777,903,754,696,1936,750,795,751],[752,904,720,761,524,1544,676,677,2064,1756,601,1241,830,689,729,776],[534,693,1732,498,780,1510,1391,740,1390,1291,1157,527,716,595,1581,730],[1319,867,802,850,833,389,930,970,153,1036,432,2194,847,1505,390,1926],[599,1288,2218,1728,1422,1235,154,549,1347,897,384,1139,879,293,551,1676],[1101,2506,2618,844,1830,2305,913,1763,2306,369,1605,685,1388,456,1042,373],[1606,682,1599,1051,506,520,2193,846,1363,428,2314,289,1499,1358,1845,374],[1814,361,674,362,2240,2316,1233,2325,2492,1462,1290,1155,1791,923,1613,1035],[1052,908,1616,1164,840,371,2188,2595,1224,1292,1532,884,1028,1912,1665,1250],[1181,1254,394,1595,1205,2472,1953,1047,2029,1442,1267,1123,2233,1627,1245,1104],[1273,1418,1060,1598,1119,1681,790,2365,2395,1305,444,127,231,1565,1615,1098],[1600,2673,1573,2335,454,2362,697,1216,1520,654,1382,1271,1335,1208,1097,1082],[1083,1085,1084,1086,1088,1089,1427,868,809,2083,2619,500,701,1213,2672,1148],[1147,1414,1324,1204,1369,1561,1623,2638,1516,539,817,771,2381,1009,1314,411],[302,960,2631,1313,1197,1200,1483,1394,1417,2756,2562,2257,1395,1397,2741,2259],[2451,1785,1165,1128,1365,1173,1198,1199,1484,2258,1362,1364,1496,1094,2353,856],[1332,1238,1293,2373,995,2396,1421,1400,1256,1611,2569,1081,2430,1237,489,2337],[1947,1501,1033,1502,658,1315,1264,1316,1860,748,1272,1266,1331,2587,1337,2045],[2605,2445,1339,905,1530,1317,1997,1321,183,1322,1333,1385,516,2040,749,1542],[324,931,2552,1431,2689,2019,1490,1281,941,604,773,622,467,502,630,503],[468,393,861,1383,820,926,860,1438,1257,858,292,727,1269,1479,1457,1463],[1955,891,1234,1482,1236,1481,2543,703,2537,1579,408,863,953,1885,1922,1412],[381,1032,1029,1185,614,453,1474,490,1475,1750,2086,410,459,1179,1789,1699],[2452,1351,464,1180,1790,1700,1485,465,1486,2108,494,1019,980,553,521,2447],[391,455,928,865,370,487,653,413,2004,2002,1027,485,517,1005,1062,1053],[1049,1473,427,797,733,1865,1044,1203,550,920,552,694,1295,2216,1992,1873],[365,895,722,2783,786,1346,564,2312,878,1135,1217,537,1563,2784,1092,2469],[1897,1939,2332,1309,1003,1190,2473,704,1787,1913,1310,1998,2069,167,1733,2243],[1693,2244,2136,1794,2246,203,212,765,2025,1891,407,2158,1450,1010,914,1900],[1803,590,1805,1804,2161,1648,1576,2408,592,593,1968,1286,916,1301,1918,1758],[594,827,576,702,406,422,2005,1684,2026,1453,798,199,2547,759,525,805],[625,603,874,875,2570,530,876,531,943,944,440,945,441,131,956,2281],[2331,792,1735,793,1193,794,769,2245,1890,2247,573,663,1982,574,664,952],[639,2641,2099,2253,726,747,976,1806,1877,474,1746,1247,1712,1914,515,1915],[1870,2220,2070,1100,842,669,645,1014,690,691,2014,800,692,801,1987,929],[1077,662,825,169,2206,409,881,1983,1836,387,2708,1263,1876,1037,707,543],[1353,585,586,1011,277,514,2364,1686,710,864,2050,372,2211,992,1075,1170],[2175,643,2450,843,1853,770,1886,763,1996,2113,2038,1866,651,652,1879,1592],[1880,1824,2567,526,2424,1776,1131,1000,1001,1002,93,2231,834,870,835,871],[901,610,1318,1016,1777,2736,2010,648,647,1320,2011,1012,588,775,994,1149],[709,2428,1766,2111,1934,470,2351,626,2112,2063,2693,556,497,609,1377,1437],[964,939,1434,570,2611,1834,946,1875,1099,1140,1220,880,1683,206,2308,824],[1360,706,1962,452,1644,2358,2334,425,1223,1079,2048,638,2080,1080,2610,103],[488,2077,424,615,1038,491,1015,828,836,1887,2725,959,1634,1635,2747,613],[528,708,2544,1846,1466,2612,1844,977,1344,1387,671,979,1689,493,849,848],[1908,430,571,637,1779,2166,2015,1066,1691,1498,1058,2414,532,192,948,990],[991,951,1639,2205,2752,1078,2095,1966,1928,542,1110,2107,611,2481,1493,1040],[2236,156,1107,2597,1624,1774,1251,711,1109,2087,1984,364,2154,401,416,1108],[1671,2180,1046,963,962,363,2313,1055,1494,2382,974,667,1274,883,778,713],[997,1283,996,999,998,742,2054,954,1202,1252,460,957,2505,533,1829,1981],[483,447,1359,501,1349,659,2102,2103,1526,578,1472,2379,2288,1872,2140,1196],[672,1419,1225,461,918,885,2172,1959,1932,2266,673,1416,1169,1729,1921,2210],[1985,1747,1222,2699,2700,1144,678,1478,1279,1500,1133,1884,2403,2097,1210,616],[1709,877,814,2321,1260,804,1801,2084,1833,380,2006,1117,859,1163,657,1118],[816,839,1424,818,2402,949,1765,640,2030,1122,2295,1670,2091,810,1106,587],[1506,1901,294,2145,854,1495,2146,607,1125,1537,2563,2418,902,1717,1126,1539],[2223,2261,1158,1159,1657,1384,1103,1171,2545,2815,1192,1740,1174,1413,310,2147],[779,1201,473,2114,1784,812,1379,1821,2591,2497,2560,1191,505,1188,2696,2647],[661,2284,1124,1212,650,1619,1065,472,1669,2049,668,1675,1706,1215,417,1218],[540,1064,1476,1440,2366,1491,383,2322,993,1492,1142,469,1447,2494,2519,1523],[1146,2819,2518,1525,2416,2478,927,1285,507,1262,1408,1096,565,1136,2586,1166],[1336,1167,2444,2626,2442,1338,2627,2443,2604,1211,2786,2234,1531,2551,2359,1302],[1303,1304,2520,1964,478,1559,985,1367,986,1368,1560,1660,1742,1334,988,1345],[1402,1031,1306,421,2782,1517,940,688,1240,2596,2598,1678,1708,2301,628,548],[1802,1904,649,2554,1864,1043,2131,2191,523,982,735,557,934,2635,602,2219],[935,2568,1923,385,1308,1076,2770,2818,2589,1524,1120,799,1091,462,463,1722],[504,1209,1073,2232,1289,451,2056,1115,911,1687,915,2007,1372,1649,1403,2157],[1373,1194,2429,922,278,414,2033,796,1568,1503,1570,1444,1141,1571,1445,1601],[2509,1374,1177,1950,2724,2022,1848,1535,2059,1538,2534,2501,1465,2692,886,888],[887,1990,1991,1112,605,1246,606,2118,808,2355,680,1764,1072,853,1792,723],[819,2122,821,1454,1607,1455,1608,1507,1533,475,1175,1456,1534,458,1127,1540],[2716,1471,1497,2755,1771,1825,1609,1849,2060,1132,1409,1514,1330,535,1183,631],[1184,1134,784,1515,420,1258,402,1259,852,838,789,910,1713,1008,1095,1328],[1186,2196,2293,1715,1433,737,1458,546,545,1459,1229,1231,803,1230,1232,1546],[1547,2328,807,2535,1867,2375,815,214,2330,1284,597,1342,596,1341,978,1355],[2407,2465,1894,1878,2009,598,1343,1356,2406,2333,2346,1583,1584,1585,1586,1587],[1588,1589,1590,1591,1300,1557,675,1832,1162,1468,788,544,755,1536,1178,1480],[1951,2820,1325,1552,1401,399,400]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x11c3802546b13b98,0x254130a098026954,0x3197ca0254130a80,0x253a411c38024791,0x1d41370254cb1370,0x1702581d4137025c,0x872541da670253a4,0x18b360c0d2541293,0x9380251293097025,0x46b1493804a25412,0x3702546b13aa8025,0x2546b813802546c1,0x25417025423d1370,0x80253a413598707c,0x2541370253a413da,0x37025479131980a9,0x6254149380625449,0x13f980625413aa80,0x806254813804a254,0x413d0d8062541399,1573]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 1259) (nx := stop_X7) (decH stop_P8 1366 [0x291a291a29391a29,0x2909291ad7d1e1f,0x4e2942927c292e1f,0xe7d29429044e2923,0x91c792a79294054e,0x93e1f1c791c79bc7,0xdbc1c79464e1c027,0xc3d930a379bc1cf7,0x9374e0a30a3930a2,0x3393d908d30a15d3,0x4e84e361df930a39,0x61d38b3b9a4e38b9,0xbc4e35b4e3b938b3,0x3b38b38b3013d4e8,0x3835d25d18a13bea,0xe05ef4ee4e28d18d,0x13bfc35e25e3fc15,0xbea33bea3ea13bea,0x3134e1f3b45eea33,0x5e1f1355e8a118d,0x75e8a16e1f01365e,0x99038e1f137e1f13,0xbc209909e1f185e0,0x6955a56956959902,0xe95e6956956955a5,0x5e5095d9392a39a5,0xdce1fbe1fae1f39b,0x8d36939c5e548d38,0xe1f858de1fd5ecb5,0x69bb45d5695fe1fe,0xa52ae5e5a9369a95,0x36968d1f1f50f1f2,0xd206e73692f1ff5e,0xf1f3f1f26e216e78,0x8d276f1f5f1f88d4,0x9b78da8d298d78d9,0xf1f7f1f246e7236e,0xfb8daf1f9f1f56e8,0xf1f66e2b9cf1fbf1,0xe2092ff1fef1f09d,0xc8d3ab92002f0c76,0x99a6e96e86e03a8c,0x3de8d3a33dd8de1d,0x6e3a993abab6e3a3,0x933d3af9993ae1dc,0x3d102fe1df8dd6e9,0x3de1d99e6ee1d993,0xe07e202ff6e7a973,0x2f37e09d27ed8d17,0xd29d19d402f47e30,0x4343434343502f39,0x602f343d955d57e3,0xd30967e3430943d4,0x702f77e65d7346f1,0xfa02f902f802f49d,0xa7ec02f97e87eb02,0x7e05e9f1d565dd95,0x5c9e7ed7ef1dc7eb,0x508e0e95095f7ec9,0xee95e95e95e9508e,0xe38e59d509028e18,0xe968e67e5e958e48,0xf02fe02fd02f0e95,0x8e598e88e012f78e,0x9e90e9079d69d50a,0xeb8ee9c95e919e91,0xd8ee975dc95119c8,0x112fc9489dc9285d,0xec999d119129e929,0xd09ec954c92f8ee8,0x32e9c9e9c94c9569,0x212f070390c9e9c9,0x19e07312f2907a9d,0x8290b9d2902929e,0x2f0fa39029039e29,0x1a512f0090fa0841,0x208029039612ffa0,0x5e95e95fa0fa049e,0x95e95e955a5e955a,0x94d9409569e59ee,0x404079e712f45e95,0x58499ebb89e05045,0x9cb95d5e95812f48,0xf5a9e45a94e9a95e,0x54e9b9ea12f54912,0x5705e90e90d9ec9e,0x5d057e9e29572c58,0x509295c9d2958291,0x39595a39595a3959,0x89d39c12fb12f598,0xaef9ed9de12fd12f,0x593959391ae5980,0x9a939592c53d5598,0x59e9d2ae5598a905,0x22ff12f3ae3a5980,0x322f3a7222f122f0,0x3a74ae3a7b97422f,0x73a7b97ba522f3a7,0x6ae05ae9907b973a,0xd7ae02a5ae0622f1,0x2a02a02a0998ae70,0xf190ab09902a02a0,0xd8daae9ae990722,0xc09c09c099caebae,0xeb0949eb49eb9909,0xb4900d49eb49eb49,0xae49eb49eb00d49e,0xbe822ffae09eaed,0xa5df9da22f49922f,0x3d1be0adc22fb22f,0xd49cbd22fd9f9d6,0xbee22f490940d494,0x22f6be5be4be3be2,0xad232f8132f032ff,0x90940d4940d332f1,0x40d7be432f4940d4,0x5d121812ea140d49,0x1abe299be8be35db,0x32fbbeea15ea1529,0x98a173d5cbe18a15,0x2f1513c102ad1510,0xf10dbe1575e18a63,0x8980d18980d29732,0x9189298980d8980d,0xefbe89189ebe80d8,0x2f12913ad291ce0c,0x29932f89d5dc5d83,0x9c32fb32f189a32f,0x9d2ce294ad129892,0xf32f3cee32fd32fb,0xad042f2989294ce1,0x2f81242f5ce142f5,0x5d83d29816ce2934,0x98ce7ce897ce93de,0x180d89180d299ce8,0x42f1891ace180d89,0x989146ad1ccebce4,0x91b9542ff5d02d1b,0x89c5dfceecedce18,0x18912993d83d17ad,0xf18642f0de18a104,0x11de8918ad010742,0xf1842f412d12deca,0xcab42f3dea42f942,0x2f12deb9ca4de1b9,0x6de5ded42f1ca1c4,0x191041ca1ca1e42f,0x10052f18f42f7de1,0x9c91919deca18de0,0x493be2beade191b1,0x152f191b190919b9,0x29ad191bde19b949,0x191baad191b19419,0xa519491902491949,0x59badcde259aa59a,0xddadcad10ddde592,0x51ead5ede13ad56a,0x2592fad29429252f,0xbd2fdeaa5924159,0xd11999e0ee2591bd,0x52f352f19a3d122b,0x2f043bd14b959b94,0xd15091194bd1ee55,0x9652f2ee6bd2195b,0xb4ee02193ee42841,0x2f02d706ee5ee595,0x2f952f852f7ee175,0x2d217b52f40bda5,0x73de871d1281890d,0xce290de9ee8ee7aa,0x52faee2ee7277de5,0x271706d9ad9ebeec,0x27e52f828d52fcee,0x7ee1aa20d1717b97,0xeeedee1062ff52f4,0xfee120db91720d18,0xce142fe1fe0fe14a,0x62f3fe1420d120d6,0x15fe20d14fe6161]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x413702585d413598,0x704a254135980625,0x541319802513f909,0x25413b919851d02,0x4813710d02548138,0x39770269541704a2,0x2541f93970254129,0x5939702ea5413970,0x2541293bb802541,0xe0d80254129312d8,0x41293d9802541293,0x8025413f912d8025,0xf9d98025413f9e0d,0xd025414938025413,0x3bb804a241493710,0xea5413d9802ea541,0xa710d025413aa802,0x2548131987025410,0x413b98062543b970,0x2548130b810d025,0x931980254130bf98,152596]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 1259) (nx := stop_X7) (decH stop_P8 1132 [0xf1922d02a262f390,0xd9462f039040362,0x2a02a099562f70d,0x3d47aa702a02a02a,0xd32d7d5d12d17bd4,0x40942d4c3d7414b3,0xd48662f16fe709bb,0x1985d7b932d78171,0xa01862f762fdaf5e,0xdf8e77fe962f90dd,0xda0717abdda9bd8b,0xdacbd79fe8febbd,0xa62f07da7da72ada,0xeebddbd0d3d49009,0xd09009bfe1b01baf,0x49dfecfee3d090d3,0x9d3d49d3d4904907,0x62f0ffeefe49d3d4,0xd49000fd62fc62fb,0x904900cdaad490fb,0xabe200f100f03c04,0xf3cab03c0ab325e,0xc03c03ce62f03030,0x27c409484094c403,0xc29500f400f14814,0x1600f409453c4297,0xf700f03c45f62f,0x590a00f14900f148,0xf059b00f05960590,0x590590591cd6072,0x19aa195919591959,0xfc00f59195919aa,0xd193e00f1975d3d0,0xf8cbd6bdf00f32c,0x1959319598359301,0xf1959195938172f,0x4cd83098193cd311,0xf310fba210f3a859,0xc6cd5cd79510f410,0x3a7cdba3aa0d29dc,0x3a793aa0dba3aa0d,0xd3af9cc3acc610f,0xcda0dcca0d8cdcca,0xbcd3abacd36a66b9,0xf3b9710f60b30b6,0x3910f6a6bb9ccd81,0xc10fb10fa10f6acd,0x6e10f3d10f6a36b3,0xa6b36c8e28ef10f3,0xb6a6b6af3d272f6,0xae220f120f6a020f,0xb6a496ab949320fe,0xa649520f6420f6a6,0x64961949ffe620f6,0x72f196ba720f1a49,0xcd1a0b81d472f0b3,0xa572f0b820f61a6d,0xb191a6672f191a6,0xb1a0b81d772f0b1a,0xe06a66a0ccd671a0,0x72f60b60b6920fa5,0xfa20f0c10f604d78,0xecd604d7c20f6b20,0xa90f90a90f950760,0x50506c9fcdd20f0,0x90f9050e20f9b0dd,0x3c9530500950090a,0x3f20f41dd3c9972f,0x3c9130f3093030f2,0x3c93c9313c931935,0x9b72f6e9a72f6e96,0xab6230fe9c72f360,0x936e96e9652d6e96,0xf4330f3e9d72f3e,0xe72f3093530f0343,0x90c34932dde932c9,0x9193730fe9630f32,0x419091949f72f194,0x90919930f219830f,0xf1981931949a30f1,0x949191196be49b30,0x9652d649082f6491,0x496182f52d652d64,0x30f49c30f68652d6,0xb49649652d6e30fd,0xb4924494b49282f4,0x4921949382f4b494,0xf294bf30f0c4b34b,0xf4b3dd7be494b040,0x9240f4b49482f140,0xde61616161616164,0x161616161340f618,0x2d8962d18962d296,0x8962d8962d891896,0x5d298682f582f898,0x8929189782f12917,0x9ad99d18929882f8,0x4dd8abd9bd5ad189,0x8540f440f8918929,0x8898982f2989298a,0x2f9b1a9b1a9b641a,0x9b7c9b39640f1aa8,0x41a9b1a41a099b39,0xc1a0c1ab82f41a2,0x2f740f1ac82f0c1a,0xc840f1a5dd290cd8,0xdd1a0c1a0c4b0c30,0xf82fe82f06ca61a5,0x6ca68ad6092fca6,0x940fbaca6ca06ca6,0xbab9b40fba5ba40f,0x14dba72dbaf972d,0x40f0c40fba7dd6dd,0xa3aba14d39d72d3d,0x14d8dd72d3a03a0b,0xd14de40f72d9ddba,0x5c08084c05014d72,0xfbdd05050add208,0x9009050095009f4,0x29b0d4ab0d295050,0x392f292f192f4ead,0x294a12dc5d29492f,0x8429844a692f592f,0x4a44ab0d294a29aa,0x50fb0d4ab0d4a29,0xcdd250f150f4a44a,0xe7d29350f14fad29,0xf294a29450f792f4,0x12984550f992f892,0xfddeddddd29a92f8,0x4a750f650f4a650f,0xfb92f464a629850f,0x64a6a96a964a6c92,0x950f6464a644a6a9,0x7d92f37b3d534a68,0x3829b50f309a50f3,0x341c50f435e92f29,0xd31ed290ed372932,0x4490a2f4f92f292e,0xd494e50f294d50f1,0x50f1949d4490940a,0x914494491a2f249f,0x23ed0492fbd4944,0x9160f4ed1081060f,0x1010100973d0102,0x260f2a2f101]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0x19da802541319598,0x25414930b8025413,0x139a802694149370,0x24130a99710d0254,0xb138025412930a80,0x625413b9802ea546,0x1fa7025411c30a80,0x806254139a806254,0x413da80269541359,0x25470d1319802695,0x30970254cb135980,0x9702548139702581,0x481395d802541993,0xd980254813bb8025,0xc0d2541370254813,0x198a5d0254131980,0x25f0d136ca025413,0x5413706254135980,0x80d2548138080d2,0x130980254813b3d8,0xd02ea5413804a254,16]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 1259) (nx := stop_X7) (decH stop_P8 1194 [0x6903a2f1056985e0,0xd0460f20360fda02,0x4a2f5ed056906916,0x1d02057ed6ed900f,0x60f6905a2f10690e,0xf20760f50d0660f5,0x696a2f009d690860,0x4de2923ed2969020,0x87e0297a2f8a12d1,0x12912918a2f29829,0x291960f29d929129,0x398a399a2f290291,0x10f26d3926d3926d,0xf8a83926da60f393,0x39b60fba2f8edaa2,0xc60f8a1391391391,0x91aed394ad1399ed,0xfbed0d60f8a13913,0x4da2fca2f67a6e60,0x7aea2f67a60967a6,0xf60f67a67a6467a6,0xb2f52b5fa2f87a68,0x70f3b2f2b2f1b2f0,0xaa832b3859a4b2f0,0xb582b82b4cd170f8,0xd5270f9dd2b52b52,0xf5b2faee5ded9ace,0xd0c9532b36b2f370,0xc9eed470f5c0c936,0x50570fc90c90505,0x41a5050c90c95009,0xa1a4293929391a2,0xb2f21a0a41a20a1a,0x391a4093909391a7,0x2f8b2f41b0d4a11a,0x14a174aeeedee19b,0xa1b0db94a1771d18,0xb2f14a1670f1b0d4,0xf4ac5d14fed770fa,0x14a129fddddd1870,0x4a181d6168bb2f14,0xccb2f3bc3931970f,0xbc393393bc39373b,0xa73bc3393db2fbc3,0xffbe1fb2feb2f47a,0x70f741dde0fd7150,0xf1c2fb70f0c2f4a,0x3c2fd70f12c2f7c7,0x47c0d0fd74c2f0fe,0xd6c2f5c2f4e70f7a,0x94b97a8c2f7c2fb3,0x97aac2f4099c2f40,0xf47a4bc2f4e70fb,0x29cc2f41fd080ff7,0xdc2f4147a47a42ce,0xc2f42280f409180f,0xf7a498d6462848e,0xa2a792fd792fd438,0x40d2ffc2f3fd2a0d,0x6cd792a2fdcc79cc,0xaedda01d2f2a2ecd,0x9680f580f480f2a0,0x9da2a4fdda2a7947,0x792a792a0780f2a7,0x99c7950d799c79cc,0x80f880f792d2f9c7,0xcc79a80f9c0229d9,0x37950d9c5fd50d9c,0x9c80fb80f45d3995,0x3135d80f399315e2,0xd2f31e80f70d3009,0x93905d2f34d2f13,0x8d2f7d2f6d2f58d0,0x2f70d0703948d38d,0x716d02da03ad2f9d,0x5bdf80f390bd2f20,0xf0a3959398398aa,0x3909190f29839809,0x5939aa39aa392959,0x9d39390f290f5939,0x90f29cd2f0a490f5,0x392ed59394bd1ee5,0x690f295939092959,0xf3cd29593959790f,0xd19f901924d19890,0x24d1924d19f91924,0x990fbcd010d24d19,0x9dd2fb90f6fda90f,0x95b3dad7fd6820f1,0xc90f19b906a190b1,0xb6a195bb9198fd0,0xf0d90f1906a199fd,0xf6d00f1965b19390,0xd2f920f675b19e90,0xa0e2f8fdfd2fafde,0x70b72e2f1e2f6a66,0xe2f3e2f0a0ff90f6,0x70f0be90f61a0f74,0x25e2f35b2370b762,0xf932322a0f323a8d,0x93f93933a0f235b3,0x93a8d6383a93f93a,0x3a93f930939bfd33,0x2f359304a0f59309,0x97e2f30966e3596e,0xf3cfd5976e29382,0x29840f7a0f6a0f5a,0xdfd293a935929359,0x55a5e95e95e95e95,0x810f8a0fe955a5e9,0x49e2f58e2f9a0f45,0x94d9409be2fae2f,0xf545454e982de95,0x5e9bb50942defdaa,0xfba0fd8ece2f54e9,0xd85ffd484de2fca0,0x82d55dcb582de982,0x1616982d4e982de9,0x169ee2f169da0f18,0xf69316919169fe2f,0x91691690969090f2,0x293ea0f8b31f2f36,0xc3b93b90b0f3fa0f,0xf33c1b0f33c3b933,0xf4f2f3f2f733c2f2,0x42b0f78786f2f5f2,0xf7aa77f2f102d38d,0x704ddd83d6ed8f2,0x7da2da272172a02a,0x55955955955957b9,0xf3b0f5955a55955a,0xfde2919295195c90,0xe2bd199f2f4b0f,0x9e519295929af2f5,0x59559585095810ee,0x9cf2f2919bf2f519,0xd2c2959509198190,0x519295a91959a946,0x5b0f295192919519,0x56b0f295295d946d,0x8df2f2958509690f,0xf2fef2f192950929,0x93830953d3003f2f,0x1931931930919381,0x97b0f37319329193,0x3f319790f38b0f1,0xb0f0a79b0f185d71,0xa092c0a319bb0fa,0xf0a540faad69d709,0xcd0a3db0f0a07cb0,0x90a09e9d0a371973,0xf646464670a70a70,0x46468eb0f6464340,0x86f9686a96f96a96,1606]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x1b939706254132c8,0x2541293b5d80254,0x4138a5d0253a4138,0x5a254137ca0253a,0x3b90a7062ea54138,0x8025413b9bb80241,0x30a598025413b9d9,0x254130ada802541,0x293198025419a397,0x25411c319802541,0x25413706253c4138,0x170254139ad980fb,0x2ea53a4138706254,0xbb98025413194b80,0x25490d1370254130,0x4136025413190980,0x254130b9a802a4d,0x954138025422d137,0x253a414938ca026,0xd41370253a413aa8,0x702541197025c3]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 1259) (nx := stop_X7) (decH stop_P8 1255 [0xf143d4aa4fb0f494,0xdf9d403f303f4203,0xf20e4942d4aa49a5,0xfc70f4490c0f4fb0,0x494ce503f2c0f1c0,0x2a3c0f603f414494,0xc0f903f803f703f4,0xc0f20e420e42a194,0x81d670f46c0f4945,0xab03fa03f6fd290b,0x3fd03f6a29c03f6,0xd7c0f29013ff03fe,0x9afd113f29b9298a,0xc0f800f8c0f681db,0x6cddfed29213f0b7,0xb7fd2981d29c20f,0x1d313fac0f299c0f,0x950943d495d5298,0x513f65413fc965d5,0xbc0f5d9545454353,0x19668e54613f5454,0x1909713f19119199,0x19091999813f1999,0xdccc0f9919991999,0x2930edc34d9934d3,0x934d99dc99dc8bdc,0x9569534d9934ddc9,0xdc0f5dc0f6956956,0xec0f6955a56955a5,0xf5fc0f2a40e5913f,0xf500f0d0fa13f160,0x69d13f16dc13fb13,0x3f3693095d916d2a,0x1d0f5f13f2a52ae1,0x69569cb52a22d50e,0xf023f3d0f2d0f52a,0x6938560e223f8123,0xa9323f0b0f56dbb3,0x4d0f1a14d0fa9369,0xd0f423f11a1720f1,0xa11ad5dfce14dcd5,0x3f1b91a18523f141,0x1a71d181b9723f62,0xf1a15dd61611a1b9,0x70eb60f823f816d0,0xf43983944d397d0f,0xf4a23f3909409923,0xfd23f070fc23fb23,0x3944d3944d390e23,0x44d9c0f39c40f44d,0x9350f49d0f8d0f39,0x94394394394ad0f3,0xbd0fd4e043943943,0x4a88d6033ff23f4a,0x9133f09b4a69b64,0xcd0f4a333f0233f,0xf294a44a04a9b09b,0xd0f47cb8d297c433,0x9533f429ed0f629d,0x33f4b29633f297c2,0xd9933f29833f3297,0x29fd0f7ca9297c29,0xda0bd0f297ca33f,0xa0da390da80eb33f,0xf0e0f39010c33fd,0xe0f039072e0fda1e,0x370fda030ad0fda3,0xb050d02bd33f02b0,0x2b0e33f50d050d02,0xe0f6e0f05e0f4e0f,0x50d02b039d2b50d7,0x2d66af96a92d6a2b,0x992d1992d66a6199,0x3ff33f6af70f92d1,0xf96ab9143f6a5b04,0x343f6243f6a92d6a,0x6a0b6a6291fd443f,0xd0296196196543f,0xd6090ec900909cd6,0x4040400904043028,0x5040404040409040,0x9e0f208e0fbc06ae,0xf50643f170d05050,0xbe0f1289162d2ae0,0xfde0fce0fd70f189,0x189550f18912d743,0xffe0fee0f410ee89,0x2d1b9894c0f1843,0x43fcee1891b98f5d,0xf0f61623fea43f9,0xb32b52b511f0f891,0xf2b2f0f2b3839a2,0x40f2b35a52b5a32f,0x4f0f9a3f0f3b43fb,0xf2e0fd43fc43f383,0xf5f0f053ff43fe43,0xf3832b253f80e153,0x2b2c39a66d08d6f0,0x32b3a9353fa4e383,0x297a453f297a29a9,0x4b294b29647a294b,0x3f653f297a29553f,0x7f0f7a853f294b75,0x297aa53f29953f4b,0xfa6e9f0f8f0f294b,0xcebcecf0fbf0faf0,0x250f770f5de5d0f0,0xf5cdcad764d54d7,0x9eb53fdf0f080fd4,0xfa0ec53f3aef0f5,0xfce0fff0f764d71c,0x1f1febae53fd53,0x764d54d764d7f53f,0x6e19163f063f764d,0x9263f101f1941948,0x90974d198201f190,0x96301f191a091981,0x190363f1999191a1,0x63f508c50d901999,0x63f563f179eb0e04,0x1f1d050ab763f056,0xd80f56d505e401f,0xa729771d29829715,0x3f29963f863f429a,0x3fd5d42927c297a6,0x94c63f29829a7eb6,0xd39d0d392942942,0x395a39d0d395a39d,0xd0d39d0d39839d0d,0xdd63f39940fd0d39,0xc0e470f501f398d0,0xe0f39e63f4398d0e,0x46e0f39f63f43940,0xe390976d36d073f,0xf0f4d93984c3909c,0x94a939d94173f395,0x94394398a94f939f,0xbb273f84e0843943,0x1fb0e053d9cb3d9,0x1f0ae3d053701f16,0xd950ea01f901f380,0x73f7309b01f30353,0x878573ff50f473f3,0x2909673f29729787,0x97773f2942957297,0x1f429094292873f2,0x94294973f29829c0,0xa90f6e7d01f2942,0x73fe01f0090a909c,0xff01f07c73fb73fa,0x7f73fe73f808d73,0x797083f9c09c011f,0xf111f8bbeddc183f,0xe8bdce0e79e0e211,0x9e0e798b798bdcf0,0xa86d0101010798b7,0xa101010101311f08,0xf1010108a108a108,0x60f283f07b019411,0x83f99483f383f190,0x907b1907b1901905,0x511f1901901907b1,0xf1a9181a91812127,0x91b00f27950feb0,0xf2611f12092683f1,0x1e36b84d33a7f60,0xa3911fba811f711f,0x3b11fa11f45ebbeb,0xfabb9a0eec0f3b9,0x1e3a84d38cabf930,0xfbf0f700f783f01,0x1f38c09dab321ecf,0x1eab3883f3a33ac1,0x83fab41ed11f38c3,0x8cab8ce11fab8c9]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0x131a70253a413998,0x1970254136a76254,0x54131930d8025413,0x2d70254131999802,0x254129380254133,0xa80253a413b984fd,0x431959702541319a,0x137025413d3d7025,0x25467d13702533d4,0x61d137025461d360,0x370254b4d1370254,0x546b1293806546b1,0x4130b802e9413602,0x6025129319702ea5,0x2541301d70269813,0x412938024813b970,0x6025c941370277d5,0x625418c70247913,0x5413804a7c254138,0x54130b597092d62]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 1259) (nx := stop_X7) (decH stop_P8 1276 [0x9a29a01051e9951e,0x90199b83fa83f61e,0x90ff8d51e999a209,0x1511f411f96d9a2f,0x9a021f29af11f29a,0x99ab9121f9a999a8,0x7e0d7b97991999a9,0x50f9ce1d83fc83f4,0x221f74145ee71e78,0xc0ff83f321fe83f4,0xe193f1f0f1093f76,0x91df0d71e7293f5f,0x1d9ed8421f09f0d,0x81e01d493f393fd9,0x693fa6d01dd9593f,0x91df0da6df901df9,0xd91df0d80991df0d,0xd510f91df0d91df0,0x8421f0991d521ff0,0x80f621f01d64e9ed,0x9a80f01da6d680f5,0x211fa6d809721f80,0x1e4c3a2d098c821f,0xa1eb6d191e3825d9,0xab3d9bb45d3d9b1e,0x7bd13109a2d3ab8c,0x1e30994d3ab370d0,0xfbdd05080ab396d9,0x921f10505b6d1600,0x793fa3d121505b5d,0xf60e2ad2993f893f,0xa0105695b93f1a93,0x1f29a26920690159,0xd0f69b21f2dbe8a2,0xf41e5b969b906d3,0xc21f260f9a29a20a,0x3f25d21fc93f9ee1,0xd4a20d46916925d9,0x9409e93fd9d4820,0xdd81a3f0a3ff93f4,0xa944a71d7fe294a4,0xd4a44a20da9294a,0xa3f2a3f4a84a44a2,0x8fee21f44a4dd843,0x44a010f844a299fe,0x40404a844a29db0f,0xb0f906b040404040,0xc1e4040404040406,0x94094c4a3f409419,0x40994995a3f14840,0x48c0f96ec1e42c1e,0xf21fd1e14cae8ae1,0x47c429031f42948,0x1131f009058c311f,0x1f08a3f57a3f6a3f,0xa0d0fe1e10810223,0xc21f9a3f101010f,0xf02a0569ba3faa3f,0x7bd7ed6edda3fca3,0xe5ed0331f569331f,0xcbe531f431f02ef1,0x69569731f631f65e,0xf21e695695690690,0xa3f2a02a831f0a20,0xd21f8bd69069569e,0x901ccb07690690,0x808fa3f931f0763d,0x3fa31f071b3f0b3f,0xb31f74b3f3b3f2b,0xf475b3f1c01cc31f,0x4734e19e1712ed31,0x17414009bb40942d,0x20f47d7d48186b3f,0x1094091a947122ed,0x9788d18187b3f1a9,0xab3f9b3f8b3f7413,0xff20f4787878bb3f,0x3f478f31f830fe31,0x8787832e409409cb,0x1db3f430f4f961d7,0x3f461db9dd0feb3f,0xc3f10c3f409409fb,0xa0f61db9b8d48181,0x1f442e7aa7b94144,0xe7d404b9d0141f04,0x40402c3f241fc3d7,0x73c3f4ee0f709409,0xcb42d373093537b9,0xf037aa0f32930d37,0xc9e3d041f352ed31,0xb6cdb6cdb6c30932,0x6cdb6cdb6c8db6cd,0xedb4c3f6c911fdb,0xf825d341f7b62e9,0x2d6c3f360f5c3f8e,0x7b441f8760f7c3fb,0x2d8541f7bb2d801f,0xc3f411a8c3fea0fb,0x11aac3f11a8197e9,0xa141a11abc3f11a8,0x3c6d60d3cc3f1a11,0x1c9362ec972e1309,0xc6d60df1d40e318d,0xd60d360d1660d163,0x3acdc6d84d60d3c6,0xf131382e6173d309,0x3613616135ed6dc3,0xd11d21d11d21d11d,0x21d11d0921d11d21,0xd7cd21d11d21d11d,0xf8ed641f21d9fd11,0x9a41f941f841f741,0xed4fd3bdf7d721f0,0xec3f095fd1cd92e1,0x8b0fc41f6b0fb41f,0x41f093a0fd41f92e,0x99a4d0dfdf0e92ee,0x999bbb4d0d90a4d,0xf0d3f808fc3f61e0,0x990a9099a90091d3,0x9a4d99a4d0999a4d,0xf0f41f092d3fc6e9,0x9151f051f031f301,0x1f9909251f03d3f9,0x8229990990121f35,0xb2e29092909a2e29,0x5d3f40929094d3f4,0x6d2d6d23ee6d3f29,0x451fd6d292d6d29d,0x1f551f2b2e297fd2,0x29a00fd1e4751f65,0x8292429851f2fad4,0x429590f07d3f429,0x6c9951f646464629,0x946c964646464c2e,0x619fb6464638e46c,0xc6fb6ac19fbac609,0x19fb19fb6ac19fba,0x6120f19a51ffb6fb,0x8c4d61b5c6b51f09,0xa2ee51fd51fc51f6,0xe1b091b096298d3f,0x9d3f19d96cfe09d2,0x6f96c2d6d9191ad6,0xade19ad3f6c2d6f9,0x6c2d6b30f19f51f6,0xa3b29c2dc30fbd3f,0xa3bea3bea3bea3be,0xa3bea3bea3bea8ae,0x4edeacd3f3bb11fe,0xfb6d28d8ae1edd3f,0xf460ffd3fed3f9e0,0x60f1e3ffc0e3f731,0xf4e3f3e3f8a2e3f8,0xe3ffc7e3f6e3f5e3,0xca01f8a061f9e3f8,0xe3ffa0ffc161f8af,0xe3fbe3f4e0d7e0da,0xee2ee0d050febe1c,0xe3f4261fe0d414cd,0xe0d0c0fee3f361fd,0xfee0f3fbe0f1fe3f,0x1f461fe2ee0d1f3f,0x12f3f440f1909e56,0x197110f19419661f,0x983f3f19719092ae,0x98190953d1971971,0x499361f4761f7091,0x74994aa4761fb70f,0x9914f3f4861fef0f,0x42a6f3f41995f3f4,0x4f2e151f051f42a1,0x321f994961ff2ebb,0x7f3f747994b9f2e4,0x1960fc5e03e0a61f,0x414071432d78f3f2,7]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0x41370211d5413098,0x80255fd41370252b,0x13f9998025481293,0xc380254135970254,0x41359c5d80254811,0x13802540d4137025,0x2b41309802540d48,0x3702541492938025,0x413f9aa8025c4d41,0x3d70254493597025,0x25471d360254134,0x9309802541293db8,0x2541309598025412,0x4131a605d5d41360,0xabb8025418b3725,0x541319e5d8025413,0x980254131987d802,0x541493804a254131,0xca02541493875d02,0x3aa875d025413aa8,0x65413097ca02541]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 1259) (nx := stop_X7) (decH stop_P8 1131 [0x9c61f1b61f197919,0x913ee6dd61f0a397,0x90a9f3f23e7923e1,0x9afee7ebf3faf3f7,0x9f61fe61fcf3f0a3,0x90ad90a39090f0a3,0x71f0a791979090a0,0x790a23e0a090a790,0xa5a67aec7a27a60a,0xf3f7a27a67a65a27,0x71f6701fec6ef3fd,0x4f271f004fff3f1,0xf7a371f304f204f1,0xc6d9404fec7a6471,0xc7a674e0aec33e6e,0x97a2cf6d67a6e6de,0x967a6a967aec6092,0x67a571f6bb0f0a6a,0x4f504f43e20977a,0x97804f704f671f6,0x294d4c08085c0507,0x563e771f0553e208,0xf29a2500920520c9,0x4f9a29a29a1ad904,0x51f2829a262192a0,0xa6262d9495be4bef,0x4920cd9aded29a29,0x28290d22d02acb27,0x2af1e232d7b04f28,0x232d7edd2e5d70d0,0x7c04f3723237202a,0x2382c31f309931f3,0x823f7d232323d04f,0x971f871f20e04f2,0x5d02d014ff04f202,0x4d25a1920292020f,0xd4d2d4d2d4d25a2d,0x1f0990f2a71fd4d2,0xf2114f07d4cbdd77,0x91980201d201d214,0x1901901920928190,0xd19d920928282090,0x19a92d919314f22b,0x2192192a919f92f9,0x195a0fb71f019219,0x1f19414f07dc71f0,0x19090190190c4d55,0x9198190741f198,0xd71f27a219019019,0xaf6d29390a7ae71f,0x97a29ecf71f0a390,0xf614f7a397a514f2,0xf814f39bfef7e714,0x9ec7a281f181f081,0x9190f29390929ec3,0x37a097a397aec293,0xe3ed0381fab0f37a,0x9080095c0560d0ac,0x299a0f481f608600,0x605914f6581f0090,0x9d0a14fc60f60dce,0x25a2d2d25a209269,0xed2d2d2d2d2d2d2d,0xd28209d2db14f2b6,0x21f21f201f4c2874,0x2c14f1d920912121,0x1f92f91a92d9161e,0x121021f2681f12a9,0x27b28c4d27b22912,0x4fe14f2d14f027b0,0xf2820202024f49f1,0x881ffa781f0bee51,0x8aa21901927b2020,0xf2808124f2089080,0x9aa012d93d83d224,0x981f89202890aa28,0x81f2324f73e0b20f,0x524f424f2989edda,0x624f2aedda089089,0xfabd2989089724f0,0xa9d22d02acb07824,0x2e042e7924f28082,0x42e744e229eb81f5,0xfb24fa24f72a02a0,0x560d67878d24fc24,0x24f6c81f46094686,0x81f17d682e46465e,0x8e4e81f64646464d,0x1f03d9bb3d9cb534,0x1f0a03532c983ef8,0xf3030903d9efd309,0x9cb0309309309191,0xa68d00907bb00900,0xf291f0c3d70f24f0,0x34f98e0702da391,0x4f491f7097134f07,0x34f709334f881f23,0x1de734f634f534f4,0x1f6ee970f9de6d0f,0x4d4094380f834f59,0x48084a50f0709bbb,0x49da34f65d47934f,0xf4b50f074040691f,0xb37c01f4b34f0791,0x39b3939b3f93a939,0xa93f939b39336e9b,0xe05bb39b398dd339,0x5d34fc34f1691f12,0x991f5e4e891f1050,0x34f22e050ab150d9,0xf10505044ff34f1e,0x150ab0f90535ea91,0xfb91f1c91c911969,0xf1c91c9d9d1692d0,0xfd11f6915b969144,0xf00f158bd1191244,0x691691091090ae15,0x904089016913196d,0x9019344f08943e08,0xa298908908908908,0x298929fa293dc29f,0x9bed298929444ffa,0x19544f0090ca0298,0x744f0ca080644fca,0xa0ca0ca0ca0190ca,0x38b844fdc8b298bc,0xfa8ba44ffa8b944f,0xbfa19231ffa8b61d,0x44f8bfa01fab44f8,0x7d39fa8bfa019fac,0x397e91fd91fc91f2,0xd371f181fe61f1bd,0xa5d09d44f3909427,0x9aa39aa39b97b939,0xf39739739aa39aa3,0xfdf0fa70f7397261,0xf88e191f78e39f91,0xf43943ceb01f000,0x43944bd394739745,0xf0943909e44f180f,0x9f44ffe0f47393c0,0x4221f70a1fb97b]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0x4813879d02548138,0x980253a8137ca025,0x31989d802541493f,0x254149359802541,0xaa59802541493da8,0x25413aada8025413,0x359802546b130a80,0x254813da8025481,0x9399802541298a38,0x4a253a4138025412,0xac41360254129370,0x4130b80a95413602,0xd3707b5413602695,0x2541f5d370254150,0x541f977025412970,0x1397702541597702,0x25412939c806254,0xc493805a25413198,0x25411c3aa8025411,0xe3d3702541d1d370,9537]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 1259) (nx := stop_X7) (decH stop_P8 1137 [0xb019019019019019,0xd41f195b19f90195,0x1a1fb71f35929190,0xb92935929054f30e,0x3593f0e293b93593,0xd1937d1901937d19,0xb90f19e8d37d1937,0xf1900994d93e86d0,0x9154f0101d1e2101,0x91901901902a1f0,0x22cd192251f09198,0x30e019219019f11f,0x5c28a2828a27a0f,0x293a1ffaec51f282,0x2254f028a020491f,0x8a20ece20249354f,0xd0e054c029ad08a2,0x10c9050525d1454f,0x790d215058be10c9,0x21554f282027282,0xf2027971f871f202,0x2993d83da81f654,0x2a92892a928929bd,0x1f4a1f89754f2820,0xa98928920237e5a,0xda289089289854f2,0xf2da202da90d2d92,0xfa54f0e5d2021954,0x2d97a1f6a1f2b54,0xa2a92ca2da0fa202,0xfcac54f28202a92c,0x54fd54f029a1f8a1,0xca2a9ca2f54fca2e,0x93ca0ca2ca20247e,0xd37330d66d330d3,0x30d39339376f0f33,0xd20330d3aa1f30d3,0x90d5e00e064fe4,0x20b3d164f2082e5e,0x851f2831f02e73e0,0x64f4fd2074b0f203,0x59364f0592cbd02,0xf2082011f009f01f,0x19dca1fba1f59464,0x50595fd205920590,0xf63e080509cd5a1d,0x7d951f673d056581,0x4fe4d25564f65051,0xf36099a764fffd66,0xda1f96d626c96864,0xe69a67ca0fba0f68,0xda64fced63964f8e,0xd191191d6e196379,0x198681f199af9e2c,0x199ab64f351f1999,0x999199919b99a198,0xa51999190199a991,0x252547d55a547d55,0xe2c925c5a2d096b5,0x96b5d9cb95d5d9c2,0x6b5f1e243d42a2d0,0xb52c95e3d09c9095,0x809f2de2df2de2d6,0xde2df2de2df2de2d,0xf2d020fe2dea1ff2,0xfe64fd64fc64f809,0x9074ff64ffa1fd50,0xebf30f174ffa1f80,0xb00deb0900deb00d,0xeb00deb00deb00de,0xd320feb0b1f00d,0x4f781f274f3a1f09,0xad474fa5d1b1f37,0x74f09674f574f40d,0x40da74f974f874f7,0xd74fc74fd30fb74f,0x7981791f47909479,0x74f47909479e74f1,0x479141ed1479479f,0x84f07e61d2b1f79,0xf5a1f660f184faae,0xa1fb9384f9a1f284,0xa39484f5e0f980fc,0x931d395a3931d395,0x1d3983931d3931d3,0x9a40f31d3931d393,0x98a5c39831d584f3,0x84f1d93970e857d3,0xf91a939d9180e396,0x3b1feed39a91f939,0xe0f39784f13970e8,0x17e0f39884f13911,0x98a398a398a398a8,0x984f94e0170f88a3,0xf89839895a39895a,0x90989d398b84fa84,0xb1f1898c84f39093,0x9189a9398990d394,0xbbd395b1f189839a,0x39661f8981893989,0x4d33a68980893989,0x1f6ba3ba6a3e38c8,0x1fb3e8a0f37b1f6b,0xaa1d6bf98b1f6b7b,0xf0f8f0f684d3c8d3,0xa3a1d17e6b39b1f9,0x8e3ae366dd3210f3,0xb36b8e3a1d0dd6b1,0xa1d2dd6ba1d230f6,0xa1fba3a6b3aa1d6b,0x1fdaeab1fa51f3ae,0x4d3af9493ab9490b,0x611e3af3d3a493af,0x49627ef4d649af0f,0xbde49efe7dd3af3d,0x3d496e30ff4d6496,0x3df4d493ddf4d49f,0xf95e03a03ab3e07f,0xd7d84f6ba0ba6bb1,0x81f21e9b1f07b954,0xcd07b954d7e84f69,0xa10fc0d7b97b9766,0x94f520ff84fb10f,0x6dedcd1cecce194f,0xfc3edad04dcddfed,0x9e394ff91f1fd294,0xfcb1f494f6a861f6,0x594fde0f1a0f72c0,0x794fafd2fe0b694f,0x83e0d9507c0d04d7,0xc0f55d5605056b5e,0xf40e32a56894f50b,0x91ff4e9beeb1fdb1,0xf31fb1f353d956d9,0xa94f70d302a31994,0x2790d28270232ad1,0x82e5d027b94f2920,0x2907ad29229c94f2,0x4f02fa28d94f2fa2,0x2020a4ffa2f94fe9,0xa2fa0fa2fa1a4f28,0x809203d25a203d25,0x410f03d203d203d2,0xf4d9280903d0c1f2,0xf94a92d943fd22a4,0x21c1f42809a94f92,0x11f080942424480f,0xd3ea923c1f72c1f1,0x73a4f282826e2a90,0xe2724c1f0d3efcd2,467155]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 32 [0x191d370254171d37,0x25412997d380254,0x1319bb8065413597,0x254131912d80254,0x25413704a6254138,0x198054130b09764c,0x512930a702546b13,0x90a802513f90a702,0x413596fd80254131,0x1380251319f97025,0x254134b70626954,0x99c810d026954138,0x254eb1370254130,0x2548170254137fd7,0x4139770254199770,0x707c254139702695,0x25479137025413db,0x413d980254137a70,0xd702541309702695,0x413090c8025413a1,37]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 1259) (nx := stop_X7) (decH stop_P8 1285 [0x10941d0911dd41d7,0x1f1030f41d784a4f,0x786c1f1930f41d5c,0x9009330f07c1f78,0xa4f2808256e5a4f0,0x8a4f7a4f530f0b96,0xb928c1f0b9ed0f2,0x56056a31f52ecb05,0xa70569a4f50d957e,0xa4f21f5d48d27d0a,0xaa17aa0b907b907a,0xe2eaa717aa7aa707,0xa4f004d54d0fd717,0x10707fdd193d7edb,0xf9071e7e3e070104,0xf22e050a90f90a90,0x1f9b0505016e14c1,0xf905161f9c1f054,0x4f585009531e05a9,0x6c1ff31f132e58ca,0x81515351ac1f5095,0xaa17515135bc1f15,0xf5b1f175ad1e8e71,0xc9ecb0f716bd7e21,0x8da4f171411ae191,0x184b1f176fe17171,0x61fc0d71b9771d18,0xe1fa4fea4f4561f4,0x44eee3ec0d750f8c,0x1f0b4f40a1fc0d41,0xb4fc0d5c0f1b4f96,0xb4f4fe3b4f0f0f12,0xe05b4fe0de3ec0d4,0x1ff61f0ed07f3e03,0x8e4709c3d7471f28,0x4042ed074040fbda,0x7bb22d370537d01f,0x3061f293441f30d3,0xb81f12e035371d0f,0xc93093cc1f1141f3,0x53f0f501f76dc81f,0x923e10f56ddb4e52,0x58d0fc935e81fc90,0x9321253e0f26b4f1,0x1b2a1f091b35cedc,0xb091bc9094f0fc0e,0xd267d267d209d2e1,0xf1b67d620f27dd67,0xe0ded1b0212129d0,0xc0c957d0c9240fc4,0x5194d3b1fd0e054,0x5dc1f10c910c905,0xf7b4f0bbd90d2515,0x20207a1f6a1f28b4,0x90fa2020219b4f28,0xb51fa2dec1fab4f0,0xd1f1209205d2fc1f,0xf155e21b1341f1b0,0x20e80febdfc0ffb1,0xf211e05d205d205d,0x121212121205d420,0xf140f1b0f0121212,0x4bb4f41d1f7941d1,0xb4f4c3e5cda0d479,0x479621f1c1f4ad1c,0x4f12aa9e43bd1479,0x3d1f2d1f477948db,0x404e2a81e42aeb4f,0x4cc04e404e42a479,0x9fb4f695a4591f79,0x4d77d45a0c4f569f,0x81c4f1a3d42d89eb,0x54c4f3c4f2c4f184,0xf95c4f69a945d56d,0x694690a96c4f069,0x1fa0e69569569469,0x4694040ebdf1d4cb,0x69280f4045bd0690,0x9069006d16906904,0xf41cd14794794796,0x4f4798611f1097c4,0x8d39bb379094798c,0xd1f39efd39c4f0a6,0xf3933932b61f87d4,0x5a3999395a393ac4,0xbc4f993999399939,0x1fc7e77dbb39cc4f,0xdc4f1391b0edbdf8,0xe391993999291f39,0x909dbd390939d977,0xf183981ec4f39993,0x9909390919939271,0x1f80f39a9199a939,0x99399939439fc4f4,0x979919905d1f1994,0x970d4f1818671f10,0x1fa71fa3e0709710,0x4fbac11fe8d01e6d,0x19d5b3cad451f61d,0xb0f3b903aba010d0,0xf92a0f5b0b914e3,0x3a7cdba3a10d05b,0xd5b03a290f04ae3a,0x1f6c00fba310d0bf,0xb010d2d4f5b0ba7d,0xb1f610d5b10dcfd5,0x14e4d4f001f3d4fb,0xd4f6d4f3a63a5d4f,0xf41ef8d67b97ba77,0x67b9ff0f79d4f8d4,0xba7b9769ddba7d1f,0x6a13d7913d797b97,0x6aa0d7913d6a790b,0x1f0c1fa60f0bd10f,0xd7913decdc3e7952,0xa790b6a9fd0b6a13,0x796a796a13d8d1f6,0xc0f19ad4ff10f6a7,0xf6a7cd4fbd4f6a7a,0x70bdd4f6a76a7d90,0x9623d51d23d676a,0x96c944c609686c96,0x17d676d36ded4f40,0x6d9ffdfd4f29d95c,0x451d6a96f96f96a9,0x951d651d451d23d6,0xd651d23d51d23d6c,0xf46710f23d6b1f51,0x40e4f481f682e9d1,0x9453e642e4f61e4f,0x91f3e4f4296570fc,0xc96c96e20f4658e0,0xa63b1ea13b616296,0x1ea13b6ea8aea3be,0xea6ea3bea3bea63b,0x6096864e4f3ba11f,0xe5e4f4ed16168a68,0x31f66e4f16400fe1,0xcb5d57d18a15c616,0xd9160e67e4f1d964,0xadd6fc6f96f96fc6,0xf8a298a6dc1f18a1,0x18e4f69c1f8a6901,0xc6bc1f1b21f6b91f,0x7d29fc9e4fda0f6f,0xe4f3fdae4f97d799,0xee4f81ede4fce4fb,0xda7d79a7d809fe4f,0xf798097997d7997,0x60f80f4f098d1f61,0xf780f3d1f2d1f79d,0x1f809a7d79a7d2b1,0x4b798c1f479809e4,0x1f4f4b794b790c79,0xce60f4b730f8cd79,0xc4b79cc821f2c1f0,0x4dcb07790c4bdfd0,0xee6d0a2c0763dbbb,0x4e0a0e3d09709713,0xd2709715d09c3d75,0xd2c3f4fd7d2f4fa9,0x9a2766d4f4f9a230,0x241f749e39e2cc1f,0xa372aa1f30dc9d2,0xad1f393aa3937393,0xa393b93710e3e6d,0x393393f6d293d61f,809]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x8 : List (List Nat) := decS stop_W 32 [0x8130980254f0d137,0x8025413990980254,0x4139c7025419b309,0x60253a41312d8025,0xe9541319802c9413,0x54136065411c3702,0xfd37025419b370bc,0x9672541bb6025418,0x7025418a3772541d,0x4818a3802541330d,0x32a80254132a7025,0x25481330d8025481,0x30c702548a7d1380,0x702548130c802541,0x259fd1360254813,0x31970254129399d8,0x254eb1309802e941,0xa9d8025413094b80,0x53a1293702541293,0x2541309b9d802]
set_option maxHeartbeats 0 in
theorem stop_I8x8 : LevelN true stop_T 8 stop_D8x8 := levelStep_fast (nl := 1259) (nx := stop_X7) (decH stop_P8 1183 [0x32e6f4f5f4f1dd07,0xac1fa30fbd1f130f,0x738382c393787878,0x939339333e29383,0x23093093093710e3,0xd5d1f279a0a8092c,0x2381f80a071f2706,0x8f4f7f4f079a571f,0xd1f3af4f099a9f4f,0x4fbf4f0cd79d70aa,0xa293890f293beecf,0x1f87db4d39070a79,0x703901c02c61fcd,0xe070090df4f0a009,0x49ff4fd91fef4fd7,0x563d87d65a5e95a6,0x5f68686e4d22d58d,0x96e96a995d55d500,0xb3ee965e9565e96a,0x927d2b0f652a6ccd,0xd6e95e9652a603ee,0x1fe31f119e96e985,0x1999bd1f1909195c,0x9199105f19991909,0xacfbac9919991911,0xfbacfbacfbac09fb,0xfacab1ffbacfbac,0x1f205ffc1f09fb22,0x5f305fa2edd1fd5,0x605fc2de50f505f4,0x805fdfed2e09705f,0xfc2db05fa05f905f,0x1040fe05fd05fc05,0xd1c9921f1c9119db,0xfb80fdb1fa1e35,0x711fdb15db15b2d1,0x5f13431f1191f05f,0x14131f13ed1f1401,0x3115f13a21f13109,0x2d7aa713c13215f1,0x61f415f315fb31f3,0xf7ad2ae0f515f4a,0xf7b9714274142787,0x1f560f715f9ae615,0x1f915f8a1f815f4a,0xa2a15f4e0f880fba,0x4924924925a24925,0xb87d2c15fb15f492,0x28171f2d901c049c,0x91b1f1be49d15f28,0x9049a92f3e491c20,0xfe15f2601f083e2a,0xf3e49391ff15fe91,0x4901c49201c0492,0x97490492499b0f2,0x25f4841d8443e41d,0x7097441d441d0970,0xe3a0dd06e7a93c1f,0xf225f640f125f31,0x7c1f78dd3abfd7cd,0x3dde6e2dd46e325f,0x525f740f425fe11f,0xfe40f8cdcfdfd0f,0xdf9625fc1db1d37f,0xc1d6c1d35a725fb1,0xc1d63b1dc1d36b1d,0xec1d3b1dc1d36b1d,0xc4db7d63bcdb1da3,0x9c2e17d657d825f3,0x93a93d9e4d925f3d,0x3d386d8a3a93f93f,0xe3ad6adb2ea25f67,0x8a68edc98ac96373,0x1f675dc959db25f3,0x5a5f95f955a363da,0xd36dc25f574d07d2,0xf5d9b1ea1eb5d276,0x95f93a95d9a3dd25,0x1ee25f52525a93f,0x2e2ead1252136fd5,0x2125213521321250,0xf34c232bad210d23,0xb7dc71f2353e2f25,0xa23641f2328a2c93,0x1b5cb7d25a2c7d25,0x27b28035f07b93e0,0xd9209dd1f21bfd1f,0x435f335f235f135f,0x92d9635f535f00e2,0xd207b2a90f92f90a,0xf26d1fc7d2c7d2c7,0xf735f93e63e0a90,0xf651ffd1f2835ff4,0xb7b1b0c50fede935,0xa35f7b07b2941f1,0xf2e00f1b207b490f,0xf1a1f021b21bb35,0x8190800974d0196a,0xf3d35fc35f009190,0x5f0e1fb7d0190e35,0x7b1901b751f19f3,0x2190841f19019019,0xd2323add2045f35c,0x53a41f23230e1f07,0x6565c9d6145f52c6,0x5b41f6565d95b0f5,0xf2592f959245f25a,0xa3d445fe4d25a345,0xf6d266d645f3545f,0x5f59a953d46d313e,0x92a9845f3592f974,0x2028fd14e5925925,0xa35920ed591bd0bd,0xd235925920a35920,0x945f3d923bad2310,0x323235ba45f333e2,0x53c41f27b0f46d32,0x8547d55a547d55a2,0x94cc4d74d25c55b5,0xb52b3d57d0f894d0,0xd92c53d5d9509855,0xb54cd8515d0985b5,0xcd06b50709780975,0xc45fb45f56e01ff,0x506b0f90568b1f05,0xe72e37b16cdb6c56,0xfb1e35db6d162e90,0xc80f401feb1f3891,0xcb2da91f200f3b2d,0x3db16c37bdb3db16,0x45f6c811fdb36cdb,0xf1310d1f7b172e3d,0x1f45f013531f0e45,0x5f13055f13ed1f7b,0x63d77d4d1f390315,0x5fb7e039040d71f1,0x1f0a0090d9c91f25,0x399355f0d9009008,0xb9e393aa393739cb,0xe655f555f3455f0a,0xcd1f77d393b93750,0x3755f393393e71f1,0x5f5c9855feed05c5,0x1fc90c9050a55f95,0x64d1d650c95050d8,0x61d1d609d1d61d1d,0xd1d6d1d24ed1d24e,0x55f096910f24ec8d,0x4649d1f86d6ec1fb,0x7ae6c55f16a2d096,0x96c909baed55f61,0x30fcc0f61616f41f,0x908d30ae9d392c36,0x393393f71f0a30a3,778]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := (((stop_D8x0 ++ stop_D8x1) ++ (stop_D8x2 ++ stop_D8x3)) ++ ((stop_D8x4 ++ stop_D8x5) ++ (stop_D8x6 ++ (stop_D8x7 ++ stop_D8x8))))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append stop_I8x0 stop_I8x1) (LevelN_append stop_I8x2 stop_I8x3)) (LevelN_append (LevelN_append stop_I8x4 stop_I8x5) (LevelN_append stop_I8x6 (LevelN_append stop_I8x7 stop_I8x8))))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 288 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[11,9,10,15,14,17,16,192,149,185,134,21,109,179,172,205],[202,176,199,254,288,13,278,163,28,83,74,88,451,588,147,470],[510,601,77,142,190,621,701,744,705,709,399,602,717,19,475,578],[675,674,751,676,721,708,625,390,600,724,506,679,552,591,526,418],[757,431,595,596,597,434,467,770,468,562,363,544,364,762,402,692],[403,746,405,442,608,731,897,629,406,589,445,407,622,410,590,630],[409,704,412,754,446,613,507,594,379,401,716,362,437,571,438,511],[484,568,632,488,599,471,425,499,766,426,419,801,480,547,449,394],[715,797,423,520,422,593,669,375,567,389,395,400,455,370,647,492],[366,382,383,555,461,576,870,848,849,396,839,577,846,823,563,540],[371,847,564,575,631,869,524,539,374,837,527,554,606,895,638,618],[441,413,456,417,421,429,775,487,517,435,387,386,463,388,433,420],[436,879,760,378,519,680,457,794,391,840,472,666,807,392,889,745],[592,490,542,479,573,640,473,464,430,690,404,691,458,469,609,443],[502,584,368,696,415,699,465,504,503,585,537,641,617,450,505,586],[657,369,697,416,700,466,474,501,536,376,432,377,361,614,615,428],[583,491,612,493,624,643,508,557,385,365,611,516,545,580,462,477],[439,397,546,424,785,498,398,752,649,494,448,753,769,543,373,481],[831,661,427,509,711,478,482,881,414,574,495,518,380,902,485,476],[486,497,533,512,720,489,460,703,569,515,623,384,570,541,556,774],[534,786,665,525,838,411,816,393,886,440,367,528,909,681,598,728],[655,558,535,670,560,713,787,755,683,828,483,771,626,572,559,671],[561,714,756,565,514,646,538,610,587,372,447,579,459,496,642,532],[773,844,712,702,664,566,836,408,500,788,581,654,582,759,722,548],[748,550,736,628,605,523,549,749,551,737,652,863,658,864,776,706],[381,607,917,603,644,604,645,620,627,616,521,648,531,522,854,777],[813,782,718,619,633,530,529,635,634,636,812,843,707,513,637,453],[452,639,454,553,444,688,667,906,729,733]]
def stop_D9 : List (List Nat) := decS stop_W 23 [0x25413710d0254137,0x413960254130a706,0x12d7025413bb7025,0x7025413d97025413,0x2695413702546b13,0x4130b70254131970,0x413704a254137025,0x97025413f970253a,0x25413da70254135,0x5411c37025412937,0x413775d025413702,0x30977025416ca025,0x254813702541]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 288) (nx := stop_X8) (decH stop_P9 1060 [0xd96d86d0bfaeada0,0x6d3b2b1b505b6da6,0x30302e6d01d6d0c,0x304bf6d303030303,0xb8b7b6b5b0f907d0,0x37d27d17dcbbbab9,0x94a3adb67d57d47d,0x1c077d0cfbeba90a,0xb7da7d97d3c2c87d,0xd0a90a9d7d8ac7d1,0x28d18d08df7d4ce7,0xa968d58d48d238d,0x578da904a5c3aa9,0xd2b92592a998d88d,0x2c926d8dc8db8da8,0x9159b959b959b95a,0x6c59b959b959b925,0x2bcac19c8c597cb9,0xc3b5aecdc0ccce8d,0xd15a10d100d212f,0x54b40d30d5af8d22,0xd09d80d70d60d50d,0xd590d6b439d29d19,0xd59d449d7cb0da0,0x9d79d0569dd0d45c,0xd1f0de0d99d02058,0xd0d9dc9db9da9d01,0xdf9de9d05020d111,0x4ad3ad02ad11ad0a,0x251d41d31d21d02,0x7ad2916ad5ad0202,0xd71d61d2968ad292,0xadaad9ada1d91d81,0xc1db1d295296cadb,0x296296296dad40d,0xbde1d1d1dfadead,0x24bd1c03bd2bd1bd,0xe9d9000d1f1d5bd0,0x9e9d9e91d921e9d9,0x9b0dd902de9d9e9d,0xd8bd7bd6bd212d1e,0x2d2b9a42d32dfb22,0x19a9bd162162d215,0x17397c1d72d9a1c9,0xbbd92dabd82d7a6a,0xcdfbdebddbd2cbd,0x5cd4cd63cd2cd1cd,0xdc98cd1a7cd8a6cd,0x3973973973971a9c,0xd397397397397397,0xb2d17a6a3980d7a2,0xbc2ddcdccdbcdacd,0xb1af2de2dd2dcbb,0xdecdbc123d13d03d,0x3dfcd01d11a33de1,0xd2dd1dd1a51d0dd4,0xdd03dd163d0a1d53,0xd8dd7dd06dd25dd4,0xdd9ddf2d93d83d73,0x42db3da3dcddbdda,0x30303eddc3ddddec,0xdd3d02320232030,0xdd243d04df3de3dd,0x41ed0ed214d4c0f,0x3ed234d2ed024d24,0x24204ed202024041,0x7916917969796920,0x7969796979697969,0xd17960d6944d7969,0xed7ed6ed5ed64d54,0xeaaa83d84d9b74d8,0xed16129eda4d194d,0xcedf3dbed1c91aaa,0x1db4deeddedaa31d,0x1fed282d19918918,0x4fd63fd2fd1fd0fd,0x9189998999ba1c91,0x9899989998999899,0x2d18970d99c4d899,0xd4d8fd7fd6fd5fdb,0x1f4dfaba93de4dab,0x1dafd04d9fd05dac,0x391d15dcfdbfdba4,0xeffd1efdcadfd30,0xe240e30e20e10e0,0x463d4a3a70e60e5,0x25d0303030303034,0xde4d84d45d35d90d,0xea0e90e80ee2dd2,0x4a3d4a3ad0ec0eb,0xdf0ee0edc32d55d4,0x10504001e14d4065,0xd41e31e21e0211e0,0x1e03df4d94d85d75,0x2d95d581e71e61e5,0x98098098091efc5,0x8098098098098098,0x950d8a5d09809809,0xeb5da1e64d7a6a10,0x6f1ee1ed1ec1e2b1,0x2a32eca22e12e02e,0x6a54d12a52ec942e,0x5d92e82e72e62e7a,0x2a73d45d35d8b7bc,0x9c8c12d1d5d85dda,0xd12af5de5da2ed1d,0x2a21dc2ee3db2ef0,0x15c071d06de2ed2e,0xd74dc5d03e02f2e0,0x3e33e23e13ec2dd4,0xe153ecc22d16ddb4,0xea3e093e83e73e63,0x6d02c3e010101b3,0xee3ed3e53d15db4d,0xd72d26d429404ef3,0x4da5d42942914e30,0x44e34e24ea2dc4d4,0x6df975d525d5b54e,0x46d74e464e6c02d3,0x4e584ed3d4f9e0d5,0xe303f95f961d5f99,0xe8ad4ec4eb4ecaa4,0xe215e56d05ef4ee4,0x303404145e35e25,0xdc0d46d030303103,0xe55e33d05d1f5de5,0x65d3c2c085e75e65,0x10d176d66d404c3d,0xa5e34d010401095e,0x9194919491949404,0x9219491911949194,0x36d1949194919491,0xc5eb5db5e19a0d49,0xd92d06ef5ee5ed5e,0x216e23d13da4d1d5,0x5deb16d46e36e26e,0x56e1295d1b0ab3d5,0x96e56d86e76e66e6,0x2d210ab6ec9a6e0a,0xa76d66dc6ef1d16,0x6ee6e24d2d6e11d1,0xb1d26d0a07e20af]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 23 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[19,28,381,364,377,373,374,370,400,396,397,393,378,362,375,371],[17,361,376,383,369,363,386,368,395,382,389,379,365,391,372,405],[366,402,388,380,367]]
def stop_D10 : List (List Nat) := decS stop_W 1 [2441526]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 23) (nx := stop_X9) (decH stop_P10 55 [0x1010101010101010,0x9190987654130210,0x9998979695949392,0xa1a0af9e9d9c9b9a,0xa9a8a7a6a5a4a3a2,2986]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 18446532951012948920
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [6, 12]⟩, ⟨.not, [8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [7, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 10) (p2 := 11) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130319__k13
theorem PEqualNP.Outside.V_meta_130319__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532951012948920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532951012948920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130319__k13.upper, PEqualNP.Outside.V_meta_130319__k13.lower⟩
