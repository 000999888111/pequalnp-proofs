import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130275__k13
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 12297829382473034410
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18446744069414584320
def w6 : Nat := 13889313184910721216
def w7 : Nat := 18446744073692839680
def w8 : Nat := 17216961135462248174
def w9 : Nat := 5787213827046133840
def w10 : Nat := 262705969688302
def w11 : Nat := 6148820867675914240
def w12 : Nat := 3472328296227680304
def w13 : Nat := 4557430888794701568
def w14 : Nat := 16927600444109941482
def w15 : Nat := 4919131752989213764
def w16 : Nat := 258290743306986
def w17 : Nat := 12297904441321516782
def w18 : Nat := 17216961135446650368
def w19 : Nat := 225176545447116
def w20 : Nat := 18446674533894045888
def w21 : Nat := 17294086455919964160
def w22 : Nat := 4539697694678990592
def w23 : Nat := 15914838024376868060
def w24 : Nat := 18429010879589711808
def w25 : Nat := 18229723555195321596
def w26 : Nat := 17216698429492559872
def w27 : Nat := 18446687779573189836
def w28 : Nat := 3038287259199220266
def w29 : Nat := 264913582878960
def w30 : Nat := 16204198715729174752
def w31 : Nat := 868082074056920076
def w32 : Nat := 12659530246651948800
def w33 : Nat := 17361588498421825728
def w34 : Nat := 1080880403494997760
def w35 : Nat := 18446744072648442048
def w36 : Nat := 10127624197330734220
def w37 : Nat := 18446744070762025040
def w38 : Nat := 18446727516610621680
def w39 : Nat := 18446650250148948650
def w40 : Nat := 16927342153366634496
def w41 : Nat := 71777214277877760
def w42 : Nat := 4340410370284600380
def w43 : Nat := 1157442765409226768
def w44 : Nat := 17361429550272098352
def w45 : Nat := 17361394228461047824
def w46 : Nat := 13455272147882261178
def w47 : Nat := 280375465148160
def w48 : Nat := 18085043209519168250
def w49 : Nat := 14757183328101338124
def w50 : Nat := 278159262022908
def w51 : Nat := 12297641735351828480
def w52 : Nat := 4008636142
def w53 : Nat := 57421771435671756
def w54 : Nat := 12250071364765024000
def w55 : Nat := 18374686483949813760
def w56 : Nat := 3327647950551526958
def w57 : Nat := 18446550907555369040
def w58 : Nat := 18446742978492890880
def w59 : Nat := 1012762419733073422
def w60 : Nat := 4557430887737720832
def w61 : Nat := 12297917687000660730
def w62 : Nat := 3689517697150995660
def w63 : Nat := 4629771061636907072
def w64 : Nat := 14757170082422194176
def w65 : Nat := 723401728380766730
def w66 : Nat := 12731870419501494448
def w67 : Nat := 6124988953138320640
def w68 : Nat := 18446480263933267984
def w69 : Nat := 9838263505978427528
def w70 : Nat := 18424225731958603520
def w71 : Nat := 12587190073825341102
def w72 : Nat := 88304527626320
def w73 : Nat := 6076574518398440532
def w74 : Nat := 18446537661876225092
def w75 : Nat := 71776943711649984
def w76 : Nat := 12321567108377804800
def w77 : Nat := 57646071807790284
def w78 : Nat := 3689292520605548544
def w79 : Nat := 18446515585744318512
def w80 : Nat := 18374897590182395904
def w81 : Nat := 71776119077928960
def w82 : Nat := 18216212550151634124
def w83 : Nat := 5787143183424032784
def w84 : Nat := 14757448241684217084
def w85 : Nat := 2459565876494606882
def w86 : Nat := 187647121205930
def w87 : Nat := 18374950366740541440
def w88 : Nat := 2025524839466146844
def w89 : Nat := 4557361348983324672
def w90 : Nat := 1085155575286742784
def w91 : Nat := 11285066962739960988
def w92 : Nat := 12659530243715891200
def w93 : Nat := 4919326022949991668
def w94 : Nat := 6148891511298015296
def w95 : Nat := 17216713882784894478
def w96 : Nat := 6148895926524396612
def w97 : Nat := 17361376567555522560
def w98 : Nat := 14757382013288497344
def w99 : Nat := 14699973487531969536
def w100 : Nat := 14757451553090633472
def w101 : Nat := 17361656934430736126
def w102 : Nat := 18446744073456894144
def w103 : Nat := 17651002172490708212
def w104 : Nat := 18446720893771049706
def w105 : Nat := 12297679264776069666
def w106 : Nat := 11574427654092267680
def w107 : Nat := 18432388630850633676
def w108 : Nat := 47851476196393130
def w109 : Nat := 18446463479201071308
def w110 : Nat := 67555025218437360
def w111 : Nat := 18158790778715962368
def w112 : Nat := 18389041707765399552
def w113 : Nat := 6124895494649937920
def w114 : Nat := 17348130476094714048
def w115 : Nat := 17216961131453612032
def w116 : Nat := 17361447211177623616
def w117 : Nat := 12659491613432581260
def w118 : Nat := 5787368359969479900
def w119 : Nat := 15408433634571829440
def w120 : Nat := 17216890491840147118
def w121 : Nat := 18085025548613642986
def w122 : Nat := 275951648832250
def w123 : Nat := 17506321826814554866
def w124 : Nat := 66992066674950382
def w125 : Nat := 1083695196212432650
def w126 : Nat := 18377781652132396810
def w127 : Nat := 18422818335611355050
def w128 : Nat := 18442521884633399280
def w129 : Nat := 18446475848706886668
def w130 : Nat := 211930866303168
def w131 : Nat := 3746713415867891712
def w132 : Nat := 18442505391958978800
def w133 : Nat := 6072070850050544708
def w134 : Nat := 2531906049330389760
def w135 : Nat := 18441958926074314496
def w136 : Nat := 3038287259196467712
def w137 : Nat := 1519143629598233856
def w138 : Nat := 13527600178847789232
def w139 : Nat := 17361623820232876256
def w140 : Nat := 14757240726044295232
def w141 : Nat := 3689310181511073808
def w142 : Nat := 15046738289414422720
def w143 : Nat := 12297900026095135466
def w144 : Nat := 4919149413894739028
def w145 : Nat := 18084972565897067194
def w146 : Nat := 18229670572478745804
def w147 : Nat := 868294004923223244
def w148 : Nat := 17361654726817545468
def w149 : Nat := 922126094231669964
def w150 : Nat := 17940362863843014904
def w151 : Nat := 70369817935872250
def w152 : Nat := 3617008641903833650
def w153 : Nat := 66228395719740
def w154 : Nat := 18446528831423462460
def w155 : Nat := 18014673391583296000
def w156 : Nat := 17721934948970067440
def w157 : Nat := 18062524867779689130
def w158 : Nat := 18432332555757604044
def w159 : Nat := 14757394382794312704
def w160 : Nat := 17601461820663854148
def w161 : Nat := 18446744073705422784
def w162 : Nat := 17357137812790505696
def w163 : Nat := 6144129543616877892
def w164 : Nat := 262705969688064
def w165 : Nat := 1157442765423907056
def w166 : Nat := 18446725308980719104
def w167 : Nat := 1085349845247520512
def w168 : Nat := 10127624197321559040
def w169 : Nat := 12659600890274049792
def w170 : Nat := 18440833009002938346
def w171 : Nat := 6149102338352152320
def w172 : Nat := 17149969068787297792
def w173 : Nat := 17289301308284661504
def w174 : Nat := 13816973012060126976
def w175 : Nat := 17361570837516300464
def w176 : Nat := 18084822448200102450
def w177 : Nat := 14757174497648575492
def w178 : Nat := 14757450449297407742
def w179 : Nat := 18397485201154441040
def w180 : Nat := 14757412919873166556
def w181 : Nat := 14757324615345540236
def w182 : Nat := 18446655769165213440
def w183 : Nat := 5787196166140608576
def w184 : Nat := 18446555322781750356
def w185 : Nat := 8102028714242486320
def w186 : Nat := 192062347587246
def w187 : Nat := 17578605705516269760
def w188 : Nat := 6148838528581439504
def w189 : Nat := 18446725308997431022
def w190 : Nat := 6148909172203540560
def w191 : Nat := 17216945682169913568
def w192 : Nat := 75058848482372
def w193 : Nat := 8391460049216894068
def w194 : Nat := 3689345503322124336
def w195 : Nat := 18446667911054473914
def w196 : Nat := 15987159432502824140
def w197 : Nat := 9838338564826909900
def w198 : Nat := 11574515958619894000
def w199 : Nat := 205308026731194
def w200 : Nat := 52982716575792
def w201 : Nat := 14974187289516638208
def w202 : Nat := 3472540227093983472
def w203 : Nat := 13889366167627297008
def w204 : Nat := 5497853135693827148
def w205 : Nat := 1083132237668945672
def w206 : Nat := 18378907569219370766
def w207 : Nat := 18413248040372076424
def w208 : Nat := 18384537154654240546
def w209 : Nat := 17364456273855836410
def w210 : Nat := 17072280789786094828
def w211 : Nat := 12153149036796881064
def w212 : Nat := 12297685887615641640
def w213 : Nat := 18374967039803588394
def w214 : Nat := 18374920679926584576
def w215 : Nat := 185439508015272
def w216 : Nat := 3026465129785993728
def w217 : Nat := 11822129413226538
def w218 : Nat := 46359877003818
def w219 : Nat := 12297688095228832298
def w220 : Nat := 14754017507706719424
def w221 : Nat := 14703351238792891404
def w222 : Nat := 13892690936171643084
def w223 : Nat := 18374910784321932288
def w224 : Nat := 71776995251257548
def w225 : Nat := 11596945995831746800
def w226 : Nat := 768438411859724970
def w227 : Nat := 12295014589755599520
def w228 : Nat := 6147507294877799760
def w229 : Nat := 12249977906276641280
def w230 : Nat := 18086439546337095920
def w231 : Nat := 720592433221472000
def w232 : Nat := 6187102340690804940
def w233 : Nat := 18374689782484697856
def w234 : Nat := 71209853409623292
def w235 : Nat := 6124983455580180480
def w236 : Nat := 57434965575208140
def w237 : Nat := 18446479095702163200
def w238 : Nat := 18446686903399861248
def w239 : Nat := 876173328588
def w240 : Nat := 18432387754677305088
def w241 : Nat := 48038393173158570
def w242 : Nat := 67818908009165040
def w243 : Nat := 14757170958595522764
def w244 : Nat := 4552645741176176384
def w245 : Nat := 13455119822572105776
def w246 : Nat := 4919281870686178508
def w247 : Nat := 15892319682628213760
def w248 : Nat := 17216961134687469760
def w249 : Nat := 18387914905912147712
def w250 : Nat := 3327647950548512256
def w251 : Nat := 18446744073407622656
def w252 : Nat := 15597806
def w253 : Nat := 18374966859430559726
def w254 : Nat := 17361394228696907518
def w255 : Nat := 18374705175647490304
def w256 : Nat := 18446744073441177600
def w257 : Nat := 18446744069666246400
def w258 : Nat := 18446481367723151616
def w259 : Nat := 6148895926524396544
def w260 : Nat := 12297904441321516714
def w261 : Nat := 1085296862530944768
def w262 : Nat := 17289301308297244608
def w263 : Nat := 3399988123386523392
def w264 : Nat := 15046755950319947984
def w265 : Nat := 12659547907557474048
def w266 : Nat := 16204198715727077568
def w267 : Nat := 263809776283596
def w268 : Nat := 3400005784292048640
def w269 : Nat := 18423944252686925568
def w270 : Nat := 17733194115710976
def w271 : Nat := 18084784918775861264
def w272 : Nat := 53481061631262910
def w273 : Nat := 13744632836034396160
def w274 : Nat := 18446484679159649300
def w275 : Nat := 16999681222398115840
def w276 : Nat := 18429854479886319360
def w277 : Nat := 4340625611560058880
def w278 : Nat := 13744489344377175100
def w279 : Nat := 1446847609025346620
def w280 : Nat := 18422817605466914560
def w281 : Nat := 6149102336926023680
def w282 : Nat := 15046755950322045168
def w283 : Nat := 18446485782966244608
def w284 : Nat := 16927342153368010752
def w285 : Nat := 8102099357862490192
def w286 : Nat := 18446603890271944874
def w287 : Nat := 9187061766995378176
def w288 : Nat := 12297688095228832256
def w289 : Nat := 6148844047614416128
def w290 : Nat := 17361429550272098304
def w291 : Nat := 13816831724827066112
def w292 : Nat := 1519189989475237632
def w293 : Nat := 17216923606038006988
def w294 : Nat := 5787390436101386480
def w295 : Nat := 14757432788391882478
def w296 : Nat := 17361464872083148880
def w297 : Nat := 12370172866730897070
def w298 : Nat := 17216890491824549376
def w299 : Nat := 3327647949776748544
def w300 : Nat := 18446744073456848912
def w301 : Nat := 16204198715714494464
def w302 : Nat := 18446725308997430784
def w303 : Nat := 17289301308298031052
def w304 : Nat := 4629771061646082252
def w305 : Nat := 18446655769181925120
def w306 : Nat := 193166154182400
def w307 : Nat := 12587190070894657536
def w308 : Nat := 65866149587976426
def w309 : Nat := 18446532142826536704
def w310 : Nat := 2893606913523066920
def w311 : Nat := 13744632839234567870
def w312 : Nat := 1446803456761533460
def w313 : Nat := 9404222468949967490
def w314 : Nat := 4340344141888880640
def w315 : Nat := 14106118461138862080
def w316 : Nat := 868138367991152640
def w317 : Nat := 3472328296224534528
def w318 : Nat := 13816973012071268266
def w319 : Nat := 9259542123276566698
def w320 : Nat := 4557361348979195904
def w321 : Nat := 18446532142843248384
def w322 : Nat := 69539815505664
def w323 : Nat := 13889101254048546816
def w324 : Nat := 6076499459549958160
def w325 : Nat := 13455347206730743550
def w326 : Nat := 3472487244377407680
def w327 : Nat := 17578671933911989500
def w328 : Nat := 217030452773587980
def w329 : Nat := 13889154236760993840
def w330 : Nat := 3675161597162081280
def w331 : Nat := 14699805262252880640
def w332 : Nat := 12659337080509235200
def w333 : Nat := 18446744070762008592
def w334 : Nat := 4008619694
def w335 : Nat := 18446709855705096416
def w336 : Nat := 18446656872988520624
def w337 : Nat := 4195730024608447034
def w338 : Nat := 18084988019189401800
def w339 : Nat := 8463724059399893040
def w340 : Nat := 4557374594662468620
def w341 : Nat := 92719754007636
def w342 : Nat := 3472553472773127420
def w343 : Nat := 18229498378649874480
def w344 : Nat := 18446654665375329966
def w345 : Nat := 18085047624745549566
def w346 : Nat := 1085367506153045760
def w347 : Nat := 17216956720235866858
def w348 : Nat := 13527611216913742522
def w349 : Nat := 14468034567615334600
def w350 : Nat := 18084767257870336000
def w351 : Nat := 1085099281151364108
def w352 : Nat := 14974412466062085324
def w353 : Nat := 13889326430589865164
def w354 : Nat := 1085086035472220160

def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 200976200024851146
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,64,128,512]
def s1_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,1,3]]
def s1_d_3 : List (List Nat) := [[w65,w1,w3,w0],[w53,w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 2 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 2) (nx := s1_x_3) (decHints s1_P 4 [12816]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 4205554667811054
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,5,6,12,13,14,17,18],[0,4,9,10,16,21,25,29,30])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,32,64,4096,8192,16384,131072,262144]
def s2_QM : List Nat := [1,16,512,1024,65536,2097152,33554432,536870912,1073741824]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [2272]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 2893606913523066920
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,32]
def s3_QM : List Nat := [1,2,4,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,3,2]]
def s3_d_1 : List (List Nat) := [[w69,w106],[w65,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w69,w2,w3],[w65,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [4896]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 786453085251308266
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,32,64,128,512,2048]
def s5_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 646276407923050744
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,32,64,128,2048]
def s6_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 623758066183571624
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [8,32,128,2048]
def s7_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 16918030148870662856
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 38556058864122504
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (281470681808895,4,[0,3,2,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(723401728380766730,3,[1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(281470681808895,4,[0,3,2,1],false)]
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
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,9,12,14,15,23],[1,2,4,8,10,21,22,25,27,28,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,512,4096,16384,32768,8388608]
def s9_QM : List Nat := [2,4,16,256,1024,2097152,4194304,33554432,134217728,268435456,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 5 5 2047 6 11 2048 36046397799139329 (ofL [1152921504606846975,63]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[5,2,3,1,0,4,6]]
def s9_d_3 : List (List Nat) := [[w47,w53,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w53,w2,w3,w0,w4],[w47,w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 2 [0]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 2 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 2) (nx := s9_x_4) (decHints s9_P 12 [111192710521140]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 16782920098433788136
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,32,64,128]
def s10_QM : List Nat := [1,2,4,16]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 13599952493558414524
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128]
def s11_QM : List Nat := [1,2,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,1]]
def s11_d_1 : List (List Nat) := [[w204,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w69,w1,w3],[w15,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12321]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12448139313584057536
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,10,11,13,15],[0,1,2,3,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,1024,2048,8192,32768]
def s12_QM : List Nat := [1,2,4,8,16,32,256,512,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1,3,5,4]]
def s12_d_3 : List (List Nat) := [[w149,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w2,w1,w21,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 5 [213280]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 12 [239612038435841760]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 4485090715960753726
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32]
def s13_QM : List Nat := [1,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,1,3]]
def s13_d_1 : List (List Nat) := [[w1,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w1,w8,w3],[w65,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 1 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12321]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 569151087465334758
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (14757395258967641292,3,[3,0,2],true) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(6148914691236517205,3,[1,3,2],false),(12297829382473034410,3,[3,1,2],true),(71777214294589695,4,[2,0,1],false),(3689348814741910323,3,[0,3,2],false),(14757395258967641292,3,[3,0,2],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(3,0,1)]),(4,[]),(5,[]),(0,[(1,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,32,64,128,256,512,1024]
def s14_QM : List Nat := [1,8,16,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,0,3,2,5,6,4,10,12,8,9,11,19,30,13,14],[15,17,20,21,22,23,18,31,16,37,7,24,25,26]]
def s14_d_3 : List (List Nat) := [[w8,w3,w150,w0],[w205,w2,w1,w0],[w124,w69,w3,w0],[w2,w1,w3,w206],[w125,w2,w1,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 5 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w2,w1,w3,w150,w0],[w2,w1,w3,w0,w207],[w69,w8,w3,w0],[w69,w2,w3,w0,w107],[w65,w1,w8,w3,w0],[w59,w2,w1,w3,w0],[w124,w2,w1,w3,w0],[w2,w1,w3,w123,w0],[w2,w1,w3,w0,w208],[w85,w1,w3,w48,w0],[w108,w15,w1,w3,w0],[w108,w1,w3,w48,w0],[w151,w2,w1,w3,w0],[w2,w1,w3,w0,w126],[w2,w1,w3,w126],[w65,w1,w3,w0,w127],[w125,w2,w1,w3,w0],[w125,w2,w1,w0],[w2,w1,w3,w209,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 5) (nx := s14_x_3) (decHints s14_P 25 [7431133136245951001,448288663651]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 19 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w69,w2,w1,w3,w0],[w2,w1,w8,w3,w0],[w85,w2,w1,w3,w0],[w2,w1,w3,w48,w0],[w65,w2,w1,w3,w0],[w2,w1,w3,w0,w127],[w108,w2,w1,w3,w0],[w2,w1,w3,w0,w128]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 19) (nx := s14_x_4) (decHints s14_P 168 [522453437209718784,584958276446913200,10330054469995344,4611722143951335728,3535608379482001515,77259598319531035,9376505113018958853,12336251500089118736,1378016081425342498,1442561592670751763,2450523052868374572,1234304131189190704]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 8 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 8) (nx := s14_x_5) (decHints s14_P 24 [2644653222531938217,1563076418912891313,2]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 1736164148113840152
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,16]
def s15_QM : List Nat := [1,2,4,32,64,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 63 2 6 64 65 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s15_d_2 : List (List Nat) := [[w69,w8,w3],[w2,w1,w123],[w2,w66,w1],[w2,w210,w3],[w28,w1,w3],[w211,w1,w3],[w152,w2,w3],[w65,w9,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 8 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w69,w2,w1,w3],[w2,w1,w8,w3],[w85,w2,w1,w3],[w106,w2,w1,w3],[w2,w1,w3,w48],[w65,w2,w1,w3],[w12,w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 8) (nx := s15_x_2) (decHints s15_P 10 [581519483136]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 7 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 7) (nx := s15_x_3) (decHints s15_P 12 [451118976617130256]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 273034893591184330
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,64,128,256,512]
def s16_QM : List Nat := [1,4,16,32,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [45024]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 65303191044489448
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
def s17_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[3,5,6,7],[0,1,2,4,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,64,128]
def s17_QM : List Nat := [1,2,4,16,256,512,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [992]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 767875453316237992
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s13_B s13_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,128,512,2048]
def s18_QM : List Nat := [1,2,4,16,64,256,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2016]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 12077207520995368
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (281470681808895,6,[3,0,1,2],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (17361641481138401520,5,[0,3,1,4],false) := mkSlice (w := 4) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (47851476196393130,4,[4,1,2],false) := mkSlice (w := 1) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (225176545447116,3,[3,0,2],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SliceProp true s19_R s19_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SliceProp true s19_R s19_T (264913582878960,3,[3,0,1],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_15 : SliceProp true s19_R s19_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_16 : SliceProp true s19_R s19_T (187647121205930,4,[3,1,2],false) := mkSlice (w := 1) s19_B s11_B s11_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[0,2,4,3],false),(281470681808895,6,[3,0,1,2],false),(1085102592571150095,4,[0,1,4,3],false),(2459565876494606882,3,[2,4,3],false),(14757395258967641292,5,[0,3,2,4],false),(723401728380766730,3,[1,4,3],false),(17361641481138401520,5,[0,3,1,4],false),(47851476196393130,4,[4,1,2],false),(18374966859414961920,5,[0,1,2,4],false),(71777214294589695,5,[0,4,1,2],false),(225176545447116,3,[3,0,2],false),(280375465148160,4,[0,1,2],false),(12297829382473034410,7,[1,2,3,4],false),(1095216660735,4,[0,1,2],false),(264913582878960,3,[3,0,1],false),(9838263505978427528,3,[4,2,3],true),(187647121205930,4,[3,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_16
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,2,3),(3,4,1)]),(2,[]),(3,[]),(4,[(2,0,2)]),(5,[]),(6,[(2,0,2)]),(4,[]),(7,[]),(8,[]),(9,[]),(10,[]),(4,[(2,1,3)]),(11,[]),(6,[]),(12,[]),(12,[(0,0,1),(1,4,2)]),(12,[(0,0,1),(1,4,3)]),(1,[]),(1,[(0,2,3)]),(12,[(1,0,1),(0,0,1)]),(12,[(1,1,3),(0,0,1)]),(13,[]),(12,[(1,0,1),(2,4,3)]),(12,[(2,0,1),(1,4,3)]),(14,[]),(12,[(3,0,1),(2,0,3)]),(6,[(2,1,3)]),(12,[(2,0,2),(1,4,3)]),(7,[(1,0,1)]),(12,[(1,0,3),(2,4,2)]),(15,[]),(12,[(0,0,1)]),(12,[(1,0,1)]),(12,[(2,0,1)]),(12,[(1,0,2)]),(12,[(2,0,2)]),(12,[(1,0,3)]),(16,[]),(12,[(2,0,3)]),(12,[(1,2,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[1]],[3,5,11,13,14,15,17,19,21],[1,4,6,7,8,9,10,12,16,18,22,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,2048,8192,16384,32768,131072,524288,2097152]
def s19_QM : List Nat := [2,16,64,128,256,512,1024,4096,65536,262144,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 41 41 131071 9 17 131072 (ofL [2251816993685505,576465150383489280,65536]) (ofL [1152921504606846975,1152921504606846975,8589934591]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[7,14,18,10,9,0,8,13,22,3,15,2,11,1,19,32],[38,41,42,12,43,51,44,4,48,50,59,17,25,39,45,52],[54,55,58,21,31,47,6,49,53,20,34,46,67,56,57,64],[66,33,36,37,40,78,63,65,94,24,68,26,28,35,5,60],[23,27,29,30,73,77,16,61,62,79,86,89,90,91,98,87],[88,95]]
def s19_d_3 : List (List Nat) := [[w50,w28,w0,w20],[w28,w25,w80,w4],[w50,w75,w2,w6],[w212,w6,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 4 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w28,w22,w25,w0,w4],[w28,w25,w0,w4,w20],[w28,w1,w3,w80,w4],[w75,w28,w1,w3,w4],[w50,w28,w6,w0,w4],[w28,w1,w3,w213,w4],[w28,w1,w3,w214,w4],[w47,w28,w1,w0,w38],[w14,w25,w0,w24,w4],[w50,w2,w6,w0,w20],[w153,w2,w6,w0,w4],[w2,w6,w25,w80,w4],[w75,w2,w6,w25,w4],[w75,w1,w14,w3,w4],[w2,w6,w0,w4,w154],[w215,w2,w6,w0,w4],[w50,w6,w14,w0,w4],[w86,w50,w2,w6,w0],[w50,w2,w6,w0,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 4) (nx := s19_x_3) (decHints s19_P 9 [11203719383681301355,187]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 19 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w28,w1,w3,w0,w24,w4],[w28,w22,w1,w3,w0,w4],[w28,w1,w3,w0,w4,w20],[w28,w6,w25,w0,w4],[w28,w6,w1,w0,w4,w38],[w216,w28,w1,w3,w0,w4],[w217,w28,w1,w3,w0,w4],[w218,w28,w1,w3,w0,w4],[w28,w1,w0,w4,w38],[w19,w28,w3,w0,w4],[w28,w1,w3,w0,w4,w58],[w47,w28,w1,w3,w0,w4],[w2,w6,w25,w0,w24,w4],[w22,w2,w6,w25,w0,w4],[w2,w6,w25,w0,w4,w20],[w2,w6,w1,w3,w80,w4],[w75,w2,w6,w1,w3,w4],[w47,w2,w1,w3,w0,w20],[w2,w1,w3,w80,w4,w20],[w75,w2,w1,w3,w4,w20],[w219,w1,w3,w0,w4],[w42,w2,w6,w0,w4],[w50,w2,w6,w0,w4],[w2,w6,w25,w0,w4,w58],[w47,w2,w6,w25,w0,w4],[w47,w2,w6,w1,w0,w38],[w50,w2,w1,w3,w0,w58],[w47,w2,w1,w3,w0,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 19) (nx := s19_x_4) (decHints s19_P 87 [11221196418552527723,4380691504793606549,15784601233327394251,12878485915714698428,12325991225639154130,5605774017995136076,1958315607715780916,16968467441560627995,628212067301325595,507]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 28 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w28,w6,w1,w3,w0,w4],[w28,w1,w3,w0,w4],[w2,w6,w1,w3,w0,w24,w4],[w22,w2,w6,w1,w3,w0,w4],[w2,w6,w1,w3,w0,w4,w20],[w2,w1,w3,w0,w4,w20],[w130,w2,w1,w3,w0,w4],[w2,w6,w25,w0,w4],[w2,w6,w1,w0,w4,w38],[w19,w2,w6,w3,w0,w4],[w2,w6,w1,w3,w0,w4,w58],[w47,w2,w6,w1,w3,w0,w4],[w50,w2,w1,w3,w0,w4],[w2,w1,w3,w25,w0,w4,w58],[w47,w2,w1,w3,w25,w0,w4],[w2,w1,w3,w0,w4,w129],[w19,w12,w2,w3,w0,w4],[w31,w2,w1,w3,w0,w4,w58],[w47,w31,w2,w1,w3,w0,w4],[w149,w2,w1,w3,w0,w4],[w2,w220,w1,w3,w0,w4],[w2,w221,w1,w3,w0,w4],[w2,w1,w3,w0,w109],[w2,w222,w1,w3,w0,w4],[w2,w98,w1,w3,w0,w4],[w47,w2,w1,w3,w0,w27],[w2,w1,w3,w223,w4],[w224,w2,w1,w3,w4],[w2,w49,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 28) (nx := s19_x_5) (decHints s19_P 639 [7732879939300055641,6177543763730847669,17945535636861376783,11365163078444190512,18209684267377319093,13529019716927927712,14605933056951634880,13136370391036523188,390728334822458679,910537206342357169,12826815447606367578,16520346114679584707,4831048879171807905,17047700811344491828,11441935942152117177,14257359378668505371,15109784961281256533,16774997945354403028,266751533045453072,2977172997875106049,13084452275086500129,4268046107977719454,7437471413092698806,5833812832822244428,3765890075142003626,1233436340307041024,13581725205338909,11659487116146556119,2315151828273142509,1081340085879689664,2338775645913420208,18236044116108571058,90076611426541810,3678128292992942608,76580528159294344,8176078488981341248,1166435895316162981,6086461242680504833,4688046074362918297,8583377884378425118,7665659228139414664,2522068640917972586,11050314340655764104,2682776778801545489,5135372581414976273,10078364858430568207,434391231641625224,242633517785277982,16149417757522387758,14415913009864015425,12224325714610517897,1234905704371147241,85723986]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 29 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w2,w6,w1,w3,w0,w4],[w2,w1,w3,w25,w0,w4],[w31,w2,w1,w3,w0,w4],[w2,w99,w1,w3,w0,w4],[w2,w1,w3,w0,w107,w4],[w53,w2,w1,w3,w0,w4],[w34,w2,w1,w3,w0,w4],[w2,w1,w3,w0,w4,w27],[w19,w2,w1,w3,w0,w4],[w2,w1,w3,w0,w4,w58],[w47,w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 29) (nx := s19_x_6) (decHints s19_P 707 [6320437836486710453,12760017936941337434,1822713997759393972,6033492308636205073,15785119149250892738,1059943524386275345,16208662596206768395,135422465064743857,11271837437027983469,16000639667299785755,144119586173083905,1232698065863891968,1224984257433280929,5913528475128500545,14554683750823499008,5787214710480436369,18121389920359419984,16573359480660767516,1383523392127639091,3690755076370068243,578712771965767762,2373925331361759715,721155397036417270,544376169889696256,9761572945908479043,4757771540000682048,4702957799306054212,5464911594247036737,15233380098574197278,229771913281619015,8611801887415501598,1592614078885611320,9304774248366084113,7053514521530736913,1386565423913361694,15400289688162001694,635040694798091704,2170864628228816906,16203109106795949600,3315159705932915218,11941957607807450372,1951485507403915977,14204392276522926879,9633979924510588930,5830844491999065947,2459002919382451152,7626456096884033400,11854633255964259997,4914587712359212100,3765858403591921187,2530496617665544674,217073710083990350,7075685473444901747,7803654165210719070,3612552252221628411,9608899042681374]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_x_7 := toC16 s19_d_7
theorem s19_n_7 : 11 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 11) (nx := s19_x_7) (decHints s19_P 26 [15261491640250318314,14110576714654099392,12031621340330794]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 47565594583170216
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,4,[2,0,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[3,5,10,12,19],[1,2,4,18,26,27,28])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,1024,4096,524288]
def s20_QM : List Nat := [2,4,16,262144,67108864,134217728,268435456]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 127 5 7 128 270549121 34359738367 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 198161407307416256
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s21_B s15_B s15_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[6,7,9],[0,1,2,3,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,128,512]
def s21_QM : List Nat := [1,2,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 3 13 8192 67117057 549755813887 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [53216]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 3182967604875373612
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32]
def s22_QM : List Nat := [1,2,16,64,128]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 31 3 5 32 1057 32767 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3]]
def s22_d_1 : List (List Nat) := [[w1,w30],[w23,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_1 : LevelN true s22_T 1 s22_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 0) rfl rfl (by decide +kernel)
def s22_x_1 := toC16 s22_d_1
theorem s22_n_1 : 2 = s22_d_1.length := rfl
def s22_d_2 : List (List Nat) := [[w1,w8,w3],[w85,w1,w3],[w106,w1,w3],[w9,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 2) (nx := s22_x_1) (decHints s22_P 2 [16]) s22_cfg s22_l_1 s22_n_1 rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 4 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 4) (nx := s22_x_2) (decHints s22_P 4 [12816]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12461650318627745008
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s23_QM : List Nat := [1,2,4,8,256,512,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 783638292533873376
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [32,64,128,512,2048]
def s24_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,0,10,11,18,12,13,14,15,16,17,2,3,4,5,6],[7,8,9,19,20,21]]
def s24_d_2 : List (List Nat) := [[w8,w3,w155],[w8,w156,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 2 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w2,w1,w3,w155],[w151,w2,w1,w3],[w2,w1,w156,w0],[w225,w2,w1,w0],[w1,w3,w157,w0],[w226,w1,w3,w0],[w227,w1,w3,w0],[w228,w1,w3,w0],[w110,w34,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 2) (nx := s24_x_2) (decHints s24_P 2 [50]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 9 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w106,w2,w1,w3,w0],[w2,w1,w3,w48,w0],[w65,w2,w1,w3,w0],[w9,w2,w1,w3,w0],[w229,w2,w1,w3,w0],[w2,w1,w3,w0,w127],[w108,w2,w1,w3,w0],[w67,w2,w1,w3,w0],[w2,w1,w21,w3,w0],[w2,w1,w3,w0,w128],[w110,w2,w1,w3,w0],[w34,w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 9) (nx := s24_x_3) (decHints s24_P 42 [4263502786766506753,102176521884205328,1445673798447102821,64]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 12 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 12) (nx := s24_x_4) (decHints s24_P 27 [16188619204260266240,772851894304440338]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 16927037485566454504
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
def s25_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s25_QM : List Nat := [1,2,4,16,256,1024,4096]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [992]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 9845019008500271264
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide +kernel)
def s26_PM : List Nat := [32,128,2048,32768]
def s26_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 4095 4 12 4096 68736258049 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 12320910682756000508
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s27_QM : List Nat := [1,2,256,1024,4096,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 12307488961492483072
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,24,25),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s28_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (12297829382473034410,5,[3,1,4,2],false) := mkSlice (w := 1) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (3689348814741910323,4,[3,0,2,4],false) := mkSlice (w := 0) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_14 : SliceProp true s28_R s28_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(723401728380766730,4,[1,3,4],false),(361700864190383365,4,[1,3,4],false),(868082074056920076,4,[0,3,4],false),(1085086035472220160,3,[0,1,3],false),(1085102592571150095,6,[0,1,3,4],false),(5787213827046133840,4,[1,3,4],false),(3674993371882992384,3,[0,2,4],false),(17361641481138401520,5,[0,1,3,4],false),(13889313184910721216,4,[0,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,5,[3,1,4,2],false),(1080880403494997760,3,[0,1,4],false),(17361376567555522560,3,[0,1,3],false),(3689348814741910323,4,[3,0,2,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_14
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(3,0,1)]),(3,[]),(2,[(3,0,2)]),(4,[(0,2,3),(3,4,1)]),(5,[(2,0,1)]),(5,[]),(6,[]),(7,[]),(2,[]),(8,[(3,0,1)]),(9,[(0,2,3),(3,4,0)]),(9,[(0,2,3),(1,4,0)]),(9,[]),(10,[]),(11,[]),(12,[]),(8,[(3,0,2)]),(13,[]),(4,[]),(8,[]),(4,[(0,2,3)]),(14,[]),(9,[(0,0,2)]),(9,[(2,0,2)]),(9,[(0,0,3)]),(9,[(0,2,3)]),(9,[(2,2,3)]),(9,[(3,2,3)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[10,11,12,13,14,15,18,22,23,25,29,31],[0,2,4,7,8,9,16,17,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [1024,2048,4096,8192,16384,32768,262144,4194304,8388608,33554432,536870912,2147483648]
def s28_QM : List Nat := [1,4,16,128,256,512,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 30 30 16383 12 14 16384 (ofL [72061992352890881,4503874522055680,17180917824]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[10,9,1,0,20,15,3,14,23,8,7,19,21,16,34,17],[31,4,32,33,35,36,2,30,37,39,40,41,42,44,46,22],[27,5,38,43,45,50,53,54,55,12,47,48,49,51,52,57],[59,62,6,13,18,56,58,60,61,63,64,65,11,24,25,26],[28,29]]
def s28_d_3 : List (List Nat) := [[w50,w76,w1,w0],[w53,w54,w25,w4],[w54,w1,w111,w4],[w131,w54,w1,w3],[w81,w54,w1,w38],[w54,w1,w87,w4],[w77,w54,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 7 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w76,w1,w230,w0,w4],[w76,w1,w25,w0,w4],[w34,w76,w1,w0,w4],[w76,w1,w0,w4,w38],[w76,w1,w3,w55,w0],[w47,w76,w1,w3,w0],[w50,w67,w1,w0,w4],[w67,w1,w87,w0,w4],[w231,w54,w1,w0,w4],[w54,w1,w25,w0,w4],[w54,w99,w1,w3,w4],[w53,w54,w1,w3,w4],[w34,w54,w1,w0,w4],[w54,w1,w0,w4,w38],[w54,w1,w3,w55,w4],[w81,w54,w1,w3,w4],[w53,w11,w25,w0,w4],[w11,w1,w111,w0,w4],[w131,w11,w1,w3,w0],[w232,w1,w3,w0,w4],[w81,w11,w1,w0,w38],[w11,w1,w87,w0,w4],[w77,w11,w3,w0,w4],[w2,w25,w0,w112,w4],[w50,w53,w2,w0,w4],[w2,w1,w111,w55,w4],[w2,w1,w233,w0,w4],[w50,w2,w1,w55,w0],[w234,w2,w1,w0,w4],[w77,w2,w0,w4,w38],[w235,w1,w87,w0,w4],[w236,w2,w87,w0,w4],[w113,w3,w0,w158,w4],[w77,w113,w3,w0,w4],[w113,w1,w0,w132,w4],[w77,w2,w0,w132,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 7) (nx := s28_x_3) (decHints s28_P 44 [13310307007271216075,2861390752824668709,14606905020423809206,13839836576196581062,2799838]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 36 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w76,w1,w3,w0,w4],[w67,w1,w25,w0,w4],[w34,w67,w1,w0,w4],[w67,w1,w0,w4,w38],[w67,w1,w3,w55,w0,w4],[w47,w67,w1,w3,w0,w4],[w54,w1,w3,w0,w4],[w11,w1,w25,w0,w4],[w11,w99,w1,w3,w0,w4],[w53,w11,w1,w3,w0,w4],[w11,w64,w1,w3,w0,w4],[w34,w11,w1,w0,w4],[w11,w1,w0,w4,w38],[w11,w1,w3,w55,w0,w4],[w81,w11,w1,w3,w0,w4],[w53,w2,w25,w0,w4],[w2,w64,w25,w0,w4],[w2,w1,w111,w0,w4],[w50,w2,w1,w0,w4],[w2,w1,w25,w55,w0,w4],[w131,w2,w1,w3,w0,w4],[w2,w1,w3,w0,w112,w4],[w2,w1,w0,w4,w237],[w34,w2,w1,w55,w0,w4],[w2,w1,w55,w0,w4,w38],[w81,w2,w1,w0,w4,w38],[w2,w1,w87,w0,w4],[w113,w1,w3,w55,w0,w4],[w2,w3,w55,w0,w158,w4],[w77,w2,w3,w55,w0,w4],[w77,w2,w3,w0,w4],[w2,w1,w55,w0,w132,w4],[w2,w159,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 36) (nx := s28_x_4) (decHints s28_P 340 [4086932230119060427,11065948685705911099,2495753039570971067,12518804800784181171,13413253138509165858,3517227657900424249,16351219195272465436,18116485710431372977,3043320824096413226,14097993782896744011,7402345292001718817,11805820042345065900,247092853515634,11295038020855118859,40533191227126969,329894155920517526,4658584339918917776,440977529666102852,1804539538727503564,845646544480623805,1945602505503324737,225937824392852144,15757052910197605161,1949443028151884716,15479912913686499611,17005785824799571934,16053522741063585773,4615938919316707731,613253194692912776]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 33 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w67,w1,w3,w0,w4],[w11,w1,w3,w0,w4],[w2,w1,w25,w0,w4],[w2,w99,w1,w3,w0,w4],[w53,w2,w1,w3,w0,w4],[w2,w64,w1,w3,w0,w4],[w19,w2,w1,w3,w0,w4],[w34,w2,w1,w0,w4],[w2,w1,w0,w4,w38],[w2,w1,w3,w55,w0,w4],[w2,w1,w3,w0,w4,w58],[w47,w2,w1,w3,w0,w4],[w81,w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 33) (nx := s28_x_5) (decHints s28_P 512 [3869485651707000293,2536295817671117106,9923746869823088563,14061323471380200677,3685833935972906679,14296891637076462642,2716554179430785826,43943100050780730,2094408993300668476,13241163005692449977,6967073296752948224,1945567136636251147,51633844856254491,819848664482648500,12684880994831927341,6293500866947915264,1229962088558104473,16921522799162432,11025288732263579659,1963582043452690615,11024971007940362513,1953187851708399718,15065741493538789776,2860669367844213011,12689738230926160442,2567669930111056897,122689126087141555,7836313998332112923,8486827072552771014,2129178133861291381,10434098213711514444,14683073186226884937,8532219468011955404,12712958857702634872,9313804955746306048,8603376566281340545,14285723769326206987,7608351524553554053,8612383902478526027,9819114999804264459,15891119701061305800,6850603]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 13 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 13) (nx := s28_x_6) (decHints s28_P 33 [4934612975127149287,3332851782353881268,13893533056913655003,1]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 550010496986777506
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s29_B s15_B s15_L (by decide +kernel)
def s29_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,32,128,256,512,1024]
def s29_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w2,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [45024]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 12041885709944840
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (11574427654092267680,5,[1,3,4],false) := mkSlice (w := 5) s30_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (225176545447116,3,[3,0,2],false) := mkSlice (w := 2) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (281470681808895,4,[1,3,0,2],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (71777214294589695,4,[0,4,1,2],false) := mkSlice (w := 0) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (47851476196393130,3,[4,1,2],false) := mkSlice (w := 1) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(11574427654092267680,5,[1,3,4],false),(1085102592571150095,4,[0,1,4,3],false),(14757395258967641292,5,[0,3,2,4],false),(17361641481138401520,6,[0,1,3,4],false),(225176545447116,3,[3,0,2],false),(281470681808895,4,[1,3,0,2],false),(12297829382473034410,6,[1,2,3,4],false),(71777214294589695,4,[0,4,1,2],false),(47851476196393130,3,[4,1,2],false),(723401728380766730,3,[1,4,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,2)]),(0,[(1,0,1)]),(2,[]),(3,[]),(0,[(2,0,2)]),(4,[]),(2,[(2,1,3)]),(5,[]),(6,[(2,0,2),(1,4,3)]),(7,[]),(0,[(0,1,2)]),(8,[]),(9,[]),(3,[(1,2,3),(0,4,1)]),(6,[]),(6,[(2,0,2)]),(6,[(0,0,3)]),(6,[(2,0,3)]),(3,[(2,1,3)]),(3,[(0,2,3)]),(6,[(1,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(6,[(3,2,3)]),(3,[(3,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,11,14,15,17,19,21],[1,2,5,6,7,9,10,12,13,16,18,20,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,2048,16384,32768,131072,524288,2097152]
def s30_QM : List Nat := [2,4,32,64,128,512,1024,4096,8192,65536,262144,1048576,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 27 27 262143 7 18 262144 (ofL [18014467229220865,281476050456576]) (ofL [1152921504606846975,1152921504606846975,63]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[4,11,7,5,9,16,0,1,8,13,27,28,29,33,22,30],[31,32,17,6,38,19,10,34,35,41,18,43,44,26,2,3],[12,14,15,36,37,39,40,42,20,45,46,47,21,23,48,49],[24,25]]
def s30_d_3 : List (List Nat) := [[w19,w28,w0,w20],[w28,w1,w80,w4],[w19,w75,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 3 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w28,w22,w1,w0,w4],[w28,w1,w0,w4,w20],[w19,w28,w6,w0,w4],[w19,w2,w6,w0,w20],[w2,w6,w1,w80,w4],[w75,w2,w6,w1,w4],[w19,w2,w6,w0,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 3) (nx := s30_x_3) (decHints s30_P 7 [1858407669946]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 7 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w28,w6,w1,w0,w4],[w2,w6,w1,w0,w24,w4],[w22,w2,w6,w1,w0,w4],[w2,w6,w1,w0,w4,w20],[w19,w2,w6,w0,w4],[w2,w6,w1,w0,w4,w58],[w47,w2,w6,w1,w0,w4],[w2,w1,w3,w0,w4,w238],[w53,w2,w1,w3,w0,w109],[w2,w1,w3,w0,w4,w109],[w2,w1,w3,w0,w109],[w239,w2,w1,w3,w0,w4],[w53,w2,w1,w3,w0,w112],[w2,w1,w3,w0,w112],[w19,w53,w2,w3,w0,w4],[w2,w1,w3,w0,w240,w4],[w2,w64,w1,w3,w0,w58],[w19,w2,w1,w3,w0,w58],[w241,w1,w3,w0,w4],[w77,w2,w3,w0,w4],[w242,w2,w1,w0,w4],[w2,w159,w1,w3,w0,w4],[w2,w243,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 7) (nx := s30_x_4) (decHints s30_P 75 [13424134535687861222,14399989009810608,9417637207502625675,2488382317898957376,6634385141269664228,14322615671400309268,135]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 23 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w2,w6,w1,w0,w4],[w2,w99,w1,w3,w0,w4],[w53,w2,w1,w3,w0,w4],[w2,w64,w1,w3,w0,w4],[w19,w2,w1,w3,w0,w4],[w2,w1,w3,w55,w0,w4],[w2,w1,w3,w0,w4,w58],[w47,w2,w1,w3,w0,w4],[w81,w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 23) (nx := s30_x_5) (decHints s30_P 256 [1977281667108610534,3128629942930273463,518881635032470802,6319130896117123856,10149776584881477557,1155093846530235292,5743320656908300768,13854163258649817968,12832782220457782080,413698582007971865,10742512397630892800,18163581351525375681,15073778244986872336,4274166396060176657,8114083353055123125,1825384002707788659,11030354600866041088,7878277963371107001,2171038161117323268,280266288164]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 9 = s30_d_6.length := rfl
def s30_d_7 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 9) (nx := s30_x_6) (decHints s30_P 20 [5404794589619568101,989862515920012720]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T : Nat := 17992597259676716
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s31_B s14_B s14_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[2,5,13,14,15,16,18,20],[0,1,4,6,7,9,12,22,24,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,32,8192,16384,32768,65536,262144,1048576]
def s31_QM : List Nat := [1,2,16,64,128,512,4096,4194304,16777216,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2047 8 11 2048 (ofL [36046397799139329,131136]) (ofL [1152921504606846975,268435455]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_7 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [118752]) s31_cfg (LevelN_nil true s31_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 4205262610034858
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s32_B s21_B s21_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[1,3,5,12,13,17,18],[0,2,4,9,16,22,26,29])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,32,4096,8192,131072,262144]
def s32_QM : List Nat := [1,4,16,512,65536,4194304,67108864,536870912]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 255 7 8 256 282578800148737 72057594037927935 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [135136]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 66127790405775072
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
def s33_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[5,6,9,10,14,17,19,22],[1,2,4,8,18,20,25,26,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [32,64,512,1024,16384,131072,524288,4194304]
def s33_QM : List Nat := [2,4,16,256,262144,1048576,33554432,67108864,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [110560]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 258282153372392
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s34_B s17_B s17_L (by decide +kernel)
def s34_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[3,5,6,9,14],[1,2,4,8,10,12,19,21,22,25])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,32,64,512,16384]
def s34_QM : List Nat := [2,4,16,256,1024,4096,524288,2097152,4194304,33554432]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 1023 5 10 1024 1100586419201 1125899906842623 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_5 : List (List Nat) := [[w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [3040]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 6072046566305185280
def s35_R : List Nat := [0,1,2,3,4,5]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9),(4,6,22),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (14757395258967641292,6,[3,5,4,2,0],false) := mkSlice (w := 2) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (3689348814741910323,6,[3,2,5,0,4],false) := mkSlice (w := 0) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s35_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (1431655765,6,[4,3,1,2],false) := mkSlice (w := 0) s35_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s35_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (4278255360,7,[1,2,4,0],false) := mkSlice (w := 8) s35_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (1426085120,4,[4,1,2],false) := mkSlice (w := 8) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (17361641477096079360,6,[3,4,1,0],false) := mkSlice (w := 36) s35_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (67555025202708480,5,[1,4,0],false) := mkSlice (w := 36) s35_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (4294967295,9,[3,1,2,4,0],false) := mkSlice (w := 0) s35_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (1085102592571150095,5,[1,3,5,0,4],false) := mkSlice (w := 0) s35_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (67555025218437360,6,[5,1,4,0],false) := mkSlice (w := 4) s35_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (6148914691236517205,8,[4,3,5,1,2],false) := mkSlice (w := 0) s35_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_14 : SliceProp true s35_R s35_T (93823560581120,4,[3,1,2],false) := mkSlice (w := 32) s35_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_15 : SliceProp true s35_R s35_T (71777214294589695,8,[5,1,2,4,0],false) := mkSlice (w := 0) s35_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_16 : SliceProp true s35_R s35_T (71777214277877760,6,[1,2,4,0],false) := mkSlice (w := 32) s35_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_17 : SliceProp true s35_R s35_T (93823560602965,6,[3,5,1,2],false) := mkSlice (w := 0) s35_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_18 : SliceProp true s35_R s35_T (6124988951712235520,4,[4,1,2],false) := mkSlice (w := 40) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_19 : SliceProp true s35_R s35_T (18374966855136706560,7,[1,2,4,0],false) := mkSlice (w := 40) s35_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_20 : SliceProp true s35_R s35_T (18446744069414584320,8,[3,1,2,4,0],false) := mkSlice (w := 32) s35_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_21 : SliceProp true s35_R s35_T (17361641481138401520,7,[3,5,4,1,0],false) := mkSlice (w := 4) s35_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_22 : SliceProp true s35_R s35_T (281470681808895,7,[3,5,0,1,2],false) := mkSlice (w := 0) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_23 : SliceProp true s35_R s35_T (18446462603027742720,6,[1,2,3,5,0],false) := mkSlice (w := 16) s35_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_24 : SliceProp true s35_R s35_T (280375465082880,4,[0,1,2],false) := mkSlice (w := 40) s35_B s13_B s13_L (by decide +kernel)
def s35_Z : List SliceD := [(14757395258967641292,6,[3,5,4,2,0],false),(21845,4,[3,1,2],false),(3689348814741910323,6,[3,2,5,0,4],false),(1431633920,4,[1,2,3],false),(1431655765,6,[4,3,1,2],false),(65280,4,[0,1,2],false),(4278255360,7,[1,2,4,0],false),(1426085120,4,[4,1,2],false),(17361641477096079360,6,[3,4,1,0],false),(67555025202708480,5,[1,4,0],false),(4294967295,9,[3,1,2,4,0],false),(1085102592571150095,5,[1,3,5,0,4],false),(67555025218437360,6,[5,1,4,0],false),(6148914691236517205,8,[4,3,5,1,2],false),(93823560581120,4,[3,1,2],false),(71777214294589695,8,[5,1,2,4,0],false),(71777214277877760,6,[1,2,4,0],false),(93823560602965,6,[3,5,1,2],false),(6124988951712235520,4,[4,1,2],false),(18374966855136706560,7,[1,2,4,0],false),(18446744069414584320,8,[3,1,2,4,0],false),(17361641481138401520,7,[3,5,4,1,0],false),(281470681808895,7,[3,5,0,1,2],false),(18446462603027742720,6,[1,2,3,5,0],false),(280375465082880,4,[0,1,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_24
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,4),(1,0,1)]),(0,[(1,0,1)]),(0,[(0,2,4),(1,0,1)]),(1,[]),(2,[(0,3,4)]),(3,[]),(4,[]),(5,[]),(6,[(1,0,3),(2,4,2)]),(7,[]),(4,[(0,2,3),(1,2,3)]),(8,[(3,2,3)]),(6,[(1,0,3),(0,0,1)]),(0,[(1,0,1),(2,5,3)]),(9,[(1,0,2)]),(5,[(1,0,1)]),(10,[]),(9,[]),(11,[(1,1,2)]),(2,[(1,0,2),(0,0,1)]),(6,[(0,0,1),(1,1,3)]),(12,[(1,1,3),(0,4,2)]),(13,[]),(6,[(2,0,3),(1,0,3)]),(2,[(1,0,2),(0,5,3)]),(14,[]),(15,[(2,1,3),(1,5,4)]),(0,[(2,2,4)]),(0,[]),(15,[(1,1,4),(0,5,3)]),(16,[(1,0,3),(0,4,2)]),(17,[]),(15,[(1,1,4),(2,5,3)]),(16,[(1,0,3),(2,4,2)]),(8,[]),(2,[(1,0,2)]),(6,[(0,0,1)]),(8,[(1,2,3)]),(13,[(0,3,4),(3,5,1)]),(2,[]),(18,[]),(4,[(0,2,3),(3,4,1)]),(19,[(0,0,1),(1,0,3)]),(0,[(2,0,3)]),(17,[(0,2,3)]),(8,[(2,2,3)]),(10,[(0,1,2),(1,1,4)]),(6,[(3,0,1),(1,0,3)]),(6,[(2,0,2),(1,0,3)]),(17,[(2,2,3),(3,2,3)]),(6,[(1,0,3),(0,4,1)]),(12,[(1,1,3),(2,4,2)]),(6,[(1,0,3),(3,4,1)]),(6,[(1,0,3),(0,4,2)]),(6,[(1,2,3),(1,4,0)]),(4,[(1,2,3)]),(20,[]),(15,[]),(6,[]),(6,[(2,1,2),(1,4,3)]),(6,[(2,0,3),(0,4,1)]),(9,[(2,0,2)]),(6,[(2,0,3),(0,0,1)]),(21,[]),(22,[]),(23,[]),(11,[]),(8,[(1,2,3),(2,4,1)]),(9,[(1,0,2),(2,3,1)]),(4,[(3,2,3)]),(12,[(0,1,3)]),(9,[(0,0,2)]),(6,[(2,1,3),(3,4,0)]),(6,[(2,1,2),(2,4,3)]),(8,[(2,1,3)]),(9,[(1,1,2)]),(8,[(1,1,3)]),(21,[(1,3,4),(2,5,2)]),(2,[(2,1,3)]),(6,[(0,0,1),(2,1,3)]),(12,[(1,1,2)]),(12,[]),(6,[(2,1,3),(1,4,0)]),(2,[(2,3,4)]),(13,[(2,3,4),(1,5,0)]),(17,[(0,2,3),(3,4,0)]),(2,[(2,3,4),(2,1,3)]),(9,[(1,0,2),(0,3,1)]),(0,[(3,0,1)]),(12,[(2,1,2),(1,4,3)]),(8,[(3,1,2),(1,4,3)]),(8,[(3,1,2)]),(8,[(1,1,2)]),(15,[(3,1,3),(3,5,0)]),(6,[(3,0,1),(0,0,1)]),(6,[(1,0,2),(0,4,1)]),(9,[(1,0,1)]),(15,[(2,1,3),(3,5,4)]),(2,[(1,0,2),(2,5,4)]),(15,[(2,1,4),(1,1,4)]),(21,[(3,2,3),(1,5,4)]),(20,[(2,1,3),(1,5,4)]),(13,[(2,3,4)]),(15,[(2,3,4),(1,1,4)]),(13,[(0,3,4)]),(13,[(3,3,4)]),(10,[(2,1,3),(1,5,4)]),(22,[(0,3,4)]),(13,[(3,0,3),(0,3,4)]),(20,[(1,1,4),(2,5,3)]),(12,[(3,1,3)]),(15,[(1,1,4)]),(12,[(1,1,3)]),(15,[(0,1,2),(1,1,4)]),(4,[(2,2,3)]),(13,[(0,3,4),(2,3,4)]),(21,[(3,3,4)]),(13,[(0,3,4),(1,5,1)]),(0,[(1,0,3)]),(13,[(0,3,4),(1,5,2)]),(0,[(1,1,3)]),(21,[(1,3,4),(0,5,2)]),(21,[(1,3,4)]),(13,[(3,2,3),(0,3,4)]),(13,[(3,0,4),(0,3,4)]),(12,[(2,1,3)]),(13,[(1,1,2),(0,3,4)]),(13,[(1,1,2),(2,3,4)]),(17,[(2,2,3)]),(22,[(2,3,4)]),(13,[(3,0,3),(2,3,4)]),(13,[(3,0,4),(3,3,4)]),(13,[(1,1,2),(3,3,4)]),(6,[(1,0,3),(1,0,2)]),(15,[(1,1,4),(1,1,3)]),(13,[(3,0,3),(3,5,4)]),(21,[(3,2,3)]),(17,[(3,2,3)]),(13,[(3,0,3),(1,1,2)]),(15,[(2,1,3),(1,1,4)]),(15,[(2,1,3)]),(16,[]),(19,[]),(15,[(1,1,4),(0,5,2)]),(24,[]),(15,[(1,3,4),(1,5,1)]),(13,[(3,2,3),(3,0,3)]),(17,[(1,2,3)]),(10,[(1,1,4),(2,5,3)]),(19,[(1,0,3),(2,4,2)]),(13,[(3,2,3),(3,0,4)]),(13,[(3,0,4),(3,5,3)]),(13,[(3,0,4),(1,1,2)]),(13,[(1,1,2),(0,5,3)]),(6,[(1,0,3)]),(15,[(1,1,4),(0,5,0)]),(21,[(2,3,4)]),(6,[(2,0,3),(3,4,1)]),(15,[(2,1,4)]),(6,[(2,0,3),(1,4,2)]),(15,[(2,1,4),(1,5,3)]),(6,[(1,2,3),(3,4,0)]),(15,[(2,1,4),(2,5,3)]),(15,[(2,1,4),(0,1,2)]),(6,[(3,0,1)]),(13,[(1,3,4),(3,3,4)]),(13,[(1,1,2),(1,3,4)]),(6,[(2,0,3),(3,0,1)]),(21,[(1,2,3)]),(15,[(1,1,3)]),(6,[(1,0,2),(2,0,3)]),(15,[(1,1,3),(2,1,4)]),(6,[(2,0,2),(2,0,3)]),(15,[(2,1,3),(2,1,4)]),(13,[(3,3,4),(0,3,4)]),(2,[(1,1,3)]),(15,[(0,1,2)]),(12,[(2,1,2)]),(21,[(0,2,3)]),(12,[(0,1,2)]),(12,[(3,1,2)]),(8,[(2,1,2)]),(13,[(0,3,4),(1,3,4)]),(6,[(2,1,3),(1,4,2)]),(12,[(3,2,3)]),(8,[(0,2,3)]),(10,[(3,1,2),(2,5,4)]),(6,[(2,1,3),(1,1,2)]),(13,[(1,3,4),(1,2,4)]),(13,[(1,3,4)]),(13,[(2,3,4),(3,3,4)]),(10,[(2,1,4),(0,5,2)]),(10,[(2,1,2),(2,2,4)]),(13,[(2,3,4),(1,2,4)]),(12,[(2,2,3)]),(21,[(2,2,4)]),(12,[(1,2,3)]),(13,[(0,3,4),(1,2,4)]),(21,[(3,2,3),(3,5,4)]),(8,[(0,1,2)]),(6,[(2,1,2),(2,1,3)]),(6,[(2,1,3)]),(13,[(1,1,2),(2,5,4)]),(15,[(1,3,4)]),(17,[(0,2,3),(1,4,0)]),(16,[(1,2,3)]),(15,[(0,1,2),(1,3,4)]),(15,[(2,3,4),(1,5,1)]),(15,[(2,3,4),(3,5,1)]),(15,[(2,3,4)]),(16,[(2,2,3)]),(15,[(2,3,4),(0,1,2)]),(6,[(0,0,1),(1,4,3)]),(13,[(0,3,4),(2,5,0)]),(15,[(0,1,2),(1,5,4)]),(6,[(3,0,1),(1,4,3)]),(6,[(3,0,1),(1,4,2)]),(6,[(0,0,1),(1,4,2)]),(15,[(0,1,2),(1,5,3)]),(15,[(0,1,2),(3,5,3)]),(6,[(1,0,2),(2,4,3)]),(15,[(1,1,3),(2,5,4)]),(15,[(0,1,2),(1,1,3)]),(15,[(3,1,3)]),(15,[(3,1,3),(0,1,2)]),(15,[(0,1,2),(3,5,0)]),(13,[(1,3,4),(2,5,0)]),(13,[(3,0,3),(1,3,4)]),(10,[(2,1,2),(1,5,4)]),(8,[(3,1,3)]),(15,[(0,1,3)]),(13,[(3,0,3),(3,3,4)]),(15,[(0,1,3),(1,1,3)]),(15,[(2,1,3),(1,1,3)]),(6,[(2,0,2),(1,0,2)]),(15,[(1,1,3),(0,5,2)]),(6,[(2,0,2),(1,4,3)]),(12,[(2,1,2),(3,4,3)]),(6,[(2,0,2),(3,4,3)]),(6,[(2,0,2),(3,4,1)]),(15,[(2,1,3),(3,1,3)]),(15,[(3,1,3),(3,5,2)]),(6,[(2,1,2),(1,4,0)]),(6,[(2,1,2),(3,4,0)]),(10,[(2,1,4),(1,1,4)]),(10,[(2,3,4),(1,1,4)]),(20,[(1,1,4)]),(6,[(2,0,1)]),(10,[(3,1,2),(1,1,4)]),(13,[(3,0,3)]),(20,[(2,1,3)]),(10,[(1,1,4),(0,5,2)]),(10,[(1,1,4),(2,5,2)]),(10,[(1,1,4),(0,5,3)]),(20,[(2,1,4)]),(13,[(3,2,3)]),(19,[(1,0,3)]),(13,[(3,0,4)]),(13,[(1,1,2)]),(6,[(2,0,3)]),(10,[(2,1,4),(3,5,2)]),(10,[(2,1,4),(0,1,2)]),(10,[(3,1,2)]),(10,[(3,1,2),(2,1,4)]),(10,[(1,2,4),(0,1,2)]),(10,[(2,2,4),(0,5,1)]),(10,[(2,2,4),(1,5,1)]),(10,[(2,2,4),(2,5,1)]),(21,[(0,3,4)]),(10,[(2,2,4),(3,5,1)]),(21,[(3,2,4)]),(13,[(1,2,4)]),(10,[(0,1,2),(2,2,4)]),(20,[(1,1,3)]),(6,[(1,2,3)]),(10,[(1,3,4),(0,1,2)]),(10,[(3,1,2),(1,3,4)]),(10,[(2,3,4),(0,1,2)]),(10,[(3,1,2),(2,3,4)]),(10,[(0,1,2),(1,5,4)]),(10,[(3,1,2),(0,1,2)]),(10,[(0,1,2),(3,5,0)]),(10,[(0,1,2),(1,5,3)]),(10,[(1,1,3),(0,5,2)]),(10,[(2,1,3),(3,5,2)]),(10,[(0,1,2),(3,5,3)]),(6,[(1,0,2)]),(10,[(0,1,2),(1,1,3)]),(10,[(3,1,3),(0,1,2)]),(6,[(2,1,2)]),(6,[(1,0,1)]),(10,[(3,1,2),(1,5,4)]),(13,[(3,3,4),(1,5,0)]),(10,[(3,1,2),(1,5,3)]),(10,[(3,1,2),(3,5,3)]),(10,[(3,1,2),(0,1,3)]),(10,[(2,1,3),(3,1,2)]),(10,[(0,1,3),(3,5,2)]),(10,[(0,1,3),(1,1,3)]),(10,[(2,1,3)]),(10,[(2,1,3),(3,1,3)]),(6,[(2,0,2)]),(10,[(3,1,3),(3,5,2)]),(10,[(0,2,3),(1,5,1)]),(10,[(0,2,3),(3,5,1)]),(10,[(2,2,3),(1,5,1)]),(10,[(2,2,3),(3,5,1)]),(10,[(1,1,4)]),(10,[(2,1,4)]),(10,[(2,2,4)]),(10,[(1,3,4)]),(10,[(2,3,4)]),(10,[(0,1,2)]),(10,[(0,1,3)]),(10,[(1,1,3)]),(10,[(3,1,3)]),(10,[(2,2,3)]),(10,[(0,2,3)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[9,10,11,12,13,22,26,28,30,33,34,35,37,41,42,43,44,45,50,54,58,60,62],[0,1,2,3,4,5,6,8,14,15,18,20,23,24,25,27,29,31,32,36,38,39,40,46,48,49,51,52,53,55,56,57,61])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [512,1024,2048,4096,8192,4194304,67108864,268435456,1073741824,8589934592,17179869184,34359738368,137438953472,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,1125899906842624,18014398509481984,288230376151711744,1152921504606846976,4611686018427387904]
def s35_QM : List Nat := [1,2,4,8,16,32,64,256,16384,32768,262144,1048576,8388608,16777216,33554432,134217728,536870912,2147483648,4294967296,68719476736,274877906944,549755813888,1099511627776,70368744177664,281474976710656,562949953421312,2251799813685248,4503599627370496,9007199254740992,36028797018963968,72057594037927936,144115188075855872,2305843009213693952]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 318 318 8589934591 23 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,64]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[31,5,28,63,39,81,65,34,64,25,3,22,66,6,56,57],[58,9,16,7,104,1,17,105,44,35,112,37,102,137,36,125],[27,40,189,8,32,12,128,80,83,45,156,122,154,147,180,177],[196,60,78,107,15,69,26,141,142,195,4,111,113,236,168,259],[175,136,164,51,179,194,14,29,286,11,46,79,92,262,72,140],[301,77,169,212,70,203,249,158,318,320,321,322,21,55,110,129],[258,319,23,108,201,209,213,38,50,106,178,247,85,157,323,334],[126,217,52,404,67,138,0,325,326,327,330,82,91,116,184,324],[328,331,333,73,89,97,18,329,335,336,338,339,340,432,94,100],[148,185,299,10,341,346,348,351,363,48,378,59,62,397,398,405],[421,435,441,443,153,183,215,223,284,332,24,342,343,349,350,352],[353,354,355,356,359,47,366,53,372,373,381,389,392,393,400,409],[410,415,416,417,419,422,423,460,95,99,103,117,130,132,560,230],[239,243,337,344,345,347,357,358,362,364,365,374,380,382,386,387],[391,395,401,403,406,408,412,414,424,425,427,429,431,436,438,444],[445,446,449,458,461,468,469,470,471,473,159,160,537,540,596,268],[274,283,289,307,360,361,368,54,369,370,371]]
def s35_d_3 : List (List Nat) := [[w13,w2,w40,w82],[w16,w133,w6,w7],[w13,w133,w14,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 3 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w15,w6,w18,w21,w4],[w244,w11,w8,w3,w4],[w11,w6,w18,w21,w4],[w2,w6,w26,w18,w21],[w10,w2,w6,w18,w21],[w51,w6,w18,w21,w4],[w2,w6,w18,w157,w4],[w245,w18,w3,w0,w4],[w10,w246,w18,w3,w0],[w2,w33,w160,w4,w7],[w88,w2,w1,w70,w4],[w88,w2,w23,w70,w4],[w2,w6,w247,w70,w4],[w134,w2,w6,w70,w4],[w16,w2,w1,w114,w161],[w2,w6,w40,w82,w7],[w13,w2,w1,w40,w21],[w16,w2,w1,w114,w7],[w16,w133,w6,w0,w5],[w16,w2,w6,w82,w7],[w13,w2,w14,w82,w4],[w16,w2,w1,w162,w7],[w16,w163,w1,w3,w7],[w89,w13,w2,w82,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 3) (nx := s35_x_3) (decHints s35_P 10 [18239332260287003455,59107680890269649]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 24 = s35_d_4.length := rfl
def s35_d_5_0 : List (List Nat) := [[w15,w1,w18,w21,w3,w4],[w17,w1,w18,w3,w0,w4],[w11,w8,w3,w24,w20,w5],[w22,w11,w8,w3,w20,w5],[w22,w60,w11,w8,w3,w4],[w11,w8,w3,w0,w20,w35],[w11,w6,w8,w3,w135,w4],[w11,w6,w8,w21,w4,w7],[w13,w11,w8,w3,w0,w4],[w11,w6,w18,w3,w0,w4],[w12,w11,w18,w3,w0,w4],[w59,w11,w1,w3,w135,w4],[w10,w11,w1,w18,w3,w0],[w164,w11,w1,w18,w3,w0],[w11,w1,w18,w21,w3,w4],[w2,w6,w1,w26,w21,w7],[w13,w2,w1,w26,w3,w0],[w10,w2,w6,w1,w21,w7],[w10,w13,w2,w1,w3,w0],[w2,w6,w1,w18,w21,w4],[w10,w56,w2,w3,w24,w5],[w56,w22,w2,w26,w3,w5],[w56,w2,w248,w3,w0,w4],[w56,w2,w6,w3,w135,w4],[w56,w2,w6,w3,w249,w4],[w22,w60,w2,w26,w8,w3],[w10,w22,w60,w2,w8,w3],[w2,w6,w26,w8,w21,w7],[w13,w2,w26,w8,w3,w0],[w2,w6,w26,w18,w3,w0],[w51,w6,w8,w45,w0,w5],[w10,w2,w6,w8,w21,w7],[w10,w13,w2,w8,w3,w0],[w10,w2,w6,w18,w3,w0],[w13,w2,w6,w8,w21,w4],[w250,w2,w8,w3,w0,w4],[w13,w9,w2,w8,w0,w4],[w13,w51,w8,w3,w0,w4],[w2,w6,w18,w8,w21,w4],[w9,w2,w6,w18,w0,w4],[w51,w6,w18,w3,w0,w4],[w165,w2,w6,w18,w0,w4],[w2,w6,w18,w21,w4],[w12,w51,w18,w3,w0,w4],[w2,w8,w21,w33,w4,w7],[w90,w2,w8,w3,w0,w4],[w19,w51,w1,w18,w3,w0],[w2,w1,w30,w26,w21,w7],[w10,w2,w1,w30,w21,w7],[w2,w1,w30,w18,w21,w4],[w2,w1,w26,w18,w21,w3],[w2,w1,w21,w3,w4,w166],[w10,w51,w1,w18,w3,w0],[w10,w17,w1,w3,w0,w251],[w252,w10,w17,w1,w3,w0],[w10,w17,w1,w3,w0,w253],[w10,w17,w1,w18,w3,w0],[w10,w2,w1,w254,w3,w0],[w10,w2,w1,w18,w3,w255],[w10,w67,w2,w1,w18,w3],[w10,w2,w1,w18,w21,w3],[w167,w2,w1,w3,w0,w4],[w10,w17,w1,w3,w0,w256],[w10,w17,w1,w21,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_0 : LevelN true s35_T 5 s35_d_5_0 := levelStep_fast (nl := 24) (nx := s35_x_4) (decHints s35_P 73 [18104213422433217823,12969838250209189811,16912913394356235147,3435105218850424304,2292347581181657840,4589432109004405437,14852647249477171891,18067051560120934650,14468018152040016816,13955880828022732474,34809451419249336]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_1 : List (List Nat) := [[w10,w110,w17,w1,w3,w7],[w10,w17,w1,w3,w0,w257],[w17,w1,w3,w0,w258,w7],[w10,w167,w2,w1,w3,w0],[w61,w1,w18,w3,w0,w4],[w29,w51,w1,w18,w3,w0],[w259,w1,w18,w3,w0,w4],[w260,w1,w18,w3,w0,w4],[w261,w2,w1,w3,w0,w4],[w136,w13,w15,w3,w0,w4],[w137,w13,w15,w3,w0,w4],[w13,w15,w9,w2,w0,w4],[w2,w33,w160,w0,w4,w5],[w15,w2,w21,w33,w4,w7],[w90,w15,w2,w3,w0,w4],[w91,w2,w3,w0,w4,w7],[w41,w91,w2,w3,w0,w4],[w2,w6,w1,w23,w70,w4],[w88,w2,w92,w1,w0,w4],[w2,w6,w23,w0,w70,w4],[w2,w6,w23,w70,w4],[w88,w2,w92,w23,w0,w4],[w2,w32,w6,w23,w0,w4],[w31,w2,w1,w23,w70,w4],[w2,w32,w1,w3,w0,w68],[w31,w43,w2,w1,w70,w4],[w2,w32,w1,w30,w0,w4],[w36,w2,w32,w6,w0,w4],[w13,w9,w1,w14,w0,w4],[w2,w32,w6,w8,w0,w4],[w15,w2,w32,w6,w0,w4],[w2,w6,w1,w262,w0,w4],[w263,w2,w6,w1,w0,w4],[w168,w2,w32,w6,w0,w4],[w134,w2,w32,w6,w0,w4],[w13,w2,w1,w264,w0,w4],[w28,w13,w9,w1,w0,w4],[w136,w13,w9,w1,w0,w4],[w137,w13,w9,w1,w0,w4],[w2,w265,w1,w3,w0,w4],[w2,w32,w1,w33,w0,w4],[w90,w9,w2,w1,w0,w4],[w2,w169,w1,w3,w0,w4],[w17,w32,w1,w3,w0,w4],[w2,w32,w1,w266,w0,w4],[w267,w2,w32,w1,w3,w0],[w268,w2,w1,w3,w0,w4],[w11,w71,w1,w3,w269,w4],[w16,w51,w1,w3,w24,w5],[w16,w2,w1,w114,w24,w5],[w16,w34,w2,w1,w24,w5],[w16,w2,w1,w3,w24,w161],[w16,w270,w2,w1,w3,w24],[w16,w22,w51,w1,w3,w5],[w16,w51,w1,w3,w0,w35],[w2,w6,w1,w271,w0,w5],[w2,w6,w40,w82,w0,w5],[w2,w6,w1,w40,w21,w7],[w13,w2,w1,w40,w3,w0],[w16,w2,w1,w114,w0,w5],[w16,w2,w1,w3,w24,w7],[w16,w41,w2,w1,w3,w24],[w16,w2,w6,w82,w0,w5],[w16,w2,w6,w1,w21,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_1 : LevelN true s35_T 5 s35_d_5_1 := levelStep_fast (nl := 24) (nx := s35_x_4) (decHints s35_P 40 [13064754494995427754,18108891622442073019,3136185805743476723,18136461575856018673,8427430670912876518,17843232025282409535,499668]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_2 : List (List Nat) := [[w16,w13,w2,w1,w3,w0],[w13,w2,w1,w14,w21,w4],[w16,w2,w1,w162,w0,w5],[w16,w2,w1,w3,w170,w7],[w16,w163,w1,w3,w0,w5],[w16,w2,w1,w3,w107,w7],[w89,w13,w2,w1,w21,w4],[w272,w42,w2,w1,w4,w5],[w42,w2,w273,w1,w0,w4],[w42,w2,w1,w0,w274,w5],[w42,w2,w1,w275,w0,w5],[w42,w2,w1,w276,w4,w5],[w42,w277,w2,w1,w0,w4],[w2,w278,w1,w0,w4,w5],[w279,w2,w1,w0,w4,w5],[w42,w2,w1,w280,w4,w5],[w42,w281,w2,w1,w0,w4],[w2,w6,w1,w100,w21,w4],[w13,w2,w1,w282,w0,w4],[w13,w2,w1,w3,w0,w283],[w13,w2,w1,w284,w3,w0],[w13,w285,w2,w1,w0,w4],[w13,w2,w1,w3,w0,w286],[w13,w287,w2,w1,w3,w0],[w13,w288,w1,w3,w0,w4],[w13,w289,w1,w3,w0,w4],[w13,w2,w1,w290,w0,w4],[w2,w291,w1,w3,w0,w4],[w292,w2,w1,w3,w0,w4],[w13,w2,w293,w3,w0,w4],[w13,w294,w2,w1,w0,w4],[w13,w2,w295,w3,w0,w4],[w13,w2,w1,w296,w0,w4],[w62,w297,w1,w3,w0,w5],[w62,w2,w1,w21,w3,w7],[w17,w169,w1,w3,w0,w4],[w171,w2,w1,w44,w3,w0],[w19,w2,w1,w100,w21,w3],[w2,w1,w298,w3,w0,w4],[w171,w2,w49,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_2 : LevelN true s35_T 5 s35_d_5_2 := levelStep_fast (nl := 24) (nx := s35_x_4) (decHints s35_P 14 [4896557248931893471,17392644408059555935,531111698388]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5 : List (List Nat) := (s35_d_5_0 ++ (s35_d_5_1 ++ s35_d_5_2))
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := (LevelN_append s35_l_5_0 (LevelN_append s35_l_5_1 s35_l_5_2))
def s35_x_5 := toC16 s35_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_5 : 168 = s35_d_5.length := by decide +kernel
def s35_d_6_0 : List (List Nat) := [[w138,w1,w8,w3,w0,w4,w5],[w93,w1,w8,w3,w0,w4,w5],[w15,w1,w18,w3,w0,w4],[w17,w1,w30,w3,w0,w4,w5],[w17,w1,w8,w3,w0,w4,w7],[w56,w11,w6,w3,w0,w4,w5],[w11,w6,w8,w3,w24,w4,w5],[w22,w11,w6,w8,w3,w4,w5],[w11,w6,w8,w3,w0,w20,w5],[w11,w6,w8,w3,w0,w4,w35],[w60,w11,w6,w8,w3,w0,w4],[w10,w11,w6,w8,w3,w0,w5],[w11,w6,w115,w8,w3,w0,w4],[w52,w11,w6,w8,w3,w0,w4],[w11,w6,w8,w21,w0,w4,w5],[w34,w11,w6,w8,w0,w4,w5],[w11,w6,w8,w3,w0,w4,w7],[w41,w11,w6,w8,w3,w0,w4],[w12,w11,w8,w3,w0,w4,w7],[w41,w12,w11,w8,w3,w0,w4],[w10,w11,w1,w30,w3,w0,w5],[w59,w11,w1,w115,w3,w0,w4],[w10,w11,w1,w172,w3,w0,w5],[w10,w11,w1,w8,w3,w0,w7],[w11,w1,w18,w8,w3,w0,w4],[w11,w1,w18,w3,w0,w4],[w2,w6,w1,w26,w21,w0,w5],[w34,w2,w6,w1,w26,w0,w5],[w2,w6,w1,w26,w3,w0,w7],[w41,w2,w6,w1,w26,w3,w0],[w10,w2,w6,w1,w101,w0,w5],[w10,w2,w6,w1,w45,w0,w5],[w10,w2,w6,w1,w21,w0,w5],[w10,w34,w2,w6,w1,w0,w5],[w10,w2,w6,w1,w3,w0,w7],[w10,w41,w2,w6,w1,w3,w0],[w13,w2,w1,w8,w3,w0,w4],[w2,w6,w1,w18,w3,w0,w4],[w56,w2,w8,w3,w24,w4,w5],[w56,w22,w2,w8,w3,w4,w5],[w56,w2,w8,w3,w0,w4,w35],[w56,w2,w6,w26,w3,w0,w5],[w10,w56,w2,w6,w3,w0,w5],[w56,w2,w6,w115,w3,w0,w4],[w299,w56,w2,w6,w3,w0,w4],[w2,w8,w3,w24,w4,w20,w5],[w2,w6,w26,w8,w3,w24,w5],[w10,w2,w6,w8,w3,w24,w5],[w22,w2,w8,w3,w4,w20,w5],[w22,w60,w2,w8,w3,w4],[w22,w2,w6,w26,w8,w3,w5],[w10,w22,w2,w6,w8,w3,w5],[w22,w2,w6,w115,w8,w3,w4],[w94,w6,w8,w3,w0,w4,w5],[w2,w8,w3,w0,w4,w20,w35],[w2,w6,w26,w8,w3,w0,w35],[w10,w2,w6,w8,w3,w0,w35],[w60,w2,w6,w26,w8,w3,w0],[w2,w6,w26,w8,w21,w0,w5],[w34,w2,w6,w26,w8,w0,w5],[w2,w6,w26,w8,w3,w0,w7],[w41,w2,w6,w26,w8,w3,w0],[w2,w6,w8,w45,w0,w4,w5],[w10,w17,w6,w8,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_0 : LevelN true s35_T 6 s35_d_6_0 := levelStep_fast (nl := 168) (nx := s35_x_5) (decHints s35_P 170 [3430044132732267275,18066954270526600887,15697067605124132854,215926362549186971,17527749440113090557,14120404808727859458,3122386265761108977,3126335917636131919,17777607065225632575,11186833395727814627,13310194233813431887,16216889753045942520,10127703798446094522,14560715926860528028,4373271003931933128,16210354396070166459,17567058676224298859,429157818014067577,1581595732385816428,18311601933440645471,5408731535199117300,3427817630031917300,9939865516206135280,17527924047861129439,17987282329551893015,229706677]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_1 : List (List Nat) := [[w10,w2,w6,w8,w101,w0,w5],[w10,w2,w6,w8,w45,w0,w5],[w10,w60,w2,w6,w8,w3,w0],[w10,w2,w6,w8,w21,w0,w5],[w10,w34,w2,w6,w8,w0,w5],[w10,w2,w6,w8,w3,w0,w7],[w10,w41,w2,w6,w8,w3,w0],[w61,w6,w8,w3,w0,w4,w5],[w2,w6,w95,w3,w0,w4,w5],[w13,w2,w6,w8,w3,w0,w4],[w13,w2,w8,w3,w0,w4],[w2,w6,w18,w8,w3,w0,w4],[w2,w6,w18,w3,w0,w4],[w31,w2,w1,w45,w0,w4,w5],[w10,w31,w2,w1,w45,w0,w5],[w12,w61,w8,w3,w0,w4,w5],[w12,w2,w95,w3,w0,w4,w5],[w12,w2,w18,w3,w0,w4],[w2,w8,w33,w3,w0,w4,w102],[w2,w8,w21,w33,w0,w4,w5],[w34,w2,w8,w33,w0,w4,w5],[w2,w8,w33,w3,w0,w4,w7],[w19,w2,w1,w18,w3,w0,w4],[w2,w30,w8,w44,w0,w4,w5],[w59,w2,w8,w44,w0,w4,w5],[w52,w2,w8,w44,w3,w0,w4],[w2,w8,w44,w3,w0,w4,w7],[w19,w2,w18,w8,w3,w0,w4],[w2,w1,w30,w26,w21,w0,w5],[w34,w2,w1,w30,w26,w0,w5],[w2,w1,w30,w26,w3,w0,w7],[w41,w2,w1,w30,w26,w3,w0],[w10,w17,w1,w30,w3,w0,w5],[w10,w2,w1,w30,w101,w0,w5],[w10,w2,w1,w30,w45,w0,w5],[w10,w2,w1,w30,w21,w0,w5],[w10,w34,w2,w1,w30,w0,w5],[w10,w2,w1,w30,w3,w0,w7],[w10,w41,w2,w1,w30,w3,w0],[w2,w1,w30,w18,w3,w0,w4],[w59,w2,w1,w45,w0,w4,w5],[w10,w59,w17,w1,w3,w0,w5],[w10,w59,w2,w1,w45,w0,w5],[w2,w1,w3,w0,w68,w7],[w2,w1,w173,w3,w0,w4],[w2,w1,w26,w18,w3,w0],[w34,w2,w1,w139,w0,w4,w5],[w2,w1,w139,w3,w0,w4,w7],[w2,w1,w3,w0,w4,w166],[w52,w2,w1,w45,w3,w0,w4],[w10,w2,w1,w18,w3,w0,w4],[w10,w17,w1,w172,w3,w0,w5],[w10,w124,w17,w1,w3,w0,w5],[w52,w10,w17,w1,w3,w0],[w10,w17,w1,w8,w3,w0,w7],[w52,w10,w2,w1,w45,w3,w0],[w10,w2,w1,w18,w3,w0],[w2,w1,w45,w3,w0,w4,w7],[w10,w17,w1,w21,w3,w0,w5],[w10,w17,w1,w3,w0,w128,w5],[w10,w110,w17,w1,w3,w0,w5],[w10,w34,w17,w1,w3,w0,w5],[w10,w17,w1,w3,w0,w7],[w10,w2,w1,w45,w3,w0,w300]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_1 : LevelN true s35_T 6 s35_d_6_1 := levelStep_fast (nl := 168) (nx := s35_x_5) (decHints s35_P 228 [6861219185278520159,18090868310281365500,17000152569538248519,15273817059348610828,18068656658023387052,12370450348550488054,12446243789142882975,12385174739009272591,12370429336934657036,1056967995820059660,12464573607814605740,15704628099153392975,12751580288549256543,12767950883621830511,10086359602497023894,17998859657660726287,16128229259216661687,9293195061062864737,8354400213539221985,10430559598140669867,13582763747636259737,9204507418074544538,18289025508494652668,13127750687016057804,18229150717467227830,4580474731202707217,10912749490644431867,13454629091725340847,13315662367017531594,13022386332350093514,17866090864005036821,584891678467158703,1237081971612139281,10]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_2 : List (List Nat) := [[w10,w2,w1,w45,w3,w0,w7],[w52,w61,w1,w8,w3,w0,w4],[w52,w2,w1,w95,w3,w0,w4],[w61,w1,w8,w3,w0,w4,w7],[w2,w1,w95,w3,w0,w4,w7],[w29,w2,w1,w18,w3,w0,w4],[w2,w1,w301,w18,w3,w0,w4],[w165,w2,w1,w18,w3,w0,w4],[w2,w1,w18,w3,w0,w4,w302],[w164,w2,w1,w18,w3,w0,w4],[w2,w174,w1,w3,w0,w4],[w2,w1,w116,w103,w0,w4,w5],[w15,w2,w33,w103,w0,w4,w5],[w15,w2,w66,w33,w0,w4,w5],[w2,w1,w116,w3,w0,w4,w7],[w2,w1,w175,w3,w0,w4,w7],[w93,w2,w6,w3,w0,w4,w5],[w13,w15,w2,w3,w0,w4],[w12,w93,w2,w3,w0,w4,w5],[w15,w2,w33,w3,w0,w4,w102],[w15,w2,w21,w33,w0,w4,w5],[w34,w15,w2,w33,w0,w4,w5],[w15,w2,w33,w3,w0,w4,w7],[w15,w2,w44,w3,w0,w4,w7],[w93,w2,w1,w3,w0,w4,w7],[w2,w1,w48,w24,w4,w20,w5],[w83,w1,w3,w176,w0,w4,w5],[w2,w177,w1,w178,w3,w0,w5],[w9,w1,w40,w14,w3,w0,w5],[w16,w9,w1,w14,w3,w0,w5],[w91,w2,w1,w3,w0,w4,w5],[w91,w2,w23,w3,w0,w4,w5],[w91,w2,w3,w0,w4,w5],[w63,w2,w23,w3,w0,w4,w7],[w41,w63,w2,w23,w3,w0,w4],[w9,w2,w174,w1,w3,w0,w4],[w63,w2,w32,w1,w3,w0,w4],[w2,w140,w23,w3,w0,w4,w5],[w61,w1,w23,w3,w0,w4,w5],[w2,w6,w1,w23,w0,w4,w37],[w29,w2,w1,w23,w0,w4,w37],[w2,w92,w6,w1,w23,w0,w4],[w88,w9,w2,w1,w0,w4,w5],[w2,w6,w23,w0,w179,w4,w5],[w2,w92,w6,w23,w0,w4],[w88,w9,w2,w23,w0,w4,w5],[w9,w2,w6,w23,w0,w4,w7],[w41,w9,w2,w6,w23,w0,w4],[w31,w2,w92,w1,w23,w0,w4],[w9,w2,w98,w23,w0,w4,w5],[w2,w32,w1,w23,w3,w0,w4],[w36,w2,w1,w3,w0,w68,w5],[w2,w1,w3,w0,w179,w68,w5],[w2,w1,w3,w0,w68,w37],[w31,w9,w2,w1,w0,w68,w5],[w9,w2,w1,w3,w0,w68,w7],[w36,w91,w2,w3,w0,w4,w5],[w43,w36,w2,w3,w0,w4,w7],[w41,w43,w36,w2,w3,w0,w4],[w31,w43,w2,w92,w1,w0,w4],[w9,w2,w1,w173,w3,w0,w4],[w43,w2,w32,w1,w3,w0,w4],[w141,w36,w2,w3,w0,w4,w5],[w9,w36,w2,w6,w0,w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_2 : LevelN true s35_T 6 s35_d_6_2 := levelStep_fast (nl := 168) (nx := s35_x_5) (decHints s35_P 149 [1309168807565692060,4249792053316874351,12381234369243950955,13006922851422928747,7276426576978833814,8893901091915036369,13151037833238866797,16940007086968468916,17397168960410054572,18050954023790236429,3533966071105183594,3959349304198372200,7907031271903393595,4102994283644973248,17847631121407768671,13307885686114691357,13285482541160788401,13216802607647355569,17600313170270090939,8009363519822319488,18090805460434106611,17779009216601402227,5014675970458]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_3 : List (List Nat) := [[w41,w9,w36,w2,w6,w0,w4],[w36,w2,w32,w1,w3,w0,w4],[w2,w140,w1,w3,w0,w4,w37],[w141,w2,w1,w3,w0,w4,w37],[w2,w32,w1,w3,w0,w4,w57],[w2,w1,w180,w3,w0,w4,w37],[w2,w181,w1,w3,w0,w4,w37],[w9,w2,w1,w3,w0,w4,w182],[w72,w2,w32,w1,w3,w0,w4],[w2,w1,w3,w0,w4,w182],[w2,w117,w1,w3,w0,w4,w37],[w118,w2,w1,w3,w0,w4,w37],[w9,w17,w1,w3,w0,w4,w37],[w9,w2,w49,w1,w0,w4,w37],[w9,w1,w14,w0,w4,w20,w5],[w9,w6,w1,w40,w14,w0,w5],[w16,w9,w6,w1,w14,w0,w5],[w9,w6,w1,w14,w0,w4,w7],[w41,w9,w6,w1,w14,w0,w4],[w9,w2,w1,w24,w4,w20,w5],[w22,w9,w2,w1,w4,w20,w5],[w22,w60,w9,w2,w1,w4],[w9,w2,w1,w0,w4,w20,w35],[w9,w2,w32,w6,w1,w0,w4],[w2,w32,w6,w1,w0,w4],[w13,w9,w2,w6,w1,w0,w4],[w13,w9,w2,w1,w0,w4],[w183,w2,w1,w3,w0,w4,w7],[w2,w117,w1,w3,w0,w4,w7],[w9,w2,w1,w33,w0,w4,w7],[w2,w32,w1,w3,w0,w4,w27],[w118,w2,w1,w3,w0,w4,w7],[w83,w2,w1,w3,w0,w4,w7],[w9,w17,w1,w3,w0,w4,w7],[w19,w2,w32,w1,w3,w0,w4],[w9,w2,w49,w1,w0,w4,w7],[w29,w9,w2,w32,w1,w0,w4],[w168,w2,w32,w1,w3,w0,w4],[w2,w32,w1,w303,w3,w0,w4],[w134,w2,w32,w1,w3,w0,w4],[w304,w2,w32,w1,w3,w0,w4],[w2,w32,w1,w3,w0,w4,w305],[w306,w2,w32,w1,w3,w0,w4],[w2,w1,w3,w24,w39,w20,w5],[w2,w1,w3,w24,w4,w104,w5],[w22,w2,w1,w3,w39,w20,w5],[w22,w2,w1,w3,w4,w104,w5],[w22,w60,w2,w1,w3,w4,w39],[w2,w1,w3,w0,w39,w20,w35],[w2,w1,w3,w0,w4,w104,w35],[w73,w6,w1,w0,w4,w39,w5],[w42,w2,w1,w0,w4,w39,w5],[w13,w2,w1,w3,w0,w4,w39],[w73,w1,w3,w0,w184,w39,w5],[w34,w2,w1,w142,w0,w4,w5],[w2,w1,w142,w3,w0,w4,w7],[w185,w2,w1,w3,w0,w4,w7],[w2,w1,w119,w3,w24,w4,w5],[w22,w2,w1,w119,w3,w4,w5],[w2,w1,w119,w3,w0,w4,w35],[w11,w1,w14,w3,w24,w4,w5],[w22,w11,w1,w14,w3,w4,w5],[w11,w1,w14,w3,w0,w20,w5],[w11,w1,w14,w3,w0,w4,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_3 : LevelN true s35_T 6 s35_d_6_3 := levelStep_fast (nl := 168) (nx := s35_x_5) (decHints s35_P 172 [5256580079893823711,5743486710951262999,5697521483578831800,8900516119152168440,17735135376892963707,16121685016206621528,13525593377843173664,12691067864600216054,17838592083529113083,13475328293929990913,3034851721593027759,11664209745308004383,7489521070333098932,17562824822189322895,13329124154218863446,13021512577207216378,17983328223713245973,13433019114800984042,17816218644853685174,7746102967420824093,7907031737951042411,14131089155343781367,5749440806989913165,72556564821179]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_4 : List (List Nat) := [[w60,w11,w1,w14,w3,w0,w4],[w16,w11,w1,w14,w3,w0,w5],[w11,w1,w14,w3,w0,w4,w7],[w41,w11,w1,w14,w3,w0,w4],[w11,w2,w1,w3,w24,w20,w5],[w22,w11,w2,w1,w3,w20,w5],[w22,w60,w11,w2,w1,w3,w4],[w11,w2,w1,w3,w0,w20,w35],[w42,w11,w2,w1,w0,w4,w5],[w13,w11,w2,w1,w3,w0,w4],[w186,w11,w71,w1,w3,w0,w5],[w11,w307,w71,w1,w3,w0,w4],[w46,w1,w14,w3,w0,w4,w5],[w16,w12,w2,w1,w3,w0,w5],[w2,w1,w40,w14,w3,w24,w5],[w16,w2,w1,w14,w3,w24,w5],[w16,w2,w1,w3,w24,w4,w5],[w16,w2,w1,w3,w24,w5],[w22,w2,w1,w40,w14,w3,w5],[w22,w2,w1,w40,w3,w5],[w16,w22,w2,w1,w14,w3,w5],[w16,w22,w2,w1,w3,w4,w5],[w16,w22,w2,w1,w3,w5],[w94,w1,w14,w3,w0,w4,w5],[w2,w1,w40,w14,w3,w0,w35],[w16,w2,w1,w14,w3,w0,w35],[w16,w2,w1,w3,w0,w4,w35],[w16,w2,w1,w3,w0,w35],[w43,w2,w6,w1,w40,w0,w5],[w16,w43,w2,w6,w1,w0,w5],[w60,w2,w1,w40,w14,w3,w0],[w2,w6,w1,w40,w21,w0,w5],[w34,w2,w6,w1,w40,w0,w5],[w2,w6,w1,w40,w3,w0,w7],[w41,w2,w6,w1,w40,w3,w0],[w16,w60,w2,w1,w14,w3,w0],[w16,w2,w6,w1,w45,w0,w5],[w16,w2,w1,w3,w0,w24,w5],[w16,w2,w6,w1,w21,w0,w5],[w16,w34,w2,w6,w1,w0,w5],[w16,w2,w6,w1,w3,w0,w7],[w16,w41,w2,w6,w1,w3,w0],[w13,w2,w1,w14,w3,w0,w4],[w96,w1,w14,w3,w0,w4,w5],[w2,w1,w14,w3,w0,w68,w5],[w16,w43,w2,w1,w3,w0,w5],[w2,w1,w40,w14,w3,w0,w7],[w41,w2,w1,w40,w14,w3,w0],[w16,w143,w1,w14,w3,w0,w5],[w16,w2,w1,w3,w0,w170,w5],[w16,w308,w2,w1,w3,w0,w5],[w16,w2,w1,w14,w3,w0,w7],[w16,w41,w2,w1,w14,w3,w0],[w16,w2,w1,w3,w0,w107,w5],[w16,w2,w1,w3,w0,w7],[w61,w1,w14,w3,w0,w4,w5],[w2,w46,w6,w1,w0,w4,w7],[w41,w2,w46,w6,w1,w0,w4],[w94,w2,w1,w3,w24,w4,w5],[w22,w94,w2,w1,w3,w4,w5],[w94,w2,w1,w3,w0,w4,w35],[w13,w2,w1,w3,w0,w4,w20],[w143,w1,w3,w0,w4,w7],[w2,w1,w3,w0,w4,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_4 : LevelN true s35_T 6 s35_d_6_4 := levelStep_fast (nl := 168) (nx := s35_x_5) (decHints s35_P 154 [3454823718654382436,17817662882099494864,15918568769050147595,1953984303654150623,17357206201770881503,17653281593175833875,14391269655827176550,16110487197880939677,5827409109051180096,10050659926135245590,8871520283833478926,2735551049252688095,17407530143213025135,12330277846188867446,4674556053568092175,8846635284683058964,12817081780400012092,1367037208896636863,18049284647079312817,17829517956903079803,17564565479434084193,1752145835741744768,16073792343570639646,1509075224829499984,1554353]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_5 : List (List Nat) := [[w89,w13,w2,w1,w3,w0,w4],[w310,w42,w2,w1,w0,w4,w5],[w42,w2,w311,w1,w0,w4,w5],[w312,w42,w2,w1,w0,w4,w5],[w42,w313,w2,w1,w0,w4,w5],[w314,w42,w2,w1,w0,w4,w5],[w42,w2,w1,w0,w4,w154,w5],[w153,w42,w2,w1,w0,w4,w5],[w42,w2,w315,w1,w0,w4,w5],[w42,w51,w2,w1,w0,w4,w5],[w86,w42,w2,w1,w0,w4,w5],[w13,w2,w1,w3,w0,w4,w27],[w316,w2,w1,w3,w187,w0,w4],[w2,w6,w1,w100,w3,w0,w4],[w78,w13,w2,w1,w3,w0,w4],[w144,w2,w6,w3,w0,w4,w5],[w317,w13,w2,w6,w1,w0,w4],[w28,w13,w2,w1,w3,w0,w4],[w136,w13,w2,w1,w3,w0,w4],[w13,w2,w318,w1,w3,w0,w4],[w137,w13,w2,w1,w3,w0,w4],[w13,w319,w2,w1,w3,w0,w4],[w320,w13,w2,w1,w3,w0,w4],[w13,w2,w1,w3,w0,w4,w321],[w322,w13,w2,w1,w3,w0,w4],[w13,w2,w323,w1,w3,w0,w4],[w85,w13,w2,w1,w3,w0,w4],[w13,w51,w2,w1,w3,w0,w4],[w86,w13,w2,w1,w3,w0,w4],[w73,w17,w1,w3,w0,w4,w5],[w324,w17,w1,w3,w0,w4,w5],[w96,w71,w1,w3,w0,w4,w5],[w188,w46,w1,w3,w0,w4,w5],[w17,w46,w1,w3,w0,w4,w5],[w17,w325,w1,w3,w0,w4,w5],[w12,w17,w1,w3,w0,w4,w7],[w41,w12,w17,w1,w3,w0,w4],[w12,w2,w120,w3,w0,w4,w5],[w12,w51,w2,w49,w3,w0,w5],[w86,w12,w2,w49,w3,w0,w5],[w326,w62,w2,w1,w3,w0,w5],[w62,w2,w1,w3,w327,w0,w5],[w328,w62,w2,w1,w3,w0,w5],[w62,w2,w329,w1,w3,w0,w5],[w330,w62,w2,w1,w3,w0,w5],[w62,w2,w331,w1,w3,w0,w5],[w62,w2,w1,w21,w3,w0,w5],[w34,w62,w2,w1,w3,w0,w5],[w62,w2,w1,w3,w0,w7],[w41,w62,w2,w1,w3,w0],[w90,w2,w1,w3,w0,w4,w27],[w2,w1,w3,w121,w0,w4,w102],[w2,w1,w3,w121,w0,w4,w7],[w90,w2,w1,w33,w3,w0,w4],[w90,w2,w1,w3,w0,w4],[w17,w1,w44,w3,w0,w4,w7],[w83,w17,w332,w1,w3,w0,w5],[w83,w17,w1,w3,w0,w4,w333],[w83,w17,w1,w3,w0,w4,w7],[w105,w1,w44,w3,w0,w4,w7],[w2,w1,w3,w145,w0,w4,w7],[w51,w2,w1,w44,w3,w0,w7],[w86,w2,w1,w44,w3,w0,w7],[w19,w2,w1,w100,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_5 : LevelN true s35_T 6 s35_d_6_5 := levelStep_fast (nl := 168) (nx := s35_x_5) (decHints s35_P 180 [2158844761310806495,2159689186928359276,3210991896251823516,2275371976639224820,2269745904314349745,4362008345744227185,2159329522705492923,4376259643903261709,10316935245821066427,14110304843130871281,13672871275833064371,13491725359578734462,2161375682079815596,14758823189279793069,16104518026618469299,13096575501746818769,15122992568685560039,11137650229227661583,11144873120630487225,15417993864442221847,16129918657328087519,2238834788642910304,1863323189995232209,6578470036881661849,10064017262071651829,4476009275970445535,139]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_6 : List (List Nat) := [[w144,w2,w1,w3,w0,w4,w7],[w334,w2,w1,w120,w3,w0,w4],[w2,w1,w120,w3,w0,w4,w7],[w51,w2,w49,w1,w3,w0,w7],[w86,w2,w49,w1,w3,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_6 : LevelN true s35_T 6 s35_d_6_6 := levelStep_fast (nl := 168) (nx := s35_x_5) (decHints s35_P 8 [17560909197681736059,24093]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6 : List (List Nat) := ((s35_d_6_0 ++ (s35_d_6_1 ++ s35_d_6_2)) ++ ((s35_d_6_3 ++ s35_d_6_4) ++ (s35_d_6_5 ++ s35_d_6_6)))
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := (LevelN_append (LevelN_append s35_l_6_0 (LevelN_append s35_l_6_1 s35_l_6_2)) (LevelN_append (LevelN_append s35_l_6_3 s35_l_6_4) (LevelN_append s35_l_6_5 s35_l_6_6)))
def s35_x_6 := toC16 s35_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_6 : 389 = s35_d_6.length := by decide +kernel
def s35_d_7_0 : List (List Nat) := [[w15,w1,w8,w3,w0,w4,w38,w5],[w29,w15,w1,w8,w3,w0,w4,w5],[w15,w1,w8,w3,w0,w4,w7],[w17,w1,w8,w3,w0,w4,w5],[w11,w6,w1,w8,w3,w0,w4,w5],[w11,w6,w8,w3,w0,w4,w5],[w31,w11,w1,w8,w3,w0,w4,w5],[w12,w11,w8,w3,w0,w4,w5],[w11,w1,w30,w8,w3,w0,w4,w5],[w59,w11,w1,w8,w3,w0,w4,w5],[w10,w11,w1,w8,w3,w0,w5],[w52,w11,w1,w8,w3,w0,w4],[w11,w1,w8,w3,w0,w4,w7],[w2,w6,w1,w26,w3,w0,w5],[w10,w2,w6,w1,w3,w0,w4,w5],[w10,w2,w6,w1,w3,w0,w5],[w2,w6,w1,w8,w3,w0,w4,w7],[w56,w2,w6,w8,w3,w0,w4,w5],[w56,w2,w6,w3,w0,w4,w5],[w2,w6,w8,w3,w24,w4,w5],[w22,w2,w6,w8,w3,w4,w5],[w2,w6,w8,w3,w0,w4,w20,w5],[w2,w6,w8,w3,w0,w4,w35],[w2,w6,w26,w8,w3,w0,w5],[w10,w2,w6,w8,w3,w0,w4,w5],[w10,w2,w6,w8,w3,w0,w5],[w52,w2,w6,w8,w3,w0,w4],[w29,w2,w6,w8,w3,w0,w4,w5],[w2,w6,w8,w3,w0,w4,w7],[w31,w2,w1,w26,w3,w0,w5],[w10,w31,w2,w1,w3,w0,w4,w5],[w10,w31,w2,w1,w3,w0,w5],[w29,w12,w2,w8,w3,w0,w4,w5],[w12,w2,w8,w3,w0,w4,w7],[w2,w8,w33,w3,w0,w4,w5],[w2,w8,w3,w0,w4,w27,w7],[w2,w1,w8,w44,w3,w0,w4,w5],[w19,w2,w1,w30,w3,w0,w4,w5],[w19,w2,w1,w8,w3,w0,w4,w7],[w2,w8,w44,w3,w0,w4,w5],[w19,w2,w30,w8,w3,w0,w4,w5],[w19,w59,w2,w8,w3,w0,w4,w5],[w52,w19,w2,w8,w3,w0,w4],[w19,w2,w8,w3,w0,w4,w7],[w2,w1,w30,w26,w3,w0,w5],[w10,w2,w1,w30,w3,w0,w4,w5],[w10,w2,w1,w30,w3,w0,w5],[w52,w2,w1,w30,w3,w0,w4],[w2,w1,w30,w8,w3,w0,w4,w7],[w2,w1,w30,w3,w0,w4,w335,w5],[w2,w1,w30,w3,w0,w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_0 : LevelN true s35_T 7 s35_d_7_0 := levelStep_fast (nl := 389) (nx := s35_x_6) (decHints s35_P 1116 [12696285491273473859,12878498948388991458,18355192754620513970,2266138453530840690,12877814337115222782,25966069571866114,11339146165820444447,1567562802935226460,11320998399612117215,4904803020120792975,4971047932519226267,5756723685659769919,7277605638156699077,11212789842770722415,1852598686928934340,18324933977070853185,861583636833443705,98517366958481307,6698248803654328576,3110607864986976607,1005922406450174365,13947953462418221910,16352621999705626901,2274209943521271339,9158455882390559121,3110753660293971856,3445515067373498521,1048210343432034520,18273812724921929725,11497000660275614378,2909436040494160376,12179528467758641587,6907150051939704027,9435748138795149307,13900586516308220942,14543827413439728077,9207032740782940589,7710433811521820660,14606599635775501951,2382254116454424403,11509503547671376114,14960106386647092732,3967094243431014650,17460248432410164639,16438758710519478029,7729073281358050033,17620320644046561092,8133294551152522407,12464273404306781526,1129466795490156767,18425435741331984193,18425556436390784962,6195816320999744695,1147571073743266015,5440302169563321339,8133232940067969012,886258385106177527,16102353221716901700,16072486086712490096,2372746139091913248,14981771865816633051,15842306380118616059,17902335331591577378,5311071200043046685,15785614739131527377,16080932442185334655,17883656623401996145,16071937289918489244,1737811260720947329,932513961499882415,3110769822565936911,18118227278217396972,12752541437576220516,17350716657121063441,8133333929880230664,14213355937018358556,1005199110757617914,14609977425190956023,14606686182670359290,18069162207238623482,18068689162448185373,14681999703368576016,13903219066807713035,3155838725268671371,3405552751519716399,3891975330073087473,434062934382391092,11460677948171984860,14468035638573403585,2462837461529303465,8017112089571227663,3114254471927901362,12333999649280732075,5479768116575580431,6538750750791204779,16072237302002742779,12833799816026836865,17381911145251475632,12326786423093059450,16093628597869392353,13414863274484864640,1778737194828095386,297369576731644330,17388141066161598979,211698925185702897,16571628057429195307,9507543151554560223,17613296796798334025,1307248483682561178,4673407036169497329,1349362393801142044,1308174604050805425,12876093366040927762,16279132963867663010,10349723411346875891,12689361329836842900,9380349320576817933,13905066967353688539,13339087669559011738,15578073293651835823,14623300206016524720,155250393039792175,2170770346099017775,17910720724592266396,3115165059858246173,14028938441208376123,8266276911564374704,1273636739601261099,7735691783493693690,18135991108012847119,9663590164211265432,15201126466359917355,13632303692325762555,6616619906868756687,4254952882262768398,13816903881289567291,3485446351]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_1 : List (List Nat) := [[w59,w2,w1,w26,w3,w0,w5],[w10,w59,w2,w1,w3,w0,w4,w5],[w10,w59,w2,w1,w3,w0,w5],[w2,w1,w3,w0,w68,w5],[w43,w2,w1,w3,w0,w4,w7],[w52,w2,w1,w26,w3,w0],[w2,w1,w26,w8,w3,w0,w7],[w2,w1,w26,w3,w0,w7],[w2,w1,w139,w3,w0,w4,w5],[w2,w1,w3,w0,w4,w189,w7],[w2,w1,w8,w45,w3,w0,w4,w5],[w52,w10,w2,w1,w3,w0,w4],[w10,w2,w1,w8,w3,w0,w4,w7],[w10,w17,w1,w8,w3,w0,w5],[w10,w2,w1,w8,w3,w101,w0,w5],[w10,w2,w1,w8,w45,w3,w0,w5],[w52,w10,w2,w1,w3,w0],[w10,w2,w1,w8,w3,w0,w7],[w2,w1,w45,w3,w0,w4,w5],[w10,w2,w1,w3,w0,w4,w7],[w10,w17,w1,w3,w0,w5],[w10,w2,w1,w3,w101,w0,w5],[w10,w2,w1,w45,w3,w0,w5],[w10,w2,w1,w3,w0,w7],[w52,w29,w2,w1,w8,w3,w0,w4],[w190,w1,w8,w3,w0,w4,w5],[w2,w98,w8,w3,w0,w4,w5],[w2,w1,w191,w8,w3,w0,w4,w5],[w2,w1,w191,w3,w0,w4,w5],[w61,w1,w8,w3,w0,w4,w5],[w2,w1,w95,w8,w3,w0,w4,w5],[w2,w1,w95,w3,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_1 : LevelN true s35_T 7 s35_d_7_1 := levelStep_fast (nl := 389) (nx := s35_x_6) (decHints s35_P 1040 [10884619757786221504,17922281490310347906,1007613057522309824,8133240324718977687,17529684719077102329,10305931505761124520,15859972385984682491,10132010808800969248,2241092905443433612,9293194744527004198,13682531680133190114,7052951915396293105,14605708027742851358,17704974770748058292,2211015329492720499,912838996240669355,4610467740014780895,11072892361724972983,11067793900417195562,2173454841335947746,10439232450077552169,2205279037212434912,11068739335749590954,12327190814078377116,12748581200328129551,12306081648950095770,11072551147547564698,3435021634473990810,12223870828531989169,13905067987852499369,1202755402973388427,13093570167743644433,17417587668341188148,18216864851574573597,13820686961023260941,1272930223897923920,4268026781344174492,12827238752341986801,3128912945710147825,13335608798920518459,12876401638063862034,14834256620635517218,10511997545324941602,11723198596790720785,14465871376653750123,1233424449913459097,13327783725823947744,6641435016841781084,3247868384361431521,1297606374610567855,8205279436108331327,12816995704005329423,11029761197960728053,15424258996566564385,17374149450718038217,10660334926770934118,2706908673465851377,13918671452792287518,14236124017517977368,11029777225398614216,12368004642676263113,14540094274345737356,14540636724362016968,4321426707942263240,797573213022099657,7399162572083105969,1955167196060955830,7384631326473828275,16352872275443052982,2158721355618528017,1246172257843235707,13970627778346988465,11029764954836277704,28710454362286353,15878808957632977382,2157753485437492316,4474449010525433739,7058937161819690175,7358917396324618256,1733781517228608668,1181739663064700518,7406202514562883600,1004685323806739612,1494932390703403478,13769772461181740017,10095128394054016022,1891259226844502465,5186204044443618460,16845936274706010027,14540084606805842112,3169159722651142552,10849416745470533921,3108543570121025,870884678310038797,1449618412538999291,12736573469533356322,869717009179609887,1228128869035324427,9861558664803590962,12815972658944116246,12757295206768918815,17415894758517698560,12816991720809983750,826707348408483759,12973476474309558372,17343749953496932672,13022214952011655197,13238385223588427189,5279716258329523]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_2 : List (List Nat) := [[w29,w2,w1,w8,w3,w0,w4,w7],[w2,w1,w18,w8,w3,w0,w4],[w2,w1,w18,w3,w0,w4],[w63,w2,w1,w3,w0,w4,w7],[w2,w1,w3,w103,w0,w4,w74,w5],[w15,w2,w3,w103,w0,w4,w27,w5],[w2,w66,w1,w3,w0,w4,w74,w5],[w15,w2,w66,w3,w0,w4,w27,w5],[w15,w2,w66,w1,w3,w0,w4,w7],[w2,w66,w1,w3,w0,w4,w336,w5],[w2,w66,w1,w3,w0,w4,w27,w5],[w2,w66,w1,w3,w0,w4,w7],[w12,w15,w2,w3,w0,w4,w74,w5],[w15,w2,w1,w116,w3,w0,w4,w5],[w15,w2,w1,w3,w0,w4,w74,w7],[w2,w1,w3,w25,w0,w4,w74,w5],[w12,w2,w1,w3,w0,w4,w74,w5],[w2,w1,w116,w3,w0,w4,w5],[w2,w1,w3,w0,w4,w74,w7],[w2,w1,w175,w3,w0,w4,w5],[w192,w2,w1,w3,w0,w4,w7],[w29,w15,w2,w6,w3,w0,w4,w5],[w15,w2,w6,w3,w0,w4,w7],[w12,w15,w2,w1,w3,w0,w4,w7],[w12,w15,w193,w2,w3,w0,w4,w5],[w12,w193,w2,w3,w0,w4,w5],[w12,w15,w2,w3,w0,w4,w79,w5],[w29,w12,w15,w2,w3,w0,w4,w5],[w12,w15,w2,w3,w0,w4,w7],[w15,w2,w1,w33,w3,w0,w4,w5],[w15,w2,w1,w3,w0,w4,w27,w7],[w15,w2,w33,w3,w0,w4,w5],[w15,w2,w3,w0,w4,w27,w7],[w15,w2,w44,w3,w0,w4,w5],[w19,w15,w2,w3,w0,w4,w7],[w15,w2,w138,w1,w3,w0,w4,w5],[w2,w138,w1,w3,w0,w4,w5],[w194,w15,w2,w3,w0,w4,w5],[w15,w93,w2,w1,w3,w0,w4,w5],[w93,w2,w1,w3,w0,w4,w5],[w29,w15,w2,w1,w3,w0,w4,w7],[w337,w2,w6,w1,w0,w4,w5],[w2,w6,w1,w48,w24,w4,w5],[w2,w6,w1,w48,w0,w4,w20,w5],[w2,w6,w1,w48,w0,w4,w27,w5],[w2,w1,w33,w48,w0,w4,w5],[w2,w1,w3,w338,w0,w4,w5],[w17,w1,w3,w48,w0,w4,w5],[w2,w1,w3,w176,w0,w4,w5],[w2,w49,w1,w48,w0,w4,w5],[w122,w2,w1,w178,w3,w0,w5],[w122,w2,w177,w1,w3,w0,w5],[w9,w1,w14,w3,w0,w4,w5],[w63,w2,w1,w23,w3,w0,w4,w5],[w63,w2,w23,w3,w0,w4,w5],[w63,w2,w1,w3,w0,w4,w57,w5],[w63,w2,w1,w3,w0,w4,w37],[w63,w9,w2,w1,w0,w4,w38,w5],[w63,w9,w2,w1,w3,w0,w4,w7],[w36,w2,w1,w23,w3,w0,w4,w5],[w2,w1,w23,w3,w0,w4,w57,w5],[w72,w2,w1,w23,w3,w0,w4,w5],[w9,w2,w1,w23,w3,w0,w4,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_2 : LevelN true s35_T 7 s35_d_7_2 := levelStep_fast (nl := 389) (nx := s35_x_6) (decHints s35_P 1126 [3178962629021579199,8341193284822536415,16283531291979918187,16623296946013564701,13010806599922166000,6267516319132006070,7718443109178870796,12370256751737118123,7718528806050067039,15473840102936009071,13362016320520386225,8028676747089270454,7740312395359808409,16116988939975128959,11146926612018225025,17348082101590179755,7744919350475054109,13970003445125160315,15120473715648699799,12814633833993276561,13174353550697807542,15481706068143554789,7893717193008931766,7875790164559031628,17537867986484719662,143019001692692619,13996990740631248672,9663576273501602484,13025183910913575008,2590909262187515826,13026343831343379007,1894708515242882228,5542563296008355745,15331592607917982271,13385225321324813018,11642033717768537089,173395415463373585,13021710032126546100,16407096898629186997,3111455794784860944,12766325112332817073,5862718156693360546,12950401626854349643,4828709951670127379,12927077735455831652,17370836720348804023,16551093238771067618,16254533053190982416,3030344897041927665,4966377412601422047,3121756688294523186,13749143047494128972,13938451682639920818,1246396437571227332,14181766919109733612,5498029057553075700,12346353858949750764,2711412450853104619,16087466034490106690,12877657066599170257,13749139032954425010,17072104374558613434,15331606418936013023,2324450254678674138,1218991647823673026,795936596074364962,15122825666825036305,17414041792088448498,3103295340722235917,13810866581672005931,12732208396524169754,3103468262299812112,3322459237116983822,1934874368590945977,14559572037746221481,801836495011781034,3693148716154343922,13238443824825873588,12763566462377374643,1496992993118527664,797332987540366070,13093292548014871051,17848807349850178741,1211995979946987874,10021049154573290481,18347910439116089621,6129174040836890448,5832336801155862775,1142776677247833371,12744994485110373301,14761660556947182928,1202655833269334491,18212858098624901915,1202762145068407600,801836574386434315,1599863409348397841,12817750844119939894,1103646898278981985,11357441771941682245,1823853507150733501,16073541731168423710,1406114909010335953,5409116816751506988,8877177826496437083,3391404794965605179,1293365488637713951,13794173155126866364,5778966955216142606,8600483268339776829,7416292704702043098,1121665701260955664,1805929153428945497,1980247588842090932,11172053043507878670,1949422150181052171,17523230159021276155,7714087482351038432,5628352872397791003,18045657753905651581,6853084570916249652,15109838234899820982,12325787863186779356,12046103918523805037,2170162547198524411,2159149280860819935,2157725399936342830,14186866068355547710,17752938058932543739,120265506]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_3 : List (List Nat) := [[w2,w1,w23,w3,w0,w4,w37],[w9,w2,w6,w1,w23,w0,w4,w5],[w9,w2,w6,w23,w0,w4,w5],[w31,w9,w2,w1,w23,w0,w4,w5],[w9,w2,w1,w23,w0,w4,w38,w5],[w29,w9,w2,w1,w23,w0,w4,w5],[w9,w2,w1,w23,w3,w0,w4,w7],[w2,w6,w23,w3,w0,w4,w5],[w29,w2,w1,w23,w3,w0,w4,w5],[w2,w1,w23,w3,w0,w4,w7],[w9,w46,w1,w3,w0,w4,w5],[w9,w2,w1,w3,w0,w68,w5],[w43,w36,w2,w1,w3,w0,w4,w5],[w43,w36,w2,w3,w0,w4,w5],[w43,w2,w1,w3,w0,w4,w57,w5],[w43,w2,w1,w3,w0,w4,w37],[w31,w43,w9,w2,w1,w0,w4,w5],[w43,w9,w2,w1,w0,w4,w38,w5],[w43,w9,w2,w1,w3,w0,w4,w7],[w36,w2,w1,w3,w0,w4,w57,w5],[w72,w36,w2,w1,w3,w0,w4,w5],[w9,w36,w2,w1,w3,w0,w4,w37],[w36,w2,w1,w3,w0,w4,w37],[w9,w36,w2,w6,w0,w4,w5],[w9,w36,w2,w1,w0,w4,w38,w5],[w29,w9,w36,w2,w1,w0,w4,w5],[w9,w36,w2,w1,w3,w0,w4,w7],[w12,w36,w2,w3,w0,w4,w5],[w29,w36,w2,w1,w3,w0,w4,w5],[w36,w2,w1,w3,w0,w4,w7],[w9,w2,w1,w3,w0,w4,w57,w37],[w2,w1,w3,w0,w4,w57,w37],[w9,w2,w6,w1,w0,w4,w57,w5],[w31,w9,w2,w1,w0,w4,w57,w5],[w9,w2,w140,w1,w3,w0,w4,w5],[w141,w9,w2,w1,w3,w0,w4,w5],[w9,w2,w1,w3,w0,w4,w57,w7],[w2,w6,w1,w3,w0,w4,w57,w5],[w12,w2,w1,w3,w0,w4,w57,w5],[w2,w1,w3,w0,w4,w57,w7],[w9,w61,w1,w3,w0,w4,w5],[w9,w2,w1,w180,w3,w0,w4,w5],[w9,w2,w181,w1,w3,w0,w4,w5],[w72,w2,w1,w3,w0,w4,w37],[w72,w31,w9,w2,w1,w0,w4,w5],[w72,w9,w2,w1,w3,w0,w4,w7],[w72,w2,w1,w3,w0,w4,w7],[w9,w2,w6,w1,w0,w4,w37],[w9,w2,w1,w3,w0,w4,w27,w37],[w19,w9,w2,w1,w3,w0,w4,w37],[w29,w9,w2,w1,w0,w4,w37],[w9,w6,w1,w14,w0,w4,w5],[w9,w2,w6,w1,w24,w4,w5],[w22,w9,w2,w6,w1,w4,w5],[w9,w2,w6,w1,w0,w4,w20,w5],[w9,w2,w6,w1,w0,w4,w35],[w9,w2,w6,w1,w0,w4,w27,w5],[w9,w2,w6,w1,w0,w4,w7],[w31,w9,w2,w1,w0,w4,w27,w5],[w183,w2,w1,w3,w0,w4,w5],[w9,w2,w117,w1,w3,w0,w4,w5],[w2,w117,w1,w3,w0,w4,w5],[w9,w2,w1,w33,w0,w4,w5],[w9,w2,w1,w3,w0,w4,w27,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_3 : LevelN true s35_T 7 s35_d_7_3 := levelStep_fast (nl := 389) (nx := s35_x_6) (decHints s35_P 1030 [8266123792174854367,2008871197288110875,8264875734034611727,1931443759911501327,2161181549536160673,16275865163405479790,2662112135009410549,17429416412668828450,17416318823386177413,2160850269630086685,16275974910424849374,13549012476948898046,3453042642927411679,16275744199600440563,3682654828023337660,3611353784605848143,17523265295608860466,4823550947351453490,5715830075154102960,16911913440077624048,13022917765828358834,18019364684431013300,3401048054679943940,2457693401994371826,18229475129154027035,2157824216014801947,9291404258141999391,3320263290679006817,2157528725549945115,18141046717546361183,17794248910229938021,17573536887843056925,13447098027179212573,15982460459159764673,1951169003959012829,13889593492164582298,18431229824852869552,17348441968714993437,7857840008927682333,17840431440778837836,8358601682890501917,16086966172673761036,2008872749987192049,3132019462747922203,15987159838801730331,16081012019777575629,17752938059366527424,1088601290695712613,12818118769653113269,8710193124602849,2161370143789270995,18383116569304178559,16087348190475892011,10518472619286707888,16047087789023440139,12746804003643675318,17560589078416897214,17951121609925386033,2300191046978707249,3600944088769073657,8266122993805142553,1805993963954560793,18004773237815424811,1165090053917577638,4891436419810136240,13818310438905971423,16127141716585159472,16112218821708681474,3817486140889698818,145834451338462304,12030569613761829643,5707462266416370511,6578374449053217171,4268164615498718027,1967543036855126785,11609048386635435776,17297993776927607553,1369902737543770528,16121868192877916187,3471695943545394178,14834256623022648817,9138604430136617489,5777546206764908767,1231174707501879133,1492298639373939115,2168204904836774686,8582078052968028239,16275757450293615403,1957783514144420277,8600764737524800299,1232785020093053723,1802248091242857183,12801788784974946075,12695068091901255906,1926338992116986343,12912349802994432681,3310622612202246369,18231379491078151104,6125227541488721965,1980769557948341099,13164504060087246606,1950390630588680689,2184726670960762638,12805933733394717467,15865930536328477617,1998396584864118103,3313526582958809019,1446463697434369809,9014917944145833079,13958557089954208539,13482501290215731638,13550125602814825183,2157992448171649877,2257814081617243086,13119794358404478800,139863647931346418,3312240385995396981,8464322120907618161,13093284718416305115,1217011726951023797,9236304569109150587,5225320368516575409,7515200850856981259,17370872475205467014,2355957796021838125,12731976430939544331,12767125617220194481,11614204072857137649,391158639865]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_4 : List (List Nat) := [[w9,w118,w2,w1,w3,w0,w4,w5],[w118,w2,w1,w3,w0,w4,w5],[w83,w2,w1,w3,w0,w4,w5],[w9,w17,w1,w3,w0,w4,w5],[w19,w9,w2,w1,w3,w0,w4,w7],[w9,w2,w98,w1,w0,w4,w5],[w9,w2,w1,w84,w3,w0,w4,w5],[w9,w2,w49,w1,w3,w0,w4,w5],[w9,w2,w49,w1,w0,w4,w5],[w29,w9,w2,w1,w0,w4,w7],[w9,w2,w32,w1,w3,w0,w4],[w2,w32,w1,w3,w0,w4],[w12,w2,w6,w1,w0,w4,w39,w5],[w2,w6,w1,w3,w24,w4,w39,w5],[w22,w2,w6,w1,w3,w4,w39,w5],[w2,w6,w1,w3,w0,w39,w20,w5],[w2,w6,w1,w3,w0,w4,w104,w5],[w2,w6,w1,w3,w0,w4,w39,w35],[w2,w6,w1,w25,w0,w4,w39,w5],[w2,w6,w1,w3,w0,w4,w39,w7],[w73,w1,w3,w0,w4,w39,w5],[w31,w12,w2,w1,w0,w4,w39,w5],[w12,w2,w1,w3,w0,w4,w195,w5],[w12,w2,w1,w3,w0,w4,w39,w7],[w2,w1,w142,w3,w0,w4,w5],[w2,w1,w196,w3,w0,w4,w7],[w185,w2,w1,w3,w0,w4,w5],[w197,w2,w1,w3,w0,w4,w7],[w198,w2,w1,w3,w0,w4,w7],[w2,w6,w1,w119,w3,w0,w4,w5],[w11,w6,w1,w14,w3,w0,w4,w5],[w11,w1,w14,w3,w0,w4,w5],[w12,w11,w2,w6,w1,w0,w4,w5],[w11,w2,w6,w1,w3,w24,w4,w5],[w22,w11,w2,w6,w1,w3,w4,w5],[w11,w2,w6,w1,w3,w0,w20,w5],[w11,w2,w6,w1,w3,w0,w4,w35],[w11,w2,w6,w1,w25,w0,w4,w5],[w11,w2,w6,w1,w3,w0,w4,w7],[w11,w71,w1,w3,w0,w4,w5],[w31,w12,w11,w2,w1,w0,w4,w5],[w12,w339,w2,w1,w3,w0,w4,w5],[w12,w11,w2,w1,w3,w0,w4,w7],[w12,w2,w1,w14,w3,w0,w4,w5],[w2,w1,w14,w3,w24,w4,w5],[w22,w2,w1,w14,w3,w4,w5],[w2,w1,w14,w3,w0,w4,w20,w5],[w2,w1,w14,w3,w0,w4,w35],[w43,w2,w6,w1,w14,w0,w4,w5],[w2,w6,w1,w40,w14,w3,w0,w5],[w2,w6,w1,w40,w3,w0,w5],[w16,w2,w6,w1,w14,w3,w0,w5],[w16,w2,w6,w1,w3,w0,w4,w5],[w16,w2,w6,w1,w3,w0,w5],[w2,w6,w1,w14,w3,w0,w4,w7],[w2,w1,w14,w3,w0,w4,w27,w5],[w43,w2,w1,w14,w3,w0,w4,w5],[w2,w1,w40,w14,w3,w0,w5],[w2,w1,w14,w3,w0,w4,w104,w5],[w16,w2,w1,w14,w3,w0,w4,w5],[w16,w2,w1,w14,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_4 : LevelN true s35_T 7 s35_d_7_4 := levelStep_fast (nl := 389) (nx := s35_x_6) (decHints s35_P 1094 [12732548071635553782,795750885046029104,5407469862781026856,4268140870815669083,1260301007412203899,12760987482055316191,13266234654705694132,1232714691510514103,1396644946896212401,11366241334223713841,207062092938788253,221540190217363226,16073893724664879057,3166362582279724306,3312839028200794961,12787935828143780610,14420619594499690672,4646732958833249777,12699921253274698486,207090892434174705,3310448306043947803,1346878353871409426,13897920809207407327,8148439041784320424,2158267552106286583,17428859218264448814,10591262560722056895,8617078094360869307,10590051502153758571,13344012944845508139,16098994768526145403,13524845882124974784,16111268586424341243,3311591443284226850,8897867098683991906,16100982168422677435,13524845560539355170,2512776565301678843,16114425588662921104,13897908488724068642,4701672446480529100,16130783295134507743,9676866567961181474,2512905435348869855,13897946667759623948,13352929762589421053,11646861352279947762,17009517667958890778,11472976710693236216,14395146887015491027,1903793320263626231,9476436804305097377,13287453666575692258,16076579063323668919,1346876812511220786,3313148186266243371,1347901980515849555,10086952595135107761,5423604127987993514,4268140870815669083,1599586082919367035,6132392724217663787,13020203782057112287,16940636598233535156,12740929271020360929,12802346917462907560,13065704161485830830,11599224585374612242,8299562475085937167,811845933220770527,13561147388629496543,4920673193591778813,795900849638040678,16070019909029852891,5239712625998213442,3313012449128100575,9452479935121492772,18176461005236683071,4818619664214996013,16128500511136535620,4707438054559576642,4570259916204880607,3140489841461819086,301162426685120348,16099139014261751595,3765913513265854274,4818688601652052419,17144539736392785768,1899540764621339151,13421536014002433953,3310922197201105081,17879151920752485556,13065422268362055433,10055346294703741777,18321452336494027487,2259643580849845293,12953676085836362216,3313575219303436223,5971521683260261811,16123500130440516592,4329071738109162066,3665859925306559949,7617430925326809532,17829996232271874059,8582531885355029293,10831966129063054619,9596598316312964601,881644752663565023,16072546434952525855,16140335759645080146,16070301406818405634,15842816709530351186,18434057568625775327,18301833928137824322,15714516988694695563,16140212279164377503,15361202085544581488,15015810351738278623,15289142255138434504,17393710405233300191,11197273782642269362,16442073994337986571,9596605340962738911,12897665787618328001,13957483341457076188,1070927603316863741,16084093687302931167,15858246865822535490,15857698602901961023,7124490298869007903,17361015248842534389,3310374115821219885,5971583761007054726,16112549954763238911,3313453815615195490,15827388452320632740,15977472813685022476,15829341240959233471,5682253208140627982,11102209503552023552,5971727123912777641,18099836836615056821,3451496732143907629,2160372255850085819,3310457090270682301,17326156964873899958,17398213610019484032,10029]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_5 : List (List Nat) := [[w16,w2,w1,w3,w0,w5],[w29,w2,w1,w14,w3,w0,w4,w5],[w2,w1,w14,w3,w0,w4,w7],[w2,w46,w6,w1,w3,w0,w4,w5],[w2,w6,w1,w3,w0,w4,w79,w5],[w12,w2,w1,w3,w0,w4,w20,w5],[w2,w46,w6,w1,w0,w4,w5],[w12,w2,w6,w1,w0,w4,w7],[w2,w1,w3,w24,w4,w20,w5],[w22,w2,w1,w3,w4,w20,w5],[w22,w89,w2,w1,w3,w4,w5],[w94,w2,w6,w1,w3,w0,w4,w5],[w2,w1,w3,w0,w4,w20,w35],[w2,w6,w1,w3,w0,w4,w20,w7],[w2,w1,w97,w3,w0,w20,w5],[w2,w1,w3,w0,w4,w20,w7],[w143,w1,w3,w0,w4,w5],[w130,w2,w1,w3,w0,w4,w7],[w89,w2,w6,w1,w3,w0,w4,w7],[w73,w2,w6,w1,w0,w4,w5],[w42,w2,w1,w0,w4,w5],[w96,w2,w6,w1,w3,w0,w4,w5],[w340,w2,w1,w3,w0,w4,w5],[w2,w6,w1,w3,w0,w4,w27,w7],[w2,w1,w3,w187,w0,w4,w5],[w78,w2,w6,w1,w3,w0,w4,w7],[w2,w6,w3,w146,w0,w4,w5],[w2,w61,w6,w1,w3,w0,w4,w5],[w2,w6,w84,w3,w0,w4,w5],[w13,w2,w6,w1,w3,w0,w4],[w13,w2,w1,w3,w0,w4],[w73,w2,w1,w3,w0,w4,w184,w5],[w341,w73,w2,w1,w3,w0,w4,w5],[w19,w73,w2,w1,w3,w0,w4,w5],[w342,w2,w1,w3,w0,w4,w5],[w2,w17,w1,w3,w25,w0,w4,w5],[w17,w1,w3,w25,w0,w4,w5],[w2,w1,w3,w343,w0,w4,w5],[w2,w71,w1,w3,w0,w4,w344,w5],[w186,w2,w71,w1,w3,w0,w4,w5],[w2,w71,w1,w3,w0,w4,w27,w5],[w31,w2,w46,w1,w0,w4,w5],[w31,w96,w2,w1,w3,w0,w4,w5],[w2,w46,w1,w3,w0,w4,w79,w5],[w199,w12,w2,w1,w3,w0,w4,w5],[w12,w2,w46,w1,w3,w0,w4,w7],[w63,w2,w46,w1,w3,w0,w4,w5],[w2,w46,w1,w3,w0,w4,w195,w5],[w199,w2,w46,w1,w3,w0,w4,w5],[w19,w2,w46,w1,w3,w0,w4,w5],[w29,w2,w46,w1,w3,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_5 : LevelN true s35_T 7 s35_d_7_5 := levelStep_fast (nl := 389) (nx := s35_x_6) (decHints s35_P 987 [18286338370463354854,9294800104112043053,1594134587691299297,13074757932660481854,13151574199555334249,18123047574519078590,2245979776587003199,13813299543472656312,16090037635360981492,8277353825197206626,935617377561414820,1958144734372101115,14180550121963588363,3198920026962537182,3618797761518843448,3823307753180426786,16505463683918279459,7434870632604970481,12355443827114988971,12388124853621972971,1360047457097439093,3312030576266063345,5901066023299148706,1968321210024719444,7202862582942622709,14755408514620081727,13257696544262702268,3313280292590845124,3313575936879505204,5887627598145864855,5421290775970135108,17383635060516601148,4342625993036678594,1964717264309374413,18226442822745592859,1905831432735453919,2512798782670720383,17784471796499885566,436273519889000237,15986889290116346143,2238839072328252892,16991065392773575617,1932290217985064865,3679922599334510654,14727880373731516876,1570648979238113771,13132248117010609333,1289742936571122611,5040005051324949534,1233530967451524891,17371142314409095903,5557073789186066221,12817608800251261259,13105992982946844899,10020813671545233086,13622824217197066813,2870997836207390003,9021672186219298078,18407020185183944053,16368383360984090669,16089160192677060177,16509670561755821442,9812764363910032881,16653785740004967135,16087064303381216849,11371835130905758050,3711960260773920954,13238387749732857016,2178930968168477619,1006979888463683467,15783950163029738221,1138339996726690594,17848722124772324531,14391176205536475921,17998346445071020268,13668914911430821933,12747634123789753121,3313748564562262145,3693656499030650967,15577373493919019119,13141980566278314813,17830797057792881073,18355462393887713325,16959147445304919597,13252817974524456439,3314282001683166155,4389733646779542455,10583308620311279547,4120215946735988208,13237147719579710951,7578983759094558203,3310584877911872223,1359856738737580937,11037743156879408056,8593676956689642207,16135006287325543198,16985299366602258818,17115863533426860753,17492182988741276374,12961605092082759981,13273102281574896336,12950021784936494516,10446397432770254771,3476231336528643520,16125470451135818763,15295847609995215840,18057640540962936267,16339255988826230676,13020860220812001824,12948895333621216693,9708895777546622167,9350445760526945777,14149762411143906015,11158524603898867185,3802380946534182652,16126019007881785520,14638963150308515474,16081135646129006603,16100638375973402226,14180550907048016450,14305792855709272798,3220123262259899890,114562621793920]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_6 : List (List Nat) := [[w2,w46,w1,w3,w0,w4,w7],[w12,w188,w2,w1,w3,w0,w4,w5],[w12,w2,w1,w3,w0,w4,w79,w7],[w2,w1,w97,w3,w0,w79,w5],[w2,w1,w3,w0,w4,w79,w7],[w200,w2,w1,w3,w0,w4,w7],[w12,w2,w1,w201,w3,w0,w4,w7],[w12,w2,w64,w1,w3,w0,w4,w7],[w12,w2,w17,w1,w3,w0,w4,w5],[w12,w17,w1,w3,w0,w4,w5],[w19,w12,w2,w1,w3,w0,w4,w7],[w147,w12,w2,w3,w0,w4,w5],[w12,w2,w61,w1,w3,w0,w4,w5],[w12,w2,w49,w3,w0,w4,w5],[w202,w2,w1,w3,w0,w4,w7],[w62,w2,w1,w3,w0,w5],[w2,w64,w1,w3,w0,w27,w7],[w96,w2,w1,w3,w0,w4,w7],[w19,w2,w1,w3,w0,w27,w7],[w2,w1,w33,w3,w0,w4,w27,w102],[w2,w1,w33,w3,w0,w4,w27,w7],[w2,w1,w33,w3,w121,w0,w4,w5],[w2,w1,w3,w121,w0,w4,w5],[w2,w1,w33,w3,w0,w4,w102],[w2,w1,w33,w3,w0,w4,w7],[w17,w1,w3,w148,w0,w4,w5],[w17,w1,w44,w3,w0,w4,w5],[w19,w17,w1,w3,w0,w4,w7],[w2,w17,w1,w3,w0,w4,w7],[w17,w1,w3,w345,w0,w4,w5],[w83,w17,w1,w3,w0,w4,w5],[w17,w1,w3,w0,w4,w7],[w105,w1,w3,w148,w0,w4,w5],[w105,w1,w44,w3,w0,w4,w5],[w19,w105,w1,w3,w0,w4,w7],[w19,w2,w1,w44,w3,w0,w4,w7],[w2,w1,w44,w3,w145,w0,w4,w5],[w2,w1,w3,w145,w0,w4,w5],[w2,w1,w44,w3,w0,w4,w7],[w19,w78,w2,w1,w3,w0,w7],[w2,w203,w1,w3,w0,w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_6 : LevelN true s35_T 7 s35_d_7_6 := levelStep_fast (nl := 389) (nx := s35_x_6) (decHints s35_P 1078 [14180550225190366203,15182396042178117326,6583056446747096262,16135336693520734795,14181499646747395698,2203068911558777556,2168218625107473858,5562809438574092800,12329372199974778081,5427212282823004506,17429312181684778161,12770866645349534989,13093297556657713426,2166547234996425909,12158224834048601003,8140454922762522539,156793681613086469,733506345265656924,13644953990633734236,9083184702295770720,17411724696743167068,17482721063229925933,3693727625571857776,3183069169562426156,4766762788241558861,16087881374274699699,10446397523893286050,10446854379413412139,6506394535404981067,10082410913516992933,11072696218625349903,17772012401678391722,16112241162779064877,12221285245432412834,17922282124843298272,11430944659583195693,13373739992878820858,16112096795658169850,13407973764162435296,13021513685285543154,4475084047706665234,12452699110194723513,13453344430787989786,17373445763569152410,805574035100511757,16071969498266853599,1274829953193546162,13020206354581696561,8878390794272421301,17550266832348986171,17417321582898715933,15065016977776384785,13236386143695396316,17919779972450423281,14707897332404267947,12368456658689135327,5842658947328839966,17560343149284552991,13694879998307131153,1161397369683692748,15124853640340463888,18019359944231999963,4629808035949449620,7353210346331563588,12759079472283128224,15066144799709927698,1806255514562142457,15126203478415643151,1166183891423273211,11318092518187659755,1891249872518058511,16092797616187316526,1492012051782221330,17959012890681872683,17429382053740002592,13857845498482127173,18147775711608396805,10734912042396155973,15839459353305368049,482693740889889241,11607290125908893600,16073766521391046417,17407804064815716530,13628157596355627821,2373837996891939825,11379217668331098091,16974376770628866575,1125228917539606425,2376090873971155186,1087920643054342425,289427791839040530,6963962188491857508,2152965999478713094,4901049020684766017,742930573612704868,3311943113135796326,16000710767371424155,11885296744627121649,16960021195872344655,12316797399634352875,17371961759349530393,13884908919075065177,5833585458471350626,6578370421269606448,4286078939348880219,13545331358475189051,11520539842328059691,10785191881633297621,5426012149971336885,1248822788729297739,1501054714047567093,16939429420342252785,2213724455822831097,12361142768896174366,16801684165227507935,5430034156263418706,10064326443153335642,13308683216760969643,178887336]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_7 : List (List Nat) := [[w2,w1,w100,w3,w0,w4],[w2,w1,w3,w146,w0,w4,w7],[w147,w2,w1,w3,w0,w4,w7],[w346,w2,w1,w3,w0,w4],[w2,w1,w347,w3,w0,w4,w5],[w2,w348,w1,w3,w0,w4,w5],[w2,w61,w1,w3,w0,w4,w7],[w2,w49,w1,w84,w3,w0,w4,w5],[w29,w2,w1,w84,w3,w0,w4,w7],[w144,w2,w1,w3,w0,w4,w5],[w2,w1,w84,w3,w0,w4,w7],[w29,w2,w49,w1,w3,w0,w4,w7],[w2,w1,w120,w3,w0,w4,w5],[w2,w49,w1,w3,w0,w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_7 : LevelN true s35_T 7 s35_d_7_7 := levelStep_fast (nl := 389) (nx := s35_x_6) (decHints s35_P 439 [12221250527632726682,18067178224929073817,11068347250616523533,12284596799744619231,11105467478320921241,11066110831315491497,14747788077458697164,6103984657768695061,13371955479622423825,1034573694947891874,10643054102307359723,5596544003379948366,8208278277327591819,16698076088571247390,16985813881949104545,16985532409445818016,1289189183964486048,13020525702673533745,8900908815226287541,13817358263051303739,13093570177696576304,13918290757874640516,11597227472801698068,3107116141354291311,1525335669465201195,11596891720644635477,12839394296634911246,13093570160512512544,17449112865733109380,12876331392180607021,1428468876343898810,12335093233413174225,11914918619907859801,1428725972155429087,13122946036642421425,229755299130772320,9662060392869485387,4268281246644680625,12736988072214978427,1110683915205541554,6170233592650411513,11868320585006101689,1147127025509513813,17946679582708907705,455109185936]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7 : List (List Nat) := (((s35_d_7_0 ++ s35_d_7_1) ++ (s35_d_7_2 ++ s35_d_7_3)) ++ ((s35_d_7_4 ++ s35_d_7_5) ++ (s35_d_7_6 ++ s35_d_7_7)))
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := (LevelN_append (LevelN_append (LevelN_append s35_l_7_0 s35_l_7_1) (LevelN_append s35_l_7_2 s35_l_7_3)) (LevelN_append (LevelN_append s35_l_7_4 s35_l_7_5) (LevelN_append s35_l_7_6 s35_l_7_7)))
def s35_x_7 := toC16 s35_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_7 : 377 = s35_d_7.length := by decide +kernel
def s35_d_8_0 : List (List Nat) := [[w15,w1,w8,w3,w0,w4,w5],[w11,w1,w8,w3,w0,w4,w5],[w2,w6,w1,w8,w3,w0,w4,w5],[w2,w6,w8,w3,w0,w4,w5],[w31,w2,w1,w8,w3,w0,w4,w5],[w12,w2,w8,w3,w0,w4,w5],[w2,w8,w3,w0,w4,w27,w5],[w19,w2,w1,w8,w3,w0,w4,w5],[w19,w2,w8,w3,w0,w4,w5],[w2,w1,w30,w8,w3,w0,w4,w5],[w2,w1,w30,w3,w0,w4,w5],[w59,w2,w1,w8,w3,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_0 : LevelN true s35_T 8 s35_d_8_0 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 913 [12683332844634455563,2332341380651856962,16286672302339982370,17811711180337720065,17487586192366931826,17811458027432136461,3164058149253722344,16153009921074720991,819107781313617988,14068966994513879054,11339211724090524917,6688956750419451996,16166969784992648767,17984545528263759090,16210981572874021828,17580130028312171185,13380390070143283897,3390818149489321024,4744177453608616512,7800991297779466484,2607059385218167007,1955727875829408802,17929485160582099762,4340382026758562404,1099987781019662119,16839491220221397839,2082067444009743356,17649905214937645602,1585002420218430964,2525730120905257204,9162960311781822706,18378960349835696112,1223513179314778761,17226228553932976399,1085643217294856433,2020778062363207167,7728785756238528692,4806585634318713076,2603719335944012322,4550080533104743454,9202527678475989584,18097559454030754338,12829398681471679245,16328682304789685024,13564752790314934803,16122572420998636012,12469684450726305712,12884722117765827597,14479318740342534351,53163723846762690,576564251890551552,9226468311002284064,1005851788798981090,16305267186690219864,6337024143225655713,291359731738476961,4671409293989252895,7794325783218701951,801359397243454132,9042538852000798,2602840956172444708,2457320940011782795,1156019412754435569,17384198026870960128,4614572511866393785,1005032735882883040,9227884982379606712,16571980949807370778,725539001516031583,3004428829156383262,1052480791186705186,801836496596970815,2464047107139607330,3098775614932824079,18096062339616566380,15416434639042171634,13991541511464038047,18410961533169498608,12806462907721244599,1052464906872351152,2525687211440904987,15200487815996644107,16288443632841600434,18112100407595807153,15808117335228160843,15200688552628695480,17352845313221532539,944589456094787597,14969331555722005787,15834390195940867312,2453126718096923404,2493622938046893579,3098775614932824079,2027114759050718316,15672295946772692750,18141167468488569632,16072259640180548316,18157121695024053488]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_1 : List (List Nat) := [[w43,w2,w1,w3,w0,w4,w5],[w2,w1,w26,w8,w3,w0,w5],[w2,w1,w26,w3,w0,w5],[w2,w1,w3,w0,w4,w189,w5],[w10,w2,w1,w8,w3,w0,w4,w5],[w10,w2,w1,w8,w3,w0,w5],[w10,w2,w1,w3,w0,w4,w5],[w10,w2,w1,w3,w0,w5],[w52,w2,w1,w8,w3,w0,w4],[w2,w1,w8,w3,w0,w4,w38,w5],[w29,w2,w1,w8,w3,w0,w4,w5],[w2,w1,w8,w3,w0,w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_1 : LevelN true s35_T 8 s35_d_8_1 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 968 [2716316167724780322,2174534254646833755,2466604475610542728,12807318911714491259,944362956496185836,944362956699405595,16713086584067932155,15186352119299943931,17439061468229287434,17482423031808254613,2504267624367661785,10512209731360008370,1137155056562479279,16116543712148494764,17575471276839800304,3037874490436088420,12398281731528583209,17356777886697761433,5622148328352579085,16126542332115677666,2464198100996981136,2716316134132488754,2306302561883632203,2572254105965562655,1089590783669154738,49733157192249520,13164504525006772224,12222635832377590,382557526463356960,15415839262737827824,144117989095173362,1162402671246835714,1157442831695024129,1746835984784298671,13946540296039789023,3107239788776791577,12821943786459410928,11506170927859634192,13988915063211106862,16093034797885103656,6852729072724877697,6852723466757559797,50068336177842949,7161680429323389704,339559314321269935,16175632120963118594,14030387287974523388,1342079294616276009,434034456111139266,17410922782254567840,432352161324681245,16095867727327398129,7019359800537343617,801371486653710849,17470853841260841759,14003364777853305383,1249174260468467913,14322209185050234764,1006211137885315766,13967569852083170415,2500264619181261270,14029538632388455211,7794442516313273008,3153919604828462891,11466900198300185102,15937626434817173295,17415171409798376658,14323346779169495069,8434119932316816,12817475371740954732,47320717023251200,2388076235809885453,612587099657155341,3684629613371164161,754085144781988657,2285208934072451088,7998686694317239056,7215349430389616643,10374074663149117793,14028730497671827459,445581687066375878,4033429892501724958,9248344922790238976,12065864069882970376,13055701308851290128,17586366321305776818,7722357188432178145,13354002683093789469,16336441196085723026,14265925599835931632,10380516725657874447,2098003217554440107,18139649922509400939,7731274278375219125,67570879728147229,9736212259444181835,5196577482160955307,12618286939550355855,15119625950405572280,68071549513433329,10508787655489814457,7740439687968329579,9]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_2 : List (List Nat) := [[w63,w2,w1,w3,w0,w4,w5],[w15,w2,w1,w3,w103,w0,w4,w5],[w15,w2,w66,w1,w3,w0,w4,w5],[w2,w66,w1,w3,w0,w4,w5],[w15,w2,w1,w3,w0,w4,w74,w5],[w2,w1,w3,w0,w4,w74,w5],[w192,w2,w1,w3,w0,w4,w5],[w15,w2,w6,w3,w0,w4,w5],[w15,w2,w1,w3,w25,w0,w4,w5],[w12,w15,w2,w1,w3,w0,w4,w5],[w12,w15,w2,w3,w0,w4,w5],[w15,w2,w1,w3,w0,w4,w27,w5],[w15,w2,w3,w0,w4,w27,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_2 : LevelN true s35_T 8 s35_d_8_2 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 900 [6576464148658690884,5064373323887391835,4878589422087129158,1989354201188644788,13817535970584862363,13817535970581528513,7891422374786287325,15851278696954519405,13818446853697946733,8593664440188292188,12829484836716823087,801838697239431104,7764755808058654658,13170428221747634027,14043419652504470722,8727400261280013903,2358954621317956292,12829360387706374980,17777603421563243308,16441354076479885505,12970893906239225009,13597530217704632497,13019566889847429964,12804934455682351040,1966749616462046196,14389484785182857464,5747797892172723134,13339086279707410868,13961090378052158148,15114011847977583039,17455861086478922442,14898686029621710010,10511195299911846610,433471467612520263,12685265778119886848,50669897497048064,13915189431933864704,12970763810551611903,3098415222671042,17620602342418022576,9226468681969366267,18428462469199954096,3034852230051188731,5431869608119658038,11644322530596709814,4279464711971430401,3919820586591061942,13140207071873857078,4279464711946259301,16437582166843328438,1877422292924501489,11664500168434295007,4943619911636309745,3761706403924849419,18346332322204269796,17638035773327098880,12943591603779156493,18225219886289321933,13330308334843162587,15847282325956161356,14638101985946116463,17830926610036245701,4911105789594313762,2788504365565784546,2649456570998128928,12844866518603839428,3109386654470381350,4991975555536790562,4477741276202813583,4774451407313183300,11664299906522143474,4918138269185288138,1305954989377195506,4898863211374101036,2158433991942687923,14838440295938573529,14564077982160572356,11592033091391892780,12487369055743952071,12053734494765535,17621261056905252672,2308729502122903665,4774451397796081666,2157860014113431554,2014993785879798506,12628128726016766465,11592066020676382537,16187084951043180555,18131737488466641082,16193270780256037389,2164561954396593937,7337805044388385,556408324]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_3 : List (List Nat) := [[w19,w15,w2,w3,w0,w4,w5],[w15,w2,w1,w3,w0,w4,w38,w5],[w29,w15,w2,w1,w3,w0,w4,w5],[w15,w2,w1,w3,w0,w4,w7],[w2,w6,w1,w48,w0,w4,w5],[w2,w349,w1,w3,w0,w4,w5],[w152,w2,w1,w3,w0,w4,w5],[w2,w1,w3,w48,w0,w4,w27,w5],[w19,w2,w1,w3,w48,w0,w4,w5],[w29,w2,w1,w48,w0,w4,w5],[w2,w1,w3,w350,w0,w5],[w122,w2,w1,w3,w0,w4,w5],[w122,w2,w1,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_3 : LevelN true s35_T 8 s35_d_8_3 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 840 [49680380645652480,16441267793691344900,578118833049699329,1004320172158746628,11592206127296733146,7417888047403507213,3745869046422045089,1446922153629365756,8816673617169560627,13838155044007047335,269954578437377999,1497079002520616976,16075113072262130448,811798118912620465,12754265755311213312,3128994773084534454,13309574180073637423,17340963614753822808,3555681704861794,71529085183389697,17675595856564915755,12974707022434643784,13023318586309391797,11049298808728517012,1097588837141509135,3162077996327321844,13055701480029630251,10573360570306721458,1111029472728103211,864039445764570804,13975812496963318799,17971331402215398393,2237797493221101376,8019947829675341500,17778312432393129879,11211349228308360000,4157753308814744331,2157755416386843109,5475732100893463467,4035752131870937329,15803401296806826574,12978943004750721511,3766305742625479488,12962237627103307038,6175942883383905072,4285095349714191435,8206717766623523767,12829385241635971870,806338624249078316,2645120779821994787,4283969411483837992,14636225877808916407,2171268550662154014,17501021652264038887,17707873015946080304,1373402177575593008,17922276061718066879,16074208563232800881,11608645080875941809,13218822477568497333,795729811202904242,1591566115940667648,13165565382432601651,6985892449292583254,2604313090161926384,297109530652958736,12688005819583697032,228590610083938304,3472803209065733715,3595875820966394848,6774510181622712382,5902000528411230691,6334434063200413470,2748996820758736958,6103840993125282630,13221287795220657499,15997317069514685299,16645410188196467171,280630896720141873,13969990538972104448,2193786411403042659,135970134518930928,2193786411441128709,4085219]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_4 : List (List Nat) := [[w63,w9,w2,w1,w3,w0,w4,w5],[w9,w2,w1,w23,w3,w0,w4,w5],[w2,w1,w23,w3,w0,w4,w5],[w43,w9,w2,w1,w3,w0,w4,w5],[w9,w36,w2,w1,w3,w0,w4,w5],[w36,w2,w1,w3,w0,w4,w5],[w9,w2,w1,w3,w0,w4,w57,w5],[w2,w1,w3,w0,w4,w57,w5],[w72,w9,w2,w1,w3,w0,w4,w5],[w72,w2,w1,w3,w0,w4,w5],[w9,w2,w1,w3,w0,w4,w37],[w9,w2,w6,w1,w3,w0,w4,w5],[w9,w2,w6,w1,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_4 : LevelN true s35_T 8 s35_d_8_4 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 989 [1971483695146736411,10589846968163048220,8582500798453586795,2157709869345583543,16263696385889656684,1984994459720464080,12806480182887783387,1989213467404269265,16121793690103414043,17780738112975337729,14479579192097471517,3388097042637637572,2518320065915122387,16208685818389184991,14396321216719356383,8970085204362997943,3251020252063931163,16082548572615332319,1226504582187922385,14698552554086167216,2531219237002412511,16346926328680559115,2356000681521885215,2461257544809951819,17848393297727006758,2662421567328374578,16209105020381614559,2518307340553474607,134864941720793167,4733760599046025946,12805917073580477211,2157535406578162097,1979175573523640765,1955154994417838891,4543599710568239583,3178394674905723319,15110069132915907355,1953378180683992570,16275757394505556447,14181602746396843506,18217587278118928817,2247851601045544221,5628923260729856499,2159017929204768700,2158103625156943726,800544636731067344,390523787045618443,5544179367710732305,12810456013433805852,12546458885437660657,4662408912367845855,12991548692794444574,5207927295304817477,4738991547314582651,16482644615281646660,18141853424739652089,17640373222977429324,18143066873376591717,3600944415905095569,17518928221696754143,2159968104819515421,18045700437358796781,12105682399736844198,117410120259789279,16082551129670287839,1365117422404497649,3472469930559872497,17428767103098335243,12691108752240873492,6853900153108759296,17794249756386394591,440793454167617332,17532409008062080582,7052883435702968349,725540238334626560,1899222402246948382,13122932961711747551,17300578498497624935,12618507396666461981,8580113846137212928,17014020705947953943,1982975474248310555,2157536070502191197,16076476287427416511,7351565499520519409,7329128319285601830,12949651810033120859,12704619894791355235,15586823026672784849,15111915529727254021,2157683682634767877,2157707418719592943,16076457717325225884,16336493047806033873,15834053473386421168,17419890235581266332,16081082195247742749,8587005424806575873,10573241069409348395,9219395615127157035,206884305335401246,12877892639583233937,12912356397772041138,4661825607060993089,1964725220734514187,8705939605118721619,2157709865068731182,1989354200866949980,2186831122043876579,3653177625396576528,3977156875383020350,13380389869691557175,17424953740516598192,6332588279588859165,12750217328547529205,17302688970193354161,12899118139741765917,11212647960443203769,141075286315952565,17416830292096975583,3312146678662914093,14996793321853155184,8637261798755523415,3312219082957586935,2267521735248819600,0]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_5 : List (List Nat) := [[w31,w9,w2,w1,w0,w4,w5],[w12,w9,w2,w1,w3,w0,w4,w5],[w9,w2,w1,w3,w0,w4,w27,w5],[w19,w9,w2,w1,w3,w0,w4,w5],[w9,w2,w1,w0,w4,w38,w5],[w29,w9,w2,w1,w3,w0,w4,w5],[w29,w9,w2,w1,w0,w4,w5],[w9,w2,w1,w3,w0,w4,w7],[w2,w6,w1,w3,w0,w4,w39,w5],[w2,w1,w3,w25,w0,w4,w39,w5],[w31,w2,w1,w3,w0,w4,w39,w5],[w12,w2,w1,w3,w0,w4,w39,w5],[w2,w1,w3,w0,w4,w39,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_5 : LevelN true s35_T 8 s35_d_8_5 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 950 [11183294614179380275,17455140681074021347,17428856058792775197,868617380271431153,16509758498421415452,5901893084436626369,2355577983632271230,16126012625891101451,3581259664143268561,3654515723159594395,13538347428106869571,3178256136439719217,3583946876697817831,4625466548535106355,9736654350426571810,2387500451606149120,3313189371632430578,17293851229706645760,17871091465406054448,3310457085493289005,3312034048537465824,17393291775924306416,17415808303574745389,12683001724609962285,13050080502219800752,436615479700838070,4753752490443293220,17370434316814802968,16168186545488113421,1446463750298654673,16077320682551898931,8287608478929672417,16154608885131247918,2176666744727281233,217085728467583463,792827838737802014,40283838579476491,8155439899922729739,12912584784885179696,5984406353224736241,1662645783761000478,3834000564086124080,12733928312388660784,792634636890016512,11759832204797932257,2157712125956668023,74315009723594142,18303094117262403584,16165882928806360320,13497797660128212897,17888223081794969089,2161304707232874443,13021402832390184878,10715571337263668052,16077278862988221945,13203211734642258399,17490594328858517363,12877289637033225042,13342851966652722002,10389229807592745874,18375495262103860197,6133049356002607405,13380390098851028567,17421569163173161392,14946269783759244076,17915875807485359797,16068923243945718061,16080947836770213922,12876655410879578402,4774606554867576306,1959557048482663922,1287803191395957843,13240780573691722163,8953769543075936192,16560337121730899214,3663064504201501872,7388752684882457437,12899266308246340312,15407611871984273090,2020747303984809925,13411574956812995356,7337212093732615862,3128994773067380278,6727607024507366940,14255531377592443615,15406883939126828347,12731745926976225733,2277463479253253308,17294533303008147130,14028715873156882989,17495555202692069062,12844905868929490220,3312132917547965233,8584420252149997426,13342919645012865567,3139768399667369650,17776471557919119915,11670835302093369901,1272864625174892395,7753410130181298602,6698742406271072619,17428672282918758943,12011500056569681326,16336164110542269259,12949741914432125347,594870]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_6 : List (List Nat) := [[w2,w1,w196,w3,w0,w4,w5],[w197,w2,w1,w3,w0,w4,w5],[w198,w2,w1,w3,w0,w4,w5],[w11,w2,w6,w1,w3,w0,w4,w5],[w11,w2,w1,w3,w25,w0,w4,w5],[w31,w11,w2,w1,w3,w0,w4,w5],[w12,w11,w2,w1,w3,w0,w4,w5],[w11,w2,w1,w3,w0,w4,w7],[w2,w6,w1,w14,w3,w0,w4,w5],[w2,w1,w14,w3,w0,w4,w5],[w12,w2,w6,w1,w3,w0,w4,w5],[w12,w2,w6,w1,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_6 : LevelN true s35_T 8 s35_d_8_6 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 944 [2199973280843085024,17501619846667338208,6567570016553828909,12829399093877614002,13817289376745536295,9948911073871395000,137388483896351262,9836057165615349771,4950760208641307716,805722912371094619,4611821549144197044,16743892897088047584,1006757586275343939,16076195398202550285,12889314236351257378,1491123052456580112,9476559569939706203,16175702468227217931,13753660873941982859,1882093493657772273,1271115626794654625,16724711102291254922,9354589891335928017,1959940233726531725,4357017803527799749,860801048311208715,11183546386955832219,12943095660929584430,17778160401224016636,3687877048752087853,7801129500037142038,3665696086747379401,1005376799003041493,8947897223781474109,3567652368108306980,14208189374068241283,827637736779470791,16103882902373927804,18361684603022791986,14031077382759869346,17093476224483899078,2084334882409091857,13749683939868881631,9957295411179278041,2036456848357505126,17311659753842098724,17311686351460091139,16055827194900782148,11600949452097138174,2387216983772375567,9001864200096286764,9957295411179402143,5526693783011506278,8139991695068607522,14749886326123576501,11514520262390039541,18028718469518589651,12187548842930626845,16074935974632808217,12779926407980231714,1420520329861718708,3139775930155635385,11723636649942758073,10858942557959926457,11758329147166175967,1272882120536845195,7740459573712743322,13445134645949270923,10478587267414453014,12804548045446952004,2512897748327578041,4950350941600302158,3665924894453790751,16072296878878941005,12841752514125909810,11176601723986000313,6035884675496276787,2512766896962618079,6065772841187683824,1006221223974616205,11188191747794722669,11194855702876316827,13381111390037794670,12911244044498744128,15800671344535044596,13380389010780668100,6593820433618054640,10677469244317612063,3313315478189039496,8899667961702119108,16120555835470134028,15844839901531004848,13814826882636188940,17879286071845507005,16080137495200362781,3310742018767659090,14678126137037083157,17673588601238172708,16657762045437011312,3581297748447721282,3831985100089946907,5919228765823775266,17672936507347250725,16081508336328204085,3690127544590925472,2685399318920447059,3888073180349391442,3888877930852634485,221047]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_7 : List (List Nat) := [[w2,w6,w1,w3,w24,w4,w5],[w22,w2,w6,w1,w3,w4,w5],[w2,w6,w1,w3,w0,w4,w20,w5],[w2,w1,w3,w0,w4,w20,w5],[w130,w2,w1,w3,w0,w4,w5],[w89,w2,w6,w1,w3,w0,w4,w5],[w2,w6,w1,w3,w0,w4,w35],[w2,w6,w1,w25,w0,w4,w5],[w2,w6,w1,w3,w0,w4,w27,w5],[w78,w2,w6,w1,w3,w0,w4,w5],[w2,w6,w1,w97,w3,w0,w4,w5],[w29,w2,w6,w1,w3,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_7 : LevelN true s35_T 8 s35_d_8_7 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 862 [11465679443514487876,3310626792336475207,11516036233648028736,6141990404667682288,16088059314487489605,15946038692670621010,6144417714172443613,1966872039286709829,13497768686786819388,4376158237552827317,16526877909411674894,5489691351677419567,5777540963493695262,2534959447851007023,5971566695165533883,15911758131078579270,6418156939502214076,2214467347722462270,17635885443677629940,11183332873247612973,17601339676179833567,4923892303246140717,15316010187971813324,1244283421612524680,12469889240658096372,6036286061086953695,4342773090817859388,1361932154163182711,3527495080353358006,7236374634854428148,18212910147224232750,3344858267645889584,12891024051998516943,5971510715145935716,7184995572135629084,2192499711705921147,7257224203288840971,16594440154968864182,8891859813692499889,2189145111089202299,1088497003326751201,1289751405516616118,15824275117957262833,12912438209216879501,272313589291564113,4920412312262361307,5971558995524797484,5378504750235748423,13533562883324109885,4921609621374628273,4906093332461990623,1004843363140054644,3665779523466747767,15984607469732388468,4921551329114839997,16680053709082284767,16697991110099647299,2180278485748149177,17430344727225647842,16098976626584283917,1598200907095242034,3617567467382330453,16545720578042897381,13781648677438234231,4783631093951639029,17807027115962679842,10683491451582965873,2603716246830649823,2529876260064124702,17374311642954486355,17593790073545374756,5925701039794837037,986354547451961922,13309335513887257636,10684902869293265992,16203742424330839113,152548866909933040,11230600726866234800,1983909568229520155,13056419664924954395,13055361492820790097,1955871873371242934,12804634395713954527,6036823711828534577,13286427159182816051,9548236498565097905,1964725202006778292,1027628864260742739,14343386142181269275,14938920664029753567,16683614946134072919,3682595511244779954,1363]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_8 : List (List Nat) := [[w2,w6,w1,w3,w0,w4,w7],[w73,w2,w1,w3,w0,w4,w5],[w2,w64,w1,w3,w25,w0,w4,w5],[w19,w2,w1,w3,w25,w0,w4,w5],[w50,w2,w1,w3,w0,w4,w5],[w2,w71,w1,w3,w0,w4,w5],[w2,w1,w3,w0,w4,w129,w5],[w31,w12,w2,w1,w0,w4,w5],[w31,w2,w1,w3,w0,w4,w27,w5],[w31,w78,w2,w1,w3,w0,w4,w5],[w12,w2,w46,w1,w3,w0,w4,w5],[w2,w46,w1,w3,w0,w4,w5],[w12,w2,w1,w3,w0,w4,w79,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_8 : LevelN true s35_T 8 s35_d_8_8 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 840 [4608358854413986795,11958253191339881141,10389226983878735167,17519811052115934293,4391543030657769299,6150603954998037333,5971673247801625419,16690149865634528956,17845001113379779505,6141877712104830509,8530626845780868789,16534936392555648318,8943621883630399095,6581084015119348491,17781950722654033333,13203278362624579117,16518701789109582707,16649381496116201409,2509038522684596017,8639485397349327583,4675528200225477662,17723403902296994626,4765643433875612189,2893758791252329442,16088143168249866886,2629112914366034034,5571641991724331828,17302902486305350228,4773267996160288301,10026172910485652194,821015032957002370,16394824652258960918,3689773398607874901,1306461103839737783,16365643328938463715,13704989275926699601,4738284075869960165,8299556739748281908,3765204729656000999,6581365765552923403,8277443985158161589,8626562489166380132,16518701743353853755,11399146927656460097,16506505452916209637,8169730273440588129,9674548138376028958,12890714998223373926,3689544700172524372,3709685948883645159,17449727974496939506,2171831453369919277,16135005422567170535,2195560755645773090,137217203893051877,17621250681891812063,5279734848691791985,17447448545093284906,14708233170581747501,13852881495841108751,3310781755005488332,17621250681892225078,2029930069182802118,2604523415865078306,5461670349998552946,14640274272425952226,2545341952756425227,2504712974179773295,2457588581396042476,1104564003078452019,8277442589616337143,18168121365304046281,3220674282169987807,13469345996114676510,12731936390400647968,13183360766200115388,16105651498120867675,13463559934614400114,3312321469555654343,2770522994803662597,3346982813478351436,3241550478293516973,16055274203371462652,16135461970738868938,17018032196269949058,17447528278187486508,4477935432779306285,18082535335023264300,2512950601926844895,2477246023302249654,6273324353414967858,17448389573652379407,35616545]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_9 : List (List Nat) := [[w2,w1,w3,w0,w4,w79,w5],[w200,w2,w1,w3,w0,w4,w5],[w12,w2,w1,w201,w3,w0,w4,w5],[w12,w2,w64,w1,w3,w0,w4,w5],[w19,w12,w2,w1,w3,w0,w4,w5],[w12,w2,w1,w97,w3,w0,w4,w5],[w29,w12,w2,w1,w3,w0,w4,w5],[w12,w2,w1,w3,w0,w4,w7],[w202,w2,w1,w3,w0,w4,w5],[w2,w64,w1,w3,w0,w27,w5],[w2,w64,w1,w3,w0,w4,w7],[w96,w2,w1,w3,w0,w4,w5],[w19,w2,w1,w3,w0,w27,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_9 : LevelN true s35_T 8 s35_d_8_9 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 903 [7353021812501979425,6985669259097628854,2477584701752026322,1102573910240932486,17502738771880244438,5417375021681489622,5201078220237792694,13131203156591649041,16288150002993363811,5414930231510330610,2860413737837995554,2008079734615236910,16581710558386041615,13843609031705227537,2932561502460321826,14024932590180903183,2531903573981318322,8139441808509710114,1955115782776182543,2504109273647341339,2932479021825258528,14640158029302367391,17661766723344450596,4765408702400451696,2626194481600209954,9430405875690857183,17661766723511825481,3310183072806360176,9520372883363332839,16104324659853994022,12118608401309771744,9809737306604052959,3582758803079109403,9346719846707724773,2002742954513145464,9430286115474254892,8300667589843163947,7301209327324830510,16076586808049252386,4733883658965990530,2194152303911338719,16515178327753305584,9159891190624426881,16084621400908373491,6277509584566465408,12718974206771116725,6039078965860100090,13093951302391253845,9430300322664500053,8617218832788748980,14265911167619396535,6156688855689703339,3665694763121584629,6156689956022853242,8843524715461488117,3314843039241856318,9837061270387254283,13334977675761765147,10644675157958035588,2163981720083741243,10445126550093246276,17506029076598047208,3312857021428638696,5755704266851330536,2202122637766305920,10055990350503773666,16332754977961336715,3035953540920900001,11140386140574628382,12225754123216788122,10783193826951010970,13428427427893117663,11797630683557706133,8659857729292835131,11065505773418131083,11070385221521854106,692033918447787674,3310439330215931906,12779831118324117936,1709691300748479253,287669627295871291,15050791854018814687,17443182290955984685,16126561220170865933,17411444616923581904,9657518798724471085,2450493090512103048,9008303078179872,16077332285919133954,1007364717973207520,3310446863958794910,505483561]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_10 : List (List Nat) := [[w2,w1,w33,w3,w0,w4,w27,w5],[w2,w1,w33,w3,w0,w4,w5],[w351,w2,w1,w3,w0,w4,w27,w5],[w2,w1,w3,w0,w4,w27,w7],[w19,w17,w1,w3,w0,w4,w5],[w2,w17,w1,w3,w0,w4,w5],[w17,w1,w3,w0,w4,w5],[w19,w105,w1,w3,w0,w4,w5],[w19,w2,w1,w3,w148,w0,w4,w5],[w19,w2,w1,w44,w3,w0,w4,w5],[w2,w1,w44,w3,w0,w4,w5],[w19,w78,w2,w1,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_10 : LevelN true s35_T 8 s35_d_8_10 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 937 [2893599191002517522,8212517017152792098,1410435525081269864,16122339047473484255,17450537126388460512,2387225724920717272,17343685415548167295,16076455486410414381,3310622278291495682,12889695882208408032,1090464305793434161,1324776467215467043,6618308696451715570,10168673977536109339,4268138310089538323,16076579064868059931,13694869288109800416,10165102711374210587,2074069115180518758,2488274051610842831,17899142338585522674,2458422929733251632,17754051525378187809,2075250291588145968,2013487242636914982,12821798655657882079,3111449817976525048,1806386412341294577,13623296293354221049,3312804332609196280,11317315595669543177,1120142254024937721,3311433114933907709,15057165608283099529,12775534536127483801,16102041992938867477,4259578212642820754,6917541122488079289,7679445945571008358,7355476317567061862,7377184128535446550,16430264350039875088,1181644949056191441,1232740409776955422,4256209611808864,1359805615741796356,17294030376834891779,49680402110472369,2390832170782523403,792716090959140017,12788992247608643584,16086984172274072339,4702286589413247106,1881954691112303578,117596264452972705,17427010746213069854,7718901279165114669,17588577396218398966,4640409471765747757,851759913864613423,1181634026670067814,1022068831829229103,17754878641873225222,13143221347237104173,7810004840872896102,1658102156015206,18365925179942764550,16186247252070624781,7358320632878985633,5046896847253745137,6732706579246952934,1157496673260688973,2246843654027625569,11608738496964507828,16075153098986119501,6986884254284407202,1252394754664690150,5072252208688464132,2775377954564339302,9169674285385126312,16071960250365884918,3310621476862686370,5554520613770555681,3321264947194236401,6986282707419795332,3199320264126241604,6482001160647792372,7377770624797317979,4259063667073561282,7040831677705336753,14295200490562071582,15488245711937302290,288503252474421601,7234017283807938560,16347516789141286532,11597014830905495033,2440855865280539289,12]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_11 : List (List Nat) := [[w19,w2,w1,w3,w0,w4,w7],[w2,w203,w1,w3,w0,w4,w5],[w78,w2,w1,w3,w0,w4,w7],[w2,w1,w3,w146,w0,w4,w5],[w147,w2,w1,w3,w0,w4,w5],[w2,w1,w97,w3,w0,w4,w7],[w190,w2,w1,w3,w0,w4,w5],[w2,w98,w1,w3,w0,w4,w5],[w194,w2,w1,w3,w0,w4,w5],[w2,w61,w1,w3,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_11 : LevelN true s35_T 8 s35_d_8_11 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 811 [16125470499300905649,17488219382054068114,5860553462627539282,17921143886809637599,12979182766789450577,5904730326724187316,9795700777740342201,3310511959856323279,1449967701940810049,16048886310667098687,5906670058866605748,2967293370045898635,17663004840927309305,10745397364621844305,1806388888501090577,49629693868112145,3580889600570166016,13309458204903854562,9476568144451844277,2429615289033915304,3035006733007332306,17570997020575865641,11105466123626749709,11666823453089506015,11155690685587954219,6599104456644188761,12950551157197739450,11140386150506118051,11138222774137035418,17503445233406730975,10038127345239235270,11105483715779279983,12682149255350660777,8515728681122414080,2587362730399269346,13311729149986393902,12847409201339183352,8872986833251883813,16112224185031009202,793171135976610466,17596747250434880224,4056412530304922838,8882141056803812072,16081863751864585184,2180842024552647554,12221114099958516557,3593777644765290984,3146224737036410496,8834560146611103130,13415653374317664798,16693043185176536474,5428444329732823377,8751539965933811029,9103839014613197535,12916641632986805479,6175942883381292592,4285094829110636619,2957544552887223,8205591858131108835,12978815458714706718,7706191174605922112,6998124410522448964,13068131882497074966,13221293355511860053,16591794557595106163,12834827816137779009,6404975336490196768,2749487933849711947,2861821456402839586,8171238249662234414,2193923592282170142,7998498499505052131,16142853835564473859,49680613118132509,5410425532102836235,8908313796300245760,17115417975872754609,500022295860010989,18364007615158946319,1881952765134040480,2062022583007]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_12 : List (List Nat) := [[w29,w2,w1,w84,w3,w0,w4,w5],[w2,w1,w84,w3,w0,w4,w5],[w29,w2,w49,w1,w3,w0,w4,w5],[w2,w49,w1,w3,w0,w4,w5],[w29,w2,w1,w3,w0,w4,w7],[w2,w1,w352,w3,w0,w4,w5],[w2,w353,w1,w3,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_12 : LevelN true s35_T 8 s35_d_8_12 := levelStep_fast (nl := 377) (nx := s35_x_7) (decHints s35_P 477 [17729314876048152086,15433569798996626221,7377425059043960419,6393059246243978011,3311902087083361080,16078046528998875419,1004691041829065394,16077326071234810159,2531911662913333602,2892632965222910760,12842898011854480163,16086034156027503575,3390631271769904560,1590106977618604767,17754914533578727782,17755993773271550765,7358336502446057104,12120177856568898438,16100139000407374455,812251979743237298,3310475708440974308,1805686848158359409,7125109186352353503,6576579835772306534,13007581231528494516,3310959894138731335,3427506378005210328,1454493642599141631,3415490972342943535,16075897297882750740,18027330050790396465,18325955105111612913,17690947561963068205,6103883098873613101,4285022579662894427,3339259796230992823,10439085918180954575,17574486593862758680,10729015192614950268,792634311274560741,16365520192358441728,5428494645798116950,8626467535322830261,16509784894108579643,3882114973432815235,13082448806212132894,8896272049198422868,9359955809577694135,16734903324883674942,1]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8 : List (List Nat) := (((s35_d_8_0 ++ (s35_d_8_1 ++ s35_d_8_2)) ++ (s35_d_8_3 ++ (s35_d_8_4 ++ s35_d_8_5))) ++ ((s35_d_8_6 ++ (s35_d_8_7 ++ s35_d_8_8)) ++ ((s35_d_8_9 ++ s35_d_8_10) ++ (s35_d_8_11 ++ s35_d_8_12))))
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := (LevelN_append (LevelN_append (LevelN_append s35_l_8_0 (LevelN_append s35_l_8_1 s35_l_8_2)) (LevelN_append s35_l_8_3 (LevelN_append s35_l_8_4 s35_l_8_5))) (LevelN_append (LevelN_append s35_l_8_6 (LevelN_append s35_l_8_7 s35_l_8_8)) (LevelN_append (LevelN_append s35_l_8_9 s35_l_8_10) (LevelN_append s35_l_8_11 s35_l_8_12))))
def s35_x_8 := toC16 s35_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_8 : 155 = s35_d_8.length := by decide +kernel
def s35_d_9_0 : List (List Nat) := [[w2,w1,w8,w3,w0,w4,w5],[w15,w2,w1,w3,w0,w4,w5],[w2,w1,w3,w48,w0,w4,w5],[w9,w2,w1,w3,w0,w4,w5],[w2,w1,w3,w0,w4,w39,w5],[w11,w2,w1,w3,w0,w4,w5],[w2,w6,w1,w3,w0,w4,w5],[w2,w1,w3,w25,w0,w4,w5],[w31,w2,w1,w3,w0,w4,w5],[w12,w2,w1,w3,w0,w4,w5],[w2,w64,w1,w3,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_0 : LevelN true s35_T 9 s35_d_9_0 := levelStep_fast (nl := 155) (nx := s35_x_8) (decHints s35_P 948 [851726446427586059,3395681085918949294,2315362584967979055,10156227445578265679,17454913333374107435,12851898238926589939,4897470180646866692,10156382452560756047,12952158520143412091,4254135058150067,13317017597122048095,17969113108753358082,804746643714812672,4834597154362277151,5022656300457101811,5377198964753571675,4270289821369895775,851726652495016884,18185328033755562494,9176067481607926855,3117671676616605510,9795542443502926879,4836290069900495775,17586322400969027627,2157298017415466953,12901417892153831491,3330921196857276896,3102241107969202895,16422927871725218679,17884721239232820403,3692777832958780409,12706070390069506939,12901452866684409170,18230236889477004528,5427084659774717759,17871608626225199407,8205425608867569418,8337217751943919625,16192612974087580475,3682532111833500468,17318926150254919551,3132019347038402333,12626670045384160565,8264203374681074484,505865367723475423,828856635773291307,1798536487918145310,9225801913786497567,11036916093224808448,622048494520770347,3112153497352536192,12707755929664760729,2157990757094087428,4253561921616087907,16107265595245527984,9476568152969611905,13284358552447386079,13275349154973933748,16192901416324477111,17550519080408000244,11036948890653526946,12819675528444915499,13365268807766161810,10511132433006665202,16281647297599343346,4143093621006647071,11194176007948693983,3691957302794498191,17565363604091274227,13227599139754957722,17694436844801377460,4268210643951728925,17544752576425345975,4347222152831031581,6036921819645801556,8714659751678488799,6036297204676921587,4360361831138205175,805638004478327927,16103779737573307187,10511174924435441281,5340690699821989437,6572086539406431986,3722492494593340851,8639446922160715699,3678089851576562462,6572356366428025311,8878903005386323123,4737838792989946803,2043211196055155427,6046912506981482975,3596118756211684382,2157420065440767541,3688655624400322506,1102071505044830271,16869912615744906679,8874372881167884735,4552215299020780471,5958037780213554979,4106352191405340431,3694913494340563487,3106909183406238451,17533448445907592946,1104353272923026219,2448750091563372375,828803859768373791,17906840434274590856,13293251677046474869,9777851677061700484,17602915029412460603,12817108884174154525,17922273314874863240,8041773665255286857,2098412255895]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9_1 : List (List Nat) := [[w2,w1,w3,w0,w4,w27,w5],[w19,w2,w1,w3,w0,w4,w5],[w78,w2,w1,w3,w0,w4,w5],[w2,w1,w97,w3,w0,w4,w5],[w2,w1,w3,w0,w4,w38,w5],[w29,w2,w1,w3,w0,w4,w5],[w354,w2,w1,w3,w0,w4,w5],[w2,w1,w3,w0,w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_1 : LevelN true s35_T 9 s35_d_9_1 := levelStep_fast (nl := 155) (nx := s35_x_8) (decHints s35_P 685 [15704166204736556832,608532204858318320,2157517822507397248,3071981803852009643,7533147753452349215,2245662198601779311,13800832946909729015,17381289981581089780,2271617523770172189,17391724135404217527,11753816482452201424,12860897927957018102,873118932455799571,2157424290417211327,2158789275515816764,7404444849106281292,7256459377009565515,13131115211716950127,8643548152352242451,17316885959868995056,1157578069506127937,4752513616923875060,6865874100091811464,9520418250517770567,1758235048196118630,9754541017047889759,17906515012815128198,11249420364591702813,12819579377005855928,8897855277994588295,18082630841902467552,8943571513956812530,10119460320179294888,12217132887961082398,579699776632336863,9231960185596575928,10128467751774749152,9622938216318597368,5443780885724232222,9779622892359353784,3853809731189846968,2198727981793817397,2201470629844729717,1737812090287031792,807042305734758480,2184777366321765875,2158037843437651560,9608586177207723789,3739495347506590899,4267076501951492575,7048660154584871859,15122903887503782367,13545348999036083698,13068150583876868232,8868633557262021428,12627705436820215280,1161357303508650739,4075494263180353280,7518706238517616115,9359474212711395718,13500876294420182839,3675794049694708191,15122862414027239603,3797479197002899000,16175579331516937091,2175766516629249585,2177629172629668325,17969172237168562664,13006922756380204882,17478279873430926516,6136750366990511954,8570601559958008767,16409075850844025311,14696824434316141745,16406868193742807989,1]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9 : List (List Nat) := (s35_d_9_0 ++ s35_d_9_1)
theorem s35_l_9 : LevelN true s35_T 9 s35_d_9 := (LevelN_append s35_l_9_0 s35_l_9_1)
def s35_x_9 := toC16 s35_d_9
theorem s35_n_9 : 19 = s35_d_9.length := rfl
def s35_d_10 : List (List Nat) := [[w2,w1,w3,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_10 : LevelN true s35_T 10 s35_d_10 := levelStep_fast (nl := 19) (nx := s35_x_9) (decHints s35_P 51 [13699681111057964811,3389885656670663152,14119997724047962288,5713760999922990399,5412899475855230197,17599914504924912475,8888781145020201940,21067878267]) s35_cfg s35_l_9 s35_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 11 := lowSearch s35_B s35_l_10 (by decide +kernel)

def T_raw : Nat := 6072046566305185280
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s35_T) (V := 13) (p0 := 10) (p1 := 14) (p2 := 30) (p3 := 31) (by decide +kernel) (by decide +kernel) s35_B (by change LowN true s35_R s35_T 11; exact s35_L) h hlt

end PEqualNP.Outside.V_meta_130275__k13

theorem PEqualNP.Outside.V_meta_130275__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6072046566305185280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6072046566305185280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130275__k13.upper, PEqualNP.Outside.V_meta_130275__k13.lower⟩
