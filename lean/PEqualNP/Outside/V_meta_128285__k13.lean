import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128285__k13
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 18446462603027742720
def w2 : Nat := 18446744069414584320
def w3 : Nat := 17361641481138401520
def w4 : Nat := 9838263505978427528
def w5 : Nat := 18374966859414961920
def w6 : Nat := 18442521884633399280
def w7 : Nat := 12297829382473034410
def w8 : Nat := 18446744073456906480
def w9 : Nat := 150117696964744
def w10 : Nat := 18446744071705233544
def w11 : Nat := 17940362863843014904
def w12 : Nat := 8608480565726806016
def w13 : Nat := 3472328296227680304
def w14 : Nat := 4222189075169280
def w15 : Nat := 9838113388281462784
def w16 : Nat := 3435973836
def w17 : Nat := 18229723555195321596
def w18 : Nat := 13889313184910721216
def w19 : Nat := 12297641735351828480
def w20 : Nat := 4919131752989213764
def w21 : Nat := 18446744073708568560
def w22 : Nat := 71777214286790792
def w23 : Nat := 18446744070223048752
def w24 : Nat := 18446744072648442048
def w25 : Nat := 18446744073591650552
def w26 : Nat := 18446744072849771712
def w27 : Nat := 4177066232
def w28 : Nat := 1085102592318504960
def w29 : Nat := 225176545447116
def w30 : Nat := 4919281870686178508
def w31 : Nat := 4222189075693576
def w32 : Nat := 18446727516610621680
def w33 : Nat := 18085032171453214960
def w34 : Nat := 8608480567613223024
def w35 : Nat := 18444773718807347192
def w36 : Nat := 1085102592453249032
def w37 : Nat := 14754017507706719424
def w38 : Nat := 14757395258765525184
def w39 : Nat := 3689292520605548544
def w40 : Nat := 3472478413924645048
def w41 : Nat := 281470681808880
def w42 : Nat := 281470681778312
def w43 : Nat := 71777214294130936
def w44 : Nat := 17868022690887037168
def w45 : Nat := 4244438268
def w46 : Nat := 18446687779573189836
def w47 : Nat := 3377751260921868
def w48 : Nat := 2814792717434890
def w49 : Nat := 18446593956012556288
def w50 : Nat := 17365863670214095096
def w51 : Nat := 18446462601023455232
def w52 : Nat := 3689345503322124336
def w53 : Nat := 17940362859665948672
def w54 : Nat := 187647121205930
def w55 : Nat := 18446744069414619272
def w56 : Nat := 18446593951717654528
def w57 : Nat := 506381209748635648
def w58 : Nat := 18446744072850558156
def w59 : Nat := 18442520853841248000
def w60 : Nat := 17365863670213570800
def w61 : Nat := 17361641481340517628
def w62 : Nat := 17216923606038006988
def w63 : Nat := 9840233860880173192
def w64 : Nat := 13310591802206107832
def w65 : Nat := 14757245141270676548
def w66 : Nat := 17940362863708270832
def w67 : Nat := 71777214277877760
def w68 : Nat := 9838263503687778304
def w69 : Nat := 2290649224
def w70 : Nat := 14754017507707505868
def w71 : Nat := 10344644715727063176
def w72 : Nat := 17216961135462248174
def w73 : Nat := 278159262022908
def w74 : Nat := 18446674533894045888
def w75 : Nat := 8608480566535270448
def w76 : Nat := 40251535858860168
def w77 : Nat := 18446744073692839680
def w78 : Nat := 1085102592570167040
def w79 : Nat := 14757395255531667456
def w80 : Nat := 67555025218437360
def w81 : Nat := 264913582878960
def w82 : Nat := 14974415777480888256
def w83 : Nat := 225177690754252
def w84 : Nat := 273744035641592
def w85 : Nat := 8608630683423770760
def w86 : Nat := 18444773718806822896
def w87 : Nat := 2251834173947912
def w88 : Nat := 14757395258966854848
def w89 : Nat := 4042322160
def w90 : Nat := 868082074056920076
def w91 : Nat := 18429010879589711808
def w92 : Nat := 4629771061636907072
def w93 : Nat := 3617006434290642992
def w94 : Nat := 17940362860474413104
def w95 : Nat := 3530594505473929400
def w96 : Nat := 9838113390285750272
def w97 : Nat := 18445899635894321148
def w98 : Nat := 18446593954008268800
def w99 : Nat := 18444773718791094016
def w100 : Nat := 18442521884634185724
def w101 : Nat := 723401728380766730
def w102 : Nat := 18229445395933298688
def w103 : Nat := 18446742978492890880
def w104 : Nat := 17361376567555522560
def w105 : Nat := 14757448241684217084
def w106 : Nat := 13310441684509143088
def w107 : Nat := 3472556784192895160
def w108 : Nat := 18442521882629539968
def w109 : Nat := 18442521884515956976
def w110 : Nat := 71777214293606640
def w111 : Nat := 13889313185112837324
def w112 : Nat := 18085043209519168250
def w113 : Nat := 17578658688232845552
def w114 : Nat := 12153149036796881064
def w115 : Nat := 18446744009285042160
def w116 : Nat := 17361640450346250240
def w117 : Nat := 18445336634401161200
def w118 : Nat := 14468034567615334600
def w119 : Nat := 18446744072900104128
def w120 : Nat := 3476550485302849584
def w121 : Nat := 3692726565951516720
def w122 : Nat := 8608480568017455240
def w123 : Nat := 8608480569162779852
def w124 : Nat := 17940089119807373312
def w125 : Nat := 14771750701823216844
def w126 : Nat := 9838263505843683456
def w127 : Nat := 18229723554993205488
def w128 : Nat := 18422818335611355050
def w129 : Nat := 18446537661876225092
def w130 : Nat := 6076574518398440532
def w131 : Nat := 1085086035472220160
def w132 : Nat := 71776995251257548
def w133 : Nat := 4222124651642880
def w134 : Nat := 18229710309516177648
def w135 : Nat := 17361654726817545468
def w136 : Nat := 14757170082422194176
def w137 : Nat := 4539697694678990592
def w138 : Nat := 18374401693258284284
def w139 : Nat := 12297679264776069666
def w140 : Nat := 18446744073658236144
def w141 : Nat := 71777214277877896
def w142 : Nat := 281440617037816
def w143 : Nat := 18444773714512838656
def w144 : Nat := 281470681795776
def w145 : Nat := 69806859392385272
def w146 : Nat := 18446744073705422784
def w147 : Nat := 71777214290460864
def w148 : Nat := 281470681743360
def w149 : Nat := 18374966857418442752
def w150 : Nat := 18442521880339415040
def w151 : Nat := 11574427654092267680
def w152 : Nat := 5787213827046133840
def w153 : Nat := 18420003542893920160
def w154 : Nat := 1080880403494997760
def w155 : Nat := 18446740762289765628
def w156 : Nat := 17361377598347673840
def w157 : Nat := 280375465148160
def w158 : Nat := 14468025737162571968
def w159 : Nat := 18443647853259980800
def w160 : Nat := 66991920646062284
def w161 : Nat := 8608630685310187768
def w162 : Nat := 4222189075169288
def w163 : Nat := 18446515584548483120
def w164 : Nat := 14757170082422211652
def w165 : Nat := 281470681807096
def w166 : Nat := 18413248040363163392
def w167 : Nat := 14757170082422194188
def w168 : Nat := 18445899635893534704
def w169 : Nat := 202116108
def w170 : Nat := 4222193117491440
def w171 : Nat := 4293984240
def w172 : Nat := 3688504376926679856
def w173 : Nat := 18432388630850633676
def w174 : Nat := 18388477864458649392
def w175 : Nat := 13527405908887011328
def w176 : Nat := 14758239683897969868
def w177 : Nat := 13527611216913742522
def w178 : Nat := 6148895926524396612
def w179 : Nat := 9259542123273814144
def w180 : Nat := 71495726432911612
def w181 : Nat := 289369521805069324
def w182 : Nat := 18229670572478745804
def w183 : Nat := 4051049678932293688
def w184 : Nat := 8608630685427630064
def w185 : Nat := 18446744073456908536
def w186 : Nat := 18446744070223083704
def w187 : Nat := 18446744072513697976
def w188 : Nat := 808499384
def w189 : Nat := 18446593956011603824
def w190 : Nat := 18446593955759943792
def w191 : Nat := 1970354901745664
def w192 : Nat := 18444492235241160704
def w193 : Nat := 8608480567730665328
def w194 : Nat := 13907046379026432192
def w195 : Nat := 14970193588405718976
def w196 : Nat := 17868022690078572736
def w197 : Nat := 18413248040372076424
def w198 : Nat := 8608480566804758592
def w199 : Nat := 18446612720724707464
def w200 : Nat := 18446593956012585072
def w201 : Nat := 4042325244
def w202 : Nat := 3692726565143052288
def w203 : Nat := 18445336677350834170
def w204 : Nat := 17348130476094714048
def w205 : Nat := 47851476196393130
def w206 : Nat := 8608424273594762308
def w207 : Nat := 71777201409687804
def w208 : Nat := 4222176191250444
def w209 : Nat := 17365863657329651964
def w210 : Nat := 17651002172490708212
def w211 : Nat := 18445899584354713584
def w212 : Nat := 18446463633819894000
def w213 : Nat := 3940701214474252
def w214 : Nat := 18084767257870336000
def w215 : Nat := 1012760212119882764
def w216 : Nat := 17651011002943470844
def w217 : Nat := 2814749767761920
def w218 : Nat := 14757958217511128270
def w219 : Nat := 18444773717948026048
def w220 : Nat := 943208504
def w221 : Nat := 3474580130401628216
def w222 : Nat := 4042324216
def w223 : Nat := 1085102592318507016
def w224 : Nat := 18446593952526118960
def w225 : Nat := 18442521918993137656
def w226 : Nat := 3099113656
def w227 : Nat := 3476550485303373880
def w228 : Nat := 4557430888680929336
def w229 : Nat := 4042846456
def w230 : Nat := 18446593956012568624
def w231 : Nat := 18444492238676348096
def w232 : Nat := 17940362862899806400
def w233 : Nat := 18446462602909843456
def w234 : Nat := 13310591799915458608
def w235 : Nat := 18446744073709092856
def w236 : Nat := 17365863668327678088
def w237 : Nat := 33496033329676288
def w238 : Nat := 18444492239535144944
def w239 : Nat := 281470681755696
def w240 : Nat := 4294508536
def w241 : Nat := 18446744069415108616
def w242 : Nat := 157844343130248
def w243 : Nat := 4222193369153520
def w244 : Nat := 17361650311591164152
def w245 : Nat := 17361641481273145592
def w246 : Nat := 134744072
def w247 : Nat := 18446744072244209832
def w248 : Nat := 18374966859430690800
def w249 : Nat := 9838263506551089834
def w250 : Nat := 16927600444109941482
def w251 : Nat := 3038287259199220266
def w252 : Nat := 17213020425657839328
def w253 : Nat := 66992066674950382
def w254 : Nat := 70369817935872250
def w255 : Nat := 57421771435671756
def w256 : Nat := 17510262536618963712
def w257 : Nat := 18226345803934399728
def w258 : Nat := 18446731931837002996
def w259 : Nat := 269328809260276
def w260 : Nat := 18157371240484696304
def w261 : Nat := 13527600178847789232
def w262 : Nat := 58266196366000332
def w263 : Nat := 71776411135705156
def w264 : Nat := 1085099281151364108
def w265 : Nat := 14974412466062085324
def w266 : Nat := 13527593556008217258
def w267 : Nat := 14757382013288497344
def w268 : Nat := 4553208493564247808
def w269 : Nat := 13889382454143287232
def w270 : Nat := 6147506951280416000
def w271 : Nat := 14468078719879147760
def w272 : Nat := 70369774986199280
def w273 : Nat := 6076759957906455804
def w274 : Nat := 14755143424793693380
def w275 : Nat := 217017207094444032
def w276 : Nat := 9982943851654580874
def w277 : Nat := 18446593955152806976
def w278 : Nat := 18446593955894685808
def w279 : Nat := 8608480567727519552
def w280 : Nat := 10344494598030098432
def w281 : Nat := 8608480566871868480
def w282 : Nat := 506381213925701880
def w283 : Nat := 71777214293606648
def w284 : Nat := 17365863670213570808
def w285 : Nat := 3472478413116145664
def w286 : Nat := 14974265656298438656
def w287 : Nat := 9838263504496242736
def w288 : Nat := 228487965233088
def w289 : Nat := 4919281870618807500
def w290 : Nat := 4629925594627624140
def w291 : Nat := 18444773715371635504
def w292 : Nat := 14757395258900269256
def w293 : Nat := 18446735243004145904
def w294 : Nat := 33496033343045836
def w295 : Nat := 18446518895159803904
def w296 : Nat := 17361641479386728584
def w297 : Nat := 3472328298518329528
def w298 : Nat := 18442521884633923576
def w299 : Nat := 9838263507123752140
def w300 : Nat := 18408462892744638208
def w301 : Nat := 9838263507730100464
def w302 : Nat := 18446744072783186120
def w303 : Nat := 71777214290985160
def w304 : Nat := 14758239696781888704
def w305 : Nat := 9838113388399362048
def w306 : Nat := 10344486871383932928
def w307 : Nat := 18446518897163121456
def w308 : Nat := 71777214278402056
def w309 : Nat := 18446744069549328392
def w310 : Nat := 18446593955153593412
def w311 : Nat := 18379189048490131200
def w312 : Nat := 18446744073709486080
def w313 : Nat := 67555025219223804
def w314 : Nat := 18446462603026759680
def w315 : Nat := 6293595035447328768
def w316 : Nat := 71777214288887976
def w317 : Nat := 12297829379609722880
def w318 : Nat := 12297641735351828490
def w319 : Nat := 3689348817318890700
def w320 : Nat := 12297829381900372104
def w321 : Nat := 18442521884617670400
def w322 : Nat := 1085102596360827120
def w323 : Nat := 4557430887737720832
def w324 : Nat := 3689348813882916864
def w325 : Nat := 17361641477096079360
def w326 : Nat := 12731870419501494448
def w327 : Nat := 5497853135693827148
def w328 : Nat := 13455272147882261178
def w329 : Nat := 1229501458975559952
def w330 : Nat := 3689067335470166834
def w331 : Nat := 13527330841448594362
def w332 : Nat := 18374403900871474942
def w333 : Nat := 6147507294877799760
def w334 : Nat := 13524516048731159472
def w335 : Nat := 16204198715729174752
def w336 : Nat := 15914838024376868060
def w337 : Nat := 2459565876494606882
def w338 : Nat := 17316604797659443280
def w339 : Nat := 13511005043687472
def w340 : Nat := 45036683478958240
def w341 : Nat := 14770906264011328764
def w342 : Nat := 14699973487531969536
def w343 : Nat := 3674993371882992384
def w344 : Nat := 13527609009300551864
def w345 : Nat := 8608477256311338100
def w346 : Nat := 71777167049949428
def w347 : Nat := 4222141831512068
def w348 : Nat := 17365863622969913588
def w349 : Nat := 13527612273475697584
def w350 : Nat := 22236815223095364
def w351 : Nat := 9838265713591618186
def w352 : Nat := 1085090450698601476
def w353 : Nat := 18443647801720373236
def w354 : Nat := 5714861512335508548
def w355 : Nat := 71776170617536524
def w356 : Nat := 6148633211964773716
def w357 : Nat := 6148914669761680720
def w358 : Nat := 3689348801857008432
def w359 : Nat := 18446475848706886668
def w360 : Nat := 18432387754677305088
def w361 : Nat := 13812750067082247936
def w362 : Nat := 9187201404974890752
def w363 : Nat := 13816972191733890816
def w364 : Nat := 18442309747608665856
def w365 : Nat := 18379119714834038784
def w366 : Nat := 281200098869184
def w367 : Nat := 18446531872260308736
def w368 : Nat := 4557430618215890688
def w369 : Nat := 18446726485818470400
def w370 : Nat := 1030792151280
def w371 : Nat := 1081144286285725440
def w372 : Nat := 6148914326164296960
def w373 : Nat := 17294086455919964160
def w374 : Nat := 18374686483949813760
def w375 : Nat := 71776119077928960
def w376 : Nat := 67256009595220220
def w377 : Nat := 12297906648934707440
def w378 : Nat := 17216976588754582780
def w379 : Nat := 4919334853402754300
def w380 : Nat := 3906375956095712316
def w381 : Nat := 18445055228143861760
def w382 : Nat := 17365582182352875772
def w383 : Nat := 18446463479201071308
def w384 : Nat := 70932776479359228
def w385 : Nat := 18431262679403921344
def w386 : Nat := 48976697498664972
def w387 : Nat := 12587011257156897804
def w388 : Nat := 18443366309563727856
def w389 : Nat := 723390690314813440
def w390 : Nat := 17723071912712929280
def w391 : Nat := 4557361348983324672
def w392 : Nat := 12297791853048793224
def w393 : Nat := 723578337436019370
def w394 : Nat := 868294004923223244
def w395 : Nat := 12297818344407081120
def w396 : Nat := 12297652773417781770
def w397 : Nat := 18374967890207113200
def w398 : Nat := 18446593954816733232
def w399 : Nat := 8608630684232235192
def w400 : Nat := 14974265659783923520
def w401 : Nat := 18446593955203139392
def w402 : Nat := 18446593955961271408
def w403 : Nat := 8608480566922200896
def w404 : Nat := 18444773718803677120
def w405 : Nat := 3692726565952041016
def w406 : Nat := 3530594505465016504
def w407 : Nat := 18446593956008458048
def w408 : Nat := 18388478448571055872
def w409 : Nat := 71777214281023672
def w410 : Nat := 817377464
def w411 : Nat := 18446744072850033860
def w412 : Nat := 4933637313541754060
def w413 : Nat := 9838113389477298176
def w414 : Nat := 18444492238726680512
def w415 : Nat := 14972163943307464640
def w416 : Nat := 18444773715321303088
def w417 : Nat := 18444492236049625136
def w418 : Nat := 17868022690954147056
def w419 : Nat := 8608480567680332912
def w420 : Nat := 14757245141270675520
def w421 : Nat := 506531327445600392
def w422 : Nat := 18446744070357792824
def w423 : Nat := 14395694394659356864
def w424 : Nat := 18444773718794239792
def w425 : Nat := 504410858319826688
def w426 : Nat := 17942333218744760568
def w427 : Nat := 506654953784277240
def w428 : Nat := 18442521918977408768
def w429 : Nat := 4222738830983304
def w430 : Nat := 33496033338589320
def w431 : Nat := 18426759045406850864
def w432 : Nat := 4919131755279862988
def w433 : Nat := 18429010878666950848
def w434 : Nat := 1085102592570691336
def w435 : Nat := 14754017507706981572
def w436 : Nat := 3689573990428346504
def w437 : Nat := 13892690936171380936
def w438 : Nat := 17365863666171248640
def w439 : Nat := 13904794544853008576
def w440 : Nat := 17363611836040147184
def w441 : Nat := 18413248040378892272
def w442 : Nat := 8608480567723325184
def w443 : Nat := 9871759539308103816
def w444 : Nat := 33496033333870656
def w445 : Nat := 18408462892748832576
def w446 : Nat := 9871759539312298184
def w447 : Nat := 3472556784192860208
def w448 : Nat := 1080880403495784204
def w449 : Nat := 3690756211100627768
def w450 : Nat := 18446744073457430776
def w451 : Nat := 18444492239283482864
def w452 : Nat := 18446744072850296008
def w453 : Nat := 4919131753123957836
def w454 : Nat := 14757395258832897220
def w455 : Nat := 14757170082422246604
def w456 : Nat := 14757395258967638208
def w457 : Nat := 8608480567747967096
def w458 : Nat := 18374966859297519616
def w459 : Nat := 18374966859431215096
def w460 : Nat := 16253176
def w461 : Nat := 17361650307548839936
def w462 : Nat := 1085093761865744384
def w463 : Nat := 1085243879562709128
def w464 : Nat := 18446744073701752712
def w465 : Nat := 1080880403377555456
def w466 : Nat := 18379189048490655496
def w467 : Nat := 69525380120183024
def w468 : Nat := 8608630683423788236
def w469 : Nat := 18444492278190309376
def w470 : Nat := 18446744073709547760
def w471 : Nat := 281470681805040
def w472 : Nat := 18413248040371552128
def w473 : Nat := 18408462892751978352
def w474 : Nat := 33496033337016432
def w475 : Nat := 10304393179868203008
def w476 : Nat := 18415218395273822088
def w477 : Nat := 12297829379643408898
def w478 : Nat := 18446462603027807484
def w479 : Nat := 18229723555194535152
def w480 : Nat := 18226345803935186172
def w481 : Nat := 2863311530
def w482 : Nat := 12297829382304604320
def w483 : Nat := 168430090
def w484 : Nat := 225176545447104
def w485 : Nat := 12297829380182385186
def w486 : Nat := 17582039750862237936
def w487 : Nat := 2459565876629350954
def w488 : Nat := 12297829382338290338
def w489 : Nat := 187647121205920
def w490 : Nat := 17868022686844715008
def w491 : Nat := 9259542123408558216
def w492 : Nat := 17733194115710976
def w493 : Nat := 185439508015272
def w494 : Nat := 17361654722775220224
def w495 : Nat := 71777214277877964
def w496 : Nat := 3377751260135424
def w497 : Nat := 187647121197192
def w498 : Nat := 786444
def w499 : Nat := 150117696973482
def w500 : Nat := 578721382704613384
def w501 : Nat := 18229723550950883328
def w502 : Nat := 868082073854803968
def w503 : Nat := 18446515585744318512
def w504 : Nat := 14974415773995368448
def w505 : Nat := 18446744069414636748
def w506 : Nat := 18446518892869189632
def w507 : Nat := 71777214291247308
def w508 : Nat := 281470681795788
def w509 : Nat := 18446518897164091392

def s0_T : Nat := 7668058320836127338
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,8,32,64]
def s0_QM : List Nat := [1,4,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w7,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w7,w18,w0],[w7,w18],[w90,w7,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w7,w326],[w250,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w7,w72,w3],[w20,w7,w3],[w7,w18,w3],[w13,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 434041037028460038
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8,16,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w112,w17],[w101,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w7,w3,w17],[w101,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12306]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1591483802437686806
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[1,0],[],[1],[0,1],[0,1,0],[0]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,16]
def s3_QM : List Nat := [1,8,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[5,0,3,1,4,8,11,6,7,14,9,10,17,2]]
def s3_d_1 : List (List Nat) := [[w250,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w7,w0,w11],[w251,w0,w3],[w4,w72,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 2 [17]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w4,w7,w0,w3],[w7,w0,w72,w3],[w101,w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 4 [50]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 3 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 12 [194130574288840002]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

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
def s4_d_2 : List (List Nat) := [[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 3092331279373970154
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s5_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1076077659394342638
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,5,9,12],[0,4,8,16,28,29])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,32,512,4096]
def s6_QM : List Nat := [1,16,256,65536,268435456,536870912]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 5 6 64 17043521 1073741823 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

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
def s7_d_1 : List (List Nat) := [[w327,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w4,w0,w3],[w20,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 9852900428109088956
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(1,[]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,7,11,15],[0,1,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,128,2048,32768]
def s8_QM : List Nat := [1,2,64,256,512,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,4,5,3,6]]
def s8_d_3 : List (List Nat) := [[w7,w0,w3,w91],[w328,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w20,w0,w3,w5],[w7,w18,w0,w3,w5],[w13,w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 8 [68362752]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 11 [35490402565894880]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 13744632839234567870
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,128]
def s9_QM : List Nat := [1,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 6 2 4 1365 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,1,3]]
def s9_d_1 : List (List Nat) := [[w20,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w7,w0,w112],[w20,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 2 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12321]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 79377154631663898
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(6148914691236517205,4,[2,3,1],false),(71777214294589695,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,1)]),(2,[]),(2,[(1,0,2)]),(0,[(3,0,1)]),(1,[(3,1,2)]),(3,[(1,0,1)]),(0,[(1,0,1)]),(3,[]),(0,[(1,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[2]],[1,3,4,8],[0,2,5,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,256]
def s10_QM : List Nat := [1,4,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 11 11 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[3,0,1,9,2,11,10,12,13,14,16,17,21,15,7,8],[20,18,19,27,4,5,6,22,24,23]]
def s10_d_2 : List (List Nat) := [[w252,w3,w128]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w253,w72,w3,w128],[w72,w3,w128,w6],[w72,w3,w5,w203],[w254,w72,w3,w5],[w7,w252,w3,w5],[w329,w7,w3,w5],[w0,w112,w128,w6],[w330,w7,w3,w5],[w7,w331,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 6 [2453781]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 9 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w72,w3,w112,w5],[w7,w72,w3,w332,w5],[w253,w7,w72,w3,w5],[w7,w72,w3,w5,w6],[w0,w3,w112,w5,w128],[w7,w0,w3,w128,w6],[w7,w0,w3,w5,w203],[w254,w7,w0,w3,w5],[w333,w7,w0,w3,w5],[w172,w7,w3,w5,w6],[w172,w7,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 9) (nx := s10_x_3) (decHints s10_P 38 [12365644609768986036,8217743493753320720,8915748583783268875,10]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 11 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w7,w72,w3,w5],[w7,w0,w3,w112,w5],[w7,w0,w3,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 11) (nx := s10_x_4) (decHints s10_P 75 [8358694870806692113,267001261439825115,1490975915200349515,13155976632316133451,7004828580155767336,2464086793316426081]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 3 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 3) (nx := s10_x_5) (decHints s10_P 20 [1369850890039661841,3310174]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 10069076508808088508
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true),(18374966859414961920,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[]),(2,[(3,0,1)]),(0,[]),(3,[]),(2,[]),(4,[]),(5,[]),(3,[(3,0,1)]),(0,[(1,0,1)]),(0,[(2,0,2)]),(0,[(1,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[2]],[2,3,4,5,7,8,9,11,15],[0,1,6,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128,256,512,2048,32768]
def s11_QM : List Nat := [1,2,64,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 12 12 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[3,5,1,4,6,2,7,12,8,13,14,18,17,15,0,9],[10,11,16]]
def s11_d_3 : List (List Nat) := [[w334,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w20,w0,w3,w17,w5],[w255,w20,w0,w3,w5],[w20,w0,w3,w5,w6],[w7,w37,w0,w3,w5],[w172,w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 12 [42061453947451]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 5 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w20,w0,w3,w5],[w7,w0,w3,w17,w5],[w255,w7,w0,w3,w5],[w7,w0,w3,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 5) (nx := s11_x_4) (decHints s11_P 84 [9879636491827552256,4756368559994275237,2321116412239757586,3907254439546794754,3896779297980982963,4839164910191659]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 4 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 4) (nx := s11_x_5) (decHints s11_P 17 [11651675048059630304,3222291]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 3182967604875373612
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32]
def s12_QM : List Nat := [1,2,16,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 31 3 5 32 1057 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w0,w335],[w336,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w0,w72,w3],[w337,w0,w3],[w151,w0,w3],[w152,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [16]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 246575842047296364
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(71777214294589695,4,[1,0,2],false),(17361641481138401520,4,[0,1,3],false),(12297829382473034410,5,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(1,0,2)]),(2,[]),(3,[]),(1,[]),(3,[(3,0,1)]),(4,[(0,0,2)]),(1,[(1,1,2)]),(1,[(2,0,2)]),(0,[(3,1,2)]),(0,[]),(4,[]),(4,[(2,0,1)]),(2,[(3,0,1)]),(2,[(1,0,2)]),(2,[(2,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,6,8,9],[0,1,4,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,256,512]
def s13_QM : List Nat := [1,2,16,128,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 16 16 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,4,3,10,11,0,17,16,18,5,19,1,6,20,22,7],[8,9,12,13,23,21,14,24,25,15,26]]
def s13_d_2 : List (List Nat) := [[w17,w153,w173],[w0,w204,w153]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 3 [1365]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w13,w0,w5,w153],[w0,w3,w153,w173],[w151,w0,w204,w5],[w205,w0,w3,w174]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 5 [353909]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 4 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w3,w5,w153],[w13,w151,w0,w5],[w151,w0,w3,w5,w173],[w0,w338,w3,w5],[w205,w13,w0,w3,w5],[w7,w0,w3,w5,w174],[w339,w7,w0,w3,w5],[w80,w13,w7,w0,w5],[w7,w0,w204,w3,w5],[w340,w80,w0,w3,w5],[w7,w0,w341,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 4) (nx := s13_x_3) (decHints s13_P 49 [2666219286915540747,9562997003492855810,4128176427406197281,9944084536]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 11 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w151,w0,w3,w5],[w205,w0,w3,w5],[w13,w7,w0,w3,w5],[w7,w0,w3,w5,w173],[w80,w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 11) (nx := s13_x_4) (decHints s13_P 102 [7125013636946330082,751575439433119771,10664350030985984,1592219537132241938,4303359955249051825,2068070451173662755,4756059601092493627,1412744017358371835,17]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 5 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 5) (nx := s13_x_5) (decHints s13_P 19 [5352599901972755168,1225011]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 12442509728149187756
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,128]
def s14_QM : List Nat := [1,2,16,64]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 10085965265112697848
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,3,[2,1,0],true),(1085102592571150095,3,[0,3,1],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(1,[]),(2,[]),(0,[(3,0,1)]),(0,[(0,1,2)]),(3,[]),(0,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,64,128,256,512,2048,32768]
def s15_QM : List Nat := [1,2,4,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 8 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,6,3,8,9,2,0,4,5,7,10,11,12]]
def s15_d_2 : List (List Nat) := [[w4,w3,w256],[w4,w257,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 2 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w7,w0,w3,w256],[w7,w0,w257,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 2) (nx := s15_x_2) (decHints s15_P 2 [67]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w7,w0,w3,w17,w5],[w90,w7,w0,w3,w5],[w7,w342,w0,w3,w5],[w343,w7,w0,w3,w5],[w154,w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 13 [440153758967046]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 5 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 5) (nx := s15_x_4) (decHints s15_P 17 [802380993127273184,110881]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 12389028666517924846
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,256,512,2048,8192,32768]
def s16_QM : List Nat := [1,16,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2016]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 12379458371278646220
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,64,128,256,512,2048,8192,32768]
def s17_QM : List Nat := [1,2,16,32,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1504]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 9851774511022115000
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,32,128,2048,32768]
def s18_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 1080317444951510782
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s19_QM : List Nat := [1,256,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 9839160930805201084
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (23925738098196565,5,[1,2,4],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (361700864190383365,4,[1,4,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (93823560602965,4,[2,3,1],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (6148914691236517205,7,[2,3,1,4],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SliceProp true s20_R s20_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_14 : SliceProp true s20_R s20_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_15 : SliceProp true s20_R s20_T (281470681808895,5,[0,2,3,1],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_16 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_17 : SliceProp true s20_R s20_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_18 : SliceProp true s20_R s20_T (280375465148160,3,[0,2,1],false) := mkSlice (w := 8) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_19 : SliceProp true s20_R s20_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(23925738098196565,5,[1,2,4],false),(361700864190383365,4,[1,4,3],false),(4222189076152335,4,[0,1,4],false),(93823560602965,4,[2,3,1],false),(1229782938247303441,4,[2,3,4],false),(47851476196393130,4,[1,2,4],false),(1085102592571150095,6,[0,1,4,3],false),(12297829382473034410,5,[1,2,3,4],false),(6148914691236517205,7,[2,3,1,4],false),(71777214294589695,7,[0,1,2,4],false),(1095216660735,4,[0,1,2],false),(67555025218437360,3,[4,1,0],true),(17294086455919964160,3,[4,1,0],true),(2459565876494606882,4,[2,3,4],false),(1085086035472220160,3,[3,1,0],true),(281470681808895,5,[0,2,3,1],false),(18374966859414961920,4,[0,1,2,4],false),(71776119077928960,3,[2,1,0],true),(280375465148160,3,[0,2,1],false),(18446462603027742720,4,[2,3,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_19
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(3,0,1)]),(3,[(1,0,1)]),(2,[(0,0,1)]),(4,[]),(5,[]),(6,[(3,0,1)]),(7,[]),(8,[(1,2,3),(2,4,1)]),(8,[(1,0,2),(1,2,3)]),(4,[(1,0,1)]),(8,[(1,0,3),(2,4,2)]),(3,[]),(3,[(3,1,2)]),(8,[(1,0,1),(1,2,3)]),(8,[(1,2,3),(1,0,3)]),(9,[(3,0,1),(2,1,2)]),(10,[(3,0,1)]),(9,[(3,0,1),(1,2,3)]),(8,[(1,0,2),(1,4,3)]),(11,[]),(12,[]),(13,[(1,0,1)]),(14,[]),(6,[]),(2,[]),(15,[]),(6,[(3,1,2)]),(9,[]),(16,[]),(4,[(3,1,2)]),(10,[]),(9,[(3,0,1),(1,1,3)]),(17,[]),(6,[(0,1,2)]),(18,[]),(8,[]),(9,[(3,0,1),(1,1,2)]),(8,[(1,2,3)]),(13,[]),(19,[]),(8,[(1,0,2),(1,0,1)]),(8,[(1,0,2),(1,0,3)]),(8,[(1,0,2),(2,4,3)]),(8,[(1,2,3),(2,4,0)]),(8,[(1,0,1),(1,4,2)]),(9,[(2,1,2)]),(9,[(1,1,2)]),(8,[(1,0,1),(1,0,3)]),(8,[(1,0,1),(1,4,3)]),(9,[(1,2,3)]),(9,[(1,2,3),(2,4,1)]),(9,[(3,0,1)]),(8,[(1,0,2)]),(9,[(1,1,3)]),(9,[(2,1,3)]),(8,[(1,0,1)]),(8,[(1,0,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,7,11,12,13,15,16,17,19,23,27,31],[0,1,6,8,9,10,18,20,21,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,128,2048,4096,8192,32768,65536,131072,524288,8388608,134217728,2147483648]
def s20_QM : List Nat := [1,2,64,256,512,1024,262144,1048576,2097152,4194304,16777216,33554432,67108864,536870912,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 59 59 32767 14 15 32768 (ofL [35185445863425,35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[5,27,25,32,21,26,8,1,24,41,6,0,37,29,30,13],[40,11,7,22,2,28,9,34,59,63,75,62,72,73,60,61],[67,55,3,65,66,68,69,70,76,78,33,64,71,74,77,82],[83,23,85,86,95,57,79,18,80,84,87,88,92,94,96,39],[99,42,104,53,19,81,89,90,36,97,98,100,101,48,49,51],[58,4,12,15,31,91,93,38,102,103,105,110,114,116,121,56],[10,14,16,20,35,106,44,109,112,113,115,118,119,120,47,123],[124,125,54,17,43,107,108,111,45,117,46,122,50,126,127,128],[129,130,52,131]]
def s20_d_3 : List (List Nat) := [[w206,w17,w6,w1],[w206,w17,w5,w32],[w344,w0,w6,w1],[w206,w0,w6,w32],[w345,w0,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 5 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w20,w0,w6,w1,w258],[w259,w20,w0,w6,w1],[w346,w20,w0,w3,w1],[w20,w0,w6,w129,w32],[w347,w20,w0,w3,w1],[w20,w0,w3,w348,w1],[w20,w0,w260,w6,w1],[w20,w175,w0,w6,w32],[w39,w20,w17,w6,w1],[w39,w20,w17,w5,w32],[w20,w0,w6,w1,w155],[w73,w20,w0,w6,w1],[w207,w20,w0,w3,w1],[w20,w0,w6,w46,w32],[w208,w20,w0,w3,w1],[w20,w0,w3,w209,w1],[w20,w0,w113,w6,w1],[w39,w20,w0,w6,w32],[w20,w261,w0,w6,w1],[w52,w20,w0,w6,w1],[w349,w0,w3,w6,w1],[w20,w176,w3,w6,w1],[w350,w20,w0,w3,w1],[w262,w20,w0,w3,w1],[w73,w130,w0,w6,w1],[w4,w17,w6,w1,w46],[w4,w17,w5,w46,w32],[w73,w39,w7,w0,w6],[w4,w0,w6,w1,w155],[w73,w114,w0,w6,w1],[w73,w4,w0,w6,w1],[w207,w4,w0,w3,w1],[w4,w0,w6,w46,w32],[w208,w4,w0,w3,w1],[w4,w0,w3,w209,w1],[w177,w0,w6,w1,w32],[w52,w177,w0,w6,w1],[w52,w351,w0,w6,w1],[w52,w4,w0,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 5) (nx := s20_x_3) (decHints s20_P 22 [14342641260982548235,12699132791731833271,328060682430]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 39 = s20_d_4.length := rfl
def s20_d_5_0 : List (List Nat) := [[w20,w0,w210,w6,w1],[w20,w0,w210,w5,w1,w32],[w20,w0,w3,w5,w1,w258],[w259,w20,w0,w3,w5,w1],[w20,w0,w3,w6,w1,w129],[w20,w0,w3,w5,w129,w32],[w131,w20,w0,w3,w5,w129],[w352,w20,w0,w3,w5,w1],[w263,w20,w0,w3,w1,w129],[w263,w20,w0,w3,w1],[w20,w0,w3,w260,w5,w1],[w20,w175,w0,w3,w6,w1],[w20,w175,w0,w3,w5,w32],[w39,w20,w3,w17,w5,w1],[w20,w0,w17,w6,w1],[w20,w0,w17,w5,w1,w32],[w20,w0,w3,w5,w1,w155],[w73,w20,w0,w3,w5,w1],[w20,w0,w3,w6,w1,w46],[w20,w0,w3,w5,w46,w32],[w131,w20,w0,w3,w5,w46],[w264,w20,w0,w3,w5,w1],[w132,w20,w0,w3,w1,w46],[w132,w20,w0,w3,w1],[w20,w0,w3,w113,w5,w1],[w39,w20,w0,w3,w6,w1],[w39,w20,w0,w3,w5,w32],[w20,w0,w3,w6,w353,w1],[w20,w0,w3,w6,w97,w1],[w20,w0,w6,w1,w32],[w20,w0,w3,w6,w1,w115],[w133,w20,w0,w3,w6,w1],[w20,w261,w0,w3,w5,w1],[w52,w20,w0,w3,w5,w1],[w20,w354,w0,w3,w5,w1],[w20,w0,w265,w3,w5,w1],[w130,w0,w17,w6,w1],[w130,w0,w3,w102,w5,w1],[w73,w130,w0,w3,w5,w1],[w7,w0,w17,w6,w1,w46],[w7,w0,w17,w5,w46,w32],[w39,w7,w0,w17,w6,w1],[w39,w7,w0,w17,w5,w32],[w73,w39,w7,w0,w3,w5],[w7,w0,w102,w17,w6,w1],[w7,w0,w6,w1,w155],[w73,w7,w0,w17,w6,w1],[w73,w7,w0,w6,w1],[w207,w7,w0,w3,w1],[w355,w7,w0,w3,w1],[w7,w0,w134,w6,w1],[w7,w0,w3,w211,w1],[w7,w0,w134,w211,w1],[w132,w178,w0,w3,w1],[w178,w0,w3,w6,w1],[w7,w0,w6,w46,w32],[w133,w7,w0,w3,w6,w46],[w208,w7,w0,w3,w1],[w7,w0,w3,w209,w1],[w7,w0,w135,w6,w1],[w266,w0,w3,w6,w1],[w7,w0,w113,w6,w1],[w39,w7,w0,w6,w32],[w356,w0,w3,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 39) (nx := s20_x_4) (decHints s20_P 317 [14821540675775603175,15784056796065028963,940103381338208695,3430789058728278763,14319680676833287285,2233975067170091189,13554846196003027911,3173712833379748279,18427528676763905803,15901210818608888705,15977013116021989882,12734413650480972227,1111225608227891056,13406947726142462393,15324135648449056948,5929109300954434309,12433695457921865684,13018574726339266769,4926094617602632514,4939759170057688354,2274867241717658548,3653381518302873785,7729218982828450483,7740355455069905771,15753785816964956899,9455450122776783494,17598754299826231384,12948652807057320976,3110698174368887875,8949684271472905092,6355478623758759163,11187135803535470389,13694122]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 : List (List Nat) := [[w7,w267,w0,w6,w1,w32],[w52,w7,w0,w6,w1,w32],[w52,w7,w0,w6,w1],[w357,w0,w3,w6,w1],[w358,w7,w0,w3,w6,w1],[w7,w0,w176,w3,w6,w1],[w177,w0,w3,w5,w1,w32],[w52,w177,w0,w3,w5,w1],[w262,w7,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 39) (nx := s20_x_4) (decHints s20_P 59 [15312862297763557971,10290178838721999097,12308610929637223336,11582647128075516036,17560833586866926148,3362146]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := (s20_d_5_0 ++ s20_d_5_1)
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append s20_l_5_0 s20_l_5_1)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 73 = s20_d_5.length := by decide +kernel
def s20_d_6_0 : List (List Nat) := [[w20,w0,w3,w210,w5,w1],[w20,w0,w3,w5,w1,w129],[w20,w175,w0,w3,w5,w1],[w20,w0,w3,w17,w5,w1],[w20,w0,w3,w5,w1,w46],[w39,w20,w0,w3,w5,w1],[w20,w0,w3,w6,w1],[w20,w0,w3,w5,w1,w32],[w131,w20,w0,w3,w5,w1],[w130,w0,w3,w17,w5,w1],[w130,w0,w3,w5,w1],[w7,w0,w3,w17,w5,w1,w46],[w39,w7,w0,w3,w17,w5,w1],[w7,w0,w17,w6,w1],[w7,w0,w17,w5,w1,w32],[w7,w0,w3,w102,w17,w5,w1],[w7,w0,w3,w5,w1,w155],[w73,w7,w0,w3,w17,w5,w1],[w73,w7,w0,w3,w5,w1],[w7,w0,w3,w5,w1,w359],[w7,w0,w3,w134,w5,w1],[w7,w0,w134,w5,w1],[w7,w0,w3,w360,w1],[w7,w136,w0,w3,w6,w1],[w178,w0,w3,w5,w1,w46],[w178,w0,w3,w5,w1],[w7,w0,w3,w6,w1,w46],[w7,w0,w3,w5,w46,w32],[w131,w7,w0,w3,w5,w46],[w264,w7,w0,w3,w5,w1],[w132,w7,w0,w3,w1,w46],[w132,w7,w0,w3,w1],[w7,w0,w3,w135,w5,w1],[w29,w7,w0,w3,w6,w1],[w266,w0,w3,w5,w1],[w7,w0,w3,w113,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 73) (nx := s20_x_5) (decHints s20_P 1052 [121626878740424198,11580922649885965158,7377006900011118778,12587590652562552395,13405996304749267981,453568796251786144,5457361849223111862,2138295056719323319,506373515094567499,15544089228663783452,13020113367311890354,12682219336942009807,9203033189096704772,863578405709085917,12974594205519843324,813969606756914948,15915386851725263840,15815358626848887991,14748931007400541050,7781546685757573047,13190493472949103515,11218741239236460791,5503909844476197903,1130541961102336502,8626557192154624271,1084119498747066187,5413591067526129529,2193451741577983152,8410326598619581324,8096066610560434251,5366958464826345307,7377378110989340580,12707757028555744795,5164071565455809285,1106484388313557575,13309564694474936575,141212598200837125,7743576786950099231,8392974742446995244,4923879314463002485,4806750336566913877,3454814034277116756,13093163517509715274,1289159796201681445,3527640276917096468,13271848998182723360,5308452454174265791,12948615475465842932,18099703198292874162,2385612695002882016,11036980437114159634,9957401108120718127,440052805203104920,13349393089992725022,12968461658852397752,144728741793347040,12817559258311962897,1306372831453573954,3535608375928560608,2169574340162733043,3675767637951976928,9469780979536846355,3403372364422116402,22008815590658864,13093283921589698651,11140440484525676676,13143222661879405754,6558842337318968929,5452361818630194608,9365303053435685785,17365369483134285835,2918666295450285752,6367860642781007748,17037953578322605371,10416845201293925273,11029758120452881592,4111805542868061369,2465740057769981969,13013468959916563331,9766065135661746,14666140706097976306,11221766997592421177,4123361924827814331,13597415765561608499,16427077223232814259,3367342017002745659,13310452004510283853,7039654230444577672,4558801717047592475,11034579621390160960,4629498257938751666,9288314163862131240,13143222698219105155,6558842337318968929,5430807518437351905,12333436008752618333,12912577777630131217,74258]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w39,w7,w0,w3,w6,w1],[w39,w7,w0,w3,w5,w32],[w7,w0,w3,w6,w97,w1],[w47,w7,w0,w3,w6,w1],[w7,w0,w6,w1,w32],[w7,w0,w3,w6,w1,w115],[w133,w7,w0,w3,w6,w1],[w7,w267,w0,w3,w5,w1,w32],[w52,w7,w0,w3,w5,w1,w32],[w52,w7,w0,w3,w5,w1],[w7,w0,w265,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 73) (nx := s20_x_5) (decHints s20_P 340 [2896008845950165771,3698364942965161795,7724705810738900348,1427908483037705011,13246416015821248785,3671466140595516853,816206923043115315,6142997009251568443,4275397360114095029,6128178683132458299,7724720324635391291,8337662774376485995,8390222813066294047,3838284176989321333,8139205138313646840,3121932722985980916,842438452495723348,13061088986846071611,6003081954706126931,6139872307035657301,17669507296751495691,6076407096949429057,5989316180395094965,4542325161647976981,4582856832424826100,1953280166489026997,2390069152562877081,5740850667635285778,12804313508244841463,2383601667780862388,3135898985247224393,288891154]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := (s20_d_6_0 ++ s20_d_6_1)
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append s20_l_6_0 s20_l_6_1)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 47 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w20,w0,w3,w5,w1],[w7,w0,w3,w17,w5,w1],[w90,w7,w0,w3,w5,w1],[w7,w136,w0,w3,w5,w1],[w7,w0,w3,w5,w1,w46],[w29,w7,w0,w3,w5,w1],[w39,w7,w0,w3,w5,w1],[w7,w0,w3,w6,w1],[w7,w0,w3,w5,w1,w32],[w131,w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 47) (nx := s20_x_6) (decHints s20_P 624 [822482506698067483,1084095378469184454,14415753082945145608,6664092127882950584,32634058906799883,8354652444456788160,849709574310484763,2314328697886584923,153633436983668782,2459743722399724066,3254785449912124085,10040974467764386625,144645268745617840,17005876622868607019,2460619191483371520,10040974922628473376,4475417362393600433,12763797407512203792,1237129930929549586,3689806210200067585,410085951391335905,12755801292937736283,12803845554518825733,3489172662174702949,14089466093031653633,3025172721103853846,14029676094864556280,12751604462832620214,1274624660433931279,193689971065888785,13692085260508988463,17514516547691876353,3538018699015425858,12760416415787364627,1234251423025271217,76890020976439585,6558842337237139531,12322358827259336112,3691213577062002736,12469078767380401937,13461454872791288749,2457877623258024784,1222679839190683474,17663721435426597789,2266752424348873985,1678458894338107845,3180215471156138423,17408903046159356450,1144460349123927856,2456680959074837031,4806820715717284625,1951771753753748511,3103562889017028881,8409547761446359345,2167558855333141579,16289836310040105442,504504854]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 10 = s20_d_7.length := rfl
def s20_d_8 : List (List Nat) := [[w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 10) (nx := s20_x_7) (decHints s20_P 26 [2649174990151953947,3110733959035362859,2174020523305872284]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 9838263729316726972
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,5,7,11,19,23],[0,1,6,9,10,13,18,21])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,32,128,2048,524288,8388608]
def s21_QM : List Nat := [1,2,64,512,1024,8192,262144,2097152]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 6 8 256 1103823438081 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [139232]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 3381691970726276846
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s22_QM : List Nat := [1,16,256,4096,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 10011654737372416752
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[4,5,6,7,9,11,15],[0,1,2,3,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,32,64,128,512,2048,32768]
def s23_QM : List Nat := [1,2,4,8,256,1024,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 13604456161906310348
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,3,6,7,10,11,12,13,15],[0,1,4,5,8,9,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,64,128,1024,2048,4096,8192,32768]
def s24_QM : List Nat := [1,2,16,32,256,512,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2272]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 9263833792035930048
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (93823560602965,4,[3,1,2],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (4919131752989213764,5,[2,3,4],false) := mkSlice (w := 2) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (14699973487531969536,3,[4,2,0],true) := mkSlice (w := 10) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (47851476196393130,3,[1,4,2],false) := mkSlice (w := 1) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (6148914691236517205,7,[1,3,2,4],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (23925738098196565,4,[1,4,2],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SliceProp true s25_R s25_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_14 : SliceProp true s25_R s25_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_15 : SliceProp true s25_R s25_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_16 : SliceProp true s25_R s25_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_17 : SliceProp true s25_R s25_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_18 : SliceProp true s25_R s25_T (18446462603027742720,4,[3,2,0,1],true) := mkSlice (w := 16) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_19 : SliceProp true s25_R s25_T (71777214294589695,5,[1,0,4,2],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_20 : SliceProp true s25_R s25_T (18374966859414961920,4,[4,1,2,0],true) := mkSlice (w := 8) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_21 : SliceProp true s25_R s25_T (281470681808895,5,[0,3,1,2],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_22 : SliceProp true s25_R s25_T (14757170082422194176,3,[3,2,0],true) := mkSlice (w := 18) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(93823560602965,4,[3,1,2],false),(2459565876494606882,4,[3,2,4],false),(5787213827046133840,4,[1,3,4],false),(4919131752989213764,5,[2,3,4],false),(1229782938247303441,4,[3,2,4],false),(264913582878960,4,[0,1,3],false),(225176545447116,4,[0,2,3],false),(14699973487531969536,3,[4,2,0],true),(9838263505978427528,4,[2,3,4],false),(47851476196393130,3,[1,4,2],false),(57421771435671756,4,[0,2,4],false),(6148914691236517205,7,[1,3,2,4],false),(23925738098196565,4,[1,4,2],false),(17361641481138401520,6,[0,1,3,4],false),(14757395258967641292,7,[0,2,3,4],false),(17294086455919964160,3,[4,1,0],true),(12297641735351828480,3,[3,2,1],true),(12297829382473034410,6,[1,2,3,4],false),(18446462603027742720,4,[3,2,0,1],true),(71777214294589695,5,[1,0,4,2],false),(18374966859414961920,4,[4,1,2,0],true),(281470681808895,5,[0,3,1,2],false),(14757170082422194176,3,[3,2,0],true)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_22
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(0,1,2),(1,3,0)]),(2,[(1,1,2),(1,0,2)]),(3,[(3,0,1)]),(4,[(0,1,2),(1,3,0)]),(5,[(3,0,1)]),(3,[]),(6,[]),(5,[(0,0,1)]),(7,[]),(8,[]),(9,[]),(10,[(3,0,1)]),(11,[]),(12,[]),(5,[]),(2,[]),(1,[(3,0,1)]),(4,[(0,1,2)]),(3,[(1,1,2)]),(4,[]),(3,[(2,1,2)]),(10,[]),(13,[]),(1,[(0,1,2)]),(14,[]),(15,[]),(13,[(0,1,2)]),(1,[]),(4,[(3,1,2)]),(12,[(0,0,2)]),(0,[]),(16,[]),(14,[(1,2,3),(3,0,1)]),(17,[]),(13,[(3,0,1)]),(13,[(3,1,2)]),(11,[(0,0,2),(1,4,3)]),(14,[(1,1,3)]),(14,[(2,1,2)]),(11,[(3,1,2),(0,0,2)]),(11,[(1,1,3),(0,0,2)]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(11,[(1,1,3),(0,4,2)]),(14,[(1,2,3),(0,4,1)]),(14,[(3,0,1)]),(11,[(0,0,2)]),(11,[(3,1,2)]),(11,[(2,2,3)]),(14,[(2,1,3)]),(11,[(1,1,3)]),(14,[(1,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[6,7,8,9,10,12,13,15,17,18,23,31],[1,2,3,4,14,20,21,22,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [64,128,256,512,1024,4096,8192,32768,131072,262144,8388608,2147483648]
def s25_QM : List Nat := [2,4,8,16,16384,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 56 56 16383 12 14 16384 (ofL [72061992352890881,4503874522055680,17180917824]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[23,43,15,45,7,22,20,14,25,16,13,34,6,31,0,9],[28,26,44,32,5,17,4,57,59,1,56,62,69,58,60,61],[63,64,65,35,18,68,71,72,54,11,66,67,70,73,74,39],[51,10,24,42,53,55,12,30,36,75,76,78,48,2,3,8],[19,21,27,29,33,37,38,40,41,77,46,79,47,49,50,52]]
def s25_d_3 : List (List Nat) := [[w361,w18,w59,w1],[w268,w7,w59,w74],[w362,w3,w5,w74],[w179,w116,w5,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 4 [15872289595]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 4 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w92,w18,w5,w59,w1],[w92,w18,w59,w1],[w363,w18,w3,w5,w1],[w92,w18,w116,w5,w1],[w92,w269,w3,w5,w1],[w92,w18,w156,w5,w1],[w7,w18,w156,w91,w1],[w7,w18,w5,w364,w1],[w137,w7,w18,w59,w1],[w137,w7,w18,w116,w1],[w7,w18,w5,w365,w1],[w80,w179,w5,w1,w74],[w7,w18,w5,w59,w74],[w7,w18,w59,w74],[w179,w3,w5,w74,w103],[w7,w18,w116,w5,w74],[w270,w18,w59,w1],[w268,w7,w18,w59,w1],[w179,w18,w116,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 4) (nx := s25_x_3) (decHints s25_P 47 [13383501530556248847,12987232652199311803,13528447962308129763,13525677315634414668,13741536614322320315,4113351622323]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 19 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w152,w0,w156,w5,w1],[w80,w92,w18,w5,w1],[w92,w18,w104,w5,w1],[w92,w18,w3,w5,w1,w103],[w157,w92,w18,w3,w5,w1],[w80,w7,w18,w91,w1],[w7,w18,w104,w5,w91,w1],[w157,w7,w18,w3,w91,w1],[w366,w7,w18,w3,w5,w1],[w7,w18,w3,w5,w1,w367],[w80,w137,w7,w18,w1],[w137,w7,w18,w104,w5,w1],[w137,w7,w18,w3,w1,w103],[w80,w7,w18,w5,w1,w74],[w7,w18,w104,w5,w74],[w7,w18,w3,w5,w74,w103],[w80,w7,w18,w5,w1,w212],[w7,w18,w5,w59,w1],[w7,w18,w59,w1],[w368,w7,w18,w3,w5,w1],[w7,w18,w116,w5,w1],[w7,w18,w269,w3,w5,w1],[w7,w18,w156,w5,w1],[w270,w0,w3,w59,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 19) (nx := s25_x_4) (decHints s25_P 198 [10511884387361668588,12806427452726950329,13382932009269705153,12882072817096047807,13381900164390493625,15660506067625508948,1082107734453146807,5028688635202575959,12362627015537701484,14610878395758419515,2791147314827183169,13020949635861033908,5641538459693005748,5425495304095808256,4815672619802348603,15797791981474562500,4909693786353331051,5534220645895503908,13021225958158699656,13023502701843101366,4]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 24 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w152,w0,w3,w5,w1,w103],[w157,w152,w0,w3,w5,w1],[w92,w18,w3,w5,w1],[w7,w18,w3,w5,w91,w1],[w137,w7,w18,w3,w5,w1],[w7,w18,w3,w5,w1,w74],[w80,w7,w18,w5,w1],[w7,w18,w104,w5,w1],[w7,w18,w3,w5,w1,w103],[w157,w7,w18,w3,w5,w1],[w7,w0,w3,w5,w1,w369],[w80,w7,w0,w3,w5,w1,w212],[w7,w0,w3,w5,w1,w212],[w370,w7,w0,w3,w5,w1],[w7,w0,w3,w5,w59,w1],[w7,w0,w3,w59,w1],[w371,w7,w0,w3,w1],[w372,w0,w3,w5,w1,w103],[w7,w0,w116,w3,w5,w1],[w7,w0,w156,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 24) (nx := s25_x_5) (decHints s25_P 672 [13308340002371473291,1973058371472395152,8578842111884001826,33602938119887115,14374327562492949104,16595231548915196542,13315113903036883381,15824396303534427292,1973058659733117756,6221272456344854966,9244491783883934571,7729802822160531589,1953267406129443948,6324573987355514981,6153700869932803684,1109674198212527581,1973058340562626154,2027856123157394870,290491732137745730,5452617141736657596,14718326555915113657,11293543162913047115,5425794469229844811,13341152289585115077,10644619772890420147,908746670740162875,4887201522347412892,12839125985332822046,6176323713847375537,2516780699374765749,144695552817505458,1971269434857506117,68204906726940918,2692120282798040405,8802099952013825317,9679733183667216570,1157443804557611654,2489348187454382609,9695443096754168461,72382706151973510,9703703647375566770,16324223908198906728,13414993910077014707,7197927737279581088,76629570084546664,2246780692936797739,2441916660534484528,2515070072726610718,13022358309612704227,6588022209399715512,13216793301462252397,13407481208125664114,7521610296683269030,3683988141449023736,6278624476503539747,9693711394881118394,1229484970667413285,146316263968]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 20 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w152,w0,w3,w5,w1],[w7,w18,w3,w5,w1],[w7,w0,w373,w3,w5,w1],[w80,w7,w0,w3,w5,w1],[w7,w0,w104,w3,w5,w1],[w81,w7,w0,w3,w5,w1],[w7,w0,w3,w374,w5,w1],[w7,w0,w3,w5,w1,w103],[w157,w7,w0,w3,w5,w1],[w375,w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 20) (nx := s25_x_6) (decHints s25_P 575 [16167372539798957579,13092445366604903859,7142457413041544705,6564941054385243675,14329161574262725403,414331998407380067,11625927509694399006,8727434980870459569,2167322691986592121,1233917102184792549,13103946462381809155,5441902405305284528,2052423227872772358,8159964891362744626,3314860762733074713,12785157514435106129,12944263117053596183,3655000486706887216,4818952773673826382,13555046610202911518,10512246199502508515,2902647108470442794,318592655688454,10057629360104686073,11333822897239832761,3612781917273015348,1878196350246933223,1230016120831992075,1157726246371071512,3536220786775691282,3298796066561618401,12049146819505010871,12885001644801506012,5986781084511554256,12835687093503413044,14389040214484070935,1881962460742750241,1592048930006282507,3350047973434200081,8958635139895340661,1230064568950985189,806341846830756387,217073709545108387,13198690897570312995,3564337607904245570,1288897357156787230,863335958327586]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 10 = s25_d_7.length := rfl
def s25_d_8 : List (List Nat) := [[w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 10) (nx := s25_x_7) (decHints s25_P 24 [10139958669738672874,866028392522198174,8154204]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T : Nat := 9259611667384287168
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[6,9,10,12,15,23],[1,2,4,14,19,21,22,25])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,512,1024,4096,32768,8388608]
def s26_QM : List Nat := [2,4,16,16384,524288,2097152,4194304,33554432]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 6 8 256 1103823438081 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [139232]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 9259558615948234624
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s27_B s18_B s18_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[7,8,11,31],[3,5,6,12,27,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [128,256,2048,2147483648]
def s27_QM : List Nat := [8,32,64,4096,134217728,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 127 4 7 128 2113665 268435455 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 163820936154710598
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,4,[0,3,1],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,64,512]
def s28_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 4095 4 12 4096 68736258049 281474976710655 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [1504]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 29836802804809834
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,32,64]
def s29_QM : List Nat := [1,4,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 4095 4 12 4096 68736258049 281474976710655 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2272]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 1688875630460934
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4]
def s30_QM : List Nat := [1,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 16383 2 14 16384 16385 268435455 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [2784]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 201539158568338124
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s31_B s1_B s1_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,64,128,512]
def s31_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w7,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [2784]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 1741884116840508
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (4222189076152335,4,[1,0,4],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (47851476196393130,5,[1,2,4],false) := mkSlice (w := 1) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s32_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (93823560602965,4,[2,3,1],false) := mkSlice (w := 0) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (23925738098196565,4,[1,4,2],false) := mkSlice (w := 0) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (71777214294589695,7,[0,1,4,2],false) := mkSlice (w := 0) s32_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (1085102592571150095,5,[1,0,4,3],false) := mkSlice (w := 0) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (12297829382473034410,7,[2,3,1,4],false) := mkSlice (w := 1) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_14 : SliceProp true s32_R s32_T (187647121205930,4,[2,3,1],false) := mkSlice (w := 1) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_15 : SliceProp true s32_R s32_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(4222189076152335,4,[1,0,4],false),(47851476196393130,5,[1,2,4],false),(1085086035472220160,4,[0,1,3],false),(6148914691236517205,5,[1,2,3,4],false),(14355442858917939,4,[0,2,4],false),(93823560602965,4,[2,3,1],false),(723401728380766730,4,[1,4,3],false),(23925738098196565,4,[1,4,2],false),(2459565876494606882,4,[2,3,4],false),(71777214294589695,7,[0,1,4,2],false),(1085102592571150095,5,[1,0,4,3],false),(12297829382473034410,7,[2,3,1,4],false),(18446462603027742720,5,[0,1,2,3],false),(71776119077928960,4,[0,1,2],false),(187647121205930,4,[2,3,1],false),(3689348814741910323,5,[0,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_15
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(3,[]),(4,[(0,0,2)]),(1,[(1,0,2)]),(5,[(1,0,1)]),(6,[]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(1,1,2)]),(5,[]),(2,[(2,1,2)]),(7,[]),(8,[]),(7,[(3,0,1)]),(2,[(1,0,2),(1,1,2)]),(2,[(2,0,2),(2,1,2)]),(0,[]),(0,[(3,1,2)]),(1,[(2,0,1)]),(9,[]),(10,[]),(11,[]),(12,[]),(5,[(3,1,2)]),(11,[(1,2,3),(2,4,1)]),(11,[(1,2,3),(1,0,3)]),(11,[(1,0,3),(1,4,2)]),(13,[]),(11,[(1,0,2),(2,4,3)]),(9,[(0,0,2),(1,4,3)]),(11,[(1,0,2),(1,0,3)]),(11,[(1,0,3),(2,4,2)]),(11,[(1,0,3),(1,0,1)]),(9,[(2,0,3),(3,4,2)]),(9,[(1,1,3),(0,0,2)]),(8,[(1,0,1)]),(4,[]),(14,[(1,0,1)]),(9,[(1,1,3),(3,4,2)]),(1,[(3,0,1)]),(1,[(0,0,1)]),(11,[(1,2,3)]),(11,[(1,0,3)]),(9,[(3,1,2),(0,0,2)]),(15,[]),(11,[(1,0,2),(1,0,1)]),(9,[(1,1,3)]),(8,[(3,1,2)]),(14,[]),(9,[(3,1,2),(1,4,3)]),(11,[(1,0,1),(1,4,2)]),(9,[(2,0,3)]),(9,[(0,0,2)]),(11,[(1,0,2)]),(9,[(3,1,2)]),(11,[(1,0,1)]),(9,[(2,2,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,4,5,12,17,18],[0,1,7,8,9,10,11,14,16,19,20,21,22,23,24,25,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,16,32,4096,131072,262144]
def s32_QM : List Nat := [1,2,128,256,512,1024,2048,16384,65536,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 59 59 1048575 7 20 1048576 (ofL [1099512676353,1099512676353,1]) (ofL [1152921504606846975,1152921504606846975,1048575]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[22,7,2,46,24,11,3,18,14,38,13,1,23,0,21,6],[29,9,59,48,31,63,37,60,72,4,62,64,67,71,73,55],[61,66,68,70,74,75,76,100,47,50,65,69,77,89,95,109],[57,10,12,79,84,92,99,106,108,113,36,54,5,8,78,80],[81,82,83,85,86,87,93,94,96,97,103,104,105,107,114,53],[91,98,101,102,111,35,115,116,117,118,119,43,56,17,19,20],[25,28,88,90,34,110,112,39,120,122,45,51,26,30,121,123],[124,125,44,58,15,16,27,32,33,40,41,42,126,49,52]]
def s32_d_3 : List (List Nat) := [[w213,w0,w33,w1],[w81,w213,w19,w0],[w376,w19,w0,w3],[w377,w0,w62,w6],[w19,w105,w62,w6],[w19,w0,w378,w6],[w93,w30,w6,w1],[w379,w19,w0,w6],[w30,w19,w105,w6],[w380,w3,w5,w1],[w180,w158,w3,w1],[w0,w214,w138,w6],[w180,w0,w3,w214],[w181,w93,w6,w1],[w93,w0,w214,w6],[w271,w0,w33,w6],[w47,w0,w159,w32],[w48,w47,w52,w1],[w52,w0,w6,w381]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 6 [47463868869419]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 19 = s32_d_3.length := rfl
def s32_d_4_0 : List (List Nat) := [[w62,w33,w17,w5,w1],[w215,w0,w33,w5,w1],[w160,w0,w3,w33,w1],[w0,w62,w33,w6,w1],[w19,w62,w17,w6,w1],[w19,w0,w138,w6,w1],[w180,w19,w0,w3,w1],[w213,w19,w0,w3,w1],[w81,w215,w19,w0,w5],[w19,w0,w3,w382,w1],[w160,w19,w0,w3,w383],[w81,w160,w19,w0,w3],[w81,w19,w0,w62,w6],[w19,w105,w62,w3,w5],[w0,w216,w33,w5,w1],[w19,w0,w216,w6,w1],[w30,w33,w17,w5,w1],[w93,w30,w3,w5,w1],[w30,w0,w33,w6,w1],[w30,w19,w17,w6,w1],[w81,w30,w19,w0,w6],[w30,w19,w105,w3,w5],[w93,w19,w0,w6,w1],[w158,w33,w17,w5,w1],[w93,w33,w17,w5,w1],[w39,w0,w33,w17,w5],[w0,w17,w5,w117,w1],[w272,w0,w17,w5,w1],[w0,w33,w5,w97,w1],[w384,w0,w33,w5,w1],[w0,w33,w102,w17,w5],[w0,w3,w33,w385,w1],[w158,w3,w138,w5,w1],[w158,w0,w33,w6,w1],[w0,w33,w138,w6,w1],[w180,w0,w3,w33,w1],[w181,w93,w3,w5,w1],[w181,w0,w33,w6,w1],[w93,w0,w33,w6,w1],[w271,w0,w3,w33,w5],[w39,w0,w33,w5,w6],[w39,w0,w33,w6],[w39,w0,w3,w5,w117],[w272,w39,w0,w3,w5],[w0,w33,w6,w97,w1],[w47,w0,w33,w6,w1],[w273,w19,w0,w6,w1],[w39,w19,w0,w17,w6],[w0,w17,w6,w117,w1],[w217,w0,w17,w6,w1],[w19,w0,w102,w17,w6],[w386,w19,w0,w3,w1],[w39,w0,w3,w6,w117],[w0,w3,w117,w97,w1],[w217,w47,w0,w3,w1],[w19,w0,w105,w6],[w48,w218,w17,w6,w1],[w48,w274,w17,w6,w1],[w0,w17,w6,w159,w1],[w7,w176,w17,w6,w1],[w48,w47,w218,w3,w1],[w47,w0,w3,w159,w1],[w0,w6,w159,w32],[w48,w47,w0,w1,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 19) (nx := s32_x_3) (decHints s32_P 136 [2861106345220471650,18143697554154135730,13991202668101569707,2038754140401439263,15379066091784502289,10109194378862692887,3294315785953089466,2475226335381077425,5413972634300554315,1301295044059343741,4551894518967220843,872760629561307834,8821177465455717228,13022935882016158511,3309732986798770]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w48,w52,w0,w6,w1],[w52,w7,w6,w97,w1],[w47,w52,w7,w6,w1],[w52,w0,w6,w203,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 19) (nx := s32_x_3) (decHints s32_P 4 [498875324]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4 : List (List Nat) := (s32_d_4_0 ++ s32_d_4_1)
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append s32_l_4_0 s32_l_4_1)
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_4 : 68 = s32_d_4.length := by decide +kernel
def s32_d_5 : List (List Nat) := [[w101,w0,w17,w6,w1],[w0,w62,w3,w33,w5,w1],[w19,w62,w3,w17,w5,w1],[w90,w19,w62,w3,w5,w1],[w19,w0,w3,w138,w5,w1],[w215,w19,w0,w3,w5,w1],[w160,w19,w0,w62,w3,w1],[w160,w19,w0,w3,w1],[w19,w0,w62,w3,w6,w1],[w81,w19,w0,w62,w3,w5],[w19,w0,w3,w216,w5,w1],[w30,w0,w3,w33,w5,w1],[w30,w19,w3,w17,w5,w1],[w30,w19,w0,w3,w6,w1],[w81,w30,w19,w0,w3,w5],[w19,w0,w33,w17,w5,w1],[w93,w19,w0,w3,w5,w1],[w19,w0,w33,w6,w1],[w0,w33,w17,w5,w1],[w158,w0,w3,w33,w5,w1],[w0,w3,w33,w138,w5,w1],[w181,w0,w3,w33,w5,w1],[w93,w0,w3,w33,w5,w1],[w39,w0,w3,w33,w5],[w0,w33,w6,w1],[w273,w19,w0,w3,w5,w1],[w39,w19,w0,w3,w17,w5],[w19,w0,w17,w6,w1],[w19,w0,w3,w102,w17,w5],[w19,w387,w0,w3,w5,w1],[w39,w19,w0,w3,w6],[w19,w0,w3,w6,w117,w1],[w0,w3,w6,w117,w1],[w217,w0,w3,w6,w1],[w19,w0,w3,w6,w97,w1],[w47,w19,w0,w3,w6,w1],[w81,w19,w0,w6],[w19,w0,w3,w182,w5],[w19,w3,w182,w5],[w19,w0,w105,w3,w5],[w7,w0,w113,w17,w5,w1],[w39,w7,w0,w17,w6,w1],[w48,w0,w17,w6,w1],[w7,w0,w102,w17,w6,w1],[w275,w7,w0,w17,w6,w1],[w133,w7,w0,w17,w6,w1],[w7,w0,w134,w6,w1],[w7,w0,w3,w6,w211,w1],[w7,w0,w113,w6,w1],[w7,w0,w3,w6,w388,w1],[w39,w7,w0,w6,w32],[w48,w0,w218,w3,w6,w1],[w48,w274,w0,w3,w6,w1],[w0,w3,w6,w159,w1],[w48,w47,w0,w3,w1],[w48,w0,w6,w1,w32],[w7,w0,w6,w97,w1,w32],[w47,w7,w0,w6,w1,w32],[w47,w133,w7,w0,w3,w1],[w52,w7,w0,w6,w1],[w7,w0,w105,w6,w1],[w7,w0,w176,w3,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 68) (nx := s32_x_4) (decHints s32_P 663 [2483453798724078353,6676810028460149515,9612277161129435058,1471563702837447436,17383704340669865163,13407480895947848208,3410053121042982350,14029007833383282885,6080701427564153638,4727763397075382721,12405197869769953596,1089203371690504438,13318622890337817779,11893932158691207879,13912387376485882619,1235306470798676208,15123669675525743281,11597265989930120809,5884004686076499759,1138093459342751247,4400645901563618043,16209535943619742991,3014631434688290111,15573291321418043989,18378956849640616186,3074192441031666433,4733813358209345839,3529340901750022431,12876321149502430988,12817892199287823906,1966435912746347810,3110598816917752587,14793077870347554379,804784968291801890,2243059500194669042,13447997741714845353,11579511864881885410,12879690338875906971,16335878263076732626,12879933000526065906,9019563271395671332,16227016022858738475,6332827249708151474,16335648018801955118,5959358718026847297,3405000258746835285,12889658767671632886,2246399159052612085,2098639016647442939,12731877818569045873,15937721232069669051,5456998424458682865,13474835212251234338,12683178560782582521,5459192104261706740,13191253451419369250,2255013735314425072,12309168116554922940,4560856743890602763,13449075257230275763,3453544237628518576,12839612435899594621,5418940741182808827,5434686926028999435,17785014754640936811,16353892182778858323,10531524237281607549,4563257084947525641,8574872596726092326,6620837610864670498,32]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 62 = s32_d_5.length := by decide +kernel
def s32_d_6_0 : List (List Nat) := [[w389,w0,w3,w5,w1],[w0,w3,w390,w5,w1],[w101,w0,w3,w17,w5,w1],[w101,w90,w0,w3,w5,w1],[w101,w0,w3,w6,w1],[w19,w0,w62,w3,w5,w1],[w30,w19,w0,w3,w5,w1],[w19,w0,w3,w33,w5,w1],[w0,w3,w33,w5,w1],[w19,w0,w3,w17,w5,w1],[w90,w19,w0,w3,w5,w1],[w19,w0,w3,w5,w46],[w39,w19,w0,w3,w5],[w19,w0,w3,w6,w1],[w19,w0,w104,w3,w5],[w81,w19,w0,w3,w5],[w251,w0,w3,w5,w1],[w7,w0,w3,w91,w1],[w7,w0,w3,w5,w74],[w391,w7,w0,w3,w5],[w39,w7,w0,w3,w17,w5,w1],[w7,w0,w3,w17,w6,w1],[w7,w0,w17,w6,w1],[w7,w0,w3,w102,w17,w5,w1],[w275,w7,w0,w3,w17,w5,w1],[w90,w7,w0,w3,w6,w1],[w276,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 62) (nx := s32_x_5) (decHints s32_P 908 [11610861680365806566,1272850328816080158,2279378168360620309,13695922631353689514,1538583619307641375,9223696468854661249,8119998610843770880,9804818092539400375,9275287335933650704,16213522166833481090,12682665557889376433,3952873719660551,7834126031511814146,213264553933702762,14558743006735439189,13277808172456438959,974579102694621617,13277816882389977880,14440412377153823153,13131470511577926274,1632174528704973932,14566441279206163100,13045707711194667691,2387420250963526065,11212737182202123023,12835653001512362586,6129721323479462137,1304666701910108602,15176053619493051153,9840329837530276385,18241979889175564673,17347830377071388943,9693768834919716256,9530892294642774664,9308534429505354581,2703570415768471586,9537317059566051922,13094316365163537028,1969619230821336389,2184621102045888952,3399749392567653720,6597412988246316383,11658397722472215282,18023733848310555099,2381853535150350210,3152795781726021903,2383003509205422818,1950373450663797309,6137866505365295537,16276274933017171243,5323611300670125493,4485917582544892916,13068139159564867525,15398107423031825845,9684458155150810643,2175777922049344998,13704990401861944288,16365678488159533824,3473188219039268353,16742164908804553006,4468102024690409009,53238217158709736,2143731314598146132,5190841919408048,2315009157196361225,15861046294978729787,15859179646254259649,11004422547869669647,11064002316592097655,2266013265427963707,13629339987839328496,648536697413693684,8142553383356021643,6929079567210549266,98623334202612542,2208980812297709598]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := [[w7,w0,w3,w174,w1],[w13,w7,w0,w6,w1],[w7,w0,w3,w134,w5,w1],[w7,w136,w0,w3,w6,w1],[w392,w0,w3,w5,w1],[w132,w7,w0,w3,w1],[w139,w0,w3,w5,w1],[w7,w0,w3,w113,w5,w1],[w39,w7,w0,w3,w6,w1],[w39,w7,w0,w3,w5,w32],[w48,w0,w3,w6,w1],[w7,w0,w3,w6,w97,w1],[w47,w7,w0,w3,w6,w1],[w7,w0,w6,w1,w32],[w81,w7,w0,w6,w1],[w133,w7,w0,w3,w6,w1],[w393,w0,w3,w5,w1],[w7,w0,w3,w182,w5,w1],[w7,w3,w182,w5,w1],[w394,w7,w3,w5,w1],[w7,w0,w3,w59,w1],[w395,w0,w3,w5,w1],[w52,w7,w0,w3,w5,w1],[w396,w0,w3,w5,w1],[w7,w0,w105,w3,w5,w1],[w7,w0,w3,w397,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 62) (nx := s32_x_5) (decHints s32_P 804 [2166813551526543841,265715206646632928,39228384028263344,16222273025528045577,9808403012391630737,5636348949248567384,10643511774194834997,12835463497181582265,689366479079089339,2443530010627788176,7357507857633394274,12258317194504602038,6583017895140567714,2964759503891086889,9504387703632028734,16364786240763364070,6151571149804939947,4840196789549883830,6134502958167090499,13416226841940737851,153719579718361264,5459191958772374896,11036397634060472907,14145811122663607586,15398426444498857054,10518899075833942564,1958867533811043851,7731412629596893687,16650686817746242411,10048462814965271463,3357106793164019575,12734573507012819743,8410799381098895776,8762240987609676574,17833163369018268055,17634177592123804625,8219652207445942577,17501635962546027295,2573564981613328353,6778480882546243808,2171270680456335639,795812272691000295,16655920400864980890,8596013926930575908,1973055914187548455,16509811267798963814,7040815196589948417,16662756895640080667,13219104907701788241,1249152128160969555,16509771685786685265,9592249258169685363,16149364991156414552,16653750539302280723,360352842365541969,2191615168157443328,16437752857647015451,1974234789075657042,13093569074459592219,12836461484592791603,4495206090277143989,7357507819918177819,5179172839925612982,2252205533935285790,8591464219975484486,8367141785401836347,16158424470417965537,265716432495713905,123934]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6 : List (List Nat) := (s32_d_6_0 ++ s32_d_6_1)
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append s32_l_6_0 s32_l_6_1)
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 53 = s32_d_6.length := by decide +kernel
def s32_d_7_0 : List (List Nat) := [[w101,w0,w3,w5,w1],[w19,w0,w3,w5,w1],[w7,w18,w0,w3,w5,w1],[w7,w0,w3,w17,w5,w1],[w90,w7,w0,w3,w5,w1],[w13,w7,w0,w3,w5,w1],[w7,w136,w0,w3,w5,w1],[w7,w0,w3,w5,w1,w46],[w29,w7,w0,w3,w5,w1],[w39,w7,w0,w3,w5,w1],[w7,w0,w3,w6,w1],[w7,w0,w104,w3,w5,w1],[w7,w0,w3,w5,w1,w32],[w81,w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_0 : LevelN true s32_T 7 s32_d_7_0 := levelStep_fast (nl := 53) (nx := s32_x_6) (decHints s32_P 928 [17744729036600055318,13096691012140927809,5919149663144839951,13042992002194126603,2048134826948889376,792904018472675254,17298056929440042523,1084008876954946304,11260191282880523696,3581236048321790133,2198847463374433334,3691597294524180617,2108215944120515529,16398700271067156963,1497450759588511236,10500253314399387740,14422914474806920392,2466065161634644788,1120060361986510115,10032773132331879173,8139170169524304158,7141356280665051797,3725378024212054755,18124877567582483507,280101140564614784,2348919508316660707,1946031883573913888,4252298874686862848,1042001488312064,1261357555531448324,3473119957080351111,11598739374748562297,12926205275158320608,5010345743209733681,4264965159228684420,16377308516445270931,6072352330484996497,13068185538522331267,3406478650399454341,3612761295094553416,4842552217382392610,298051390677796164,12987050585087018052,2176680379140490307,4239632291106763574,12912826439022359102,9884981299664601907,11044765356188185572,5888486776567536018,13043926114261877830,4071785382093598547,6162435879694888069,4121419089368597189,3174777124103144249,1365810407293653753,6704453251161773396,13623210052024318641,4679342315213272528,7061098282676245775,13627908122226074327,432874918798372032,16148509818204827675,1230683111853202963,1292585877950754864,266240505533068256,16163423132951039344,94950888368627781,5638888632049738017,1964049254557294406,4887219739861385760,852783902274831427,12962578278517834354,12683858410383033411,3387556661884027313,10517875708653666314,4468099970384507360,2162542130852098529,5179364352886456807,1854]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_1 : List (List Nat) := [[w131,w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_1 : LevelN true s32_T 7 s32_d_7_1 := levelStep_fast (nl := 53) (nx := s32_x_6) (decHints s32_P 87 [7285446857362749013,2682830654958544181,17010118972517102933,5855898965760888913,4775355194088555040,6052912666631106645,1348]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7 : List (List Nat) := (s32_d_7_0 ++ s32_d_7_1)
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := (LevelN_append s32_l_7_0 s32_l_7_1)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 15 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 15) (nx := s32_x_7) (decHints s32_P 32 [1953219932610846235,4254964844028894155,953421150357879838,2178401756806647355]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 9840286813532436664
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s33_B s15_B s15_L (by decide +kernel)
def s33_Z : List SliceD := [(71777214294589695,6,[0,1,4,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[3,4,5,7,12,17,18,27],[1,2,6,8,21,22,25,26,28])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8,16,32,128,4096,131072,262144,134217728]
def s33_QM : List Nat := [2,4,64,256,2097152,4194304,33554432,67108864,268435456]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6 : List (List Nat) := [[w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [118752]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 9838941251817894128
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,16,17),(1,21,23),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s34_B s17_B s17_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[4,15,17,23,27],[0,11,16,20,21,22,25,26])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [16,32768,131072,8388608,134217728]
def s34_QM : List Nat := [1,2048,65536,1048576,2097152,4194304,33554432,67108864]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 255 5 8 256 4311810305 1099511627775 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_5 : List (List Nat) := [[w7,w0,w3,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [3040]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 9840083743991672888
def s35_R : List Nat := [0,1,2,3,4,5]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,7,23),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (64424509455,4,[5,0,1],false) := mkSlice (w := 0) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (23925373025976320,4,[5,1,2],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (13245679143948,4,[0,5,3],false) := mkSlice (w := 2) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (730144440490,5,[1,2,5],false) := mkSlice (w := 1) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (11038065953290,4,[1,5,3],false) := mkSlice (w := 1) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (18446744069414584320,5,[2,3,0,1,4],true) := mkSlice (w := 32) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (2814792717434890,4,[4,1,5],false) := mkSlice (w := 1) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (1229764173535182848,4,[2,3,5],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (3377751260921868,4,[4,0,5],false) := mkSlice (w := 2) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (365072220245,4,[5,1,2],false) := mkSlice (w := 0) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (43690,4,[2,3,1],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (868082074056920076,6,[4,0,5,3],false) := mkSlice (w := 2) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (47850746051952640,4,[1,2,5],false) := mkSlice (w := 17) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (187647121205930,7,[2,3,1,5],false) := mkSlice (w := 1) s35_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_14 : SliceProp true s35_R s35_T (18764712120593,4,[2,3,5],false) := mkSlice (w := 0) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_15 : SliceProp true s35_R s35_T (723401728380766730,6,[4,1,5,3],false) := mkSlice (w := 1) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_16 : SliceProp true s35_R s35_T (57421771435671756,6,[4,0,5,2],false) := mkSlice (w := 2) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_17 : SliceProp true s35_R s35_T (47851476196393130,7,[4,1,2,5],false) := mkSlice (w := 1) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_18 : SliceProp true s35_R s35_T (876173328588,4,[0,5,2],false) := mkSlice (w := 2) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_19 : SliceProp true s35_R s35_T (11141290,4,[4,1,2],false) := mkSlice (w := 1) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_20 : SliceProp true s35_R s35_T (255,4,[0,2,1],false) := mkSlice (w := 0) s35_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_21 : SliceProp true s35_R s35_T (1095216660735,7,[0,5,1,2],false) := mkSlice (w := 0) s35_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_22 : SliceProp true s35_R s35_T (71776119077928960,6,[0,1,5,2],false) := mkSlice (w := 16) s35_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_23 : SliceProp true s35_R s35_T (12297829382473034410,9,[4,1,2,3,5],false) := mkSlice (w := 1) s35_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_24 : SliceProp true s35_R s35_T (14757395258967641292,7,[4,0,5,2,3],false) := mkSlice (w := 2) s35_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_25 : SliceProp true s35_R s35_T (71777214294589695,9,[4,0,1,5,2],false) := mkSlice (w := 0) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_26 : SliceProp true s35_R s35_T (2459528347070365696,4,[2,3,5],false) := mkSlice (w := 17) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_27 : SliceProp true s35_R s35_T (1085102592571150095,7,[4,0,1,5,3],false) := mkSlice (w := 0) s35_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_28 : SliceProp true s35_R s35_T (18374966859414961920,5,[0,4,1,2,5],false) := mkSlice (w := 8) s35_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_29 : SliceProp true s35_R s35_T (281470681808895,9,[0,5,2,3,1],false) := mkSlice (w := 0) s35_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_30 : SliceProp true s35_R s35_T (18446462603027742720,7,[0,1,2,3,5],false) := mkSlice (w := 16) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_31 : SliceProp true s35_R s35_T (37529424241186,4,[2,3,5],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_32 : SliceProp true s35_R s35_T (4294967295,6,[0,4,2,3,1],false) := mkSlice (w := 0) s35_B s34_B s34_L (by decide +kernel)
def s35_Z : List SliceD := [(64424509455,4,[5,0,1],false),(23925373025976320,4,[5,1,2],false),(13245679143948,4,[0,5,3],false),(730144440490,5,[1,2,5],false),(11038065953290,4,[1,5,3],false),(18446744069414584320,5,[2,3,0,1,4],true),(2814792717434890,4,[4,1,5],false),(1229764173535182848,4,[2,3,5],false),(3377751260921868,4,[4,0,5],false),(365072220245,4,[5,1,2],false),(43690,4,[2,3,1],false),(868082074056920076,6,[4,0,5,3],false),(47850746051952640,4,[1,2,5],false),(187647121205930,7,[2,3,1,5],false),(18764712120593,4,[2,3,5],false),(723401728380766730,6,[4,1,5,3],false),(57421771435671756,6,[4,0,5,2],false),(47851476196393130,7,[4,1,2,5],false),(876173328588,4,[0,5,2],false),(11141290,4,[4,1,2],false),(255,4,[0,2,1],false),(1095216660735,7,[0,5,1,2],false),(71776119077928960,6,[0,1,5,2],false),(12297829382473034410,9,[4,1,2,3,5],false),(14757395258967641292,7,[4,0,5,2,3],false),(71777214294589695,9,[4,0,1,5,2],false),(2459528347070365696,4,[2,3,5],false),(1085102592571150095,7,[4,0,1,5,3],false),(18374966859414961920,5,[0,4,1,2,5],false),(281470681808895,9,[0,5,2,3,1],false),(18446462603027742720,7,[0,1,2,3,5],false),(37529424241186,4,[2,3,5],false),(4294967295,6,[0,4,2,3,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_32
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(0,1,2),(1,3,0)]),(2,[]),(3,[]),(4,[]),(2,[(1,1,2)]),(5,[(0,2,3),(1,0,1)]),(6,[]),(7,[(1,0,1)]),(8,[(3,0,1)]),(3,[(3,0,2)]),(9,[(0,1,2),(1,3,0)]),(10,[(1,0,1)]),(11,[(0,1,2),(1,4,3)]),(12,[]),(11,[(1,1,2),(2,4,0)]),(11,[]),(8,[(0,0,1),(3,3,2)]),(10,[]),(13,[]),(14,[]),(14,[(3,1,2)]),(10,[(3,1,2)]),(11,[(1,1,2),(2,4,3)]),(15,[]),(11,[(3,1,2)]),(7,[]),(11,[(1,1,2)]),(14,[(1,0,1)]),(14,[(3,0,1)]),(11,[(3,0,1)]),(9,[]),(2,[(2,1,2)]),(16,[]),(17,[]),(15,[(3,1,2)]),(1,[]),(8,[(0,0,1)]),(13,[(1,0,3),(1,4,2)]),(18,[]),(13,[(1,0,3),(2,4,2)]),(13,[(1,2,3),(1,0,2)]),(9,[(0,1,2)]),(16,[(3,0,1)]),(3,[(3,1,2)]),(15,[(1,1,2)]),(7,[(0,1,2)]),(19,[]),(1,[(0,1,2)]),(11,[(2,1,2)]),(5,[(0,2,3)]),(16,[(1,1,2)]),(1,[(3,1,2)]),(9,[(3,0,1)]),(1,[(3,0,1)]),(8,[]),(6,[(0,0,1)]),(14,[(0,1,2),(1,3,0)]),(7,[(3,1,2)]),(11,[(3,1,2),(1,4,0)]),(11,[(0,1,2)]),(17,[(1,2,3),(2,4,1)]),(17,[(1,1,3),(1,4,2)]),(20,[(0,0,2)]),(8,[(3,0,2)]),(21,[(0,0,2),(1,1,3)]),(5,[(1,0,1)]),(0,[]),(21,[]),(20,[]),(22,[]),(13,[(1,0,2),(1,0,1)]),(13,[(1,0,2),(1,0,3)]),(13,[(1,0,2),(2,4,3)]),(23,[]),(23,[(1,1,4),(2,5,3)]),(9,[(3,1,2)]),(24,[]),(21,[(0,0,2),(1,4,3)]),(15,[(2,1,2)]),(13,[(1,0,1),(1,2,3)]),(13,[(1,2,3),(1,0,3)]),(13,[(1,2,3),(2,4,0)]),(13,[(1,2,3),(2,4,1)]),(13,[(1,2,3)]),(23,[(1,2,3),(3,0,1)]),(13,[(1,0,1),(1,4,2)]),(13,[(1,0,1),(1,0,3)]),(15,[(3,0,1)]),(13,[(1,0,1),(1,4,3)]),(3,[(1,1,2)]),(16,[(0,1,2)]),(24,[(3,1,2)]),(17,[(1,1,3)]),(16,[(1,1,2),(2,4,3)]),(7,[(3,0,1)]),(17,[(1,1,3),(2,4,2)]),(15,[(1,1,2),(2,4,3)]),(16,[(2,1,2)]),(16,[(3,1,2)]),(17,[(1,1,2)]),(25,[]),(26,[(1,0,1)]),(27,[]),(22,[(3,2,3)]),(22,[(1,2,3)]),(6,[(3,0,1)]),(22,[(2,2,3)]),(19,[(3,0,1)]),(17,[(3,0,1),(1,2,3)]),(17,[(2,1,2),(2,4,3)]),(28,[(0,0,1)]),(6,[(3,0,2)]),(19,[(3,0,2)]),(17,[(1,2,3),(2,4,0)]),(13,[(1,0,2)]),(25,[(0,1,2),(1,5,4)]),(23,[(1,1,2),(1,2,3)]),(23,[(1,2,4),(1,1,2)]),(23,[(1,1,2),(1,5,4)]),(23,[(1,1,2),(2,5,4)]),(29,[(0,0,4),(3,5,1)]),(23,[(3,0,1),(1,1,4)]),(29,[(0,0,4),(1,5,1)]),(23,[(3,0,1),(1,1,2)]),(23,[(3,0,1),(3,1,4)]),(13,[(1,0,1)]),(13,[(1,0,3)]),(23,[(1,2,4),(3,0,1)]),(23,[(1,2,3),(2,1,4)]),(23,[(1,2,4),(2,1,4)]),(23,[(1,1,4)]),(23,[(1,1,4),(1,1,2)]),(25,[(0,1,2),(1,5,3)]),(23,[(1,1,4),(2,5,0)]),(23,[(1,2,3),(0,1,4)]),(23,[(3,1,4),(1,5,2)]),(23,[(1,2,4),(2,5,1)]),(23,[(3,1,4),(1,1,2)]),(23,[(1,2,3),(3,1,4)]),(23,[(1,2,4),(3,1,4)]),(25,[(0,2,4),(0,1,2)]),(23,[(1,2,3),(1,5,1)]),(25,[(1,3,4),(0,1,2)]),(25,[(0,1,2),(2,3,4)]),(23,[(1,2,4),(3,5,1)]),(23,[(1,2,4),(0,5,1)]),(28,[]),(25,[(0,2,3),(1,5,4)]),(25,[(2,2,3),(1,5,4)]),(30,[]),(30,[(2,2,4)]),(29,[(1,2,3),(1,1,2)]),(25,[(3,0,2),(1,3,4)]),(25,[(3,0,2),(2,3,4)]),(29,[]),(31,[]),(32,[]),(5,[]),(25,[(2,2,3),(2,5,4)]),(25,[(2,2,4),(2,5,3)]),(25,[(1,3,4),(3,5,2)]),(25,[(1,3,4),(2,2,3)]),(25,[(1,3,4)]),(25,[(1,3,4),(0,5,2)]),(25,[(1,3,4),(2,5,0)]),(29,[(0,0,4),(1,5,2)]),(23,[(1,1,2)]),(29,[(3,2,4),(0,5,0)]),(25,[(0,1,2),(2,5,0)]),(23,[(2,1,4)]),(23,[(3,1,4)]),(23,[(0,1,4)]),(25,[(0,1,2),(3,5,3)]),(29,[(0,2,4),(0,0,4)]),(29,[(2,2,4),(0,0,4)]),(29,[(0,0,4)]),(29,[(1,1,4),(0,0,4)]),(29,[(3,1,4),(0,0,4)]),(25,[(0,1,2),(2,2,3)]),(29,[(1,2,3),(0,0,4)]),(29,[(1,1,2),(0,0,4)]),(29,[(2,1,2),(0,0,4)]),(25,[(0,2,4),(1,5,3)]),(29,[(1,2,4),(0,5,0)]),(29,[(1,2,4),(1,2,3)]),(23,[(1,1,2),(2,5,0)]),(26,[]),(29,[(1,2,4),(2,5,1)]),(29,[(2,2,4),(1,5,3)]),(29,[(2,2,4),(1,5,1)]),(25,[(0,2,4)]),(29,[(2,2,4),(1,2,3)]),(30,[(1,2,4)]),(29,[(1,1,2)]),(30,[(3,2,4)]),(23,[(3,2,4),(3,0,1)]),(23,[(0,1,4),(1,5,2)]),(29,[(1,1,4),(0,5,0)]),(29,[(1,1,4),(2,5,3)]),(23,[(2,1,4),(1,5,2)]),(29,[(2,1,4),(3,5,0)]),(23,[(3,1,4),(1,5,0)]),(23,[(1,2,3),(3,5,1)]),(25,[(2,3,4)]),(23,[(1,2,3),(1,2,4)]),(25,[(0,3,4)]),(29,[(3,1,2),(1,2,3)]),(23,[(1,2,3),(1,5,4)]),(29,[(1,2,3),(1,5,1)]),(23,[(1,2,3),(3,5,4)]),(29,[(1,2,3),(3,5,1)]),(25,[(3,3,4)]),(29,[(3,1,2),(1,5,3)]),(25,[(2,3,4),(3,5,2)]),(25,[(0,1,2)]),(29,[(1,2,4)]),(23,[(2,1,2)]),(25,[(2,2,4)]),(29,[(2,2,4)]),(23,[(3,0,1)]),(25,[(3,0,2)]),(25,[(0,2,3)]),(29,[(0,1,4)]),(29,[(1,1,4)]),(25,[(2,2,3)]),(29,[(3,1,4)]),(23,[(1,2,3)]),(29,[(1,2,3)]),(23,[(3,2,4)]),(23,[(1,2,4)]),(29,[(3,1,2)]),(29,[(2,1,2)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,4,5,12,19,23,27,28,29,31,32,33,34,49,50,51,55,59,63],[0,1,2,6,7,8,9,10,11,14,15,17,18,22,24,25,26,30,35,37,38,39,40,41,42,43,44,45,46,47,52,54,57,58,60,61,62])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,16,32,4096,524288,8388608,134217728,268435456,536870912,2147483648,4294967296,8589934592,17179869184,562949953421312,1125899906842624,2251799813685248,36028797018963968,576460752303423488,9223372036854775808]
def s35_QM : List Nat := [1,2,4,64,128,256,512,1024,2048,16384,32768,131072,262144,4194304,16777216,33554432,67108864,1073741824,34359738368,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,4503599627370496,18014398509481984,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 233 233 137438953471 19 37 137438953472 (ofL [137438953473,2251799813701632,268435456,4398046511136,72057594038452224,8589934592,140737488356352,16777216,274877906946,4503599627403264,536870912,64]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[16,20,7,24,77,55,47,103,2,8,33,31,4,26,157,27],[30,0,70,67,19,25,34,150,36,18,50,3,74,23,6,101],[49,68,60,9,21,155,51,66,64,39,147,163,14,15,69,156],[13,59,43,92,75,79,158,131,152,238,12,105,237,240,249,241],[242,239,245,22,28,107,149,234,244,248,37,133,230,233,235,236],[292,294,335,243,251,35,312,42,143,194,29,272,276,298,304,307],[316,334,45,359,366,390,404,85,93,128,246,250,275,277,309,310],[389,443,170,5,252,253,256,259,260,267,273,287,40,303,308,313],[348,349,354,360,363,365,367,424,425,428,116,148,153,193,204,11],[247,258,262,266,38,274,282,286,289,291,293,297,299,332,338,340],[341,356,369,370,377,387,391,393,396,403,409,429,208,255,257,261],[263,265,279,280,281,285,288,290,295,296,300,301,302,306,315,320],[324,325,346,357,368,374,380,383,385,388,394,395,401,405,407,419],[427,431,76,83,674,164,176,205,210,220,227,254,271,278,283,323],[337,339,343,352,372,378,386,400,412,420,423,426,430,432,460,484],[94,686,717,766,117,161,167,172,183,229,264,268,270,284,305,311],[318,322,327,329,333,48,336,342,345,351,355]]
def s35_d_3 : List (List Nat) := [[w161,w118,w6,w2],[w63,w11,w1,w26],[w162,w40,w4,w2],[w31,w40,w4,w2],[w4,w6,w98,w23],[w4,w6,w398,w2],[w399,w4,w6,w2],[w85,w4,w6,w23],[w85,w64,w6,w2],[w4,w400,w6,w2],[w40,w63,w6,w2],[w4,w6,w401,w119],[w9,w63,w3,w26],[w4,w6,w277,w140],[w4,w6,w402,w26],[w31,w4,w106,w2],[w107,w4,w108,w2],[w31,w4,w163,w2],[w31,w107,w4,w2],[w403,w35,w1,w119],[w4,w219,w1,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [16834411]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 21 = s35_d_3.length := rfl
def s35_d_4_0 : List (List Nat) := [[w4,w65,w6,w2,w25],[w4,w0,w6,w278,w2],[w27,w4,w65,w6,w2],[w43,w4,w65,w3,w2],[w31,w15,w0,w11,w2],[w27,w31,w4,w0,w1],[w30,w12,w11,w6,w2],[w30,w12,w11,w5,w8],[w27,w12,w15,w0,w6],[w220,w57,w4,w5,w1],[w183,w4,w99,w1,w2],[w4,w11,w99,w1,w24],[w43,w4,w11,w1,w24],[w4,w11,w404,w1,w24],[w279,w11,w5,w1,w24],[w15,w94,w11,w6,w2],[w30,w4,w6,w2,w25],[w27,w30,w4,w6,w2],[w161,w4,w0,w6,w2],[w161,w0,w11,w6,w2],[w15,w118,w6,w2,w25],[w27,w15,w118,w6,w2],[w27,w57,w15,w0,w6],[w280,w0,w11,w6,w2],[w184,w0,w11,w6,w2],[w14,w221,w4,w1,w2],[w14,w4,w11,w1,w26],[w281,w11,w6,w1,w26],[w405,w4,w6,w1,w2],[w27,w14,w4,w37,w1],[w63,w37,w11,w1,w2],[w184,w0,w11,w5,w2],[w282,w15,w0,w3,w5],[w43,w15,w0,w3,w53],[w43,w15,w118,w3,w2],[w43,w30,w4,w3,w2],[w4,w65,w6,w2,w185],[w222,w4,w65,w6,w2],[w283,w4,w65,w3,w2],[w40,w4,w6,w2,w55],[w223,w40,w4,w5,w2],[w141,w40,w4,w3,w2],[w9,w4,w6,w55,w23],[w9,w4,w6,w2,w186],[w9,w162,w13,w4,w2],[w9,w406,w4,w3,w2],[w4,w65,w6,w55,w8],[w162,w4,w65,w3,w2],[w4,w65,w3,w284,w2],[w40,w4,w6,w56,w2],[w9,w4,w6,w224,w2],[w9,w4,w6,w56,w23],[w40,w4,w6,w2,w10],[w36,w40,w4,w5,w2],[w22,w40,w4,w3,w2],[w4,w3,w5,w98,w23],[w13,w4,w6,w98,w2],[w9,w4,w6,w23,w10],[w9,w4,w6,w2,w187],[w9,w31,w13,w4,w2],[w9,w95,w4,w3,w2],[w4,w0,w6,w98,w8],[w4,w65,w6,w10,w8],[w31,w4,w65,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4_0 : LevelN true s35_T 4 s35_d_4_0 := levelStep_fast (nl := 21) (nx := s35_x_3) (decHints s35_P 45 [2241399012300914888,13904498572185575922,4593939666329287787,17350329646164216968,17082418249188776753,296970314826445071]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_d_4_1 : List (List Nat) := [[w4,w65,w3,w50,w2],[w40,w12,w4,w6,w2],[w85,w4,w3,w5,w23],[w13,w85,w4,w6,w2],[w9,w75,w4,w6,w2],[w9,w12,w64,w6,w2],[w9,w12,w4,w6,w23],[w85,w4,w0,w6,w8],[w4,w3,w5,w407,w24],[w188,w9,w4,w6,w2],[w40,w4,w6,w225,w2],[w40,w4,w3,w408,w2],[w285,w40,w4,w6,w2],[w40,w4,w6,w2,w186],[w409,w40,w4,w3,w2],[w188,w40,w4,w6,w2],[w40,w4,w286,w6,w2],[w40,w4,w6,w35,w2],[w40,w4,w6,w2,w21],[w14,w40,w4,w6,w2],[w226,w9,w4,w6,w2],[w9,w4,w6,w2,w119],[w9,w4,w6,w119],[w13,w4,w6,w189,w2],[w9,w4,w82,w6,w2],[w9,w120,w4,w6,w2],[w9,w13,w63,w6,w2],[w9,w4,w6,w26,w8],[w9,w14,w4,w3,w26],[w4,w3,w6,w277,w26],[w9,w4,w6,w26,w140],[w9,w121,w4,w6,w2],[w9,w63,w37,w3,w2],[w4,w65,w6,w190,w2],[w34,w4,w65,w6,w2],[w4,w86,w1,w2,w23],[w4,w66,w219,w1,w2],[w13,w122,w6,w1,w2],[w15,w4,w6,w23,w10],[w4,w106,w6,w2,w10],[w36,w4,w106,w5,w2],[w22,w4,w106,w3,w2],[w15,w64,w6,w2,w10],[w15,w4,w6,w2,w187],[w31,w13,w15,w4,w2],[w95,w15,w4,w3,w2],[w31,w4,w64,w1,w2],[w4,w82,w6,w1,w10],[w120,w4,w6,w1,w10],[w42,w13,w4,w108,w2],[w227,w4,w6,w1,w2],[w31,w13,w4,w51,w2],[w42,w31,w13,w4,w2],[w31,w227,w4,w1,w2],[w4,w6,w163,w2,w10],[w107,w4,w6,w2,w10],[w107,w4,w6,w2],[w36,w95,w4,w1,w2],[w36,w4,w5,w163,w2],[w36,w107,w4,w5,w2],[w31,w228,w4,w1,w2],[w36,w227,w4,w1,w2],[w95,w4,w3,w51,w2],[w42,w95,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4_1 : LevelN true s35_T 4 s35_d_4_1 := levelStep_fast (nl := 21) (nx := s35_x_3) (decHints s35_P 74 [1099148853916055055,1953191085875355890,14060011506264281529,11533139999817273232,18234870350995221355,15573320315807173701,10112269119735140239,1111099522384596876,16208672828432642286,10515974657330442812,286294346364316476,248095]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_d_4_2 : List (List Nat) := [[w22,w4,w3,w163,w2],[w22,w107,w4,w3,w2],[w31,w95,w4,w1,w2],[w410,w95,w4,w3,w1],[w30,w4,w6,w10,w8],[w31,w30,w4,w3,w2],[w31,w4,w3,w1,w26],[w121,w4,w6,w1,w10],[w34,w38,w6,w1,w10],[w83,w4,w6,w10,w8],[w4,w164,w6,w10,w8],[w83,w4,w6,w2,w25],[w4,w164,w6,w2,w25],[w83,w31,w4,w3,w2],[w31,w4,w164,w3,w2],[w31,w4,w3,w1,w411],[w229,w31,w4,w0,w1],[w83,w43,w4,w3,w2],[w43,w4,w164,w3,w2],[w83,w4,w3,w50,w2],[w4,w164,w3,w50,w2],[w22,w412,w4,w3,w2],[w30,w4,w3,w50,w2],[w123,w4,w44,w6,w1],[w30,w4,w44,w6,w2],[w4,w44,w6,w1,w26],[w75,w4,w6,w49,w2],[w12,w4,w6,w49,w23],[w4,w6,w49,w2,w23],[w75,w96,w4,w6,w2],[w12,w96,w4,w6,w23],[w12,w287,w4,w6,w1],[w12,w15,w4,w6,w23],[w12,w4,w106,w6,w2],[w75,w15,w4,w6,w2],[w75,w4,w6,w230,w2],[w75,w413,w4,w6,w2],[w226,w12,w4,w6,w1],[w4,w6,w414,w1,w2],[w12,w4,w6,w1,w119],[w4,w415,w6,w1,w2],[w12,w4,w82,w6,w1],[w120,w12,w4,w6,w1],[w191,w4,w3,w1,w26],[w30,w12,w4,w6,w8],[w4,w6,w231,w1,w8],[w14,w4,w3,w231,w1],[w121,w12,w4,w6,w1],[w4,w6,w1,w56,w23],[w4,w6,w1,w224,w2],[w4,w6,w230,w2,w23],[w142,w4,w6,w2,w23],[w4,w6,w143,w1,w23],[w4,w6,w416,w1,w2],[w4,w6,w192,w1,w23],[w4,w6,w417,w1,w2],[w4,w35,w1,w2,w119],[w4,w35,w1,w119],[w4,w82,w35,w1,w2],[w162,w13,w4,w1,w2],[w193,w64,w6,w1,w2],[w41,w4,w82,w6,w2],[w288,w4,w82,w6,w2],[w41,w14,w13,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4_2 : LevelN true s35_T 4 s35_d_4_2 := levelStep_fast (nl := 21) (nx := s35_x_3) (decHints s35_P 38 [3246112626653130815,1005126877084454668,1038961982132349712,1006195248171758687,1038966680704740112]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_d_4_3 : List (List Nat) := [[w63,w64,w6,w1,w2],[w226,w14,w4,w6,w1],[w184,w0,w3,w35,w2],[w4,w35,w1,w26,w8],[w4,w35,w1,w26,w140],[w4,w3,w219,w1,w26],[w4,w37,w143,w1,w8],[w34,w4,w6,w1,w26],[w4,w63,w3,w1,w26],[w14,w4,w60,w1,w26],[w144,w14,w4,w3,w26],[w4,w418,w6,w1,w26],[w419,w4,w6,w1,w26],[w30,w34,w4,w6,w2],[w34,w4,w420,w6,w2],[w289,w34,w4,w6,w2],[w76,w30,w4,w3,w2],[w76,w290,w4,w3,w2],[w45,w48,w14,w19,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4_3 : LevelN true s35_T 4 s35_d_4_3 := levelStep_fast (nl := 21) (nx := s35_x_3) (decHints s35_P 15 [6891622157249470315,2814680454290949620,8811]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_d_4 : List (List Nat) := ((s35_d_4_0 ++ s35_d_4_1) ++ (s35_d_4_2 ++ s35_d_4_3))
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := (LevelN_append (LevelN_append s35_l_4_0 s35_l_4_1) (LevelN_append s35_l_4_2 s35_l_4_3))
def s35_x_4 := toC16 s35_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_4 : 211 = s35_d_4.length := by decide +kernel
def s35_d_5_0 : List (List Nat) := [[w9,w4,w0,w6,w2,w25],[w27,w9,w4,w0,w6,w2],[w9,w4,w0,w3,w99,w2],[w4,w0,w3,w5,w278,w2],[w9,w43,w4,w0,w3,w2],[w421,w4,w0,w3,w5,w2],[w15,w0,w11,w6,w2,w10],[w15,w0,w11,w5,w10,w8],[w36,w15,w0,w11,w5,w2],[w22,w15,w0,w3,w11,w2],[w27,w4,w0,w6,w1,w10],[w31,w4,w0,w11,w1,w2],[w27,w36,w4,w0,w5,w1],[w4,w0,w3,w99,w1,w10],[w22,w4,w0,w3,w53,w1],[w27,w22,w4,w0,w3,w1],[w15,w0,w44,w11,w5,w2],[w30,w12,w3,w11,w5,w2],[w12,w15,w0,w11,w6,w2],[w12,w15,w0,w11,w5,w8],[w27,w12,w15,w0,w3,w5],[w27,w12,w4,w0,w6,w1],[w4,w11,w5,w1,w2,w422],[w220,w4,w11,w5,w1,w2],[w183,w4,w53,w5,w1,w2],[w57,w183,w4,w5,w1,w2],[w4,w53,w11,w5,w1,w24],[w4,w11,w5,w1,w24,w25],[w27,w4,w11,w5,w1,w24],[w57,w4,w11,w5,w1,w24],[w4,w232,w11,w5,w1,w2],[w4,w11,w5,w1,w24,w77],[w67,w4,w11,w5,w1,w24],[w4,w11,w5,w35,w1,w24],[w145,w4,w11,w5,w1,w24],[w4,w232,w11,w5,w1,w24],[w220,w4,w11,w5,w1,w24],[w4,w11,w5,w1,w24,w146],[w147,w4,w11,w5,w1,w24],[w4,w18,w11,w99,w1,w2],[w228,w4,w11,w5,w1,w2],[w43,w4,w18,w11,w1,w2],[w27,w57,w4,w18,w5,w1],[w4,w423,w11,w5,w1,w2],[w4,w194,w11,w5,w1,w2],[w15,w3,w94,w11,w5,w2],[w4,w94,w11,w6,w1,w2],[w4,w94,w5,w6,w1,w2],[w4,w94,w6,w1,w2],[w4,w94,w5,w1,w2,w8],[w4,w3,w94,w424,w1,w2],[w425,w4,w3,w94,w1,w2],[w16,w15,w11,w5,w6,w2],[w16,w15,w11,w6,w2],[w16,w15,w11,w5,w2,w8],[w16,w15,w3,w5,w35,w2],[w16,w145,w15,w3,w5,w2],[w4,w3,w5,w291,w1,w2],[w30,w4,w11,w6,w2],[w15,w4,w0,w6,w2,w25],[w27,w15,w4,w0,w6,w2],[w15,w0,w53,w11,w6,w2],[w15,w0,w11,w6,w2,w25],[w27,w15,w0,w11,w6,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_0 : LevelN true s35_T 5 s35_d_5_0 := levelStep_fast (nl := 211) (nx := s35_x_4) (decHints s35_P 140 [16947592614356513311,9299803055463337883,1147715290223546609,13325448704071488193,17730420062941044977,5833077359344941120,1092882470125142515,12764134765641804567,17487853322989925106,1086270275562835841,10529014854293053694,11389489665031745311,13284241481204795499,868175415149114081,12738592019132445455,7713418989334163889,13335423170172418367,41880305]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_1 : List (List Nat) := [[w57,w15,w0,w11,w6,w2],[w15,w0,w11,w6,w2,w21],[w14,w15,w0,w11,w6,w2],[w221,w4,w11,w6,w1,w2],[w221,w4,w6,w1,w2],[w4,w11,w6,w1,w2,w26],[w4,w11,w6,w1,w26],[w4,w37,w6,w1,w2,w25],[w27,w4,w37,w6,w1,w2],[w14,w4,w37,w11,w1,w2],[w4,w0,w124,w6,w2,w25],[w27,w4,w0,w124,w6,w2],[w84,w4,w0,w6,w2,w25],[w27,w84,w4,w0,w6,w2],[w4,w118,w6,w1,w2,w25],[w27,w4,w0,w6,w1,w25],[w34,w0,w6,w1,w2,w25],[w4,w292,w6,w1,w2,w25],[w4,w0,w109,w1,w2,w25],[w31,w4,w0,w1,w2,w25],[w4,w0,w6,w233,w2,w25],[w165,w4,w0,w6,w2,w25],[w27,w4,w118,w6,w1,w2],[w27,w57,w4,w0,w6,w1],[w27,w4,w0,w6,w1,w21],[w27,w14,w4,w0,w6,w1],[w193,w0,w11,w6,w1,w2],[w63,w0,w11,w6,w1,w2],[w4,w0,w426,w6,w1,w2],[w30,w4,w11,w5,w2,w8],[w15,w38,w11,w5,w2,w8],[w15,w0,w5,w35,w2,w8],[w145,w15,w0,w5,w2,w8],[w15,w0,w53,w11,w5,w8],[w27,w15,w0,w11,w5,w8],[w15,w0,w11,w5,w2,w21],[w110,w15,w0,w11,w5,w2],[w34,w38,w11,w5,w1,w2],[w4,w0,w86,w1,w2,w8],[w84,w4,w0,w3,w99,w2],[w84,w43,w4,w0,w3,w2],[w427,w4,w0,w3,w5,w2],[w15,w0,w3,w11,w99,w2],[w15,w0,w3,w53,w5,w25],[w282,w4,w0,w3,w5,w1],[w43,w4,w0,w3,w53,w1],[w161,w0,w3,w11,w5,w2],[w43,w15,w0,w3,w11,w2],[w43,w4,w0,w3,w124,w2],[w27,w43,w4,w0,w3,w1],[w43,w4,w118,w3,w1,w2],[w30,w4,w3,w5,w2,w25],[w161,w4,w0,w3,w5,w2],[w43,w15,w4,w0,w3,w2],[w43,w4,w292,w3,w1,w2],[w43,w4,w0,w3,w233,w2],[w165,w43,w4,w0,w3,w2],[w27,w57,w15,w0,w3,w5],[w27,w30,w4,w3,w5,w2],[w27,w4,w0,w6,w1,w77],[w27,w67,w4,w0,w6,w1],[w280,w0,w3,w11,w5,w2],[w9,w4,w0,w6,w2,w185],[w222,w9,w4,w0,w6,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_1 : LevelN true s35_T 5 s35_d_5_1 := levelStep_fast (nl := 211) (nx := s35_x_4) (decHints s35_P 170 [4555375297047530303,7720016445240346776,4340399748410414777,12854947452148064914,2461536195456328646,7719894150389787545,9168368676676813769,6875685976077515940,12733957687014835190,18023385624054834161,3223410805781016737,17564231226272827629,6337041551820829223,12807973392786465008,15758131238726007793,7491842880156120533,18320380471866161247,17348727273838079365,2879628705445944076,16119507569254350619,1989023665409]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_2 : List (List Nat) := [[w9,w4,w0,w3,w428,w2],[w9,w283,w4,w0,w3,w2],[w40,w4,w3,w5,w2,w55],[w9,w4,w3,w5,w55,w23],[w9,w4,w3,w5,w2,w186],[w9,w13,w4,w6,w2,w55],[w9,w223,w13,w4,w5,w2],[w9,w141,w13,w4,w3,w2],[w9,w141,w4,w3,w2,w58],[w9,w4,w0,w6,w55,w8],[w9,w162,w4,w0,w3,w2],[w9,w141,w4,w125,w3,w2],[w9,w4,w0,w3,w284,w2],[w40,w4,w3,w5,w56,w2],[w9,w4,w3,w5,w224,w2],[w9,w4,w3,w5,w56,w23],[w9,w13,w4,w6,w56,w2],[w9,w4,w0,w6,w293,w2],[w9,w4,w0,w6,w56,w8],[w22,w4,w0,w3,w98,w2],[w40,w4,w3,w5,w2,w10],[w13,w4,w3,w5,w98,w2],[w9,w4,w3,w5,w23,w10],[w9,w4,w3,w5,w2,w187],[w9,w13,w4,w6,w2,w10],[w9,w36,w13,w4,w5,w2],[w9,w22,w13,w4,w3,w2],[w4,w0,w3,w6,w98,w2],[w9,w4,w0,w6,w10,w8],[w9,w31,w4,w0,w3,w2],[w4,w0,w3,w5,w98,w8],[w9,w22,w4,w3,w2,w58],[w9,w22,w4,w125,w3,w2],[w9,w4,w0,w3,w50,w2],[w9,w4,w0,w44,w6,w2],[w40,w12,w4,w3,w5,w2],[w13,w85,w4,w3,w5,w2],[w9,w75,w4,w3,w5,w2],[w9,w12,w64,w3,w5,w2],[w9,w12,w4,w3,w5,w23],[w9,w13,w12,w4,w6,w2],[w85,w4,w0,w3,w6,w2],[w9,w12,w4,w0,w6,w8],[w85,w4,w0,w3,w5,w8],[w28,w85,w4,w0,w3,w5],[w9,w4,w3,w5,w24,w77],[w9,w67,w4,w3,w5,w24],[w9,w4,w3,w5,w24,w146],[w9,w147,w4,w3,w5,w24],[w9,w4,w194,w3,w5,w2],[w188,w9,w4,w3,w5,w2],[w9,w40,w4,w6,w2],[w285,w40,w4,w3,w5,w2],[w40,w4,w3,w5,w2,w186],[w188,w40,w4,w3,w5,w2],[w40,w4,w286,w3,w5,w2],[w40,w4,w6,w2],[w9,w4,w6,w2,w23],[w9,w13,w4,w6,w225,w2],[w9,w4,w64,w6,w2],[w9,w4,w195,w6,w2],[w9,w13,w4,w6,w35,w2],[w9,w13,w4,w6,w2,w21],[w9,w14,w13,w4,w6,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_2 : LevelN true s35_T 5 s35_d_5_2 := levelStep_fast (nl := 211) (nx := s35_x_4) (decHints s35_P 237 [18360963591058862059,1436700624215424933,2593861334118543663,9154833920467597919,1988330504419049351,12947767508176927583,9195396680818437361,9157208168416539066,16569112224409310715,2010290434671804315,6846866850323963788,15561660269206655487,1108432317774267935,13357553145190871240,17397284474271507185,17417989176132460535,10374026550968413976,18012129952032944560,14920763053536653106,3427768948427004691,6583055361433504916,1957079222460357403,1458941973582781201,6576657467722092351,4579197853063912283,11753824677173085171,4105244570059512009,17496225006147153804,10368960141561409298,2263976843519584448,871720910084747468,872321546381582092,10142652546608275212,10156494526236859163,919287063628603276,3392369373603664783,603789946101]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_3 : List (List Nat) := [[w16,w9,w4,w6,w2,w8],[w9,w4,w3,w6,w2,w26],[w9,w4,w3,w6,w26],[w9,w4,w37,w6,w2,w8],[w9,w14,w4,w37,w3,w2],[w9,w4,w0,w6,w190,w2],[w9,w34,w4,w0,w6,w2],[w9,w4,w38,w6,w2,w8],[w4,w0,w3,w6,w189,w2],[w9,w78,w4,w0,w6,w2],[w9,w63,w0,w3,w6,w2],[w9,w4,w0,w60,w6,w2],[w4,w0,w3,w5,w189,w2],[w9,w429,w4,w0,w3,w2],[w9,w76,w4,w0,w3,w2],[w9,w63,w0,w3,w5,w2],[w4,w66,w5,w1,w2,w23],[w13,w4,w66,w86,w1,w2],[w13,w4,w86,w1,w2],[w4,w66,w86,w1,w2,w58],[w4,w232,w66,w5,w1,w2],[w172,w4,w66,w86,w1,w2],[w4,w3,w166,w1,w2,w23],[w22,w122,w0,w3,w1,w2],[w430,w122,w0,w3,w1,w2],[w13,w122,w3,w5,w1,w2],[w122,w0,w3,w6,w1,w2],[w13,w68,w6,w1,w2,w10],[w4,w234,w3,w431,w1,w2],[w4,w234,w6,w1,w2],[w68,w4,w6,w1,w2,w23],[w13,w4,w6,w86,w1,w2],[w294,w123,w4,w3,w1,w2],[w432,w4,w6,w1,w2,w8],[w13,w12,w6,w1,w2,w10],[w16,w12,w3,w6,w1,w10],[w12,w0,w6,w1,w10,w8],[w22,w4,w3,w5,w1,w24],[w22,w4,w3,w1,w24],[w4,w194,w3,w5,w1,w10],[w4,w3,w433,w1,w2,w10],[w4,w18,w109,w1,w2,w10],[w15,w4,w3,w5,w23,w10],[w4,w6,w1,w23,w10],[w4,w106,w3,w5,w2,w10],[w13,w15,w4,w6,w2,w10],[w36,w13,w15,w4,w5,w2],[w22,w13,w15,w4,w3,w2],[w4,w64,w6,w1,w2,w10],[w4,w195,w6,w1,w2,w10],[w4,w6,w1,w2,w187],[w13,w4,w6,w1,w10,w21],[w14,w13,w4,w6,w1,w10],[w13,w4,w108,w1,w2,w10],[w13,w4,w6,w1,w2,w235],[w31,w13,w4,w6,w1,w2],[w31,w13,w4,w1,w2,w10],[w31,w13,w4,w1,w2],[w13,w4,w6,w51,w2,w10],[w42,w13,w4,w6,w2,w10],[w42,w13,w4,w6,w2],[w22,w36,w13,w4,w1,w2],[w36,w13,w4,w5,w51,w2],[w42,w36,w13,w4,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_3 : LevelN true s35_T 5 s35_d_5_3 := levelStep_fast (nl := 211) (nx := s35_x_4) (decHints s35_P 238 [9695998812354500024,17926791524899484905,4746610348265344124,2159694341171828936,17896050659326818468,12649499249363323976,1117167279629241588,11249813292469659384,6744438541001060189,7130938904422240093,17436004717818163004,13975736971862405938,8283030368875035679,16288955536959613996,8210466384472946236,13996250017166784287,12617886533691884067,17807069081392053957,6266036964584004422,14316722168204686767,13502857227650872499,12955376594506665755,2577678446347662283,4351090557772648927,10498671904191332924,17676395699671618015,3205141003326578532,14902219806566267948,1984672729121534915,17499128841546579004,17499067421575157277,14939837783310417068,105867007]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_4 : List (List Nat) := [[w36,w228,w4,w5,w1,w2],[w31,w36,w13,w4,w1,w2],[w36,w4,w64,w5,w1,w2],[w95,w4,w3,w1,w2,w10],[w22,w13,w4,w3,w51,w2],[w42,w22,w13,w4,w3,w2],[w22,w95,w4,w3,w1,w2],[w95,w4,w3,w1,w2],[w31,w22,w13,w4,w1,w2],[w22,w4,w64,w3,w1,w2],[w4,w3,w5,w163,w2,w10],[w107,w4,w3,w5,w2,w10],[w107,w4,w3,w5,w2],[w22,w4,w0,w3,w295,w2],[w16,w31,w4,w3,w1,w2],[w16,w4,w3,w236,w1,w2],[w16,w4,w3,w50,w1,w2],[w16,w4,w3,w108,w1,w10],[w16,w31,w4,w3,w1,w10],[w16,w4,w3,w236,w1,w10],[w16,w4,w3,w236,w1],[w16,w4,w3,w109,w1,w10],[w16,w4,w109,w1,w10],[w16,w4,w3,w50,w1,w10],[w30,w4,w3,w6,w2,w10],[w15,w4,w0,w6,w10,w8],[w31,w15,w4,w0,w3,w2],[w4,w3,w6,w1,w10,w26],[w4,w37,w6,w1,w10,w8],[w14,w4,w37,w3,w1,w10],[w31,w4,w37,w3,w1,w2],[w34,w0,w6,w1,w2,w10],[w31,w4,w0,w1,w2,w8],[w42,w4,w0,w6,w2,w8],[w126,w0,w6,w1,w10,w8],[w34,w0,w6,w1,w10,w8],[w4,w38,w6,w1,w10,w8],[w4,w0,w108,w1,w10,w8],[w31,w4,w0,w1,w10,w8],[w4,w0,w6,w51,w10,w8],[w42,w4,w0,w6,w10,w8],[w4,w0,w108,w1,w2,w25],[w4,w0,w6,w51,w2,w25],[w42,w4,w0,w6,w2,w25],[w78,w4,w0,w6,w1,w10],[w4,w0,w60,w6,w1,w10],[w42,w4,w0,w3,w108,w2],[w434,w4,w0,w6,w1,w2],[w4,w0,w50,w6,w1,w2],[w31,w4,w0,w3,w51,w2],[w42,w31,w4,w0,w3,w2],[w31,w4,w435,w3,w1,w2],[w31,w4,w0,w50,w1,w2],[w83,w4,w3,w6,w2,w10],[w30,w4,w3,w5,w10,w8],[w34,w38,w3,w5,w1,w10],[w4,w0,w109,w1,w10,w8],[w83,w4,w3,w5,w10,w8],[w22,w4,w0,w296,w3,w1],[w28,w30,w4,w3,w5,w10],[w28,w4,w0,w109,w1,w10],[w83,w28,w4,w3,w5,w10],[w43,w4,w0,w3,w51,w2],[w42,w43,w4,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_4 : LevelN true s35_T 5 s35_d_5_4 := levelStep_fast (nl := 211) (nx := s35_x_4) (decHints s35_P 146 [8860989935604185231,9437380443068378363,9582078770108298575,13588752949618996815,3212473221148074463,18361121924660049839,3521646626830521885,2158403856519011828,4376421505574972694,3521642345226362668,5984715071728848373,18141277494616338655,18036796620883038116,17454921849129596978,17492589598746438580,8011108906890443956,2159624398524086007,15044444922712960311,16093062606815174130,12174724029277075504,14443570861719384543,10334384122338711282,17479329926668723450,8205465022098174342,11]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_5 : List (List Nat) := [[w83,w4,w3,w5,w2,w25],[w36,w4,w0,w109,w1,w2],[w36,w4,w0,w50,w1,w2],[w83,w36,w4,w3,w5,w2],[w36,w30,w4,w3,w5,w2],[w22,w4,w125,w3,w51,w2],[w42,w22,w4,w125,w3,w2],[w4,w0,w3,w50,w51,w2],[w42,w4,w0,w3,w50,w2],[w22,w30,w4,w3,w2,w10],[w22,w85,w4,w0,w3,w2],[w22,w436,w4,w0,w3,w2],[w83,w22,w4,w3,w2,w10],[w83,w22,w4,w3,w2],[w22,w15,w4,w125,w3,w2],[w229,w22,w4,w0,w3,w1],[w15,w4,w0,w3,w50,w2],[w4,w437,w3,w50,w1,w2],[w4,w0,w3,w438,w50,w1],[w229,w4,w0,w3,w50,w1],[w22,w30,w4,w3,w2],[w69,w13,w12,w6,w1,w2],[w297,w4,w6,w1,w2],[w13,w4,w6,w298,w1,w2],[w69,w34,w0,w6,w1,w2],[w4,w0,w44,w6,w49,w2],[w96,w4,w0,w44,w6,w2],[w123,w4,w3,w44,w5,w1],[w16,w12,w4,w44,w6,w1],[w4,w299,w44,w6,w1,w2],[w30,w4,w3,w44,w5,w2],[w15,w4,w0,w44,w6,w2],[w16,w4,w44,w6,w1,w2],[w4,w37,w44,w6,w1,w2],[w75,w4,w3,w5,w49,w2],[w12,w4,w3,w5,w49,w23],[w13,w12,w4,w6,w49,w2],[w12,w4,w0,w6,w49,w8],[w4,w3,w5,w49,w2,w23],[w13,w4,w6,w49,w2],[w4,w0,w6,w49,w2,w8],[w4,w3,w196,w5,w1,w77],[w67,w4,w3,w196,w5,w1],[w4,w3,w5,w300,w1,w24],[w4,w439,w3,w5,w1,w2],[w237,w4,w3,w5,w1,w24],[w12,w4,w194,w3,w5,w1],[w12,w75,w4,w6,w1,w2],[w12,w4,w6,w1,w2,w23],[w12,w96,w4,w3,w5,w23],[w12,w287,w4,w3,w5,w1],[w12,w15,w4,w3,w5,w23],[w12,w4,w6,w1,w23],[w13,w12,w96,w4,w6,w2],[w12,w4,w106,w3,w5,w2],[w13,w12,w15,w4,w6,w2],[w75,w4,w6,w1,w2],[w12,w4,w64,w6,w1,w2],[w12,w4,w195,w6,w1,w2],[w13,w4,w6,w238,w1,w2],[w191,w13,w4,w6,w1,w2],[w13,w12,w4,w6,w1,w21],[w14,w13,w12,w4,w6,w1],[w16,w12,w4,w6,w1,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_5 : LevelN true s35_T 5 s35_d_5_5 := levelStep_fast (nl := 211) (nx := s35_x_4) (decHints s35_P 152 [17348616383392053403,10348325324201069736,926506342399024635,10346736958967446415,3428079960025971644,2242394336511865798,12718692048626543980,13473116056907143418,13731314352878757626,15685183015927150289,3561622843511624694,18066805249250890027,9808272018657516371,18342917513840884607,17460393047861878710,10309215977496058786,11340001187662072319,3735768865232276284,1987014582677860511,14929294088428450191,13390061448521773498,8944762866646507297,171]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_6 : List (List Nat) := [[w294,w12,w123,w4,w3,w1],[w12,w123,w4,w3,w6,w1],[w4,w0,w440,w6,w1,w2],[w191,w4,w37,w3,w1,w2],[w12,w96,w4,w0,w6,w8],[w30,w12,w4,w3,w6,w2],[w12,w15,w4,w0,w6,w8],[w4,w3,w6,w231,w1,w2],[w12,w4,w3,w6,w1,w26],[w12,w4,w37,w6,w1,w8],[w14,w12,w4,w37,w3,w1],[w12,w4,w299,w6,w1,w8],[w12,w4,w301,w0,w6,w1],[w12,w4,w38,w6,w1,w8],[w12,w4,w0,w60,w6,w1],[w12,w4,w0,w3,w441,w1],[w30,w12,w4,w3,w5,w8],[w4,w3,w197,w1,w24,w77],[w442,w4,w3,w5,w1,w24],[w4,w443,w3,w5,w1,w24],[w4,w3,w197,w1,w24,w146],[w444,w4,w3,w5,w1,w24],[w147,w4,w3,w5,w1,w302],[w303,w4,w3,w5,w1,w24],[w303,w4,w3,w1,w24],[w4,w3,w5,w445,w1,w24],[w198,w4,w3,w5,w1,w146],[w147,w198,w4,w3,w5,w1],[w279,w4,w3,w5,w1,w24],[w4,w446,w3,w5,w1,w24],[w15,w4,w6,w2,w23],[w4,w6,w1,w199,w2,w23],[w4,w3,w5,w1,w56,w23],[w9,w4,w6,w1,w2,w23],[w4,w3,w5,w230,w2,w23],[w75,w4,w6,w1,w2,w23],[w4,w6,w35,w1,w2,w23],[w87,w4,w6,w1,w2,w23],[w14,w4,w6,w1,w2,w23],[w148,w4,w6,w1,w2,w23],[w239,w4,w6,w1,w2,w23],[w4,w195,w35,w1,w2],[w13,w4,w35,w1,w2,w21],[w142,w13,w4,w6,w35,w2],[w142,w13,w4,w6,w2],[w13,w4,w6,w143,w1,w2],[w240,w13,w4,w6,w1,w2],[w13,w4,w6,w1,w2,w241],[w13,w4,w6,w192,w1,w2],[w87,w14,w13,w4,w1,w2],[w4,w106,w6,w2],[w13,w4,w6,w1,w2,w55],[w13,w4,w6,w1,w56,w2],[w4,w64,w6,w1,w2,w21],[w4,w82,w6,w1,w2,w21],[w4,w82,w6,w1,w2],[w13,w193,w4,w6,w1,w2],[w14,w13,w4,w1,w2,w21],[w41,w13,w4,w6,w2,w21],[w41,w13,w4,w6,w2],[w14,w120,w4,w6,w1,w2],[w120,w4,w6,w1,w2],[w13,w4,w63,w6,w1,w2],[w14,w4,w64,w6,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_6 : LevelN true s35_T 5 s35_d_5_6 := levelStep_fast (nl := 211) (nx := s35_x_4) (decHints s35_P 264 [15632214806717563359,3647781691599490843,3399002911307895263,17911342549778262939,3022495364636930617,3104865470609797483,12766331224816623915,1971199133934247698,17613515432355654462,14947265860243188489,2157710832165517043,1025759350164152249,4384568687623610987,17568421059373208031,16623386231059450397,16076194747528233456,7730977060045333153,1988552381005786009,10149698251491384217,4351494914811269599,17950770914546336526,10860745079491288876,7745659165279582571,10511294530353642526,7189330361776566074,7360748621931909558,9592088046592533663,7269648686004736479,12807198452540088799,7753393969025392118,5722701384114419385,3734343901413057084,3346136000759542322,1958022393601447154,860796533949977849]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_7 : List (List Nat) := [[w447,w4,w6,w1,w2],[w16,w448,w4,w6,w1,w2],[w4,w3,w6,w291,w1,w2],[w16,w15,w3,w6,w35,w2],[w16,w15,w4,w6,w2,w8],[w16,w34,w4,w6,w1,w2],[w16,w4,w60,w6,w1,w2],[w16,w76,w4,w3,w1,w2],[w30,w4,w3,w6,w35,w2],[w15,w0,w6,w35,w2,w8],[w15,w0,w3,w35,w2,w21],[w449,w4,w3,w35,w1,w2],[w4,w3,w35,w1,w2,w26],[w4,w3,w35,w1,w26],[w4,w37,w35,w1,w2,w8],[w4,w37,w3,w143,w1,w2],[w142,w4,w0,w6,w2,w8],[w4,w0,w6,w143,w1,w8],[w240,w4,w0,w6,w1,w8],[w4,w0,w6,w1,w241,w8],[w4,w0,w6,w1,w2,w450],[w4,w0,w6,w451,w1,w2],[w4,w0,w6,w192,w1,w8],[w87,w15,w0,w6,w2,w8],[w87,w14,w15,w0,w3,w2],[w4,w6,w1,w26,w8],[w14,w4,w3,w1,w2,w26],[w14,w4,w3,w1,w26],[w144,w4,w3,w6,w2,w26],[w4,w3,w6,w1,w26,w452],[w281,w4,w3,w6,w1,w26],[w4,w6,w1,w26,w140],[w144,w4,w3,w6,w26],[w34,w4,w37,w6,w1,w2],[w121,w4,w6,w1,w2,w8],[w121,w4,w6,w1,w2],[w14,w4,w37,w1,w2,w8],[w4,w63,w37,w3,w1,w2],[w14,w4,w304,w3,w1,w2],[w14,w4,w37,w60,w1,w2],[w30,w4,w6,w2,w8],[w34,w15,w4,w0,w6,w2],[w15,w4,w38,w6,w2,w8],[w4,w0,w6,w1,w55,w8],[w4,w0,w6,w1,w56,w8],[w4,w0,w6,w1,w2,w185],[w4,w0,w6,w1,w190,w2],[w453,w4,w6,w1,w2,w8],[w4,w38,w6,w1,w2,w25],[w165,w4,w0,w6,w2,w8],[w4,w454,w6,w1,w2,w8],[w4,w0,w6,w200,w2,w8],[w34,w4,w38,w6,w1,w2],[w34,w4,w0,w6,w200,w2],[w34,w305,w4,w0,w6,w2],[w4,w70,w6,w1,w2,w8],[w4,w455,w6,w1,w2,w8],[w4,w456,w6,w1,w2,w8],[w30,w4,w3,w6,w2,w21],[w184,w4,w0,w3,w6,w2],[w78,w4,w88,w6,w1,w2],[w14,w4,w88,w3,w1,w2],[w4,w88,w6,w1,w2,w8],[w41,w78,w4,w0,w6,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_7 : LevelN true s35_T 5 s35_d_5_7 := levelStep_fast (nl := 211) (nx := s35_x_4) (decHints s35_P 271 [1988780909280174745,9597416457392233369,12733941331022097179,1111080649379279089,2461601694495340223,2015760095543423641,15861512953600064303,16170729478259982837,7777987795449016563,17565853795603918415,14318001092632256555,3394339670379930163,17776486123907522043,7727116060539894888,2466913313849728875,3396359661101488975,17776279447045893019,13970829178258734204,2466964603133500963,7727169169016664809,2534385992718212971,16099016483306338095,14565248751856318529,2459442445221723939,17482873637364216287,12736398234255220528,584178353146229169,3255352408963857152,13217961485355784963,2345000984031131354,17513925796534792624,2790049699459202845,3885389635015205]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_8 : List (List Nat) := [[w41,w14,w4,w0,w3,w2],[w41,w4,w0,w6,w2,w8],[w4,w70,w60,w6,w1,w2],[w14,w30,w4,w3,w6,w2],[w457,w0,w3,w5,w1,w2],[w43,w4,w38,w3,w1,w2],[w289,w34,w4,w3,w5,w2],[w30,w34,w4,w3,w5,w2],[w76,w4,w0,w1,w2,w8],[w76,w4,w111,w3,w1,w2],[w30,w4,w71,w3,w5,w2],[w76,w15,w4,w0,w3,w2],[w4,w71,w0,w109,w1,w2],[w76,w4,w306,w0,w3,w2],[w242,w76,w4,w0,w3,w2],[w290,w4,w71,w3,w5,w2],[w45,w48,w19,w0,w6,w2],[w45,w48,w14,w7,w0,w1],[w45,w19,w7,w0,w6,w21],[w45,w14,w19,w7,w0,w6],[w45,w54,w7,w0,w6,w21],[w45,w54,w14,w7,w0,w6],[w45,w14,w7,w0,w1,w115],[w41,w14,w7,w0,w17,w2],[w48,w14,w19,w0,w17,w2],[w41,w7,w0,w82,w6,w2],[w288,w7,w0,w82,w6,w2],[w41,w14,w13,w7,w0,w2],[w201,w29,w7,w0,w6,w21],[w201,w29,w14,w7,w0,w6],[w48,w139,w0,w6,w2,w8],[w29,w7,w70,w6,w2,w8],[w7,w0,w3,w6,w189,w2],[w78,w7,w0,w6,w307,w2],[w48,w14,w139,w0,w3,w2],[w29,w7,w70,w60,w6,w2],[w16,w34,w7,w6,w1,w2],[w16,w4,w19,w6,w2,w8],[w16,w54,w4,w6,w2,w8],[w14,w7,w0,w60,w1,w26],[w144,w14,w7,w0,w3,w26],[w87,w19,w0,w6,w2,w8],[w4,w19,w38,w6,w2,w8],[w54,w4,w38,w6,w2,w8],[w89,w41,w14,w7,w0],[w41,w243,w7,w0,w3,w2],[w78,w7,w167,w0,w6,w2],[w14,w7,w167,w0,w3,w2],[w7,w167,w0,w6,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_8 : LevelN true s35_T 5 s35_d_5_8 := levelStep_fast (nl := 211) (nx := s35_x_4) (decHints s35_P 67 [1445080632063282255,3200684914150210411,14680216488413093644,2157444191131401648,14678990109529227179,18084405110060085804,17365529173251033995,12948375779945887800,18269938470250316584,34864261651946749]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5 : List (List Nat) := (((s35_d_5_0 ++ s35_d_5_1) ++ (s35_d_5_2 ++ s35_d_5_3)) ++ ((s35_d_5_4 ++ s35_d_5_5) ++ (s35_d_5_6 ++ (s35_d_5_7 ++ s35_d_5_8))))
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := (LevelN_append (LevelN_append (LevelN_append s35_l_5_0 s35_l_5_1) (LevelN_append s35_l_5_2 s35_l_5_3)) (LevelN_append (LevelN_append s35_l_5_4 s35_l_5_5) (LevelN_append s35_l_5_6 (LevelN_append s35_l_5_7 s35_l_5_8))))
def s35_x_5 := toC16 s35_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_5 : 561 = s35_d_5.length := by decide +kernel
def s35_d_6_0 : List (List Nat) := [[w9,w4,w0,w11,w6,w2],[w9,w4,w0,w11,w5,w2,w8],[w9,w4,w0,w3,w53,w5,w2],[w9,w4,w0,w3,w5,w2,w25],[w27,w9,w4,w0,w3,w5,w2],[w9,w57,w4,w0,w3,w5,w2],[w15,w0,w3,w11,w5,w2,w10],[w4,w0,w11,w6,w1,w2,w10],[w4,w0,w11,w5,w1,w10,w8],[w36,w4,w0,w11,w5,w1,w2],[w4,w0,w3,w53,w5,w1,w10],[w27,w4,w0,w3,w5,w1,w10],[w22,w4,w0,w3,w11,w1,w2],[w4,w0,w44,w11,w5,w1,w2],[w12,w15,w0,w3,w11,w5,w2],[w12,w4,w0,w11,w6,w1,w2],[w12,w4,w0,w11,w5,w1,w8],[w27,w12,w4,w0,w3,w5,w1],[w183,w4,w11,w5,w1,w2],[w4,w11,w5,w1,w2,w24],[w4,w11,w5,w1,w24],[w4,w18,w11,w5,w35,w1,w2],[w145,w4,w18,w11,w5,w1,w2],[w4,w18,w53,w11,w5,w1,w2],[w4,w18,w11,w5,w1,w2,w25],[w27,w4,w18,w11,w5,w1,w2],[w57,w4,w18,w11,w5,w1,w2],[w4,w18,w11,w5,w1,w2,w77],[w67,w4,w18,w11,w5,w1,w2],[w4,w3,w94,w11,w5,w1,w2],[w4,w3,w94,w5,w1,w2],[w16,w15,w3,w11,w5,w2],[w16,w4,w11,w5,w6,w1,w2],[w16,w4,w11,w6,w1,w2],[w16,w4,w11,w5,w1,w2,w8],[w16,w4,w3,w5,w35,w1,w2],[w16,w145,w4,w3,w5,w1,w2],[w15,w4,w0,w11,w6,w2],[w15,w0,w11,w6,w2],[w4,w37,w11,w6,w1,w2],[w4,w0,w124,w11,w6,w2],[w84,w4,w0,w11,w6,w2],[w4,w0,w53,w11,w6,w1,w2],[w4,w0,w11,w6,w1,w2,w25],[w4,w0,w6,w1,w2,w25],[w27,w4,w0,w11,w6,w1,w2],[w27,w4,w0,w6,w1,w2],[w57,w4,w0,w11,w6,w1,w2],[w4,w0,w11,w6,w1,w2,w21],[w14,w4,w0,w11,w6,w1,w2],[w15,w4,w0,w11,w5,w2,w8],[w15,w0,w11,w5,w2,w8],[w126,w0,w11,w5,w1,w2,w8],[w34,w0,w11,w5,w1,w2,w8],[w4,w38,w11,w5,w1,w2,w8],[w4,w0,w5,w35,w1,w2,w8],[w145,w4,w0,w5,w1,w2,w8],[w4,w0,w124,w11,w5,w2,w8],[w84,w4,w0,w11,w5,w2,w8],[w4,w0,w53,w11,w5,w1,w8],[w27,w4,w0,w11,w5,w1,w8],[w4,w0,w66,w5,w1,w2,w8],[w4,w0,w11,w5,w1,w2,w21],[w110,w4,w0,w11,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_0 : LevelN true s35_T 6 s35_d_6_0 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 667 [825299980598643467,9842828882315250568,2237175852523150171,12760307996533768434,12979257512403341710,1004778878197178249,9300385742886539156,17343853320537699855,3798820579200864080,3679724637661155573,2213254557763178268,8140290531950326513,13531585995808505359,9350371119088401840,17951084502945837297,2237122659308158867,4544441257378683577,1239532176554527482,3917911716334794655,17618033347641691667,7490326150090424181,16426984282900017633,2160952721025998354,1941646215562616784,3105336920522039777,14119769124492277663,11957888229642543151,17631943594522653361,13768620474905996050,8642744888845345791,13920962766473079569,13110286137098733559,1275329327427465084,9188435446011007663,15419057938299930106,9194541994431420543,14265315998581299191,6862426560296294793,12805981688127877899,6560590135745566194,4674467162165742427,11033550123064275134,5904431083294876088,9807582264604659551,13291263761363732507,17778177189002051809,9212102175999386637,3609343396544186110,2924727945808445475,5699571410402246434,4391906386031256098,12733957680903432434,1984134156328677601,12735529630149667598,13668622022076317888,6618896220764733629,13356369762134636763,2252911690722809269,18067737264704178486,13483552933224336204,5905546427555893488,13971488959612236319,4106069321458064883,14253843471271967675,6697730049723445749,4337891109486457679,6678077050104001987,14109508218375962463,339686507221860837,6093276867152688307,4746522781321048623,17942540544903962801,7851553775061764968,1736488542121902559,1982725077176387713,2159502199552800904,1964096808480722820,12360060671412348657,9520030402358343215,1250735263845249205,13942216587159945695,6471438542952165879]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_1 : List (List Nat) := [[w84,w4,w0,w3,w53,w5,w2],[w84,w4,w0,w3,w5,w2,w25],[w27,w84,w4,w0,w3,w5,w2],[w84,w57,w4,w0,w3,w5,w2],[w15,w0,w3,w53,w11,w5,w2],[w4,w0,w3,w11,w99,w1,w2],[w4,w0,w3,w53,w5,w1,w25],[w4,w0,w3,w99,w1,w2],[w15,w0,w3,w11,w5,w2,w25],[w4,w0,w3,w124,w5,w2,w25],[w27,w4,w0,w3,w5,w1,w25],[w43,w4,w0,w3,w11,w1,w2],[w15,w4,w0,w3,w5,w2,w25],[w34,w0,w3,w5,w1,w2,w25],[w4,w0,w5,w6,w1,w2,w25],[w36,w4,w0,w5,w1,w2,w25],[w4,w0,w3,w458,w1,w2,w25],[w4,w0,w3,w5,w1,w2,w235],[w43,w4,w0,w3,w5,w1,w2],[w43,w4,w0,w3,w1,w2,w25],[w43,w4,w0,w3,w1,w2],[w4,w0,w3,w5,w233,w2,w25],[w165,w4,w0,w3,w5,w2,w25],[w27,w15,w0,w3,w11,w5,w2],[w27,w4,w0,w3,w124,w5,w2],[w27,w57,w4,w0,w3,w5,w1],[w4,w0,w3,w5,w459,w1,w2],[w460,w4,w0,w3,w5,w1,w2],[w27,w15,w4,w0,w3,w5,w2],[w27,w4,w0,w5,w6,w1,w2],[w27,w4,w0,w3,w5,w1,w77],[w27,w67,w4,w0,w3,w5,w1],[w57,w15,w0,w3,w11,w5,w2],[w308,w4,w0,w3,w1,w2,w309],[w308,w4,w0,w3,w1,w2],[w9,w4,w0,w244,w6,w2],[w9,w4,w0,w244,w5,w2,w8],[w9,w4,w0,w3,w461,w5,w2],[w9,w4,w0,w3,w5,w2,w185],[w222,w9,w4,w0,w3,w5,w2],[w9,w462,w4,w0,w3,w5,w2],[w4,w0,w3,w5,w56,w2,w55],[w9,w13,w4,w3,w5,w2,w55],[w9,w4,w3,w5,w2,w55,w58],[w9,w4,w0,w3,w6,w2,w55],[w9,w4,w0,w3,w5,w55,w8],[w9,w28,w4,w0,w3,w5,w55],[w9,w223,w4,w0,w3,w5,w2],[w9,w141,w4,w0,w3,w2,w55],[w9,w141,w4,w0,w3,w2],[w9,w13,w4,w3,w5,w56,w2],[w9,w4,w3,w5,w56,w2,w58],[w9,w4,w0,w3,w6,w56,w2],[w9,w4,w0,w3,w5,w293,w2],[w9,w4,w0,w3,w5,w56,w8],[w9,w28,w4,w0,w3,w5,w56],[w4,w0,w3,w5,w98,w2,w10],[w9,w12,w0,w3,w5,w2,w10],[w9,w13,w4,w3,w5,w2,w10],[w9,w4,w0,w3,w6,w2,w10],[w9,w4,w0,w3,w5,w10,w8],[w9,w28,w4,w0,w3,w5,w10],[w9,w36,w4,w0,w3,w5,w2],[w9,w22,w4,w0,w3,w2,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_1 : LevelN true s35_T 6 s35_d_6_1 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 390 [12916185102836101400,12791189704270764784,18032939994727967505,6728429979705477994,14768832903694510859,13102615029853711206,6880082275903890910,16072017709253523481,14919360087969085521,18234926418762002893,14928506005185594653,7274808154143021821,17423954026769283227,12809697198468255649,15784039417263124724,14968648988947039260,3204576537538654926,1145354608914259756,3593742484312810177,14928636285253513421,16073823919200402869,12787121502359648576,5256052011684541681,17724549639089232705,11993010665345711027,18353029503931775119,14538394682984451846,12883041380003263170,6560478778814873008,2092920432875749599,6583019888049720075,4674604813314474169,14511124740865856952,7052369298141713904,13324890128575830810,5748314931004641561,11024472478475022778,17316586424445693163,17926722320274852242,12792177329302353693,8205290343932753950,11274473323563562227,16112923959445163531,10348177977797113201,1979083523241047801,18433686185956635103,16985077473508694166,16985077442970038145,11220983118537263121,8205513569699831473,2006619374389020926,16785004732719483823,10124689357664722319,6048769083746155055,871487269823758001,11244565747608517167,164135391]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_2 : List (List Nat) := [[w9,w22,w4,w0,w3,w2],[w12,w85,w4,w0,w3,w5,w2],[w9,w12,w4,w3,w5,w2,w58],[w9,w4,w0,w3,w44,w5,w2],[w9,w13,w12,w4,w3,w5,w2],[w9,w12,w4,w0,w3,w6,w2],[w9,w12,w4,w0,w3,w5,w8],[w9,w28,w12,w4,w0,w3,w5],[w9,w4,w3,w5,w2,w24],[w9,w4,w3,w5,w24],[w9,w4,w18,w3,w5,w2,w77],[w9,w67,w4,w18,w3,w5,w2],[w9,w40,w4,w3,w5,w2],[w40,w4,w3,w5,w2],[w9,w4,w3,w5,w2,w23],[w9,w13,w4,w6,w2],[w9,w4,w3,w5,w310,w2],[w4,w3,w5,w310,w2],[w16,w9,w4,w3,w5,w6,w2],[w16,w9,w4,w3,w6,w2],[w16,w9,w154,w4,w3,w2],[w16,w9,w4,w3,w5,w2,w8],[w16,w9,w28,w4,w3,w5,w2],[w16,w9,w4,w3,w5,w2,w77],[w16,w9,w67,w4,w3,w5,w2],[w9,w4,w0,w3,w6,w225,w2],[w9,w4,w0,w3,w6,w35,w2],[w9,w4,w37,w3,w6,w2],[w9,w4,w0,w6,w2,w8],[w9,w4,w0,w3,w6,w2,w21],[w9,w14,w4,w0,w3,w6,w2],[w9,w4,w0,w3,w5,w190,w2],[w9,w34,w4,w0,w3,w5,w2],[w9,w4,w38,w3,w5,w2,w8],[w9,w4,w0,w5,w6,w2,w8],[w9,w28,w4,w0,w5,w2,w8],[w9,w4,w0,w3,w5,w2,w21],[w9,w110,w4,w0,w3,w5,w2],[w9,w463,w4,w0,w3,w5,w2],[w9,w4,w71,w0,w3,w5,w2],[w9,w28,w4,w111,w3,w5,w2],[w9,w4,w0,w3,w5,w311,w2],[w9,w14,w4,w0,w3,w5,w2],[w13,w4,w66,w5,w1,w2],[w4,w0,w66,w6,w1,w2],[w4,w0,w3,w66,w86,w1,w2],[w4,w0,w3,w86,w1,w2],[w4,w66,w5,w1,w2,w58],[w4,w0,w66,w86,w1,w2],[w13,w4,w3,w166,w1,w2],[w4,w3,w166,w1,w2,w58],[w4,w0,w3,w166,w1,w2,w8],[w122,w0,w3,w5,w1,w2,w10],[w122,w0,w3,w5,w1,w2],[w13,w68,w3,w5,w1,w2,w10],[w68,w0,w3,w6,w1,w2,w10],[w22,w68,w0,w3,w1,w2,w10],[w4,w234,w3,w5,w1,w2],[w68,w4,w3,w5,w1,w2,w23],[w13,w68,w4,w6,w1,w2],[w123,w4,w3,w5,w1,w2],[w4,w0,w3,w6,w86,w1,w2],[w68,w4,w0,w6,w1,w2,w8],[w22,w12,w4,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_2 : LevelN true s35_T 6 s35_d_6_2 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 769 [10348364814922550795,2160161689701163775,16077310057340705928,17338719937148925008,16076698510333960150,18242144689246109569,18334032722292359928,1291171890934115250,13092445383690281352,10117650992103273905,1971269433695277983,16108350140248185691,2159073462477965457,12779827135279395241,13442991240333327633,13339092891161268501,1971193132220382555,18358879757721252273,16138963718865148189,2216190006586445985,15399409928034415071,1971429137945599479,1980999436693347163,18036783595500199707,17330378904012027677,13092705047972407325,15777712246300455349,10709437737932545883,12635793883508439436,16094487767202248126,10854202411031048865,14965334129969265036,13942326502853035256,13740783639614057246,13742697659896018357,12820648427802794425,9634810297800846110,9038420279309327340,907432174906584811,14509220704604441647,6600407444088233608,14400207859910266749,17437690498087235776,6625357037553146749,12749344991567895320,7713410058224471542,14049377189484712159,14049425134571782328,6564941563264612620,17858383949677197704,8434670907914214372,18118508546656100187,17671944089847840642,6594886477643128806,14246495867955400539,834588666910259400,16108401205795992031,16111640015452230321,1511178404085691569,17913934990918023323,14246944865655479145,10740510864465510606,14578397741296852465,13742366884514991800,14895804965549022094,1713832420343414456,8978803203747118097,11485295739867623905,3715998227867859447,13526980236016391036,6744898965746725040,6744584510300207883,12734312616736691775,16096676349080334832,7385018410716654769,10655716877007525830,16941971581040713625,2236894407546624779,6727552203972720087,17713186603186123051,7338103314163580793,1346960457937049181,17343750391918826961,2157418929871457309,16073735271444508956,16081261353457726401,16110714931541570753,3536203204750454977,16103821911984030175,12817099938351414096,16139649329289879353,8977862918168627137,14518615766888598559,12837957412474190117,5484814359610898833,4727686652091580825,7379084750639665473,867799488051855839,14608187842472566747,11277278164593268679]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_3 : List (List Nat) := [[w12,w18,w3,w5,w1,w2,w10],[w13,w12,w3,w5,w1,w2,w10],[w29,w12,w0,w3,w5,w2,w10],[w16,w12,w3,w5,w1,w10],[w12,w0,w3,w6,w1,w2,w10],[w12,w0,w3,w5,w1,w10,w8],[w22,w12,w0,w3,w1,w2,w10],[w42,w12,w0,w3,w5,w2,w10],[w4,w3,w5,w1,w10,w24],[w4,w18,w3,w5,w1,w10,w77],[w67,w4,w18,w3,w5,w1,w10],[w4,w18,w3,w149,w1,w2,w10],[w4,w18,w3,w5,w1,w2,w464],[w22,w4,w18,w3,w5,w1,w2],[w22,w4,w18,w3,w1,w2,w10],[w22,w4,w18,w3,w1,w2],[w4,w3,w5,w1,w23,w10],[w13,w15,w4,w3,w5,w2,w10],[w13,w4,w6,w1,w2,w10],[w36,w13,w4,w5,w1,w2,w10],[w36,w13,w4,w5,w1,w2],[w22,w13,w4,w3,w1,w2,w10],[w22,w13,w4,w3,w1,w2],[w13,w4,w3,w5,w51,w2,w10],[w42,w13,w4,w3,w5,w2,w10],[w42,w13,w4,w3,w5,w2],[w4,w0,w3,w5,w295,w2,w10],[w29,w22,w4,w0,w3,w2,w10],[w29,w22,w4,w0,w3,w2],[w16,w4,w3,w6,w1,w2,w10],[w16,w154,w4,w3,w1,w2,w10],[w16,w28,w4,w3,w5,w1,w10],[w16,w36,w4,w3,w5,w1,w2],[w16,w67,w4,w3,w5,w1,w10],[w16,w22,w4,w3,w5,w1,w2],[w16,w22,w4,w3,w1,w2],[w16,w4,w3,w5,w6,w1,w10],[w16,w4,w3,w6,w1,w10],[w16,w154,w4,w3,w1,w10],[w16,w36,w4,w3,w5,w1,w10],[w16,w4,w3,w149,w1,w10],[w16,w22,w4,w3,w5,w1,w10],[w16,w22,w4,w3,w1,w10],[w15,w4,w0,w3,w6,w2,w10],[w4,w37,w3,w6,w1,w2,w10],[w4,w0,w6,w1,w2,w10,w8],[w4,w0,w6,w1,w10,w8],[w4,w0,w6,w1,w2,w10,w25],[w4,w0,w3,w6,w1,w10,w21],[w14,w4,w0,w3,w6,w1,w10],[w4,w0,w3,w108,w1,w2,w10],[w4,w0,w3,w6,w1,w2,w235],[w31,w4,w0,w3,w6,w1,w2],[w31,w4,w0,w3,w1,w2,w10],[w31,w4,w0,w3,w1,w2],[w4,w0,w3,w6,w51,w2,w10],[w42,w4,w0,w3,w6,w2,w10],[w42,w4,w0,w3,w6,w2],[w34,w0,w3,w5,w1,w2,w10],[w28,w4,w0,w5,w1,w10,w8],[w36,w4,w0,w5,w1,w2,w8],[w22,w4,w0,w3,w1,w2,w8],[w42,w4,w0,w3,w5,w2,w8],[w15,w4,w0,w3,w5,w10,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_3 : LevelN true s35_T 6 s35_d_6_3 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 646 [1268638239523139508,3107402807432516278,2158279461118393647,18089725896984493020,2284135536144594959,3436892155355548667,2288356358772093691,15122988803438619454,2160521635895835232,1859914219532360749,18135203965652678187,18000095663030388381,2205754271436545234,14969896854146038972,13321577039363120633,12919502750630003903,1005940848639015732,9358228881553874834,17040809489031356189,16090126845696594399,5426026058801789649,3797586847144915787,5484814631456333643,2160533612657384953,16082022075863261133,16077320640178106321,13338323019718300385,2159859055600123793,16275828685087421214,11393536281318137334,6627858151065894731,2183047480259830239,16275933151881022459,2157999307316141564,16275989390921162606,3183126552537594831,16121811472241258975,18428654684161688305,18157175720662502685,17041090963958783771,17271673035987739103,4831791624234028016,3125249595173429727,18099172029233959211,3269083314146717179,11200203773742616877,836751011785859035,11294142948311874590,17994981946683079868,9795856200209480763,16106676505386135657,1725406030730391376,11343384119400375883,16113630950792023990,14542045998161573873,10716597113004478386,16090020873124969145,13599913267662027505,16072991153594593055,7417990573608271089,13542851557137973023,18311882010349301684,2160547984484786701,2232584812819823871,11311842418098176735,17366688368530619150,9902604075341392157,16098991331732545292,18139706826813649666,16079542676427329581,13259406389420852994,16107408700489270212,2318778450773850626,18087265189962102079,5404571018933026861,3310792033566749424,3310166479133864672,8283443286264197905,1359818063365726027,15122818409403854323,3312729256636655964,17448458081965039457,3310341829792099613,1359923449783574496,3206894921633832439,1017242950303800076,2157754044964602591,3454311424633810111,17495097929141973701,436271701523677485,14568916293472030508,17428664665862173154,3311238499689049591,3310166475314630625,1008166481821375281,1359837694095461381,3312136800700542449,15784004051970821041,2158026426305682702,206896252218169694,3310286661169038042,14967997994606730384,18015206844333669321,3310569179747184941,288]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_4 : List (List Nat) := [[w126,w0,w3,w5,w1,w10,w8],[w34,w0,w3,w5,w1,w10,w8],[w4,w38,w3,w5,w1,w10,w8],[w4,w0,w5,w6,w1,w10,w8],[w36,w4,w0,w5,w1,w10,w8],[w4,w0,w3,w149,w1,w10,w8],[w22,w4,w0,w3,w1,w10,w8],[w4,w0,w3,w5,w1,w10,w21],[w110,w4,w0,w3,w5,w1,w10],[w4,w0,w3,w5,w51,w10,w8],[w42,w4,w0,w3,w5,w10,w8],[w22,w28,w4,w0,w3,w1,w2],[w42,w28,w4,w0,w3,w5,w2],[w28,w4,w111,w3,w5,w1,w10],[w4,w0,w3,w5,w311,w1,w10],[w14,w4,w0,w3,w5,w1,w10],[w4,w0,w296,w3,w5,w1,w10],[w28,w15,w4,w0,w3,w5,w10],[w28,w4,w0,w3,w149,w1,w10],[w22,w28,w4,w0,w3,w1,w10],[w28,w4,w0,w3,w5,w51,w10],[w42,w28,w4,w0,w3,w5,w10],[w4,w0,w3,w149,w1,w2,w25],[w22,w4,w0,w3,w1,w2,w25],[w43,w4,w0,w3,w1,w2,w10],[w4,w0,w3,w5,w51,w2,w25],[w42,w4,w0,w3,w5,w2,w25],[w36,w4,w0,w3,w149,w1,w2],[w22,w36,w4,w0,w3,w1,w2],[w36,w4,w0,w3,w5,w51,w2],[w42,w36,w4,w0,w3,w5,w2],[w465,w36,w4,w0,w3,w1,w2],[w4,w0,w3,w5,w466,w1,w2],[w31,w36,w4,w0,w3,w1,w2],[w31,w4,w0,w3,w5,w1,w2],[w36,w15,w4,w0,w3,w5,w2],[w22,w4,w125,w3,w1,w2,w10],[w4,w0,w3,w50,w1,w2,w10],[w22,w15,w4,w0,w3,w2,w10],[w22,w4,w136,w0,w3,w2,w10],[w22,w4,w0,w3,w51,w2,w10],[w22,w4,w0,w3,w51,w2],[w42,w22,w4,w0,w3,w2,w10],[w42,w22,w4,w0,w3,w2],[w237,w22,w4,w0,w3,w1,w2],[w22,w4,w125,w3,w1,w2],[w22,w4,w0,w3,w50,w1,w2],[w4,w0,w3,w50,w1,w2],[w31,w22,w4,w0,w3,w1,w2],[w22,w15,w4,w0,w3,w2],[w22,w4,w136,w0,w3,w2],[w4,w0,w245,w6,w1,w2],[w4,w0,w245,w5,w1,w2,w8],[w69,w13,w12,w3,w5,w1,w2],[w69,w12,w0,w3,w6,w1,w2],[w297,w4,w3,w5,w1,w2],[w69,w13,w4,w6,w1,w2],[w4,w0,w3,w6,w298,w1,w2],[w69,w4,w0,w6,w1,w2,w8],[w69,w34,w0,w3,w5,w1,w2],[w4,w3,w5,w49,w2,w58],[w4,w0,w3,w44,w5,w49,w2],[w96,w4,w0,w3,w44,w5,w2],[w16,w12,w4,w3,w44,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_4 : LevelN true s35_T 6 s35_d_6_4 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 412 [18159321847965614815,3310160032104645165,2387716914449566704,3104405908382221023,17366212153411034961,14682035149235492109,17393288982587093705,16945343503566713389,3312895754475806943,15126442580364045362,5980130230769003442,13478113690032785874,16105485756895530747,3310360211944487202,1359855166636895602,13775591151466574004,14637507733908237813,3310358943026248139,5827589945528803233,10240617186180403922,14249208843818164012,17393147143965768626,2211649983917186898,17586506164697489164,18312444680659959069,16360999927802753581,229115892538203948,3665687301922566879,840423393332359347,9291147908365955807,16297961562901394143,11244258113336041372,855153937887464971,13816962511402671115,796850208947957936,17450877495532247819,13480081908142059743,18153480108376033789,9292627026682690811,14336983873830530150,3521582892810419244,3310352216062242302,10345663289864806275,16077336799121425103,18100775941867489777,17321089549568099117,17357068616275382573,16110270842846502784,852075305209213698,11277278108678331438,3214651614551396831,795970602607184684,807089963173461148,14821546249471342878,17420306385123130261,4331897911059885085,1568575607463403437,6697747589860645918,16080043040834963804,6650569500942045250,16815381476085462473,795325426106052082,17709773602661119158,15451118966609613869,17785244804731791062,4912850237074252845,344799]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_5 : List (List Nat) := [[w12,w4,w0,w44,w6,w1,w2],[w15,w4,w0,w3,w44,w5,w2],[w16,w4,w3,w44,w5,w1,w2],[w4,w0,w44,w5,w6,w1,w2],[w4,w0,w44,w6,w1,w2],[w4,w0,w3,w5,w238,w1,w2],[w467,w4,w0,w3,w5,w1,w2],[w13,w12,w4,w3,w5,w49,w2],[w12,w4,w0,w3,w6,w49,w2],[w12,w4,w0,w3,w5,w49,w8],[w13,w4,w3,w5,w49,w2],[w4,w0,w3,w6,w49,w2],[w4,w0,w3,w5,w49,w2,w8],[w12,w4,w3,w196,w5,w1,w2],[w4,w3,w196,w5,w1,w2],[w4,w18,w3,w5,w300,w1,w2],[w237,w4,w18,w3,w5,w1,w2],[w12,w4,w3,w5,w1,w2,w24],[w12,w4,w3,w5,w1,w24],[w12,w4,w18,w3,w5,w1,w77],[w67,w12,w4,w18,w3,w5,w1],[w12,w75,w4,w3,w5,w1,w2],[w12,w4,w3,w5,w1,w2,w23],[w12,w4,w3,w5,w1,w23],[w13,w12,w96,w4,w3,w5,w2],[w13,w12,w15,w4,w3,w5,w2],[w13,w12,w4,w6,w1,w2],[w12,w468,w4,w0,w3,w5,w2],[w16,w12,w4,w3,w6,w1,w2],[w16,w12,w4,w3,w5,w1,w8],[w12,w123,w4,w3,w5,w1],[w16,w12,w4,w3,w5,w6,w1],[w16,w12,w4,w3,w6,w1],[w16,w154,w12,w4,w3,w1],[w4,w0,w3,w6,w238,w1,w2],[w191,w4,w0,w3,w6,w1,w2],[w12,w96,w4,w0,w3,w6,w2],[w12,w15,w4,w0,w3,w6,w2],[w12,w4,w37,w3,w6,w1,w2],[w12,w4,w0,w6,w1,w2,w8],[w12,w4,w0,w6,w1,w8],[w12,w4,w0,w3,w6,w1,w21],[w14,w12,w4,w0,w3,w6,w1],[w12,w96,w4,w0,w3,w5,w8],[w12,w4,w301,w0,w3,w5,w1],[w12,w15,w4,w0,w3,w5,w8],[w12,w4,w38,w3,w5,w1,w8],[w12,w4,w0,w5,w6,w1,w8],[w12,w4,w0,w3,w5,w1,w21],[w110,w12,w4,w0,w3,w5,w1],[w4,w3,w5,w197,w1,w2,w24],[w15,w4,w3,w5,w2,w24],[w198,w4,w3,w5,w1,w2,w24],[w4,w3,w5,w1,w24,w77],[w67,w4,w3,w5,w1,w2,w24],[w67,w4,w3,w5,w1,w24],[w147,w4,w3,w5,w1,w2,w24],[w4,w3,w5,w197,w1,w24],[w15,w4,w3,w5,w24],[w4,w3,w5,w1,w24,w302],[w198,w4,w3,w5,w1,w24],[w4,w3,w5,w1,w24,w146],[w147,w4,w3,w5,w1,w24],[w15,w4,w3,w5,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_5 : LevelN true s35_T 6 s35_d_6_5 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 691 [3310782202526228395,8371622938769599284,12338376726492025615,13021713826445869791,12322026635326139898,13349477568301247984,16099722352380820411,4818736003363576898,16442072504298686162,7859110575717871981,15066475081723882349,13174946814270574070,7897502510611280349,13361576515902395103,17785116718736994480,2209935419145131309,1392420585588470577,17378042217188634097,12907245824285304109,2761515009748122298,3313165774803899057,18105406046656657957,17893610066531795679,13353982116318934061,18037725491249755327,12378983958648239405,5740871082101137631,18325955212271808945,16124344615500192532,5971679855222136433,16117163960076479992,16072972369319866978,13970073323630885202,12850509114402350267,3312684695930809841,11458896844144974821,3314142311763533713,8940078165508939622,3311200746334248875,1757212604188371846,17731435233257845089,17854074745638721069,4818652847291344429,13972023856249936565,2301891796984864359,7124618770005765631,13574657788079033787,16514121160860830861,16072377918603262223,17345930513267931202,2338177404984952365,12360628552931623647,248506288826315487,12383806025412980211,12343201225057526495,18321451572412674048,3311948673711068717,16072972304895602678,15810280314386429554,17826055613674872722,16073748816479139629,8277487950450522226,8277404334012077049,1344093551418086662,16241438207637741355,7736651232071193018,17735088690497786142,7574481395476460283,4224987172796608870,3652748187920966194,16124907504733921842,3110600837716710994,7178574649388167713,12840645424645317158,2454860993208181039,2167030963050193699,3314578632178053419,16243144726737314279,12824930202659840436,16139576379332158655,12718973693606965106,12759457188529319423,16080152987917005599,1924410515907489394,9430369032232631086,8277371813362150899,4048172808262347565,2531900561970634673,3103738785338424094,8277449186658626555,2390051387773952798,3314490358739639026,18096144029933821943,16135531591330634530,1951458728283599825,12804034876735152108,1]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_6 : List (List Nat) := [[w4,w3,w5,w1,w199,w2,w23],[w9,w4,w3,w5,w1,w2,w23],[w75,w4,w3,w5,w1,w2,w23],[w4,w6,w1,w2,w23],[w148,w4,w3,w5,w1,w2,w23],[w239,w4,w3,w5,w1,w2,w23],[w13,w4,w6,w35,w1,w2],[w87,w13,w4,w6,w1,w2],[w13,w15,w4,w6,w2],[w13,w4,w6,w1,w199,w2],[w9,w13,w4,w6,w1,w2],[w13,w4,w6,w1,w2,w21],[w14,w13,w4,w6,w1,w2],[w13,w4,w6,w1,w2,w312],[w148,w13,w4,w6,w1,w2],[w16,w4,w61,w5,w6,w1,w2],[w16,w4,w61,w6,w1,w2],[w16,w4,w3,w5,w100,w1,w2],[w16,w313,w4,w3,w5,w1,w2],[w16,w4,w3,w6,w100,w1,w2],[w16,w4,w3,w6,w35,w1,w2],[w16,w15,w4,w3,w6,w2],[w16,w4,w6,w1,w2,w8],[w16,w4,w3,w6,w1,w2,w21],[w16,w14,w4,w3,w6,w1,w2],[w16,w15,w4,w3,w5,w2,w8],[w16,w34,w4,w3,w5,w1,w2],[w16,w4,w5,w6,w1,w2,w8],[w16,w110,w4,w3,w5,w1,w2],[w16,w4,w71,w3,w5,w1,w2],[w15,w4,w0,w3,w6,w35,w2],[w15,w0,w3,w6,w35,w2],[w4,w37,w3,w35,w1,w2],[w4,w0,w6,w35,w1,w2,w8],[w4,w0,w3,w35,w1,w2,w21],[w4,w0,w3,w6,w469,w35,w2],[w142,w4,w0,w3,w6,w35,w2],[w142,w4,w0,w3,w6,w2],[w4,w0,w3,w6,w143,w1,w2],[w240,w4,w0,w3,w6,w1,w2],[w4,w0,w3,w6,w1,w2,w241],[w4,w0,w3,w6,w192,w1,w2],[w87,w15,w0,w3,w6,w2],[w87,w4,w0,w6,w1,w2,w8],[w87,w14,w4,w0,w3,w1,w2],[w4,w3,w6,w1,w2,w26],[w4,w3,w6,w1,w26],[w4,w37,w6,w1,w2,w8],[w14,w4,w37,w3,w1,w2],[w15,w4,w0,w6,w2,w8],[w4,w0,w6,w1,w199,w2,w8],[w9,w4,w0,w6,w1,w2,w8],[w126,w4,w0,w6,w1,w2,w8],[w4,w0,w6,w1,w2,w8,w25],[w246,w4,w0,w6,w1,w2,w8],[w34,w4,w0,w6,w1,w2,w8],[w34,w4,w0,w6,w1,w2],[w4,w38,w6,w1,w2,w8],[w4,w0,w6,w1,w115,w2,w8],[w14,w4,w0,w6,w1,w2,w8],[w4,w0,w6,w1,w2,w8,w312],[w148,w4,w0,w6,w1,w2,w8],[w4,w0,w6,w1,w2,w8,w470],[w471,w4,w0,w6,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_6 : LevelN true s35_T 6 s35_d_6_6 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 956 [18129290876268610271,13511607745483223375,16081372263973865681,8659843409205132674,12871815123420349151,17565395203374456305,4358391513242113325,7124633235212718559,3310747992766704417,13961021264735511288,16076509381644906931,3310307213049016722,2491298882186506777,2510807310397628639,7740031830089409170,1953272663927368082,16076541348819840505,3312277541676250770,13371665109320935766,2966063318635306897,7753266244735917854,10583193161309221529,7717792571693576635,13092775245010377499,16111265624451946977,10498425851624789713,16076497940152806171,12867362596908546178,13373737718515470774,10562825805538528753,2006685659815606555,1992893352008659385,1986564321204877598,17429559676924780329,12842346323971668269,17971101926944668406,11092966328002805021,16109860869493201394,2711975263996867490,6209891740121735903,16078450700563159545,16077339958895847586,3314035659826969234,1986564802480335734,1959544242436774763,13334625693756352795,13376499152768932753,1986816077385118129,661450465869936926,12806297328102742811,1498637261250609,5917257123219020505,16121248371417195231,868219015985495202,6595669783865952539,11286829394673832936,154029321986427033,14794283191823762176,767114690890706419,16091965755008111136,16070235115052425122,7782133375087791522,16115599130073932546,10095713518648758450,13262140688423600351,1039078270046369456,12738072467707707151,13592672851381502150,16071952250115584736,16078459327288357810,2480126553088795826,3312796819156615666,12889068135065509771,12889191280299823159,17560343135605435898,13900005866583963949,10705864508655209344,14821572588273187017,16108418869968887216,3310340037090776466,15027155118701120667,12901353582839673018,9884833502820118000,3187900785504416265,16086491592311542495,4674572635653324722,13373788787846852798,16071952472988161718,3310739659809009858,12889261649167572939,3310757103253859838,3310736118136364828,17960405861624361563,3311203329286018861,16081829953627349548,14041942301881529282,16310962488125134515,10530096723838248177,17972790762909178219,18006108389224119341,14042107886279805997,16133291011579179833,12406839932321920258,3310957355448123904,11720546691575898044,14280350106380172282,10313842186691527391,8277440390554938146,2471400820489265699,15195013594378042354,3310905347372957313,17663106940764610316,17931695383338757421,12736398234174897453,16090567559823786417,9838063768065406418,16117163937509200607,15194946427358268162,15195014313200858297,6655277138015286730,13847992347361730307,12992792416434697295,17090582380373123572,15195052379830473439,16074523513215478258,15194920206484552386,16097885957757283315,16155309214605900242,13164238659987185233,13815672440665194694,9345500149318833495,149649593917214]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_7 : List (List Nat) := [[w15,w4,w0,w3,w6,w2,w21],[w193,w4,w0,w3,w6,w1,w2],[w4,w88,w3,w6,w1,w2,w21],[w4,w88,w3,w6,w1,w2],[w78,w4,w0,w6,w1,w2,w21],[w14,w4,w0,w3,w1,w2,w21],[w4,w0,w3,w6,w314,w2,w21],[w41,w4,w0,w3,w6,w2,w21],[w41,w4,w0,w3,w6,w2],[w4,w63,w0,w3,w6,w1,w2],[w14,w4,w70,w3,w6,w1,w2],[w4,w70,w3,w6,w1,w2],[w14,w4,w0,w60,w6,w1,w2],[w14,w15,w4,w0,w3,w6,w2],[w14,w4,w0,w3,w1,w115,w2],[w4,w0,w3,w472,w1,w2,w8],[w126,w0,w3,w5,w1,w2,w25],[w4,w38,w3,w5,w1,w2,w25],[w43,w4,w0,w3,w1,w2,w8],[w165,w4,w0,w3,w5,w2,w8],[w246,w34,w0,w3,w5,w1,w2],[w4,w0,w3,w5,w200,w2,w8],[w34,w4,w38,w3,w5,w1,w2],[w4,w0,w3,w5,w473,w1,w2],[w474,w4,w0,w3,w5,w1,w2],[w34,w4,w0,w3,w5,w200,w2],[w34,w305,w4,w0,w3,w5,w2],[w34,w15,w4,w0,w3,w5,w2],[w34,w4,w0,w5,w6,w1,w2],[w15,w4,w38,w3,w5,w2,w8],[w4,w38,w5,w6,w1,w2,w8],[w28,w4,w38,w5,w1,w2,w8],[w4,w38,w3,w5,w1,w2,w21],[w110,w4,w38,w3,w5,w1,w2],[w4,w38,w3,w5,w1,w2,w77],[w67,w4,w38,w3,w5,w1,w2],[w4,w71,w0,w5,w1,w2,w8],[w4,w71,w111,w3,w5,w1,w2],[w76,w28,w4,w0,w3,w1,w2],[w242,w28,w4,w0,w3,w5,w2],[w15,w4,w71,w0,w3,w5,w2],[w4,w475,w71,w0,w3,w1,w2],[w4,w0,w3,w5,w476,w1,w2],[w76,w4,w71,w0,w3,w1,w2],[w76,w4,w0,w3,w5,w1,w2],[w76,w4,w0,w3,w1,w2],[w4,w306,w71,w0,w3,w5,w2],[w242,w4,w71,w0,w3,w5,w2],[w315,w0,w3,w5,w1,w2,w247],[w316,w114,w0,w3,w1,w2,w247],[w316,w114,w0,w3,w1,w2],[w45,w477,w7,w0,w6,w1,w2],[w45,w7,w0,w6,w100,w1,w2],[w45,w7,w0,w6,w1,w478,w2],[w45,w48,w7,w0,w6,w1,w2],[w45,w19,w7,w0,w6,w2],[w45,w54,w7,w0,w6,w1,w2],[w45,w54,w7,w0,w6,w2],[w45,w317,w7,w0,w6,w1,w2],[w45,w7,w0,w6,w1,w115,w2],[w45,w7,w0,w6,w1,w21],[w45,w14,w7,w0,w6,w1,w2],[w45,w14,w7,w0,w6,w1],[w45,w148,w7,w0,w6,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_7 : LevelN true s35_T 6 s35_d_6_7 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 421 [17451253040303825631,1006194530802416429,16089937385050127347,16347888723855286690,2203832088769695990,6148014209377711507,13498816601781691103,16348052413654904309,16093299767364270888,16099111992697469410,14545564865487814448,12734458871157751245,13373789679273090480,15842429591043583478,10348759561846579935,14034176294019341813,16072998385215208880,2203838823170976738,3311945627994371475,3311601186966033678,14856796006696625421,2368730036798615919,6707501788447164080,3311769369216677663,10389226761432724893,17497258276983857147,15183553807211539757,2238617786442919414,15937670290740306682,1511440166134396091,18438545606910595807,17362185295992192301,3312427749543521581,2462090346840261437,2037426596878443024,17500755135778729462,3254744750432923122,3310367547017322477,15784197115445455951,8011329984141171500,7116468256621720287,17501770668684815862,3310905222143871789,13382150382581181327,13421148200047391454,13884804087490465200,17448366360251907017,9836463272220401453,16107299087120984155,2198358295011261426,12361252821822611035,2723589463985851275,3313508991883812866,2670296294534960607,14699798396850755020,10087204307933721061,575511851493]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_8 : List (List Nat) := [[w19,w7,w0,w17,w6,w2,w21],[w54,w7,w0,w17,w6,w2,w21],[w7,w88,w17,w6,w1,w2,w21],[w7,w88,w17,w6,w1,w2],[w7,w0,w479,w6,w1,w2,w21],[w14,w7,w0,w17,w1,w2,w21],[w7,w0,w17,w6,w314,w2,w21],[w41,w7,w0,w17,w6,w2,w21],[w41,w7,w0,w17,w6,w2],[w14,w7,w70,w17,w6,w1,w2],[w7,w70,w17,w6,w1,w2],[w14,w7,w0,w480,w6,w1,w2],[w48,w14,w7,w0,w17,w1,w2],[w14,w19,w7,w0,w17,w6,w2],[w54,w14,w7,w0,w17,w6,w2],[w14,w7,w0,w17,w1,w115,w2],[w14,w7,w0,w6,w1,w2,w23],[w148,w7,w0,w6,w1,w2,w23],[w239,w7,w0,w6,w1,w2,w23],[w7,w0,w82,w6,w1,w2,w21],[w7,w0,w82,w6,w1,w2],[w14,w13,w7,w0,w1,w2,w21],[w41,w13,w7,w0,w6,w2,w21],[w41,w13,w7,w0,w6,w2],[w14,w120,w7,w0,w6,w1,w2],[w120,w7,w0,w6,w1,w2],[w201,w29,w7,w0,w6,w2],[w29,w7,w0,w135,w6,w2,w21],[w29,w14,w7,w0,w135,w6,w2],[w9,w7,w0,w6,w2,w8],[w139,w7,w0,w6,w2,w8],[w29,w48,w7,w0,w6,w2,w8],[w29,w317,w7,w0,w6,w2,w8],[w481,w29,w7,w0,w6,w2,w8],[w29,w482,w7,w0,w6,w2,w8],[w483,w29,w7,w0,w6,w2,w8],[w29,w14,w7,w0,w6,w2,w8],[w9,w7,w0,w3,w6,w2,w21],[w139,w7,w0,w3,w6,w2,w21],[w484,w7,w0,w3,w6,w2,w21],[w7,w0,w3,w6,w307,w2,w21],[w29,w78,w7,w0,w6,w2,w21],[w29,w14,w7,w0,w3,w2,w21],[w9,w14,w7,w0,w3,w6,w2],[w14,w139,w7,w0,w3,w6,w2],[w29,w14,w7,w70,w3,w6,w2],[w29,w7,w70,w3,w6,w2],[w29,w14,w7,w0,w60,w6,w2],[w29,w48,w14,w7,w0,w3,w2],[w19,w7,w0,w127,w6,w2],[w54,w7,w0,w127,w6,w2],[w7,w0,w127,w6,w1,w2,w21],[w19,w7,w0,w3,w6,w168,w2],[w54,w7,w0,w3,w6,w168,w2],[w7,w0,w6,w168,w1,w2,w8],[w19,w7,w0,w61,w6,w2],[w54,w7,w0,w61,w6,w2],[w7,w0,w61,w6,w1,w2,w21],[w14,w7,w0,w61,w6,w1,w2],[w19,w7,w0,w61,w5,w2,w8],[w54,w7,w0,w61,w5,w2,w8],[w7,w0,w5,w100,w1,w2,w8],[w313,w7,w0,w5,w1,w2,w8],[w110,w7,w0,w61,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_8 : LevelN true s35_T 6 s35_d_6_8 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 394 [7403686858118455067,18212670001821290937,3339858952397871504,279061306354827980,15893688535963177200,10444666673074264524,14755964678844565913,403517812460355020,17366969926083944016,16078136403562114861,12806195725550042354,12839624957533040120,17955272902505475569,11736189459998149490,4465520730339024416,12971457204047897136,4464090734856632497,10056793818743409472,13372492274807327883,25383265967816184,2172602950297481847,6980447846604612069,8890173786970607240,9873433584194305528,1088494007484282235,8902644626124812768,16107266684768426875,1148683885597292624,16100436776127543231,1953170310883572320,4465236939846467056,16105982571184098448,17888193240807279712,14240450165956386877,1123660254652534614,18087546638900496576,14324144742733971981,6160992403686266262,914298848288703455,13526142813410461317,13504099973934252859,8891826866544063419,13279991600485459468,10068844265664749189,13311439317271206686,2025584820365316245,76]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_9 : List (List Nat) := [[w19,w7,w0,w3,w6,w100,w2],[w54,w7,w0,w3,w6,w100,w2],[w7,w0,w6,w100,w1,w2,w8],[w485,w7,w0,w6,w1,w2,w8],[w16,w4,w7,w6,w1,w2,w8],[w16,w19,w7,w0,w6,w2,w8],[w16,w54,w7,w0,w6,w2,w8],[w7,w0,w6,w1,w26,w8],[w14,w7,w0,w3,w1,w2,w26],[w14,w7,w0,w3,w1,w26],[w144,w7,w0,w3,w6,w2,w26],[w7,w0,w6,w1,w26,w140],[w144,w7,w0,w3,w6,w26],[w202,w7,w0,w6,w1,w8],[w202,w7,w0,w486,w6,w1],[w121,w7,w0,w6,w1,w2,w8],[w121,w7,w0,w6,w1,w2],[w14,w7,w37,w0,w1,w2,w8],[w14,w7,w0,w304,w3,w1,w2],[w14,w7,w37,w0,w60,w1,w2],[w87,w7,w0,w6,w1,w2,w8],[w47,w19,w7,w0,w6,w2,w8],[w54,w47,w7,w0,w6,w2,w8],[w47,w14,w7,w0,w1,w2,w8],[w47,w14,w19,w7,w0,w3,w2],[w54,w47,w14,w7,w0,w3,w2],[w126,w7,w0,w6,w1,w2,w8],[w487,w7,w0,w6,w1,w2,w8],[w4,w7,w38,w6,w1,w2,w8],[w19,w7,w38,w0,w6,w2,w8],[w54,w7,w38,w0,w6,w2,w8],[w488,w7,w0,w6,w1,w2,w8],[w169,w19,w7,w0,w6,w2,w8],[w169,w54,w7,w0,w6,w2,w8],[w170,w7,w0,w6,w1,w2,w8],[w170,w7,w0,w6,w1,w2],[w170,w7,w0,w6,w1,w8],[w170,w7,w0,w6,w1],[w171,w14,w7,w0,w1,w8],[w7,w70,w0,w6,w1,w2,w8],[w89,w14,w7,w0,w1,w21],[w89,w41,w7,w0,w6,w2],[w89,w41,w7,w0,w6,w21],[w14,w170,w7,w0,w6,w1],[w41,w28,w7,w0,w3,w6,w2],[w243,w7,w0,w3,w1,w2,w21],[w243,w7,w0,w3,w1,w2],[w41,w7,w0,w3,w150,w2,w21],[w41,w7,w0,w3,w150,w2],[w78,w7,w88,w0,w6,w1,w2],[w14,w7,w88,w0,w3,w1,w2],[w41,w78,w7,w0,w3,w6,w2],[w41,w78,w7,w0,w6,w2],[w41,w14,w7,w0,w3,w2],[w489,w7,w0,w3,w6,w2,w21],[w318,w7,w0,w3,w6,w2,w21],[w7,w167,w0,w3,w6,w2,w21],[w41,w20,w0,w3,w6,w2,w21],[w318,w7,w0,w3,w6,w2],[w7,w167,w0,w3,w6,w2],[w41,w20,w0,w3,w6,w2],[w7,w70,w0,w60,w6,w1,w2],[w41,w7,w0,w3,w248,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_9 : LevelN true s35_T 6 s35_d_6_9 := levelStep_fast (nl := 561) (nx := s35_x_5) (decHints s35_P 588 [6800681431780953593,15005416728614161410,4464062221067879391,17664735136781469920,145610546738244653,8225768145212812480,4465898897498975728,2674615648093594113,16099261725805825109,1242422561929479618,5900432590823362443,13601401715942577749,1047982543645228232,14703843325237190553,2675734118588713867,2460405921363387682,2162497676697018853,16509682499468817010,14041984822859670049,16096096924014874479,2455551880131780627,13990129254213489631,1006600855155567720,3875288889327518454,17308481117216437196,9670376150658134333,7421969990870493275,7301881068886893170,13309863295917274709,2658634668617171048,12817840826484689694,2586514247188292072,1021742423594903086,2474206173958447136,14703842795767091750,1007893621984531423,14463518894694915974,15875538278848970189,1004426822060613259,10078172558053399559,2762490246348398540,4478023210227165366,10055198194950255957,2473147061061520230,7007034506052194898,8902344926144822781,161301152851000203,17681872077073866581,8880389635062525485,18018645982929980299,8880389809493537085,15859159975417842446,16114160778760391485,16347938601510885395,15979901634134015961,887558719090710707,12814651958202757343,14974874339181982160,4465059407765215414,13240531712214830209,12812936454576656567,2814177710640844976,13371381631803224287,14489170147620591543,13670973663745015245,2814184333480415709,5931816728248835292,508335427911680991,511385308]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6 : List (List Nat) := (((s35_d_6_0 ++ s35_d_6_1) ++ (s35_d_6_2 ++ (s35_d_6_3 ++ s35_d_6_4))) ++ ((s35_d_6_5 ++ s35_d_6_6) ++ (s35_d_6_7 ++ (s35_d_6_8 ++ s35_d_6_9))))
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := (LevelN_append (LevelN_append (LevelN_append s35_l_6_0 s35_l_6_1) (LevelN_append s35_l_6_2 (LevelN_append s35_l_6_3 s35_l_6_4))) (LevelN_append (LevelN_append s35_l_6_5 s35_l_6_6) (LevelN_append s35_l_6_7 (LevelN_append s35_l_6_8 s35_l_6_9))))
def s35_x_6 := toC16 s35_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_6 : 639 = s35_d_6.length := by decide +kernel
def s35_d_7_0 : List (List Nat) := [[w9,w4,w0,w3,w11,w5,w2],[w4,w0,w3,w11,w5,w1,w2,w10],[w12,w4,w0,w3,w11,w5,w1,w2],[w4,w18,w11,w5,w1,w2],[w16,w4,w3,w11,w5,w1,w2],[w4,w0,w11,w6,w1,w2],[w4,w0,w11,w5,w1,w2,w8],[w84,w4,w0,w3,w11,w5,w2],[w84,w4,w0,w3,w5,w2],[w4,w0,w3,w53,w11,w5,w1,w2],[w4,w0,w3,w53,w5,w1,w2],[w4,w0,w3,w11,w5,w1,w2,w25],[w4,w0,w3,w5,w1,w2,w25],[w27,w4,w0,w3,w11,w5,w1,w2],[w27,w4,w0,w3,w5,w1,w2],[w57,w4,w0,w3,w11,w5,w1,w2],[w57,w4,w0,w3,w5,w1,w2],[w4,w0,w3,w5,w1,w2,w309],[w4,w0,w3,w490,w5,w1,w2],[w9,w4,w0,w3,w244,w5,w2],[w9,w4,w0,w3,w5,w2,w55],[w9,w4,w0,w3,w5,w56,w2],[w9,w4,w0,w3,w5,w2,w10],[w9,w12,w4,w0,w3,w5,w2],[w9,w4,w18,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_0 : LevelN true s35_T 7 s35_d_7_0 := levelStep_fast (nl := 639) (nx := s35_x_6) (decHints s35_P 975 [1765711457060722705,1851431737475209262,2236981768775643547,795743347379581106,6989253535186755340,1095517243548191505,13129316523789200149,5418941902192996592,16208891639478954806,13696821972894946063,16403228319714713395,17378016650467520289,17446413065098854323,3545180844438581971,314483938816993,6874727308219891473,2157452511436345352,13814249459147479760,13065152866379096943,12834989605354216688,11236728394673490816,603409783088931584,4542930305252916149,1364941481332030911,15783858816110228031,15783909385471069147,1093521741594221323,14263366149209329548,5692800561279561951,16572261285840748560,17731060897517888799,3110601076097581015,1347343408685584769,1563078009763365163,12759455194885983787,13096010164327546293,1653435720053669296,1851737071221940095,12759457204905126811,12766318120854558178,1347334037092510482,1563506819206306603,15783950506613484331,10365892002739619256,2239400723166245872,2661750435070145989,7502770474218362470,9001360166276398204,7384891569269511014,11221768944139791286,9199513673488083755,5832494683619003891,17345124623341253263,17527811249456460084,17424342178666097473,17632801186897491725,5745381397828353868,5977279166509087668,11181201323506610655,3549669673101549355,6667313125157041683,3393164634502853295,5027162854108785908,13499808918640071444,14615504807283862427,16555302396844009717,16557342623027023794,17506341365944909041,9199565684037725003,7044956296230469304,13144805228729361476,2191486885265369531,12350748056795999723,1230803293666416230,5423199562086027595,795812448879463179,4746525430255389627,3321881479737515514,4833284081548399379,840875342348509457,12761437386684741291,1004610709288431897,11176159532395073847,6564473211578594017,795772574443311374,7129410075240020431,5827409521332254495,11177392692968493332,12759057222012574129,6264959091374059289,2159601333353369355,796026674747214725,1400371767066295759,16077315970361594735,11176163740617390929,16105072718182174481,12738624978286513745,1463915336559538368,17501435713078550289,12037543447716229492,1852591815674933521,7358310659448566171,796023378207588856,1267233297466592270,16942009019816877553,1250621151220551441,12738692981179587483,5697360632443093168,13038124533039058714,11173882772633729423,16238817083341258209,6582885096405038838,9032843555736607515,665582793183]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_1 : List (List Nat) := [[w9,w13,w4,w3,w5,w2],[w9,w4,w3,w5,w2,w58],[w16,w9,w4,w3,w5,w2],[w9,w4,w0,w3,w6,w2],[w9,w4,w0,w3,w5,w2,w8],[w9,w28,w4,w0,w3,w5,w2],[w4,w0,w3,w66,w5,w1,w2],[w4,w0,w66,w5,w1,w2],[w4,w0,w3,w166,w1,w2],[w68,w0,w3,w5,w1,w2,w10],[w13,w68,w4,w3,w5,w1,w2],[w68,w4,w3,w5,w1,w2,w58],[w68,w4,w0,w3,w6,w1,w2],[w68,w4,w0,w3,w5,w1,w2,w8],[w12,w4,w0,w3,w5,w1,w2,w10],[w12,w0,w3,w5,w1,w2,w10],[w4,w18,w3,w5,w1,w2,w10],[w13,w4,w3,w5,w1,w2,w10],[w29,w4,w0,w3,w5,w2,w10],[w16,w4,w3,w5,w1,w2,w10],[w16,w4,w3,w5,w1,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_1 : LevelN true s35_T 7 s35_d_7_1 := levelStep_fast (nl := 639) (nx := s35_x_6) (decHints s35_P 889 [12804200988855623515,12618735948850617105,14343390549125488406,13096117752773587217,12779908541114611121,17437077853585873685,13290649704843647908,14245366871212606897,1735488429495338974,17705144459259199869,1716295161294576534,16094621458949337580,9637360547322510704,6595622284121627483,13747193739407253192,1851431544061610117,12961741524826168081,13329372726252404245,16653737191094058331,10339429244318027611,16094711740481700029,13094228178538380912,17344891635272235760,2447056267138521956,832052842787616779,9825594039824594543,13324169670108863323,13310658859524381573,10113778016042320096,13794771436914133551,14973613039506886133,6621127638865354526,1449907633450761231,8205377494735764591,11461198713493975438,13650276022436451312,2157450179187103477,16959133394773575912,1291911806892617518,6617741760460601435,16971829381797371660,13284312238386175979,10191511497298474421,12895995828005822811,1231665316837277969,2166759953519049739,822221373907427830,12761437433928659871,11392751406622847849,13794256325818487263,2168057030808309984,16260560850251750923,4175031129125494265,16241631376512716299,18271630451184623793,16240281492921641245,2157418494186951009,11664067677922595098,5328087647813441474,11759209992800113020,1918844130062306801,8940200642300972334,1157843455171055839,16096322469766487932,16103770754841123729,8964351359991223713,12759455842146174918,17852465838791573728,7646532390496176937,13884792011886736287,11664092186315239600,13243374503955837104,17856683509521305008,12370083808611870733,6994848669496754556,2039861345626050539,2026081538988708139,17732384359405321551,2189241315053625828,17933663564085769887,16139512470192845268,1279370688250057137,17488004342156041803,6565679032308480797,10024440688926203386,5192074986788140513,13022635373068438289,12991556100200024900,2274844614519889396,13132422068945080511,12817045754238153188,13595182812119113212,12880209034583342026,16080967448840494866,11176163929009025473,6481490769749154225,5310044449813912049,13023764385214608459,13464546541246106372,16238887293453065133,5536081527178337489,2158946397714455569,2158560904315264876,13815858116397346956,2160315703447264767,16225109903029566396,17635621006067449935,2160536769829788701,945180601025159676,16139769792087966177,759630416179921]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_2 : List (List Nat) := [[w4,w0,w3,w6,w1,w2,w10],[w4,w0,w3,w5,w1,w2,w10,w8],[w4,w0,w3,w5,w1,w10,w8],[w28,w4,w0,w3,w5,w1,w2,w10],[w28,w4,w0,w3,w5,w1,w10],[w4,w0,w3,w5,w1,w2,w10,w25],[w36,w4,w0,w3,w5,w1,w2,w10],[w36,w4,w0,w3,w5,w1,w2],[w22,w4,w0,w3,w1,w2,w10],[w22,w4,w0,w3,w1,w2],[w42,w4,w0,w3,w5,w2,w10],[w42,w4,w0,w3,w5,w2],[w4,w0,w3,w245,w5,w1,w2],[w69,w12,w0,w3,w5,w1,w2],[w69,w13,w4,w3,w5,w1,w2],[w69,w4,w3,w5,w1,w2,w58],[w69,w4,w0,w3,w6,w1,w2],[w69,w4,w0,w3,w5,w1,w2,w8],[w69,w28,w4,w0,w3,w5,w1,w2],[w12,w4,w3,w5,w1,w2,w58],[w12,w4,w0,w3,w44,w5,w1,w2],[w4,w0,w3,w44,w5,w1,w2],[w12,w4,w0,w3,w5,w49,w2],[w4,w0,w3,w5,w49,w2],[w12,w4,w18,w3,w5,w1,w2],[w13,w12,w4,w3,w5,w1,w2],[w29,w12,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_2 : LevelN true s35_T 7 s35_d_7_2 := levelStep_fast (nl := 639) (nx := s35_x_6) (decHints s35_P 1053 [17641126729155394863,12324083546743311206,13101498411350536319,846326945328002020,12731870467321475147,3797862497804688884,5419153218713280331,13627314872839164383,15123049194430733813,16275741716768431614,2157754048056187776,12961886469861608238,17633512147983208372,17901278508527514443,1102100922172145181,2016126709905880244,2183029888022093297,12762042317263275184,13022107606731060404,17635898083163458356,16073098579952004637,12876901700452872689,16090065974575837970,16955804065746585793,1653348051723874783,10312671339953736689,2159029558926125867,5404852499874176943,16122638121408180320,2161430815007702257,10168552578934897470,12682945787441389387,3471696981918756336,15122818257277481649,12741210884281668798,16090149797685588724,3311837734123729922,8283320704416658288,13527546840605204275,18087264932532388575,1412770374407159069,206966918957444913,16482525783089971964,13106001905108917744,16131944430693264884,11357439504286875345,12799756856532599519,17848292444543609328,11262409685092789021,14189104999366892701,3310934015287893499,17347229924835929088,18280319460015280429,139858652463837485,7002529839571079903,17803537660560355260,3241780262377324845,793179025527528203,12880496209517518091,13358203208290348528,2159982136160022704,17347779864154651787,13886218193277268269,15783916284829882841,2158005844878035931,12876092442123373391,3142123937053335314,3110846817153233195,3110604710383567327,3104810690130342577,16086609369439002382,206933792834903793,18280305422415805879,3142123942934688045,12876088390077493547,12766344921126975929,3103737891767003922,3103756257456206513,3110604710385226417,15974476454274521867,12733349462303186418,6655778272399175869,1231102366346985745,17370578084584950620,11221575041539690797,10511226938867292945,17429259385285513502,13768312276561027373,6643108667310477584,14173639059532806705,1571669594766840085,16079554868948426542,18014781144188698914,1280742836087629325,6980574192704296494,6633251469528516034,13552139815129415903,873894190552133808,818541649210379019,1309969035958607694,16071952433230689737,12919487107309093666,16094763100458128148,7333480170388763426,17489195231020232909,16941448987060949549,13162731667549722959,10226314844930730202,3311102885583565073,17880099267685834594,4233154290332897837,13574376639520486219,12342875865168689850,13992115278698438414,3313442520376877791,12876558500622426082,2512774813435638553,15447960207142073013,12761425704591929526,3665696085756678834,12768513270048231696,12759469316796263933,1346905122842284722,1346905122985290651,1346914035998731051,17487806773090431275,3313999182363185709,3311867749684992835,12735529599332937043,3665703412350235325,12370037087438823190,3105956718672273315,1264685887949509297,16911327981067251185,10178448737173712369,10180620707205886687,3310964660861198221,5407689387679080435,6980357381108185779,12912628457454563747,2607004817605012978,18067899504324975183,1004842247522301453,16076076825459089206,1558049868354389058,13452423177317944731,1250297422668478986,13456116531319347409,900538]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_3 : List (List Nat) := [[w16,w12,w4,w3,w5,w1,w2],[w16,w12,w4,w3,w5,w1],[w12,w4,w0,w3,w6,w1,w2],[w12,w4,w0,w3,w5,w1,w2,w8],[w12,w4,w0,w3,w5,w1,w8],[w28,w12,w4,w0,w3,w5,w1],[w4,w3,w5,w1,w2,w24],[w4,w3,w5,w1,w24],[w4,w3,w5,w1,w2,w23],[w13,w4,w6,w1,w2],[w16,w29,w4,w3,w5,w2],[w16,w4,w3,w61,w5,w1,w2],[w16,w4,w3,w6,w1,w2],[w16,w4,w3,w5,w1,w2,w8],[w16,w28,w4,w3,w5,w1,w2],[w4,w0,w3,w6,w35,w1,w2],[w87,w4,w0,w3,w6,w1,w2],[w4,w37,w3,w6,w1,w2],[w4,w0,w6,w1,w2,w8],[w4,w0,w3,w6,w1,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_3 : LevelN true s35_T 7 s35_d_7_3 := levelStep_fast (nl := 639) (nx := s35_x_6) (decHints s35_P 902 [1612758355995123553,1347040737869573616,6065769385621446955,17573378256835632998,2512834753252652077,17793179729506249576,4818687470233158701,3021134496751130,13340470493870522591,3310765488485838330,12768513136923959220,9281147936304213501,16442073508808624907,13768312249295878447,16915312251847438826,12731879843442208243,18066947824637259258,3678805048518714669,16117006442507218422,2014903792349025858,3906529688977189707,14218672461778662111,13039700891701147239,12326762495269055249,12370004088687091627,3110761584504528742,13119379414419968787,3891116998896301674,12370149021176968038,1383612183336430571,17373852580523496159,16073658360719806838,16076970724114168370,12768887194008120658,17450976728051749554,3310984792587105581,12766344921450483990,16074248274263091986,9723574385839837794,13705969751231225617,3310821023591609009,1954177285377667446,18042228893308969695,11177371001432012573,13015126043725586427,1007507655783550463,215676227516838808,2005841200366598634,13777430788513405947,14280340352392885049,12828272638486848307,3976100621221047793,3311904854287872479,16078328317912211218,7434864321477158002,1268635968428236571,4918469820101106097,11664391281552786401,1153222678417760542,3310163791049666560,18018814217057132423,4900445996038727469,3310199171530340752,6469189908541997207,17654119744179575170,10347555803486607149,16113529682113984907,16086305916616308034,589397080334667634,1131304661879893493,1026613183348072499,4818847096368169695,5201077268762458902,18085231274109137631,2176048045575198765,7395017681052569600,16125418497687366426,17650205075601123521,7743990077240058037,16079348666912506591,16121520626638937954,16092856944985620096,12733268436761754994,14424455352931958192,9430497866268129292,3313754185709514958,17651026607487508233,3310340067761898763,2355578466677492505,808728119869573899,12732274774271939083,16092849305138805085,211682042351592850,7746792346031890432,3312781384230014873,16285019757267136756,8487761068240372,17789781514890722826,9430347625805682989,3313121964595949050,16139485254239051705,3311028494319613649,10583416440689450757,16071708795929043966,8277578768535454114,4192276543669469199,13063304200994116997,3312479087287980539,17904673813521365082,3311720167229327917,11321480120636405176,16072165223677711071,16510837446558427810,3313421030949137906,6137596112297545930,13773450841985527285,14823873248710016854,153600533342322096]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_4 : List (List Nat) := [[w14,w4,w0,w3,w6,w1,w2],[w126,w4,w0,w3,w5,w1,w2,w8],[w4,w0,w3,w5,w1,w2,w8,w25],[w246,w4,w0,w3,w5,w1,w2,w8],[w34,w4,w0,w3,w5,w1,w2,w8],[w34,w4,w0,w3,w5,w1,w2],[w4,w38,w3,w5,w1,w2,w8],[w4,w38,w3,w5,w1,w2],[w28,w4,w0,w5,w1,w2,w8],[w28,w4,w71,w0,w3,w5,w1,w2],[w4,w71,w0,w3,w5,w1,w2],[w28,w491,w4,w0,w3,w5,w1,w2],[w28,w4,w111,w3,w5,w1,w2],[w4,w111,w3,w5,w1,w2],[w7,w0,w3,w91,w1,w2,w146],[w492,w7,w0,w3,w91,w1,w2],[w493,w114,w0,w3,w5,w2],[w114,w0,w3,w5,w1,w2,w247],[w315,w114,w0,w3,w5,w1,w2],[w7,w37,w17,w6,w1,w2],[w45,w7,w0,w6,w1,w2],[w7,w0,w17,w6,w1,w2,w21],[w14,w7,w0,w17,w6,w1,w2],[w7,w0,w6,w1,w2,w23],[w13,w7,w0,w6,w1,w2,w21],[w14,w13,w7,w0,w6,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_4 : LevelN true s35_T 7 s35_d_7_4 := levelStep_fast (nl := 639) (nx := s35_x_6) (decHints s35_P 839 [6128207419592072971,16090004624994332672,13668641936668317106,6426062016114204877,3313191234661954271,3310802627929133621,2766644131716736409,17462622752428303071,3311097841193013867,11393538058565137803,15649436690565149407,13453060551265071839,16093017195284394036,10439086430186605490,15793544773955038706,16096713861905105244,12546461622206172850,13813348936308356159,2063199159301320186,13490157964069876764,16112677821552313055,11212621865281565378,5489308411770114865,16912180842898259055,3311767366906949106,14041942503333800730,17398863295265372406,3688505248717056813,3317357956230561792,14042039757153288927,1153679253250957145,16001289544796279233,3473119762886688832,3311760006572809696,2177039647915499980,3316421727481443100,17631986385508556550,18171450759269313581,12819016079033688043,12810045689466582196,17531188651546264644,3311222009416592685,16121599335268015949,3138215035868395474,9430307045217901355,6656684511804568758,1651745677998508897,5263023369380864,231494605254683443,2162221578112206430,4611789458420010465,2674594908750078016,2310366284710228258,10024945683643442974,1382924132889072305,3110600843085680641,2171549905928213025,1563223927163724427,9635466844694055774,17410122264256318299,13021089808040172845,837874089861532464,12876883962218861279,1460447423404830994,12799424454882669363,15064995049305615122,13701040911393927448,13285104193978359840,924046810602572680,2723795064060932208,18074473663598243320,3313190148715707693,14615274665348882206,14232868156679785180,16347906316047363580,3310679599913421959,16509672400852541342,361709513629117938,3311656652608038178,3310798861877927902,10368094603213403630,2458734434457719225,17667390372018754361,17676397571273473837,2457726364495830960,3312101617166054117,5932967926673252991,17500845412865728302,3310202157393637976,2932411796346102726,13990980757578588699,16076667713835889196,8628665927342340850,3310676567669416487,16305051506979299279,10084159920554717746,10023758346057386994,278979086355788511,17654200918859833121,2679115905588376203,6281946565153316654,155584342229144802]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_5 : List (List Nat) := [[w29,w7,w0,w135,w6,w2],[w29,w7,w0,w3,w494,w5,w2],[w201,w29,w7,w0,w3,w5,w2],[w29,w495,w7,w0,w3,w2],[w29,w7,w0,w6,w2,w8],[w29,w7,w0,w3,w6,w2,w21],[w29,w14,w7,w0,w3,w6,w2],[w29,w28,w7,w0,w5,w2,w8],[w16,w7,w79,w3,w6,w1,w2],[w7,w79,w0,w127,w6,w1,w2],[w7,w0,w127,w6,w1,w2],[w319,w7,w3,w5,w1,w2],[w7,w79,w0,w3,w6,w168,w1,w2],[w7,w0,w3,w6,w168,w1,w2],[w496,w7,w0,w3,w6,w1,w2],[w7,w79,w0,w6,w1,w2,w8],[w7,w79,w0,w3,w6,w1,w2,w21],[w497,w320,w0,w3,w5,w2],[w16,w7,w0,w61,w6,w1,w2],[w7,w0,w61,w6,w1,w2],[w7,w0,w61,w5,w1,w2,w8],[w16,w319,w7,w3,w5,w1,w2],[w16,w249,w3,w5,w1,w2],[w16,w7,w0,w3,w6,w100,w1,w2],[w7,w0,w3,w6,w100,w1,w2],[w498,w7,w0,w3,w6,w1,w2],[w16,w7,w0,w6,w1,w2,w8],[w16,w7,w0,w3,w6,w1,w2,w21],[w16,w14,w7,w0,w3,w6,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_5 : LevelN true s35_T 7 s35_d_7_5 := levelStep_fast (nl := 639) (nx := s35_x_6) (decHints s35_P 832 [5973939008425176699,12816595680329997947,134459129620967901,17431301167193553854,279034077528993853,13324885532085448373,12739280455324506910,16964193297070000268,13380699172176129259,17036005494983246105,17032199897057094892,7961217265175823327,2098074200270419896,15788931663867144411,12816595680296286237,17897373020433842653,1118315271358904320,9227743699255955280,17893046870885269752,17893047130150764605,16118451203077021757,15999126598166902864,17781847668269604693,4463068125116941589,6053927896370896864,9777336641592227903,12740038310752024699,5863499043290632397,17678221789673807646,13293312395095388477,17693324887584923527,16069421788061585469,1510388613885984,9312871269195453407,1431931733063702005,1431896591372873305,1059435219233191251,3341671562483903518,28816008894915040,7928696916203140720,9698034052348553734,209049312454906847,7351551097422938224,9625607505229486156,5554772147261488630,4695894392406147405,4257609606548807710,5791380886161973278,13524510227403526758,3341129825564621744,7345720580670115920,8897983095830805534,6200255724023586924,7406090107857428310,15256712455284310,4403155878253037158,47945304149721526,2297284845923734495,13284353228468695218,8070619503468339381,17334355556715573493,11529375439894124333,9627242095061851658,15672847621508047839,5502801091475058074,10754042415657884431,10966896165651346821,1248128165518180504,2584892729293787872,4466399858102044423,2162256978291403650,77093431450407402,4918459789746380304,13691474703898550752,5979748623702013418,13818545559826100959,2584945506047278000,11592261379161075290,6901200164714855920,13477901504618396524,6902627757893356475,16531708162000813164,4381937956003142033,13813171116803505651,504405068453190442,1113197305443350318,27038244518641136,2584785442706427072,10413130501040831522,6900116216063034960,93562338451679]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_6 : List (List Nat) := [[w499,w249,w0,w3,w5,w2],[w7,w0,w3,w6,w1,w2,w26],[w7,w0,w3,w6,w1,w26],[w202,w7,w0,w3,w6,w1,w2],[w202,w7,w0,w3,w6,w1],[w7,w37,w0,w6,w1,w2,w8],[w14,w7,w37,w0,w3,w1,w2],[w47,w7,w0,w6,w1,w2,w8],[w47,w14,w7,w0,w3,w1,w2],[w28,w7,w0,w6,w1,w2,w8],[w14,w7,w0,w3,w6,w1,w2,w8],[w7,w38,w0,w6,w1,w2,w8],[w169,w7,w0,w6,w1,w2,w8],[w7,w0,w150,w6,w1,w2,w8],[w7,w0,w150,w6,w1,w8],[w171,w7,w0,w6,w1,w2,w8],[w171,w7,w0,w6,w1,w8],[w14,w7,w0,w6,w1,w2,w8],[w89,w7,w0,w6,w1,w2,w21],[w89,w7,w0,w6,w1,w21],[w89,w14,w7,w0,w6,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_6 : LevelN true s35_T 7 s35_d_7_6 := levelStep_fast (nl := 639) (nx := s35_x_6) (decHints s35_P 697 [13092158391313367009,10583267938332991712,5786653125011795494,2818725823950626336,17380480844990713292,12768794697596412733,17849673760994935272,2851587056864015165,16099849583708145662,17503435887640192051,7444456968945816381,13237979407088492754,6153414990399416007,10044683459788938790,3737743969948149387,3450411023229931047,158252580782531152,10025012917093044959,17735741847306903986,3737743655191077693,17429579278383791608,17296694354595455805,6044608320671757117,10025683632307933919,2675739877558181666,16078460021941331234,68991056147070259,11936322810149164571,4467064913279691455,11548319220897809139,1134995067098757797,6195921729606526460,1458591587511368704,5909916721653892063,4403154898529558069,2585122468639175094,2477584853417555742,4890685186459780063,4890737937530593029,1088506552508353735,14739726838114484464,17527094964189446144,12392538240875004989,4464721015599067570,5764831952427540372,362225525267431454,2932444057539335506,13565932467796468251,7545981434463412776,2170772405665026594,4466801032326276389,9626369939333860,15524485303880065573,7125361279121015328,6782958382684783583,18313086487415889952,16771198164255892740,963862537506796385,11736182914968599835,4396707281041829476,2748273110856565727,2473076951342136822,3618046729391231586,2401508637815407845,12806180947241330870,15700205680742759624,4478800164049724608,7076630502977917919,442252584403354591,16308134268563564112,16096466000271529303,7196408684883]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_7 : List (List Nat) := [[w89,w14,w7,w0,w6,w1],[w28,w7,w0,w3,w6,w1,w2,w21],[w7,w0,w3,w150,w1,w2,w21],[w7,w88,w0,w3,w6,w1,w2,w21],[w7,w88,w0,w3,w6,w1,w2],[w78,w7,w0,w3,w6,w1,w2,w21],[w78,w7,w0,w6,w1,w2,w21],[w14,w7,w0,w3,w1,w2,w21],[w41,w7,w0,w3,w6,w2,w21],[w41,w7,w0,w3,w6,w2],[w171,w14,w7,w0,w3,w1,w2],[w14,w7,w70,w0,w3,w6,w1,w2],[w7,w70,w0,w3,w6,w1,w2],[w14,w7,w0,w3,w60,w6,w1,w2],[w14,w7,w0,w60,w6,w1,w2],[w7,w0,w321,w1,w2,w8],[w322,w7,w0,w5,w1,w2,w8],[w322,w7,w0,w5,w1,w2],[w28,w7,w38,w0,w5,w1,w2,w8],[w7,w0,w3,w248,w1,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_7 : LevelN true s35_T 7 s35_d_7_7 := levelStep_fast (nl := 639) (nx := s35_x_6) (decHints s35_P 582 [6044644604627902242,13123863007004552162,4490739945032551272,2759622594077559586,2679119670583171878,2747800650670809573,1048060247279918886,11736137178335957983,5909072324448890363,11906943453956550128,12734966682368037855,8501838790311933339,7822863635450978137,2460380226278488940,6150050519187412229,2747867253217516191,2748995863616392034,16634658702894435686,4464846325887608353,4434750830819657125,2462716792716233486,16081904291188449494,17749552405928476386,7013194658406511933,16078665674112689110,4463089079327522643,4463263903392697110,17362184832789895974,18289065077675720493,6043774125758741504,17923574313488039411,13714550545732830525,3349330387576273080,1958500387874169823,12816599555115965213,12816595680296284637,17922390474489377245,11369772652958515261,1005886973758307292,10039999055290927962,16518640245941031903,10024490649192226658,7300989077915067938,7351716423971763749,2662435774996571103,1432140486091628482,3311724284366337382,6174705119735141707,5939257778618323063,10729051153901954304,377728863148905439,7359552640891887829,15491367603278176101,5973562208647547747,6346661757221813749,7078881406178453030,7061923493010670434,12818289239320146354,281306165146664625,2011731767920035043,1956358969159284715,71547634973404139,3310249334068882400,3338050361188419468,1973247486624407632,7196748403954097035,551]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7 : List (List Nat) := (((s35_d_7_0 ++ s35_d_7_1) ++ (s35_d_7_2 ++ s35_d_7_3)) ++ ((s35_d_7_4 ++ s35_d_7_5) ++ (s35_d_7_6 ++ s35_d_7_7)))
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := (LevelN_append (LevelN_append (LevelN_append s35_l_7_0 s35_l_7_1) (LevelN_append s35_l_7_2 s35_l_7_3)) (LevelN_append (LevelN_append s35_l_7_4 s35_l_7_5) (LevelN_append s35_l_7_6 s35_l_7_7)))
def s35_x_7 := toC16 s35_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_7 : 189 = s35_d_7.length := by decide +kernel
def s35_d_8_0 : List (List Nat) := [[w4,w0,w3,w11,w5,w1,w2],[w500,w4,w0,w3,w5,w1,w2],[w9,w4,w0,w3,w5,w2],[w68,w4,w0,w3,w5,w1,w2],[w4,w0,w3,w5,w1,w2,w10],[w69,w4,w0,w3,w5,w1,w2],[w12,w4,w0,w3,w5,w1,w2],[w4,w18,w3,w5,w1,w2],[w13,w4,w3,w5,w1,w2],[w29,w4,w0,w3,w5,w2],[w4,w79,w0,w3,w5,w1,w2],[w4,w3,w5,w1,w2,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_0 : LevelN true s35_T 8 s35_d_8_0 := levelStep_fast (nl := 189) (nx := s35_x_7) (decHints s35_P 807 [797331945993470435,2238687098014666225,2247352422765631506,4619773964761366532,298783765443011,12695647619591897137,13477866542016430130,13159763421198151503,1445421425889556921,3418510360220864411,1347334062516164095,3103738758780899083,12758991432878982371,1170673230212602651,5625843727545736977,16155256509198541023,3472328295469559835,1506931130761944592,11813235463892441407,1563067864890149617,9158983615861797131,1202842727131846067,1004502541315882843,6600603531356700570,13375936133103728479,1238898863802813936,1277632725710798783,1851467334164176651,143582615873624878,135000308881169983,1216167402191655197,2164857127801910814,12775335619200864993,1332803492635544336,215960589004848913,12775487226565599455,13190463913532134388,4544639779631869713,1498938714759047922,9151860574938516764,5409582575736894647,5420921488202528895,14265854634035719411,793179025514345137,18136030587625009183,17302550473893486337,1347334037502131972,11174190136243052443,14697182683035806507,800428183100191025,15067270710384374033,2260576206212955676,13654644737369841566,501533979923321056,17577601151822508513,17385658328504451533,17866183474946030093,11592102372547703030,3142135610930683757,1004631655982477455,1377844620651371415,1267497149052006827,2238838702687198015,10165521066958671637,1242132688817557681,13133326159647537361,1004507996205223408,12988156982328472026,16096059867186646890,3110612544409091488,17524002243571004081,16076194259197440833,5699972805948415648,18317353210259653698,16117680339406731776,4952820782501404032,11665242545274732099,1974248923658656542,11759799124387688655,18018323447806833551,4511229821986070299,16145012694689161696,16430324346656988833,2022417406500295417,16221580892374679825,13520701096837726537,2182472176477385450,1579283544826510912,1016421500219154462,3414288018672946239,2180672270314299202,1006584263530661866,19125298203]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_1 : List (List Nat) := [[w16,w4,w0,w3,w5,w1,w2],[w16,w4,w3,w5,w1,w2],[w4,w0,w3,w6,w1,w2],[w4,w0,w3,w5,w1,w2,w8],[w28,w4,w0,w3,w5,w1,w2],[w7,w0,w3,w91,w1,w2],[w7,w0,w3,w5,w1,w2,w24],[w7,w0,w3,w5,w1,w24],[w323,w7,w0,w3,w5,w1,w2],[w323,w7,w0,w3,w5,w1],[w114,w0,w3,w5,w1,w2],[w7,w0,w17,w6,w1,w2],[w73,w7,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_1 : LevelN true s35_T 8 s35_d_8_1 := levelStep_fast (nl := 189) (nx := s35_x_7) (decHints s35_P 758 [217320745738551569,16256617735180231470,16221580892372355506,5351483914219438153,4985222984194978078,14114666799451488580,11745901428743412753,1082064706552967391,12744934142355939345,17377968464858444050,11555378684907237160,17518422077772902623,11795173309396175088,3525107607349211359,6255240526338133712,17424291164555251192,3472275532635012983,13476405875005391759,17654169427639468814,7214192009261959949,136034937123573240,17896495480859461135,9795803660457761549,1715664695079729535,4746539811504407007,18293677762339413498,290991417115865885,241220889653543936,445578393682117376,17713208764526846704,2286523627068962257,6561173302108803581,1007038488044763576,7768553163802749787,17311911863274631951,17778909932031766582,11199245048392059149,22018539388283883,18353867286870286179,18113317952107211533,229687106348281658,3472278612043141086,652448014692975408,2175299006910852790,8926265786377318887,1347334257781470407,3687061272810112754,13853040698730983920,289354085207651121,1690107100304143360,13772812485061061419,17636900965389097981,12876093368313954267,8985449548057652242,16365644416350696311,1347334670217387643,3687061275041520626,18084768111145411,16408367490968774471,13597419180080215232,16365643315740637891,71617857571418127,4261449844659499697,16149402160662784814,4263566496803528305,137217066454102065,4907869347589384062,10019929859855233476,9592088291702525713,3472278612043883572,12123977004625968,4161102867765134083,4161108075831598072,5534376174919563711,1005718404663132160,17894197377690338715,16082015186201385741,5326837811400952496,13524555057284112446,138061319545490930]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_2 : List (List Nat) := [[w7,w0,w3,w501,w5,w1,w2],[w45,w7,w0,w3,w5,w1,w2],[w502,w7,w0,w3,w5,w1,w2],[w169,w7,w0,w3,w5,w1,w2],[w276,w0,w3,w5,w1,w2],[w7,w0,w3,w174,w1,w2],[w7,w0,w3,w5,w503,w2],[w7,w0,w3,w5,w1,w2,w23],[w7,w0,w504,w3,w5,w1,w2],[w13,w7,w0,w6,w1,w2],[w29,w7,w0,w3,w135,w5,w2],[w29,w7,w0,w3,w5,w2,w505]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_2 : LevelN true s35_T 8 s35_d_8_2 := levelStep_fast (nl := 189) (nx := s35_x_7) (decHints s35_P 526 [12770832015786116068,18321175120919306691,5521430599782395914,12951424243139396330,15124134190436238268,1761152768826715419,14045122668823774692,10140941688934214788,8133362294580503724,16107248172636437208,842547423074416,17923631534284705696,4259344339269569293,7184582467234315009,4308603079425265211,2178473498667400139,13912004331924688864,1495477651044899857,14635222471541825759,1144123327999909041,2166408301944053265,16482666554904035780,4805669650513686543,14371003886057154366,1004784210092017524,3595911330879445979,14331613113973197598,11667907336198603850,16475044796535065374,16437069029012872818,11551705990113489071,13533803572162612334,2002903006196731377,14065707337104023468,12674464372867478321,12410596961366466160,8378010579628706619,17829854768004459230,231785181338925837,12865425001620059023,1004793988924956449,14664543580566002444,17055355861656711371,11190620007796145669,775991657480920699,260265895570436,3349390024994500475,9832757149826938988,14667305585683930747,15096366674032244926,1246675560243612948,8899536842673724237,12399688237756977438,9245468817759107912,13170696592085778568,17059582095312470247,0]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_3 : List (List Nat) := [[w29,w7,w0,w3,w5,w506,w2],[w29,w7,w79,w0,w3,w5,w2],[w16,w29,w7,w0,w3,w5,w2],[w29,w7,w0,w3,w6,w2],[w29,w7,w0,w3,w5,w2,w8],[w29,w28,w7,w0,w3,w5,w2],[w16,w7,w79,w3,w5,w1,w2],[w7,w79,w0,w3,w127,w5,w1,w2],[w7,w0,w3,w127,w5,w1,w2],[w7,w79,w3,w5,w1,w2,w58],[w7,w79,w0,w3,w6,w1,w2],[w7,w79,w0,w3,w5,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_3 : LevelN true s35_T 8 s35_d_8_3 := levelStep_fast (nl := 189) (nx := s35_x_7) (decHints s35_P 763 [9794413007453302475,1734193792484380363,1852335221588152653,13265375591594046673,1247139486138896871,16937611071420543256,10284120294393153664,14654285941539826811,12401982826645610766,1268728743256261652,4747109162825959857,14863781932283846721,1928045393300292673,4690975766448222636,4919833955049791553,4891224350902010849,16221580892056137537,8871712897257008705,4060234322250799,13293315174963349679,14048349001033965703,28974334287274014,3397392394140290896,3318624121205710734,9810520602125164421,16179405025272705631,17379077557772496727,17152449765396421602,16169876902444793860,6868375739067040503,1582669017101855825,13897977384491024735,5480304331289705651,3318783816117054443,13897977519392481157,13384339371271622323,12718992181516304414,10439321572584183502,13024656324290440282,16933543596970083054,1225476370463634749,1289072123013894560,16407705949483110459,16409493319555169025,1157541688158209089,4297483090713576368,266804197360079166,4279465281621867294,2162858385399813046,2640886810476603,6774540022430722619,14182136238585151565,17372003202011057425,5107146938075143181,6845475488318636032,6866973186117213680,12879365549549445600,12876143661292760092,16406942450887047954,1590158927631235938,16407152332122627643,2183085374748433985,4878775114843178474,7458206636641357302,16106693118700019899,16607038982598911872,17336076734118252290,14275832919940441629,8880373209903360591,16178320055999432630,7519129016837857441,244104123700894095,8072424932225390176,16148566770362594875,3317832825301894071,193983635238662203,0]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_4 : List (List Nat) := [[w320,w0,w3,w5,w1,w2],[w507,w7,w0,w3,w1,w2],[w508,w7,w0,w3,w5,w2],[w16,w7,w0,w3,w61,w5,w1,w2],[w7,w0,w3,w61,w5,w1,w2],[w16,w324,w7,w3,w5,w1,w2],[w16,w7,w0,w3,w6,w1,w2],[w16,w7,w0,w3,w5,w1,w2,w8],[w16,w28,w7,w0,w3,w5,w1,w2],[w249,w0,w3,w5,w1,w2],[w7,w0,w3,w5,w509,w2],[w7,w37,w0,w3,w6,w1,w2],[w47,w7,w0,w3,w6,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_4 : LevelN true s35_T 8 s35_d_8_4 := levelStep_fast (nl := 189) (nx := s35_x_7) (decHints s35_P 689 [17374502396360933828,14779917975700990989,12766321666666008548,4487250155785166498,13709495855128347104,13240828678618711520,12413128680359719660,17488016242691579595,16185457333846653709,282703385665191,17298326297933188887,4629700752212808477,37993688741052672,2169240762877787393,1232945133428540480,10091987653371173965,16162597525998591761,17293840229475549254,17501035697307508656,5499435070933434522,8118895782237747905,12751118478659829824,6277441921458745589,2166770310343398644,11664388860809254884,12384932214391005470,13523491704356617054,37418683030158253,8583301727422803719,10878874937665380133,16171449592692787237,12490417306328370673,1733315953435736153,5622832018574912920,17691710538606657034,3728303848238200605,697789485373620447,6853119441616447344,1130809557892050,68431336642049140,5554294210417557727,289360793590315776,4252439151178326239,193983617962060762,7360852597993059886,5565041772041515442,13419436078755217723,6918812183481791155,2035627286014963718,13897846672312091716,4877789486888382745,4278045675860459774,14636313823490060587,13478697205296185567,3335694299464743723,16870144583918203872,842774267398581425,8071026549337665282,2093490545380384,17429612425631180482,17330378161788020509,12384940622978605272,9975312783379198944,12878935666776914059,7804738844112323931,6149998815878010805,13897969784865511791,5621216443829713195,5908738719494106626,42951682822591058]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_5 : List (List Nat) := [[w7,w0,w3,w6,w1,w2,w8],[w7,w0,w6,w1,w2,w8],[w89,w7,w0,w6,w1,w2],[w28,w7,w0,w3,w6,w1,w2],[w7,w0,w3,w150,w6,w1,w2],[w7,w0,w3,w6,w1,w2,w21],[w171,w7,w0,w3,w6,w1,w2],[w14,w7,w0,w3,w6,w1,w2],[w7,w0,w3,w321,w1,w2],[w7,w0,w325,w5,w1,w2,w8],[w7,w38,w0,w3,w5,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_5 : LevelN true s35_T 8 s35_d_8_5 := levelStep_fast (nl := 189) (nx := s35_x_7) (decHints s35_P 726 [17165315444508320515,536052014135849915,8610274968929240830,10027879711175469021,15331017232571572658,15932387460773585104,7789956171399159067,3473840785189207005,4457952070498647199,11474221033351585757,15928826212403420988,12610277901250449629,14991479307683885066,16129343894301766125,940491519802867073,8101542444186853196,16357932833605476142,2157817033075326991,1957128436664020984,12912941693421994207,971140852970928955,13025032403220362434,8605283204832941761,8104155176016687159,16691172443699404919,13124306191732869921,2462264903472362449,167200406706840251,14011372811790209506,10339742212051586084,2860484119792585215,3399699514274030188,7561965337084042795,17444685141708894802,9160742898891849495,3148605476886943729,6137933361004748277,10312414068153907378,11481284164349169496,2331017410354159090,940445878268857613,4178900421907177250,12865415653743260511,18433074928555323944,16108000438065786677,18188944940854718928,2159390057007188859,3148784965178744745,2471393666722177070,12860915775056268364,5796100087484673063,9358434910844376290,3287453905246469677,6942632448440906427,17950783592247926256,1006272770366022111,2480510856911378118,3287387099247925746,15706500349595328302,5715672822502644210,2683958078464651861,2158298304043081611,12855003330272126310,2515293357624953640,15050901475710333343,17798157732462780195,2175298591678902050,5510081584503337447,2843770405656153207,13741524466795655819,71549512798188465,11664155320728289767,5328499290282884721,16408344219366830690,10439193847299748273,7999115176463884082,5553660578642128898,11504993286063117521,8574883540307483434,2004911887795629575,16929840824462253824,1347044636144036592,43]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_6 : List (List Nat) := [[w7,w38,w0,w3,w5,w1,w2],[w169,w7,w0,w3,w5,w1,w2,w8],[w28,w7,w0,w3,w5,w1,w2,w8],[w28,w7,w0,w5,w1,w2,w8],[w7,w0,w3,w248,w1,w2],[w89,w28,w7,w0,w5,w1,w2],[w28,w7,w111,w0,w3,w5,w1,w2],[w7,w111,w0,w3,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_6 : LevelN true s35_T 8 s35_d_8_6 := levelStep_fast (nl := 189) (nx := s35_x_7) (decHints s35_P 441 [11308556377058820369,1454104128014653152,12802630660165071180,506496645765122844,17662587636776165440,1005212914453968297,15762363052614270233,301180131280362283,15081730041049583088,14337982568005971460,1927360139095692000,7183769300891775275,3492385052861641275,8601320036849906487,16711590168451588854,8610514970162374179,13118487636756607803,7134655043860329699,3725386421547447862,18352427876185683510,15054108603067904130,2178368250544514571,3595876019916447467,5509956746283706302,2711693786476127719,16076545609300234463,12695620179388233168,5637208982018858547,2751101250852370295,16410750783269321499,16157512159752074449,4263566771681428401,7349934997956157441,13740960089894842427,16157541105462702526,126401076786103220,12759744348112203521,17387294449238817539,2067622909078236429,8574924334253654475,7183770283600494304,15855760310]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8 : List (List Nat) := ((s35_d_8_0 ++ (s35_d_8_1 ++ s35_d_8_2)) ++ ((s35_d_8_3 ++ s35_d_8_4) ++ (s35_d_8_5 ++ s35_d_8_6)))
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := (LevelN_append (LevelN_append s35_l_8_0 (LevelN_append s35_l_8_1 s35_l_8_2)) (LevelN_append (LevelN_append s35_l_8_3 s35_l_8_4) (LevelN_append s35_l_8_5 s35_l_8_6)))
def s35_x_8 := toC16 s35_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_8 : 81 = s35_d_8.length := by decide +kernel
def s35_d_9_0 : List (List Nat) := [[w4,w0,w3,w5,w1,w2],[w7,w18,w0,w3,w5,w1,w2],[w7,w0,w3,w17,w5,w1,w2],[w90,w7,w0,w3,w5,w1,w2],[w13,w7,w0,w3,w5,w1,w2],[w29,w7,w0,w3,w5,w2],[w7,w79,w0,w3,w5,w1,w2],[w7,w0,w3,w5,w1,w2,w58],[w16,w7,w0,w3,w5,w1,w2],[w324,w7,w0,w3,w5,w1,w2],[w7,w0,w3,w6,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_0 : LevelN true s35_T 9 s35_d_9_0 := levelStep_fast (nl := 81) (nx := s35_x_8) (decHints s35_P 906 [16121492550236245532,16978460349769316304,1147592120737673712,13424021091903475462,17993305177577879995,18137388742264026241,13245332498438651149,12902546915189635577,15050954757235346939,17995152226255764407,17308209075070662585,539274300322169888,288143375000695876,8609958538946855399,4548205987629229996,289360981048691450,11725893985305362496,3107396742680731553,17634957541584552625,11790920925115958311,13543375194352762755,8358768751021374451,506381179813100032,12413130354796577799,6866516326621504684,1006658576464168006,14095437735549335693,342348645410020401,14630717772297985792,5183644081379347632,1374626150645776864,1374614994485367007,18018813855287155,8102098905014207492,18063109048284979312,13961691193473608973,14155627774022523969,14144764222562608196,5389333093326566474,1099802308013096772,16461752568501448260,1972200500262238075,11514504739890647263,12748228881446189502,13172105005698321660,1146713454922440188,13735867875612903861,17995996653013284553,12640659038963538921,17581438178336714561,1436830735050602176,4313619371756937068,17373827209598082239,5593493624201495681,5565073371509289377,17455794323981276081,1006075847129381674,12410597511861844973,289431782065159345,1941420672887858340,1004377565054891076,193915428262150125,12007057002284547841,15056885144825314107,15573110519356064484,4918428553840509420,16162934727194559516,5495733493431158605,16203814773190870084,4920961786957586304,17385934442665391276,1364999641465209203,324008895359421631,17374339744952962215,14635768241688550925,17507479067069532865,15708921668763598660,5553347294838856212,16203692681661252817,5701065848752632130,16203846696199839488,13458990813066308353,1288275379783442850,4738943614992953643,4917999299422981620,4948405700329229383,13782330614902759371,11592242482672320076,4280173829308803947,4287055072970420196,12734866927696735211,18140393450581260795,11527521521663523833,17328654684012542911,13862626067346321587,14933740711157042678,17780462845229565942,17863525170883808781,16203755806183796486,13947376464431609540,1373150106226166]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9_1 : List (List Nat) := [[w7,w0,w325,w3,w5,w1,w2],[w7,w0,w3,w5,w1,w2,w8],[w89,w7,w0,w3,w5,w1,w2],[w28,w7,w0,w3,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_1 : LevelN true s35_T 9 s35_d_9_1 := levelStep_fast (nl := 81) (nx := s35_x_8) (decHints s35_P 350 [8198582242053841667,2194502563959399198,18356917784633310176,8986841198958339876,8300026905482472567,17009522101367386654,4259256515204871090,8302124173520597279,17515045542090977567,2247611984871759633,2031439068851802609,16284487390969294855,15415831965728760304,5184821023621762816,972354266992793408,8299984450677241614,3746642174159041783,940491520426667533,14852814267526344223,3971174057655394810,17831090022670354295,14360937005460704525,221229963422452602,8926167978888557027,5547281383100047223,15050833201987266738,16076528017166360356,4521397963489130464,4671345239093527324,2248408160773283648,14282589745000530865,14896979290669892532,17001936527221028730,16951197064416883511,17322814987289968319,10236102020993822773,6877010370598994239,8710207365949367027,7264155788981008363,13741524483976377917,958]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9 : List (List Nat) := (s35_d_9_0 ++ s35_d_9_1)
theorem s35_l_9 : LevelN true s35_T 9 s35_d_9 := (LevelN_append s35_l_9_0 s35_l_9_1)
def s35_x_9 := toC16 s35_d_9
theorem s35_n_9 : 15 = s35_d_9.length := rfl
def s35_d_10 : List (List Nat) := [[w7,w0,w3,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_10 : LevelN true s35_T 10 s35_d_10 := levelStep_fast (nl := 15) (nx := s35_x_9) (decHints s35_P 33 [2288092836584890140,15126115486712938995,14199639558506740430,1089497337283343556,12420448754571636989,30]) s35_cfg s35_l_9 s35_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 11 := lowSearch s35_B s35_l_10 (by decide +kernel)

def T_raw : Nat := 8606660329717878727
def wit : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s35_T) (V := 13) (p0 := 0) (p1 := 3) (p2 := 7) (p3 := 23) (by decide +kernel) (by decide +kernel) s35_B (by change LowN true s35_R s35_T 11; exact s35_L) h hlt

end PEqualNP.Outside.V_meta_128285__k13

theorem PEqualNP.Outside.V_meta_128285__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8606660329717878727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8606660329717878727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128285__k13.upper, PEqualNP.Outside.V_meta_128285__k13.lower⟩
