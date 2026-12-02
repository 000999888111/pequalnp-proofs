import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128900__k13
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
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 12731870419501494448
def w7 : Nat := 17072280789786094828
def w8 : Nat := 3038287259199220266
def w9 : Nat := 12153149036796881064
def w10 : Nat := 3617008641903833650
def w11 : Nat := 723401728380766730
def w12 : Nat := 5787213827046133840
def w13 : Nat := 2459565876494606882
def w14 : Nat := 11574427654092267680
def w15 : Nat := 18085043209519168250
def w16 : Nat := 3472328296227680304
def w17 : Nat := 16927600444109941482
def w18 : Nat := 4919131752989213764
def w19 : Nat := 13889313184910721216
def w20 : Nat := 868082074056920076
def w21 : Nat := 18229723555195321596
def w22 : Nat := 18158790778715962368
def w23 : Nat := 18177931369194519620
def w24 : Nat := 14699973487531969536
def w25 : Nat := 17601461820663854148
def w26 : Nat := 18028747355170470450
def w27 : Nat := 18014673391583296000
def w28 : Nat := 18172301783759649840
def w29 : Nat := 17651002172490708212
def w30 : Nat := 18062524867779689130
def w31 : Nat := 18374966859414961920
def w32 : Nat := 18226345803934399728
def w33 : Nat := 3673304496252531450
def w34 : Nat := 17294086455919964160
def w35 : Nat := 5711777382218878788
def w36 : Nat := 18350759642045021866
def w37 : Nat := 18422818335611355050
def w38 : Nat := 18206079296368868520
def w39 : Nat := 14954993707731570570
def w40 : Nat := 14468034567615334600
def w41 : Nat := 57421771435671756
def w42 : Nat := 3832621764059346224
def w43 : Nat := 3906369333256140342
def w44 : Nat := 18302908165848628736
def w45 : Nat := 17197820544983690922
def w46 : Nat := 17365019232399323388
def w47 : Nat := 14754017507706719424
def w48 : Nat := 14756269341880667336
def w49 : Nat := 430663285767538170
def w50 : Nat := 13455272147882261178
def w51 : Nat := 14738254668489084040
def w52 : Nat := 1083695196212432650
def w53 : Nat := 11082401887084648908
def w54 : Nat := 9857404096456984780
def w55 : Nat := 17433700174704734704
def w56 : Nat := 17870556004450629632
def w57 : Nat := 17941488780929988860
def w58 : Nat := 70932776479359228
def w59 : Nat := 17721934948970067440
def w60 : Nat := 10145638870722317516
def w61 : Nat := 11957239463663412720
def w62 : Nat := 922126094231669964
def w63 : Nat := 12316969972951591662
def w64 : Nat := 307375364743889988
def w65 : Nat := 12605204747216924398
def w66 : Nat := 13892690936171643084
def w67 : Nat := 1080880403494997760
def w68 : Nat := 4337032619023678512
def w69 : Nat := 13402917003337972224
def w70 : Nat := 52355144544288954
def w71 : Nat := 864704322795998208
def w72 : Nat := 14108867016870642636
def w73 : Nat := 16348879061405328098
def w74 : Nat := 17510262536618963712
def w75 : Nat := 2516987647930278638
def w76 : Nat := 67555025218437360
def w77 : Nat := 1008821709928664576
def w78 : Nat := 17366145149486297344
def w79 : Nat := 1012762419733073422
def w80 : Nat := 18442521884633399280
def w81 : Nat := 18370463191067066096
def w82 : Nat := 17149969068787297792
def w83 : Nat := 1075813776603614958
def w84 : Nat := 17213020425657839328
def w85 : Nat := 14703351238792891404
def w86 : Nat := 17153909778591706638
def w87 : Nat := 16208139425533583598
def w88 : Nat := 17582321230185296896
def w89 : Nat := 792645629229665024
def w90 : Nat := 18086732085149629184
def w91 : Nat := 17649876255403734256
def w92 : Nat := 18154287110368066544
def w93 : Nat := 13474975696904305408
def w94 : Nat := 3674993371882992384
def w95 : Nat := 17577817561837401072
def w96 : Nat := 13524516048731159472
def w97 : Nat := 4968672104816067828
def w98 : Nat := 12320347724212513530
def w99 : Nat := 6076574518398440532
def w100 : Nat := 360293467831665920
def w101 : Nat := 12587190073825341102
def w102 : Nat := 14916149568230969088
def w103 : Nat := 18374403900871474942
def w104 : Nat := 3963228146148325120
def w105 : Nat := 71495735022846206
def w106 : Nat := 289360691352306692
def w107 : Nat := 18373277983784500986
def w108 : Nat := 6144129543616877892
def w109 : Nat := 1084258154755919628
def w110 : Nat := 18070969245931993800
def w111 : Nat := 361419384918639876
def w112 : Nat := 18086169126606142206
def w113 : Nat := 13522827173100698538
def w114 : Nat := 18157101903085501434
def w115 : Nat := 14482108531202509050
def w116 : Nat := 18216212550151634124
def w117 : Nat := 6147507294877799760
def w118 : Nat := 3688504376926679856
def w119 : Nat := 12658122850304700330
def w120 : Nat := 70369817935872250
def w121 : Nat := 18445336677350834170
def w122 : Nat := 3689067335470166834
def w123 : Nat := 8286749760128316160
def w124 : Nat := 10127624197330734220
def w125 : Nat := 18432388630850633676
def w126 : Nat := 12610271374108307200
def w127 : Nat := 15875430926332779600
def w128 : Nat := 12649678472152395660
def w129 : Nat := 5826620925090222300
def w130 : Nat := 8309268101867795280
def w131 : Nat := 6868094230541131600
def w132 : Nat := 4551519824092217130
def w133 : Nat := 17555862178641408930
def w134 : Nat := 18228597638108347640
def w135 : Nat := 6124988953138320640
def w136 : Nat := 4899991162510656512
def w137 : Nat := 15982393049595305420
def w138 : Nat := 16208702384077070576
def w139 : Nat := 1224997790627664128
def w140 : Nat := 8084084684473004080
def w141 : Nat := 15910334356028972236
def w142 : Nat := 5764695485306654720
def w143 : Nat := 11596945995831746800
def w144 : Nat := 15402545749803718080
def w145 : Nat := 1513232564892996864
def w146 : Nat := 6052930259571987456
def w147 : Nat := 12176793295623334140
def w148 : Nat := 6704836252929907980
def w149 : Nat := 5836754178872987904
def w150 : Nat := 8444378152304670000
def w151 : Nat := 4972049856076989696
def w152 : Nat := 16861734294521965056
def w153 : Nat := 13811061947366031274
def w154 : Nat := 17564306556793713600
def w155 : Nat := 12322036599842974464
def w156 : Nat := 12538212680541974016
def w157 : Nat := 12586064156738367146
def w158 : Nat := 18134583561346022314
def w159 : Nat := 18427322003959250874
def w160 : Nat := 17269879238550024106
def w161 : Nat := 4553208699722678064
def w162 : Nat := 1011636502646099466
def w163 : Nat := 6075448601311466576
def w164 : Nat := 14767528512750406896
def w165 : Nat := 17723060866057041396
def w166 : Nat := 12659248767391674286
def w167 : Nat := 724527645467740686
def w168 : Nat := 5788339744133107796
def w169 : Nat := 795460421947099914
def w170 : Nat := 5859272520612467024
def w171 : Nat := 14450019894223751304
def w172 : Nat := 18369900232523579118
def w173 : Nat := 3612504973555937826
def w174 : Nat := 17215835218375274218
def w175 : Nat := 17198946462070664878
def w176 : Nat := 14973571339666640844
def w177 : Nat := 216176080698999552
def w178 : Nat := 16928726361196915438
def w179 : Nat := 18394107449893519172
def w180 : Nat := 4539697694678990592
def w181 : Nat := 18378344610675883788
def w182 : Nat := 3526372316402430192
def w183 : Nat := 17307597460963651632
def w184 : Nat := 16204198715729174752
def w185 : Nat := 15914838024376868060
def w186 : Nat := 18288271243717967308
def w187 : Nat := 47851476196393130
def w188 : Nat := 18220716218499529948
def w189 : Nat := 15986896717943201244
def w190 : Nat := 720586935663331840
def w191 : Nat := 18377781652132396810
def w192 : Nat := 2814792717434890
def w193 : Nat := 17654379923751630080
def w194 : Nat := 12249977906276641280
def w195 : Nat := 18082228416801733360
def w196 : Nat := 17364456273855836410
def w197 : Nat := 17316604797659443280
def w198 : Nat := 12295014589755599520
def w199 : Nat := 11577242446809702570
def w200 : Nat := 18420003542893920160
def w201 : Nat := 6845575888801652480
def w202 : Nat := 768438411859724970
def w203 : Nat := 644292854586342640
def w204 : Nat := 12297641735351828480
def w205 : Nat := 2497808943911927808
def w206 : Nat := 18377512271783528970
def w207 : Nat := 67832102148701424
def w208 : Nat := 18305454677728823818
def w209 : Nat := 18377513371295157002
def w210 : Nat := 17197558131071778816
def w211 : Nat := 18226067696211984384
def w212 : Nat := 18350571994923815936
def w213 : Nat := 18226160398786122832
def w214 : Nat := 18350479635947061248
def w215 : Nat := 220659820398637296
def w216 : Nat := 18350667283068267178
def w217 : Nat := 18226337007841375472
def w218 : Nat := 18419992547777639840
def w219 : Nat := 18446462603027742720
def w220 : Nat := 70556734912637690
def w221 : Nat := 70644695842880250
def w222 : Nat := 792352059624980480
def w223 : Nat := 18446473641093696010
def w224 : Nat := 17654110543402762240
def w225 : Nat := 18374697479066094080
def w226 : Nat := 18299756965522689024
def w227 : Nat := 18422724877122972330
def w228 : Nat := 17197782431443897344
def w229 : Nat := 18374686483949813760
def w230 : Nat := 6075634006459743472
def w231 : Nat := 18373008672155109898
def w232 : Nat := 18158513701785698304
def w233 : Nat := 18374689782484697856
def w234 : Nat := 2825787833715210
def w235 : Nat := 14700011601071763114
def w236 : Nat := 187647121205930
def w237 : Nat := 15948877959487933440
def w238 : Nat := 6148820867675914240
def w239 : Nat := 3746713415867891712
def w240 : Nat := 2497847057451721386
def w241 : Nat := 18422575343541559978
def w242 : Nat := 18419907885382281376
def w243 : Nat := 12150897202622933152
def w244 : Nat := 12371106704290414592
def w245 : Nat := 18203735103218165920
def w246 : Nat := 12297791268933240832
def w247 : Nat := 580116611420978428
def w248 : Nat := 18085032171453214960
def w249 : Nat := 18422630688490149120
def w250 : Nat := 278107722415344
def w251 : Nat := 12173415544362412272
def w252 : Nat := 6273307574201697280
def w253 : Nat := 6273232807410991104
def w254 : Nat := 6273325166387745792
def w255 : Nat := 12321744061030441200
def w256 : Nat := 6273326265899373824
def w257 : Nat := 6849787018337015040
def w258 : Nat := 6149008514797120170
def w259 : Nat := 17870551606404117504
def w260 : Nat := 6701547562110856704
def w261 : Nat := 1083689698654292490
def w262 : Nat := 18181124402501932112
def w263 : Nat := 18372997634089156608
def w264 : Nat := 18374779942438196480
def w265 : Nat := 18158793707883658922
def w266 : Nat := 6701369441227115520
def w267 : Nat := 12297650531444852736
def w268 : Nat := 17508573660988502778
def w269 : Nat := 17508306505432694784
def w270 : Nat := 6222380781161567834
def w271 : Nat := 18299532665150570496
def w272 : Nat := 18446727516610621680
def w273 : Nat := 18230849472282295552
def w274 : Nat := 12297818344407081120
def w275 : Nat := 288213814824923376
def w276 : Nat := 12297827140500105376
def w277 : Nat := 220673014538173680
def w278 : Nat := 18158794077250846464
def w279 : Nat := 11936134037315627690
def w280 : Nat := 11574438692158220970
def w281 : Nat := 18232255747654548480
def w282 : Nat := 6510615555426900570
def w283 : Nat := 14757315784892777604
def w284 : Nat := 18374867903368439040
def w285 : Nat := 5208638146812103884
def w286 : Nat := 6485463840388611840
def w287 : Nat := 12442500897696425124
def w288 : Nat := 17361652519204354810
def w289 : Nat := 14699823953950557184
def w290 : Nat := 14735994038222111872
def w291 : Nat := 17050879569040565408
def w292 : Nat := 5787401474167339770
def w293 : Nat := 10127474079633769476
def w294 : Nat := 15852949967988653568
def w295 : Nat := 12442324288641172484
def w296 : Nat := 18158781982622938112
def w297 : Nat := 3673248446929305600
def w298 : Nat := 18084987160195942400
def w299 : Nat := 18373221934461275136
def w300 : Nat := 48038393173158570
def w301 : Nat := 18084767257870336000
def w302 : Nat := 14699753585206363136
def w303 : Nat := 18014415006350708480
def w304 : Nat := 5497844305241064516
def w305 : Nat := 6510604517360947280
def w306 : Nat := 6845564893685372160
def w307 : Nat := 18374691981507953920
def w308 : Nat := 14700028463113371136
def w309 : Nat := 18227462924928349428
def w310 : Nat := 14699975729504898570
def w311 : Nat := 11038065953290
def w312 : Nat := 17723071912712929280
def w313 : Nat := 14846905667382070794
def w314 : Nat := 146932179850101258
def w315 : Nat := 644024573749102832
def w316 : Nat := 17654390918867910400
def w317 : Nat := 17723082950778882570
def w318 : Nat := 578928898344535236
def w319 : Nat := 723390690314813440
def w320 : Nat := 18226348045907328762
def w321 : Nat := 18374955864298681600
def w322 : Nat := 578937728797297868
def w323 : Nat := 12321567108377804800
def w324 : Nat := 17870560402497141760
def w325 : Nat := 723655603897692400
def w326 : Nat := 12150861331056068608
def w327 : Nat := 6148895634466620416
def w328 : Nat := 18230795596212521984
def w329 : Nat := 6125175870115086080
def w330 : Nat := 12150711797474656256
def w331 : Nat := 18442505391958978800
def w332 : Nat := 15924952586461957120
def w333 : Nat := 12150989905197071600
def w334 : Nat := 18377503475690504714
def w335 : Nat := 15948653659115814912
def w336 : Nat := 17723287416992023552
def w337 : Nat := 723399486407837696
def w338 : Nat := 6269106340270987008
def w339 : Nat := 6295750805553086464
def w340 : Nat := 12297643977324757514
def w341 : Nat := 12150899444595862186
def w342 : Nat := 18446686903399861248
def w343 : Nat := 14702790479272660490
def w344 : Nat := 723671108729634570
def w345 : Nat := 15875281392751367248
def w346 : Nat := 17726151576063570160
def w347 : Nat := 18230848372770667520
def w348 : Nat := 17721664537829048320
def w349 : Nat := 18445325639284880880
def w350 : Nat := 270411141019120
def w351 : Nat := 725068476339713520
def w352 : Nat := 12173507903339166960
def w353 : Nat := 18226160055188739072
def w354 : Nat := 220396006327386368
def w355 : Nat := 18086439546337095920
def w356 : Nat := 12173229795616751616
def w357 : Nat := 6053116008317648112
def w358 : Nat := 18205893856860853248
def w359 : Nat := 1083684158146479360
def w360 : Nat := 6848379643453134080
def w361 : Nat := 6725294814253091840
def w362 : Nat := 220394906815758336
def w363 : Nat := 6271921132988421898
def w364 : Nat := 14920368394347727872
def w365 : Nat := 12321716641959217152
def w366 : Nat := 1085099229611756544
def w367 : Nat := 18446740710750158064
def w368 : Nat := 12321752857123465456
def w369 : Nat := 6125174701883981296
def w370 : Nat := 1373335103388717312
def w371 : Nat := 5476451914948297728
def w372 : Nat := 17050890607106518698
def w373 : Nat := 18229714707562689776
def w374 : Nat := 17005853880677887488
def w375 : Nat := 18014662396467015680
def w376 : Nat := 1085086035472220160
def w377 : Nat := 12173230826408902896
def w378 : Nat := 17940358448616633588
def w379 : Nat := 18014667894025155840
def w380 : Nat := 6845663849731895040
def w381 : Nat := 6727725482275352238
def w382 : Nat := 1011634260673170432
def w383 : Nat := 17508571419015573744
def w384 : Nat := 17486052390081327104
def w385 : Nat := 18062513142518968320
def w386 : Nat := 18373275741811571952
def w387 : Nat := 146929937877172224
def w388 : Nat := 5764883132427860650
def w389 : Nat := 6125083141771143850
def w390 : Nat := 14747862347123715754
def w391 : Nat := 17364467268972116730
def w392 : Nat := 1085097073538173450
def w393 : Nat := 17294091953478104320
def w394 : Nat := 18226253101360261280
def w395 : Nat := 220397148788687370
def w396 : Nat := 17294097451036244480
def w397 : Nat := 18158792977739218432
def w398 : Nat := 67739743171946736
def w399 : Nat := 67730947078922480
def w400 : Nat := 12150888406529908896
def w401 : Nat := 146940975943125514
def w402 : Nat := 18158606060762452992
def w403 : Nat := 768426686599004160
def w404 : Nat := 17294098181180684970
def w405 : Nat := 17723336826295808240
def w406 : Nat := 17940102365486517260
def w407 : Nat := 17654374426193489920
def w408 : Nat := 18299810772872985840
def w409 : Nat := 938169291734584320
def w410 : Nat := 18298403397989104880
def w411 : Nat := 18446475797167279104
def w412 : Nat := 11745106355940163584
def w413 : Nat := 960687289876679680
def w414 : Nat := 15924728286089838592
def w415 : Nat := 1152640029898506240
def w416 : Nat := 17294102948594384640
def w417 : Nat := 24149673398094848
def w418 : Nat := 17723259559834135210
def w419 : Nat := 18420003585843593130
def w420 : Nat := 6655287070650291284
def w421 : Nat := 18182250319588906068
def w422 : Nat := 12153241756550888700
def w423 : Nat := 18373262547672035568
def w424 : Nat := 147117584998378154
def w425 : Nat := 147192351789084330
def w426 : Nat := 18350743518737788928
def w427 : Nat := 15924971278159633664
def w428 : Nat := 18299797578733449456
def w429 : Nat := 2373661917759729904
def w430 : Nat := 2521734316937904128
def w431 : Nat := 960674095737143296
def w432 : Nat := 17486055319249023658
def w433 : Nat := 1152653224038042624
def w434 : Nat := 17485788507290599424
def w435 : Nat := 3458521153188864682
def w436 : Nat := 6295825572343792640
def w437 : Nat := 1079191527864536826
def w438 : Nat := 17441018635770065418
def w439 : Nat := 6125026336533673728
def w440 : Nat := 11574429896065196714
def w441 : Nat := 287948901242044416
def w442 : Nat := 6295843508127224912
def w443 : Nat := 147210287572516602
def w444 : Nat := 18302628889895108608
def w445 : Nat := 280349695344378
def w446 : Nat := 70649093889392378
def w447 : Nat := 12371283313345667232
def w448 : Nat := 6124999948254600960
def w449 : Nat := 18226332609794863344
def w450 : Nat := 6124991152161576704
def w451 : Nat := 6148913570250052688
def w452 : Nat := 12295003594639319200
def w453 : Nat := 18062521938611992576
def w454 : Nat := 18085040967546239216
def w455 : Nat := 18062469162053847040
def w456 : Nat := 3650786154513052330
def w457 : Nat := 768435482692028416
def w458 : Nat := 384217741346014208
def w459 : Nat := 3650730448787210240
def w460 : Nat := 14795732154240532480
def w461 : Nat := 18350703936319179776
def w462 : Nat := 14700029193257811626
def w463 : Nat := 14795956454612651008
def w464 : Nat := 384213343299502080
def w465 : Nat := 11529402695874030250
def w466 : Nat := 17005854610822327978
def w467 : Nat := 9991948259182675968
def w468 : Nat := 4995974129591337984
def w469 : Nat := 14773438456470555648
def w470 : Nat := 18062530365337829290
def w471 : Nat := 11913616039173532330
def w472 : Nat := 17144622066430766830
def w473 : Nat := 5208488029115139140
def w474 : Nat := 18421410960727474090
def w475 : Nat := 6485276923411846400
def w476 : Nat := 12659524727630441130
def w477 : Nat := 14468038982841715916
def w478 : Nat := 18376374234298842880
def w479 : Nat := 14829734327999122636
def w480 : Nat := 18014678889141436160
def w481 : Nat := 17072282997399285486
def w482 : Nat := 361695345157406720
def w483 : Nat := 12943551670895295402
def w484 : Nat := 6629391012009628672
def w485 : Nat := 868647231623663118
def w486 : Nat := 6150327585153374810
def w487 : Nat := 12154279351930367148
def w488 : Nat := 6510610057868760410
def w489 : Nat := 18446650250148948650
def w490 : Nat := 6872211557990727680
def w491 : Nat := 9838338564826909900
def w492 : Nat := 6510516212833320960
def w493 : Nat := 18446561945621322330
def w494 : Nat := 99342593579610
def w495 : Nat := 11935946390194421760
def w496 : Nat := 6872222596056680970
def w497 : Nat := 868073243604157444
def w498 : Nat := 578796441553095756
def w499 : Nat := 17723248521768181920
def w500 : Nat := 15914875553801109246
def w501 : Nat := 5835252220219292410
def w502 : Nat := 12657935203183494400
def w503 : Nat := 18229714724742558964
def w504 : Nat := 14773214156098437120
def w505 : Nat := 18014398513676288000
def w506 : Nat := 361960258740285680
def w507 : Nat := 280375465148160
def w508 : Nat := 360568345738673920
def w509 : Nat := 14767002937602273006
def w510 : Nat := 14718964544429114436
def w511 : Nat := 18037004816346009680
def w512 : Nat := 14771524198136217342
def w513 : Nat := 14700879502293337092
def w514 : Nat := 14846903425409141760
def w515 : Nat := 14699964691438945280
def w516 : Nat := 720856316012199680
def w517 : Nat := 17798281806605202176
def w518 : Nat := 723578337436019370
def w519 : Nat := 578725797930994700
def w520 : Nat := 17940367279069396220
def w521 : Nat := 576685052809759744
def w522 : Nat := 3599783477990719488
def w523 : Nat := 634106824245431500
def w524 : Nat := 17721929451411927280
def w525 : Nat := 14846679125037023232
def w526 : Nat := 6147501797319659600
def w527 : Nat := 578936886983707656
def w528 : Nat := 144734221745926914
def w529 : Nat := 18082217421685453040
def w530 : Nat := 18302625574180355324
def w531 : Nat := 576473998116785164
def w532 : Nat := 364510094925168640
def w533 : Nat := 1085091533030360320
def w534 : Nat := 18446556061516125440
def w535 : Nat := 724798065198694400
def w536 : Nat := 18446733014168761840
def w537 : Nat := 18301728166533450956
def w538 : Nat := 580063628704402636
def w539 : Nat := 6124895494649937920
def w540 : Nat := 17221707804469873664
def w541 : Nat := 14738104550792119296
def w542 : Nat := 3684526137698029824
def w543 : Nat := 5764700982864794880
def w544 : Nat := 1080863910820577280
def w545 : Nat := 5479829614669612032
def w546 : Nat := 1369957403667403008
def w547 : Nat := 6510781126416199920
def w548 : Nat := 17721945944086347760
def w549 : Nat := 3673302254279602416
def w550 : Nat := 47862471312673450
def w551 : Nat := 723671065779961600
def w552 : Nat := 10127482910086532108
def w553 : Nat := 5787390436101386480
def w554 : Nat := 17361376567555522560
def w555 : Nat := 868294004923223244
def w556 : Nat := 9838188447129945156
def w557 : Nat := 5787302131573760160
def w558 : Nat := 17723347864361761530
def w559 : Nat := 361706383223360010
def w560 : Nat := 11574339349564641360
def w561 : Nat := 18374873400926579200
def w562 : Nat := 1152651755159227050
def w563 : Nat := 17510271332711987968
def w564 : Nat := 768427416743444650
def w565 : Nat := 922116714023093316
def w566 : Nat := 1080869408378717440
def w567 : Nat := 11574515958619894000
def w568 : Nat := 8574909767602942720
def w569 : Nat := 15987159432502824140
def w570 : Nat := 576473946577177600
def w571 : Nat := 17798492912837784320
def w572 : Nat := 3599837285341016304
def w573 : Nat := 18302062624226802940
def w574 : Nat := 633895718012849356
def w575 : Nat := 614755419592068300
def w576 : Nat := 17678299799219466240
def w577 : Nat := 11577253441925982890
def w578 : Nat := 6196859260849072810
def w579 : Nat := 913859836963106478
def w580 : Nat := 1011621066533634048
def w581 : Nat := 17434841536494108672
def w582 : Nat := 1225259474395135744
def w583 : Nat := 16186199478450056874
def w584 : Nat := 938156097595047936
def w585 : Nat := 3436003155046769322
def w586 : Nat := 2350917119574549162
def w587 : Nat := 18062249259728240640
def w588 : Nat := 275608051448490
def w589 : Nat := 12682042725772536490
def w590 : Nat := 14987922388774013952
def w591 : Nat := 9946912262898485248
def w592 : Nat := 614966525824650444
def w593 : Nat := 17678035916428738560
def w594 : Nat := 18446474328288463530
def w595 : Nat := 12658117352746560170
def w596 : Nat := 3963223748101812992
def w597 : Nat := 14411743111313148928
def w598 : Nat := 3602935777828287232
def w599 : Nat := 12898514944466664192
def w600 : Nat := 1369112978737074432
def w601 : Nat := 18230288712762064638
def w602 : Nat := 865821443789947908
def w603 : Nat := 18445331179792694010
def w604 : Nat := 578725780751125512
def w605 : Nat := 723407225938906890
def w606 : Nat := 11574438649208548000
def w607 : Nat := 18085048707077308410
def w608 : Nat := 723390733264486410
def w609 : Nat := 5787219324604274000
def w610 : Nat := 5497853135693827148
def w611 : Nat := 14757245141270676548
def w612 : Nat := 12249790989299875840
def w613 : Nat := 18084855562397962320
def w614 : Nat := 275951648832250
def w615 : Nat := 18086174632754216960
def w616 : Nat := 14757174497648575492
def w617 : Nat := 12297642465496268970
def w618 : Nat := 18084768331612160250
def w619 : Nat := 17725886662480691200
def w620 : Nat := 14757386428514878660
def w621 : Nat := 6148909172203540560
def w622 : Nat := 12297922840961417130
def w623 : Nat := 12659337080509235200
def w624 : Nat := 18081952508102574080
def w625 : Nat := 6196671613727866880
def w626 : Nat := 720575940547051520
def w627 : Nat := 12614488001201809920
def w628 : Nat := 11529401965729589760
def w629 : Nat := 360287970273525760
def w630 : Nat := 5497994422938029260
def w631 : Nat := 6845751810662137600
def w632 : Nat := 11574251045037015040
def w633 : Nat := 360304462947946240
def w634 : Nat := 18084954904991541930
def w635 : Nat := 1080874905936857600
def w636 : Nat := 3675142905464404736
def w637 : Nat := 18442510889517118960
def w638 : Nat := 720592433221472000
def w639 : Nat := 5497782492071726092
def w640 : Nat := 6845487927871409920
def w641 : Nat := 12250071364765024000
def w642 : Nat := 6727546665606908940
def w643 : Nat := 18374950366740541440
def w644 : Nat := 11725260720810
def w645 : Nat := 12610265876550167040
def w646 : Nat := 18085032214402887930
def w647 : Nat := 17361657973812822000
def w648 : Nat := 12297917687000660730
def w649 : Nat := 12297652773417781770
def w650 : Nat := 14757183328101338124
def w651 : Nat := 18374702976624234240
def w652 : Nat := 264913582878960
def w653 : Nat := 18446744069414584320

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w3,w6,w4],[w3,w7,w2],[w8,w4,w2],[w9,w4,w2],[w10,w3,w2],[w11,w12,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w13,w3,w4,w2],[w14,w3,w4,w2],[w3,w4,w2,w15],[w11,w3,w4,w2],[w16,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w3,w6],[w17,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w1,w2],[w18,w3,w2],[w3,w19,w2],[w16,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7668058320836127338
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,32,64]
def s2_QM : List Nat := [1,4,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,1,2,5]]
def s2_d_1 : List (List Nat) := [[w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w3,w19,w4],[w3,w19],[w20,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 3 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 3) (nx := s2_x_2) (decHints s2_P 5 [274960]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 434041037028460038
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8,16,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w15,w21],[w11,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w3,w2,w21],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12306]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 484707305942288058
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,5,[1,3,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,5,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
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
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,1,2),(3,3,0)]),(3,[(2,1,2)]),(0,[(1,1,2),(0,3,0)]),(2,[(0,1,2)]),(0,[(2,0,2)]),(1,[(0,1,2)]),(0,[(0,0,1)]),(1,[(0,1,2),(1,3,0)]),(3,[(1,0,2)]),(1,[(3,1,2)]),(0,[(1,0,2)]),(0,[(3,0,1)]),(1,[(1,0,1)]),(0,[(3,0,2)]),(3,[(1,0,2),(1,1,2)]),(3,[(1,1,2)]),(0,[(1,0,2),(0,3,1)]),(2,[(3,1,2)]),(0,[(1,0,1)]),(0,[(3,0,1),(1,3,2)]),(0,[(0,0,2)]),(0,[(0,1,2)]),(0,[(2,0,1)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(1,[(3,0,1),(3,3,2)]),(1,[(3,0,1)]),(2,[(2,1,2)]),(0,[(2,0,1),(1,3,2)]),(3,[(2,0,2)]),(0,[(0,0,2),(3,3,1)]),(0,[(1,0,2),(2,3,1)]),(0,[(0,1,2),(1,3,0)]),(0,[(1,1,2),(2,3,0)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5,7,9,10],[0,2,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,128,512,1024]
def s5_QM : List Nat := [1,4,64,256,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 40 40 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[1,2,0,3,4,8,17,29,13,20,14,15,10,22,33,11],[6,19,21,26,9,41,32,16,30,46,40,42,43,18,80,12],[44,45,47,52,79,88,49,50,53,57,59,61,63,66,68,72],[73,74,75,81,82,87,97,54,55,56,60,62,64,76,78,83],[86,89,92,93,95,115,156,157,222,236,5,7,48,51,58,65],[67,69,71,34,77,84,85,90,91,94,98,108,25,113,124,131],[137,141,151,24,70,96,23,99,100,101,106,111,114,116,118,122],[126,127,128,129,133,135,138,28,142,143,144,145,146,148,149,155],[162,163,169,176,185,187,102,103,104,105,107,109,110,112,117,119],[120,121,123,125,130,132,136,140,147,150,152,158,159,160,161,164],[165,166,167,170,171,174,177,180,182,183,186,190,27,197,204,205],[208,209,213,215,230,233,238,251,266,275,282,288,31,134,139,153],[154,168,172,173,175,178,179,181,184,188,189,195,196,200,35,201],[202,203,206,211,216,217,218,219,220,36,224,226,227,228,229,231],[232,234,235,237,239,240,244,249,250,253,254,256,257,262,263,268],[269,271,273,274,276,287,289,290,291,302,303,191,192,193,194,198],[199,207,210,212,214,221,223,225,241,242,243]]
def s5_d_2 : List (List Nat) := [[w15,w22,w23],[w24,w25,w15],[w3,w26,w22],[w3,w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [5]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3_0 : List (List Nat) := [[w4,w29,w30,w31],[w18,w2,w15,w22],[w18,w15,w22,w31],[w18,w15,w22],[w18,w15,w32,w31],[w33,w18,w2,w31],[w18,w24,w34,w15],[w4,w25,w15,w31],[w35,w4,w15,w31],[w18,w30,w21,w31],[w3,w2,w22,w23],[w18,w2,w22,w36],[w3,w24,w2,w25],[w4,w15,w22,w37],[w4,w15,w38,w31],[w4,w39,w15,w31],[w3,w40,w2,w22],[w3,w40,w15,w22],[w3,w26,w21,w31],[w3,w15,w28,w31],[w41,w3,w27,w21],[w41,w3,w15,w22],[w4,w15,w22,w36],[w16,w3,w24,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3_0 : LevelN true s5_T 3 s5_d_3_0 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 26 [13144718664624990981,13889478085867910746,1952880964033]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_1 : List (List Nat) := [[w42,w3,w4,w31],[w43,w3,w2,w31],[w3,w40,w2,w44],[w4,w45,w2,w27],[w3,w4,w46,w27],[w3,w47,w2,w27],[w3,w48,w2,w27],[w49,w3,w4,w2],[w41,w12,w3,w22],[w50,w51,w2,w31],[w52,w50,w4,w31],[w53,w3,w2,w31],[w54,w3,w55,w31],[w3,w4,w56,w57],[w58,w3,w4,w57],[w54,w3,w2,w22],[w4,w59,w30,w31],[w60,w3,w59,w31],[w61,w3,w4,w31],[w62,w3,w59,w31],[w3,w63,w2,w22],[w64,w30,w21,w31],[w3,w65,w21,w31],[w3,w66,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3_1 : LevelN true s5_T 3 s5_d_3_1 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 2 [229]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_2 : List (List Nat) := [[w67,w68,w3,w31],[w69,w50,w24,w2],[w67,w69,w50,w4],[w70,w50,w24,w2],[w70,w67,w50,w4],[w67,w50,w24,w31],[w71,w67,w50,w31],[w4,w30,w32,w31],[w4,w2,w30,w44],[w3,w72,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3_2 : LevelN true s5_T 3 s5_d_3_2 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [338773]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3 : List (List Nat) := (s5_d_3_0 ++ (s5_d_3_1 ++ s5_d_3_2))
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := (LevelN_append s5_l_3_0 (LevelN_append s5_l_3_1 s5_l_3_2))
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 58 = s5_d_3.length := by decide +kernel
def s5_d_4_0 : List (List Nat) := [[w20,w3,w73,w2,w31],[w71,w3,w1,w2,w31],[w3,w1,w2,w74,w31],[w75,w3,w24,w2,w31],[w3,w1,w2,w32,w31],[w3,w24,w1,w34,w2],[w76,w3,w24,w1,w2],[w77,w3,w4,w2,w31],[w3,w4,w2,w78,w31],[w79,w3,w4,w31,w80],[w76,w79,w3,w4,w31],[w3,w4,w2,w81,w31],[w3,w4,w82,w34,w2],[w76,w3,w4,w82,w2],[w4,w1,w2,w30,w31],[w62,w3,w1,w2,w31],[w83,w3,w4,w2,w31],[w3,w47,w1,w2,w31],[w3,w4,w84,w2,w31],[w3,w85,w1,w2,w31],[w3,w4,w86,w2,w31],[w3,w4,w87,w2,w31],[w18,w4,w29,w15,w31],[w3,w4,w34,w29,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_0 : LevelN true s5_T 4 s5_d_4_0 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 28 [1009128817037406450,3580663525272322843,83561266]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_1 : List (List Nat) := [[w67,w3,w4,w29,w31],[w3,w4,w2,w88,w31],[w89,w3,w4,w2,w31],[w3,w4,w2,w90,w31],[w18,w6,w4,w15,w31],[w3,w4,w2,w91,w31],[w3,w4,w2,w92,w31],[w3,w93,w4,w2,w80],[w67,w3,w93,w4,w2],[w18,w2,w15,w21,w31],[w18,w15,w21,w31],[w20,w18,w2,w15,w31],[w18,w40,w2,w15,w31],[w10,w18,w2,w15,w31],[w18,w24,w2,w15,w31],[w94,w18,w2,w15,w31],[w18,w4,w34,w15,w31],[w67,w18,w4,w15,w31],[w18,w3,w34,w21,w31],[w67,w18,w3,w21,w31],[w18,w3,w2,w22,w31],[w18,w3,w2,w22],[w18,w3,w2,w74,w31],[w18,w3,w2,w32,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_1 : LevelN true s5_T 4 s5_d_4_1 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 67 [3175507233391816739,12854993025887549110,13866221263300649472,16842415966087198231,14607348203650031809,2722755257573029809,0]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_2 : List (List Nat) := [[w18,w3,w24,w34,w2],[w76,w18,w3,w24,w2],[w18,w3,w2,w95,w31],[w3,w4,w2,w25,w31],[w18,w4,w2,w30,w31],[w3,w96,w4,w2,w31],[w97,w3,w4,w2,w31],[w18,w98,w4,w2,w31],[w35,w3,w4,w2,w31],[w4,w15,w21,w31,w37],[w16,w4,w15,w31,w37],[w51,w4,w2,w15,w31],[w4,w2,w27,w15,w37],[w99,w4,w2,w15,w31],[w3,w40,w2,w21,w31],[w3,w4,w2,w15,w22],[w58,w3,w4,w2,w15],[w3,w40,w15,w21,w31],[w41,w3,w15,w21,w31],[w3,w4,w27,w21,w31],[w100,w3,w4,w21,w31],[w3,w4,w15,w22,w31],[w3,w4,w15,w22],[w101,w4,w2,w15,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_2 : LevelN true s5_T 4 s5_d_4_2 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 66 [8972000256997635468,1293096850495867906,12388594562109391211,18172577270559854821,8925044591976058365,69051282209770849,8814783611]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_3 : List (List Nat) := [[w3,w4,w102,w15,w31],[w16,w3,w24,w15,w31],[w16,w3,w4,w27,w31],[w100,w16,w3,w4,w31],[w3,w40,w2,w103,w31],[w104,w3,w4,w2,w31],[w94,w3,w40,w2,w31],[w3,w4,w2,w15,w44],[w105,w3,w4,w2,w15],[w106,w10,w3,w2,w31],[w4,w45,w2,w15,w31],[w3,w4,w15,w32,w31],[w3,w4,w2,w107,w31],[w33,w3,w4,w2,w31],[w3,w24,w4,w34,w15],[w3,w24,w4,w2,w27],[w108,w4,w2,w15,w31],[w109,w3,w4,w15,w31],[w3,w4,w2,w110,w31],[w111,w3,w4,w2,w31],[w3,w4,w46,w15,w31],[w3,w4,w2,w112,w31],[w3,w4,w2,w26,w31],[w41,w3,w4,w34,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_3 : LevelN true s5_T 4 s5_d_4_3 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 36 [15191801600664477180,243858836841307906,2738699098784197484,6679195300818]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_4 : List (List Nat) := [[w41,w3,w4,w2,w27],[w113,w4,w2,w15,w31],[w3,w4,w2,w114,w31],[w3,w115,w4,w2,w31],[w3,w15,w116,w31],[w117,w4,w2,w15,w31],[w3,w47,w2,w15,w31],[w118,w3,w2,w15,w31],[w3,w4,w2,w27,w80],[w119,w4,w2,w15,w31],[w67,w3,w4,w2,w27],[w67,w119,w4,w15,w31],[w67,w3,w4,w27,w15],[w120,w67,w3,w4,w15],[w3,w4,w2,w27,w121],[w100,w3,w4,w2,w27],[w4,w2,w27,w30,w31],[w3,w48,w2,w15,w31],[w122,w3,w2,w15,w31],[w120,w100,w3,w4,w2],[w100,w119,w4,w2,w31],[w100,w3,w4,w59,w31],[w123,w3,w4,w2,w31],[w124,w3,w2,w31,w125]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_4 : LevelN true s5_T 4 s5_d_4_4 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 31 [7740392608318422333,10588844952968622694,3103586108268554015,43]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_5 : List (List Nat) := [[w3,w126,w4,w21,w31],[w3,w126,w4,w2,w125],[w94,w3,w126,w4,w2],[w41,w12,w3,w21,w31],[w12,w3,w4,w22,w31],[w12,w3,w4,w22],[w3,w4,w127,w2,w31],[w12,w3,w4,w32,w31],[w3,w128,w4,w2,w31],[w109,w12,w3,w4,w31],[w129,w3,w4,w2,w31],[w12,w3,w4,w46,w31],[w130,w3,w4,w2,w31],[w67,w131,w3,w4,w31],[w4,w17,w2,w31,w37],[w132,w3,w4,w2,w31],[w52,w3,w4,w21,w31],[w3,w4,w2,w22,w37],[w3,w4,w2,w38,w31],[w3,w4,w2,w133,w31],[w50,w4,w2,w31,w37],[w3,w4,w39,w2,w31],[w16,w3,w51,w2,w31],[w52,w16,w3,w4,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_5 : LevelN true s5_T 4 s5_d_4_5 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 46 [13480633860884066703,3833923909126022477,14812581286462038075,10799018847372116224,109]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_6 : List (List Nat) := [[w3,w4,w2,w134,w31],[w135,w4,w45,w2,w31],[w136,w3,w137,w2,w31],[w135,w113,w4,w2,w31],[w135,w3,w4,w55,w31],[w135,w3,w4,w138,w31],[w139,w54,w3,w2,w31],[w135,w3,w4,w57,w31],[w135,w140,w3,w4,w31],[w3,w4,w2,w57,w31],[w3,w4,w57,w31],[w54,w3,w2,w21,w31],[w94,w54,w3,w2,w31],[w135,w4,w2,w30,w31],[w135,w3,w141,w2,w31],[w135,w60,w3,w2,w31],[w142,w3,w4,w59,w31],[w3,w19,w4,w59,w31],[w20,w3,w4,w59,w31],[w3,w4,w34,w59,w31],[w67,w3,w4,w59,w31],[w135,w119,w4,w2,w31],[w100,w143,w3,w4,w31],[w3,w4,w144,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_6 : LevelN true s5_T 4 s5_d_4_6 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 33 [1116084497863746563,13385033414051634946,1223247177804751810,674884547520]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_7 : List (List Nat) := [[w145,w3,w4,w2,w31],[w146,w3,w4,w2,w31],[w147,w3,w4,w2,w31],[w135,w3,w4,w2,w22],[w148,w3,w4,w2,w31],[w149,w3,w4,w2,w31],[w150,w3,w4,w2,w31],[w151,w3,w4,w2,w31],[w135,w50,w4,w2,w31],[w135,w3,w2,w116,w31],[w62,w135,w3,w2,w31],[w3,w24,w17,w2,w31],[w94,w3,w17,w2,w31],[w3,w4,w152,w2,w31],[w3,w4,w2,w74,w31],[w3,w153,w4,w2,w31],[w3,w2,w154,w31],[w3,w155,w4,w2,w31],[w99,w3,w4,w34,w31],[w67,w99,w3,w4,w31],[w3,w63,w2,w21,w31],[w3,w2,w28,w31],[w41,w3,w2,w22],[w3,w4,w30,w21,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_7 : LevelN true s5_T 4 s5_d_4_7 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 39 [4679259809042662400,652551724302725857,5552094283262697968,310348]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_8 : List (List Nat) := [[w4,w30,w21,w31],[w62,w3,w21,w31],[w3,w47,w2,w21,w31],[w3,w4,w2,w22,w80],[w3,w4,w2,w32,w31],[w3,w66,w2,w21,w31],[w67,w3,w4,w2,w22],[w3,w119,w4,w21,w31],[w67,w3,w66,w21,w31],[w3,w4,w2,w36,w31],[w3,w4,w2,w22,w36],[w146,w3,w4,w2,w22],[w3,w4,w2,w22,w32],[w71,w3,w4,w2,w22],[w3,w156,w4,w2,w31],[w3,w157,w4,w2,w31],[w3,w4,w2,w158,w31],[w62,w3,w2,w74,w31],[w3,w4,w2,w74,w80],[w67,w3,w4,w2,w74],[w20,w3,w2,w154,w31],[w20,w108,w3,w2,w31],[w20,w3,w63,w2,w31],[w3,w69,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_8 : LevelN true s5_T 4 s5_d_4_8 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 45 [17637440520325898060,5778209932254975056,68151075482030253,12849996082395594896,18]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_9 : List (List Nat) := [[w3,w50,w24,w2,w31],[w67,w3,w50,w4,w31],[w69,w50,w4,w2,w31],[w50,w4,w2,w31,w159],[w70,w50,w4,w2,w31],[w151,w50,w4,w2,w31],[w50,w24,w2,w31],[w67,w50,w4,w31],[w3,w4,w160,w2,w31],[w3,w24,w2,w28,w31],[w67,w16,w3,w24,w31],[w67,w161,w3,w4,w31],[w16,w3,w119,w4,w31],[w71,w67,w16,w3,w31],[w162,w3,w4,w2,w31],[w3,w24,w4,w34,w32],[w163,w3,w4,w2,w31],[w3,w47,w2,w32,w31],[w3,w4,w34,w32,w31],[w67,w3,w4,w32,w31],[w24,w4,w2,w30,w31],[w3,w24,w4,w164,w2],[w3,w4,w2,w165,w31],[w3,w166,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_9 : LevelN true s5_T 4 s5_d_4_9 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 53 [491180277337486163,2261078660258802732,1937102058562782557,17677554880120603121,3845545572002183552,350324148495]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_10 : List (List Nat) := [[w167,w3,w4,w2,w31],[w168,w3,w4,w2,w31],[w3,w4,w34,w46],[w3,w4,w46,w112,w31],[w168,w3,w4,w46,w31],[w169,w3,w4,w2,w31],[w170,w3,w4,w2,w31],[w3,w4,w34,w95,w31],[w67,w3,w4,w95,w31],[w94,w4,w2,w30,w31],[w62,w94,w3,w2,w31],[w94,w3,w66,w2,w31],[w171,w4,w2,w30,w31],[w4,w2,w30,w172,w31],[w64,w4,w2,w30,w31],[w173,w4,w2,w30,w31],[w100,w4,w2,w30,w31],[w3,w65,w4,w2,w31],[w62,w3,w65,w2,w31],[w3,w4,w174,w2,w31],[w3,w47,w174,w2,w31],[w3,w4,w175,w2,w31],[w71,w3,w176,w2,w31],[w177,w3,w66,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_10 : LevelN true s5_T 4 s5_d_4_10 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 32 [3495620366170186675,9957260970150808626,3823363605696475643,11386301]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_11 : List (List Nat) := [[w3,w4,w178,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_11 : LevelN true s5_T 4 s5_d_4_11 := levelStep_fast (nl := 58) (nx := s5_x_3) (decHints s5_P 0 []) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_d_4 : List (List Nat) := (((s5_d_4_0 ++ (s5_d_4_1 ++ s5_d_4_2)) ++ (s5_d_4_3 ++ (s5_d_4_4 ++ s5_d_4_5))) ++ ((s5_d_4_6 ++ (s5_d_4_7 ++ s5_d_4_8)) ++ (s5_d_4_9 ++ (s5_d_4_10 ++ s5_d_4_11))))
set_option maxRecDepth 16384 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := (LevelN_append (LevelN_append (LevelN_append s5_l_4_0 (LevelN_append s5_l_4_1 s5_l_4_2)) (LevelN_append s5_l_4_3 (LevelN_append s5_l_4_4 s5_l_4_5))) (LevelN_append (LevelN_append s5_l_4_6 (LevelN_append s5_l_4_7 s5_l_4_8)) (LevelN_append s5_l_4_9 (LevelN_append s5_l_4_10 s5_l_4_11))))
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 265 = s5_d_4.length := by decide +kernel
def s5_d_5_0 : List (List Nat) := [[w20,w3,w1,w2,w31],[w3,w24,w1,w2,w31],[w79,w3,w4,w2,w31],[w3,w4,w82,w2,w31],[w3,w4,w1,w34,w2,w31],[w3,w4,w1,w2,w31,w80],[w76,w3,w4,w1,w2,w31],[w67,w3,w4,w1,w2,w31],[w18,w3,w4,w2,w29,w31],[w3,w4,w2,w29,w31],[w106,w3,w4,w2,w31],[w18,w3,w6,w4,w2,w31],[w136,w3,w4,w2,w31],[w18,w3,w4,w2,w31,w179],[w18,w3,w93,w4,w2,w31],[w3,w93,w4,w2,w31],[w18,w4,w2,w15,w31],[w18,w3,w2,w21,w31],[w20,w18,w3,w2,w31],[w18,w3,w24,w2,w31],[w94,w18,w3,w2,w31],[w18,w3,w4,w34,w2,w31],[w18,w3,w4,w2,w31,w80],[w76,w18,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_0 : LevelN true s5_T 5 s5_d_5_0 := levelStep_fast (nl := 265) (nx := s5_x_4) (decHints s5_P 352 [4574838922476322,5767622109509722715,153162636252857088,700784735897746446,2327036380568144832,14465563635771047968,1067378133055843549,225105287260455195,14754333326103789571,4907411559317285693,2315044487088308465,2238554908714345536,3693146190347686708,4756876546335327519,3804206079669454004,12691183342082598091,16434436786417052860,1242150107886744049,1110092047085732096,15258804405241245698,6704620707382378504,1125059888583215981,2381877539795246852,1244137010977833540,6062728143879787611,15326610604771511860,17450092884256358474,13385598260513865921,4334449735567744796,9291828120219589952,1098923454584975620,6]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_1 : List (List Nat) := [[w67,w18,w3,w4,w2,w31],[w4,w2,w15,w31,w37],[w3,w4,w2,w15,w21,w31],[w3,w4,w15,w21,w31],[w20,w3,w4,w2,w15,w31],[w16,w3,w4,w15,w31],[w3,w40,w4,w2,w15,w31],[w3,w40,w4,w2,w31],[w3,w4,w2,w15,w103,w31],[w106,w3,w4,w2,w15,w31],[w10,w3,w4,w2,w15,w31],[w3,w24,w4,w2,w15,w31],[w3,w4,w2,w15,w31,w125],[w41,w3,w4,w2,w15,w31],[w94,w3,w4,w2,w15,w31],[w3,w4,w34,w15,w31],[w3,w4,w2,w15,w31,w80],[w67,w3,w4,w2,w15,w31],[w67,w3,w4,w15,w31],[w3,w4,w2,w27,w15,w31],[w3,w4,w2,w27,w31],[w3,w4,w2,w15,w31,w121],[w120,w3,w4,w2,w15,w31],[w100,w3,w4,w2,w15,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_1 : LevelN true s5_T 5 s5_d_5_1 := levelStep_fast (nl := 265) (nx := s5_x_4) (decHints s5_P 343 [5562245638901310196,2489417410387644301,1261305370190643592,814889723999146536,15424278783184552450,16497824242986590486,5711163230411690340,285522687134401279,2454778764735815858,17372180773077979313,11597120206388079857,2604204624825159442,292210612070707489,3742742756187304756,6193680157633674799,17591378341254967359,6859248606195418769,17312452169939743767,17888040932179590995,4553603183425814677,17561217474566983481,7621092272905785938,9300516050007950143,17671873265901367656,4567479274873024931,357793332723180541,9033977950379340578,9302421498921952866,3396051896524667560,17376910351905649181,18397076421397193205,2387389346706883603,5257441803939151679,9849690312469869967,8283204953989657423,1103]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_2 : List (List Nat) := [[w100,w3,w4,w2,w31],[w124,w3,w4,w2,w31],[w3,w126,w4,w2,w31],[w12,w3,w4,w21,w31],[w12,w3,w24,w4,w2,w31],[w12,w3,w4,w2,w31,w125],[w41,w12,w3,w4,w2,w31],[w94,w12,w3,w4,w2,w31],[w67,w12,w3,w4,w31],[w3,w19,w4,w2,w31,w37],[w3,w4,w2,w21,w31,w37],[w20,w3,w4,w2,w31,w37],[w16,w3,w4,w2,w31,w37],[w3,w51,w4,w2,w31],[w52,w3,w4,w2,w31],[w136,w135,w3,w4,w2,w31],[w135,w3,w4,w137,w2,w31],[w139,w135,w3,w4,w2,w31],[w135,w54,w3,w4,w2,w31],[w54,w3,w4,w2,w31],[w142,w135,w3,w4,w2,w31],[w135,w3,w4,w2,w59,w31],[w3,w4,w2,w59,w31],[w100,w135,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_2 : LevelN true s5_T 5 s5_d_5_2 := levelStep_fast (nl := 265) (nx := s5_x_4) (decHints s5_P 298 [8285985663116147471,1317780770276739211,11170883330974417953,8246725812902170132,1328299248835363854,1445110882313237359,13479592590523691451,1998390349205845583,7999889884372538991,5700350478665346865,7274441045913923351,17510764670329876539,16265800234293996372,11020643821474224752,10320965587828784388,3201849023182144266,8003132929075638320,3696262273678068526,3735441230915754225,8579956744095278962,8055696117866100815,10369813360371789647,17352096633843549375,4391800465862636060,4656512553978040644,17824390595791493620,13668918492332159273,6481981527611876141,1312788982399435780,549369853283660065]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_3 : List (List Nat) := [[w135,w143,w3,w4,w2,w31],[w135,w3,w19,w4,w2,w31],[w135,w3,w4,w2,w21,w31],[w20,w135,w3,w4,w2,w31],[w16,w135,w3,w4,w2,w31],[w135,w3,w24,w4,w2,w31],[w94,w135,w3,w4,w2,w31],[w135,w3,w4,w34,w2,w31],[w67,w135,w3,w4,w2,w31],[w3,w4,w17,w2,w31],[w20,w3,w4,w2,w31],[w180,w3,w4,w2,w31],[w3,w19,w24,w2,w31],[w94,w3,w19,w2,w31],[w99,w3,w4,w2,w31],[w41,w3,w2,w21,w31],[w3,w4,w34,w21,w31],[w3,w4,w2,w21,w31,w80],[w67,w3,w4,w2,w21,w31],[w67,w3,w4,w21,w31],[w3,w4,w2,w22,w31],[w3,w4,w2,w22],[w58,w3,w4,w2],[w20,w3,w101,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_3 : LevelN true s5_T 5 s5_d_5_3 := levelStep_fast (nl := 265) (nx := s5_x_4) (decHints s5_P 354 [11463208532425961947,17295651069573591060,4645450426885906300,2999265344346920351,2317470620094603505,17470046906647990082,2484755171685953897,8006859457855375345,18203283707113247482,12851007495631675609,1444827768261972553,4612853148895298016,4907492023773233424,3692956153497296657,13807802284358518084,2306740222473224194,14768207522771444224,3094446880503770880,17505495801895426329,684424060665349711,1950440106019639728,1016425553906962607,7706558032693500697,10011505330564345760,214395127346573316,1126202973497241508,2234809789052989348,13150279804637873658,16182524557309753079,8860060276293730195,6900910673704826869,14950803936631543729,17706734306100905231,2162821964088172301,4746859230856564539,17087268]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_4 : List (List Nat) := [[w3,w101,w4,w2,w31],[w71,w3,w4,w2,w31],[w20,w3,w4,w2,w31,w181],[w20,w3,w4,w2,w74,w31],[w3,w4,w2,w74,w31],[w20,w3,w2,w31,w125],[w41,w20,w3,w2,w31],[w20,w3,w4,w2,w31,w80],[w20,w67,w3,w4,w2,w31],[w3,w50,w4,w2,w31],[w50,w4,w2,w31],[w3,w4,w102,w2,w31],[w16,w3,w24,w2,w31],[w67,w16,w3,w4,w31],[w3,w24,w4,w45,w2,w31],[w3,w4,w45,w2,w31],[w3,w24,w4,w2,w32,w31],[w3,w4,w2,w32,w31],[w182,w3,w24,w4,w2,w31],[w3,w24,w4,w34,w2,w31],[w3,w24,w4,w34,w2],[w76,w3,w24,w4,w2],[w67,w3,w24,w4,w2,w31],[w108,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_4 : LevelN true s5_T 5 s5_d_5_4 := levelStep_fast (nl := 265) (nx := s5_x_4) (decHints s5_P 391 [2306425894711063012,17490779701679419615,15056906779430780685,15056454207841363115,17349009549615608068,1957790346688459344,12970871539766471451,4956208843022490437,1125632660544903936,5741879386110434991,12949450797376148545,11542796489383063349,17492510084108961779,17375470104256392390,1156282748146810637,16077883594413834687,2163137254386430721,2575828166189510657,4467894054543688159,16153269191641661921,17294671407909707248,18266351942672663842,11843334588706435101,1414377930569485844,4895945165289860479,17523244682041051979,234544041436504093,2841619610082674367,13777994776489960239,17693505236033876023,279487150151151591,17311859755623661872,17679661818946257291,1033223192807945555,2157473872150332752,5995997457274831697,15560473228069569566,1454487985891312128,17308374567898587954,1002]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_5 : List (List Nat) := [[w109,w3,w4,w2,w31],[w3,w63,w4,w2,w31],[w3,w24,w4,w2,w31],[w3,w4,w2,w46,w31],[w3,w4,w46,w31],[w3,w4,w183,w31],[w41,w3,w4,w34,w2],[w3,w113,w4,w2,w31],[w3,w4,w2,w95,w31],[w94,w3,w4,w34,w2,w31],[w67,w94,w3,w4,w2,w31],[w3,w4,w2,w30,w31],[w4,w2,w30,w31],[w3,w2,w116,w31],[w62,w3,w4,w2,w31],[w62,w3,w2,w31],[w67,w3,w4,w2,w31],[w117,w3,w4,w2,w31],[w3,w47,w4,w2,w31],[w3,w47,w2,w31],[w118,w3,w2,w31],[w3,w98,w4,w2,w31],[w3,w85,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_5 : LevelN true s5_T 5 s5_d_5_5 := levelStep_fast (nl := 265) (nx := s5_x_4) (decHints s5_P 447 [3680531766511214066,3694110785980564465,150890239474352676,298559411636580128,3521885282952482868,2985747990314087248,4632596844396882239,88697875729724208,12762629732317794307,4200242048929757215,16231449919179685678,3833092415143616051,4556300542404703035,4268034774519186362,5749912906374329115,12813055379777912874,17474802388151845420,194182738018693811,2093902224789887806,13543760862309838913,15848171555949113547,16244757345898991759,289379018580986035,16238556488103829793,7070076515869924848,6781224257389535711,2044372006395744095,765499108096073742,2635201658224763166,5552657144223908065,4675202542811942877,17362680712964863067,2066947393619394321,2169503502772932382,1879986845291652978,2485338557396488497,2440706785580085777,16208511409412916267,5900652755122458628,4540178188728393539,16380854033062363645,1008312823144637266,1805877415854156658,1311428346743112497,63419573749276451,219328753680]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_6 : List (List Nat) := [[w67,w3,w119,w4,w2,w31],[w3,w119,w4,w2,w31],[w100,w67,w3,w4,w2,w31],[w71,w67,w3,w4,w2,w31],[w67,w3,w4,w176,w2,w31],[w177,w67,w3,w4,w2,w31],[w67,w3,w66,w4,w2,w31],[w3,w66,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_6 : LevelN true s5_T 5 s5_d_5_6 := levelStep_fast (nl := 265) (nx := s5_x_4) (decHints s5_P 79 [5742361189463273719,2387807477967615856,17388178200097042194,17676276453164910512,9153834607824519003,17380446215097794315,16375103921802048170,13767021028465184832,242621]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5 : List (List Nat) := ((s5_d_5_0 ++ (s5_d_5_1 ++ s5_d_5_2)) ++ ((s5_d_5_3 ++ s5_d_5_4) ++ (s5_d_5_5 ++ s5_d_5_6)))
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := (LevelN_append (LevelN_append s5_l_5_0 (LevelN_append s5_l_5_1 s5_l_5_2)) (LevelN_append (LevelN_append s5_l_5_3 s5_l_5_4) (LevelN_append s5_l_5_5 s5_l_5_6)))
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 151 = s5_d_5.length := by decide +kernel
def s5_d_6_0 : List (List Nat) := [[w3,w4,w1,w2,w31],[w18,w3,w4,w2,w31],[w3,w4,w2,w15,w31],[w12,w3,w4,w2,w31],[w3,w4,w2,w31,w37],[w135,w3,w4,w2,w31],[w3,w19,w4,w2,w31],[w3,w4,w2,w21,w31],[w20,w3,w4,w2,w31],[w16,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6_0 : LevelN true s5_T 6 s5_d_6_0 := levelStep_fast (nl := 151) (nx := s5_x_5) (decHints s5_P 403 [1130931882475783138,13898121704354220720,2868430973127822849,2291289603246923296,16347447846683329554,17648485773597663744,67800079947022385,2455555730156097309,15357042804895380001,6702718676043702035,3528886009478540748,4682011680804966626,3083509239527897631,1216641437563674913,5629866960596374286,2270085856228089617,4752391221293453566,18172009085344560866,16357323452441617362,17451979297837343506,18387931536265546948,13852815100946165748,17451182627760449018,3743392198993514259,2406594701377614943,3439926520456414225,3522111794981184241,3404722284667465953,2216580386482226179,1009383693559865133,89803651324133122,17367075333957279760,6845545072412868467,17455954969728422906,16144862174526529443,6861501504406499136,1852053884257677388,1288048876510261147,17430040022052384516,2440974020384923891,963504251563224578,14785084540692926750,1288070106972169202,216878]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_1 : List (List Nat) := [[w3,w24,w4,w2,w31],[w3,w4,w2,w31,w125],[w41,w3,w4,w2,w31],[w94,w3,w4,w2,w31],[w3,w4,w34,w2,w31],[w3,w4,w2,w31,w80],[w76,w3,w4,w2,w31],[w67,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6_1 : LevelN true s5_T 6 s5_d_6_1 := levelStep_fast (nl := 151) (nx := s5_x_5) (decHints s5_P 348 [327709764710457124,13190844835109290155,10373462577709970228,3671574995164016452,4967471363949654080,3395151649062468367,144646806162055419,1010546972310831630,175409492352257539,5706941313060119299,17374382065481625909,17951092976465797206,4559400959679012631,136065608451109645,472664664443416322,18212507279049097486,17308445235043355440,10053990637029023877,8714912716324440924,3714077821486833953,1904768170129757279,4967718277071509903,5705523407722068751,71414163676672280,17519252289449997249,12174042461790007734,1280978329167706355,17375416469332832531,15488161696792502728,16221336931705762529,16221468943794118193,8847690736346277683,17359389354978440946,17833252736388333560,17525655632950645008,3815098589455446357,221014007089410159]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6 : List (List Nat) := (s5_d_6_0 ++ s5_d_6_1)
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := (LevelN_append s5_l_6_0 s5_l_6_1)
def s5_x_6 := toC16 s5_d_6
theorem s5_n_6 : 18 = s5_d_6.length := rfl
def s5_d_7 : List (List Nat) := [[w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 18) (nx := s5_x_6) (decHints s5_P 24 [2720768051915730866,2449056327700114284,260506372660364]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 8 := lowSearch s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w4,w184],[w185,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w4,w1,w2],[w13,w4,w2],[w14,w4,w2],[w12,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 206042826916233948
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(2,0,2)]),(1,[(3,1,2)]),(0,[(1,1,2),(0,3,0)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,3,0)]),(0,[(0,0,1)]),(2,[(0,0,2)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,3,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,6,7,9],[0,1,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,64,128,512]
def s7_QM : List Nat := [1,2,32,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 14 14 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,2,0,4,5,14,16,8,10,12,13,9,3,20,30,11],[15,18,17,19,7,6,21,22,23,24,25,26,27,28,29,31]]
def s7_d_3 : List (List Nat) := [[w3,w2,w186,w31],[w187,w3,w188,w31],[w189,w2,w31,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 3 [199579]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w190,w3,w4,w2,w31],[w3,w4,w2,w31,w191],[w192,w3,w4,w2,w31],[w3,w4,w2,w193,w31],[w187,w11,w4,w2,w31],[w11,w3,w4,w31,w80],[w187,w194,w4,w2,w31],[w3,w4,w2,w195,w31],[w187,w3,w4,w196,w31],[w3,w4,w2,w196,w31],[w3,w4,w196,w31],[w187,w3,w4,w197,w31],[w198,w3,w4,w2,w31],[w198,w4,w2,w31,w80],[w198,w4,w2,w31],[w117,w4,w2,w31,w80],[w67,w3,w4,w31,w80],[w199,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 31 [801641902525559619,2179842484331655956,3351366]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 18 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w11,w3,w4,w2,w31],[w194,w3,w4,w2,w31],[w187,w3,w4,w2,w31],[w3,w4,w2,w31,w80],[w67,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 18) (nx := s7_x_4) (decHints s7_P 112 [8891712051482833409,12793338642858774960,13190481851940565506,2918898495373643264,9286442203230354609,14461508688093034160,2963808617259778496,5476466291902189081,1270361032543120034,4411]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 5 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 5) (nx := s7_x_5) (decHints s7_P 16 [1720944629111591906,438651]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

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
def s8_d_1 : List (List Nat) := [[w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 2 := lowSearch s8_B s8_l_1 (by decide +kernel)

def s9_T : Nat := 1941081057943100144
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (12297829382473034410,2,[2,3],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,2,[2,3],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,1)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,64,128,512,2048,4096]
def s9_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 5 5 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,1,3,5,4,6,7,8]]
def s9_d_3 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [3]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w14,w3,w4,w2,w31],[w3,w4,w2,w15,w31],[w11,w3,w4,w2,w31],[w12,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 12 [35528527446786]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 19 [3315741722290291200,504507906]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1767689826549110920
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,7,11,12],[0,1,2,4,5,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,128,2048,4096]
def s10_QM : List Nat := [1,2,4,16,32,64,256,512,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [49120]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 169450521589580378
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (71777214294589695,2,[0,2],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false),(71777214294589695,2,[0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,64,512]
def s11_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 9 9 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,13,9,10,11,12,14,15,16,17,3,4,5,6],[7,8,18,19,20]]
def s11_d_3 : List (List Nat) := [[w3,w4,w2,w200],[w201,w3,w4,w2],[w3,w4,w2,w27],[w120,w3,w4,w2],[w11,w12,w4,w31],[w3,w4,w59,w31],[w143,w3,w4,w31],[w4,w2,w30,w31],[w202,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [34]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 9 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w14,w3,w4,w2,w31],[w3,w4,w2,w15,w31],[w11,w3,w4,w2,w31],[w12,w3,w4,w2,w31],[w194,w3,w4,w2,w31],[w3,w4,w2,w31,w37],[w187,w3,w4,w2,w31],[w135,w3,w4,w2,w31],[w3,w4,w34,w2,w31],[w3,w4,w2,w31,w80],[w76,w3,w4,w2,w31],[w67,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 9) (nx := s11_x_3) (decHints s11_P 42 [1166453264910144513,11716115783536880411,483486122151903499,1]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 12 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 12) (nx := s11_x_4) (decHints s11_P 22 [1155903618063274464,171023367083488]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 571965880182769648
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,256,512,1024]
def s12_QM : List Nat := [1,2,4,8,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2784]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 786453085251308266
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,512,2048]
def s13_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 169717247648658672
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,8,[2,0,3,4],false) := mkSlice (w := 2) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,7,[0,2,1,4],false) := mkSlice (w := 8) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (1080880403494997760,5,[0,4,1],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (868082074056920076,5,[0,4,3],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (12249977906276641280,4,[2,1,4],false) := mkSlice (w := 9) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (71777214294589695,4,[2,0,4],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (14355442858917939,4,[2,0,4],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (57421771435671756,4,[2,0,4],false) := mkSlice (w := 2) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SliceProp true s14_R s14_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_17 : SliceProp true s14_R s14_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,8,[2,0,3,4],false),(18374966859414961920,7,[0,2,1,4],false),(3689348814741910323,6,[0,3,2,4],false),(1085102592571150095,6,[0,4,1,3],false),(18446462603027742720,6,[0,1,2,3],false),(1080880403494997760,5,[0,4,1],false),(868082074056920076,5,[0,4,3],false),(12297829382473034410,5,[1,3,2,4],false),(9838263505978427528,4,[2,3,4],false),(12249977906276641280,4,[2,1,4],false),(71777214294589695,4,[2,0,4],false),(14355442858917939,4,[2,0,4],false),(57421771435671756,4,[2,0,4],false),(3674993371882992384,4,[0,2,4],false),(3689292520605548544,4,[0,3,2],false),(14757170082422194176,4,[0,2,3],false),(6148914691236517205,4,[2,1,3,4],false),(4919131752989213764,3,[2,3,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_17
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(3,0,1)]),(3,[(0,0,1)]),(5,[(0,0,1)]),(0,[(3,1,3)]),(5,[(3,0,1)]),(4,[(0,0,2),(3,4,3)]),(5,[(0,0,1),(1,0,1)]),(5,[(1,0,1)]),(3,[(2,0,1)]),(5,[(2,0,1)]),(6,[(3,0,1)]),(0,[(0,1,3),(2,4,0)]),(4,[(0,0,2)]),(0,[(3,0,3),(3,4,1)]),(0,[(0,1,3)]),(0,[(0,1,3),(3,0,1)]),(1,[(0,0,3)]),(0,[(0,1,3),(1,4,0)]),(0,[(1,1,3)]),(3,[(2,0,1),(3,4,2)]),(2,[(0,0,2)]),(0,[(2,1,3),(1,4,0)]),(4,[(3,0,2)]),(0,[(2,1,3),(3,4,2)]),(4,[(0,0,2),(1,4,3)]),(1,[(2,0,3)]),(0,[(2,1,3)]),(0,[(3,1,3),(3,0,1)]),(0,[(1,0,1)]),(4,[(1,0,2)]),(2,[(1,0,2)]),(0,[(3,0,1),(3,4,3)]),(0,[(1,0,1),(0,4,3)]),(2,[(1,0,2),(0,4,3)]),(4,[(2,0,2)]),(0,[(0,1,3),(1,0,1)]),(0,[(3,0,3),(0,4,1)]),(11,[(0,1,2)]),(1,[(2,0,3),(3,4,0)]),(13,[(0,0,2)]),(0,[(1,0,1),(0,2,3)]),(0,[(0,2,3),(0,1,3)]),(4,[(1,0,2),(2,4,3)]),(5,[(2,0,1),(3,3,2)]),(9,[(0,1,2)]),(8,[(0,1,2)]),(0,[(2,1,2)]),(1,[(2,0,2)]),(2,[(3,0,2)]),(0,[(1,0,1),(2,1,2)]),(0,[(2,1,2),(3,4,3)]),(10,[(3,1,2)]),(5,[(2,0,2)]),(0,[(0,2,3)]),(0,[(3,2,3),(3,4,3)]),(1,[(1,0,1),(1,2,3)]),(1,[(1,2,3)]),(5,[(1,1,2),(0,3,0)]),(9,[(3,1,2)]),(1,[(3,2,3),(1,0,1)]),(0,[(1,0,3)]),(6,[(0,0,1)]),(0,[(3,0,3),(1,4,1)]),(6,[(2,0,1)]),(0,[(3,0,3)]),(0,[(3,0,3),(2,4,1)]),(0,[(3,1,3),(1,4,0)]),(4,[(1,0,2),(0,4,3)]),(0,[(0,2,3),(3,4,1)]),(0,[(2,2,3)]),(2,[(2,0,2)]),(11,[(3,1,2)]),(0,[(3,0,1),(1,4,3)]),(0,[(3,0,1),(3,4,2)]),(0,[(3,0,1),(1,4,2)]),(2,[(2,0,2),(1,0,1)]),(0,[(3,0,1),(1,0,2)]),(0,[(3,0,1),(1,0,2),(1,1,2)]),(4,[(1,0,3)]),(4,[(0,1,3),(1,0,3)]),(1,[(2,0,3),(1,4,2)]),(10,[(2,1,2)]),(11,[(2,1,2)]),(0,[(3,1,3),(1,4,2)]),(13,[(3,0,2)]),(5,[(2,0,1),(1,3,2)]),(5,[(3,0,1),(3,3,2)]),(5,[(3,0,1),(1,3,2)]),(0,[(3,1,2)]),(4,[(3,0,3)]),(0,[(0,1,2)]),(4,[(0,0,3)]),(0,[(3,1,2),(3,4,3)]),(4,[(3,0,3),(0,1,3)]),(14,[(3,0,1)]),(7,[(0,0,1),(1,4,2)]),(0,[(3,1,2),(0,1,3)]),(1,[(1,1,2),(0,4,0)]),(9,[(1,0,1)]),(0,[(0,1,3),(1,0,2)]),(0,[(0,1,3),(1,4,2)]),(1,[(0,0,3),(1,4,2)]),(0,[(3,2,3),(0,4,1)]),(1,[(0,0,3),(2,4,2)]),(3,[(0,2,3),(2,4,1)]),(5,[(3,1,2)]),(0,[(3,0,1),(0,1,3),(1,0,2)]),(0,[(3,0,1),(0,2,3)]),(0,[(2,1,3),(1,0,2)]),(6,[(1,0,1)]),(0,[(3,0,1),(3,1,3),(1,0,2)]),(0,[(3,1,3),(1,0,2)]),(5,[(1,0,2)]),(5,[(0,0,2)]),(9,[(3,0,1)]),(0,[(2,1,2),(2,4,0)]),(0,[(1,0,2),(3,4,1)]),(5,[(2,0,2),(3,0,2)]),(5,[(3,0,2)]),(0,[(1,1,2),(1,0,2)]),(0,[(3,2,3),(1,1,2)]),(5,[(1,0,2),(0,3,1)]),(0,[(3,0,1),(2,1,2)]),(0,[(3,0,1),(1,0,2),(2,1,2)]),(0,[(2,1,2),(1,0,2)]),(0,[(1,0,2)]),(5,[(1,1,2)]),(5,[(2,1,2)]),(0,[(3,2,3),(1,0,2)]),(0,[(3,0,1),(1,0,2),(3,1,2)]),(5,[(0,1,2),(1,3,0)]),(5,[(0,1,2)]),(0,[(3,0,1),(1,0,2),(0,2,3)]),(0,[(1,0,2),(0,2,3)]),(5,[(1,1,2),(2,3,0)]),(1,[(1,2,3),(0,4,0)]),(1,[(3,2,3)]),(0,[(3,0,1),(0,2,3),(1,1,2)]),(4,[(2,0,2),(3,0,2)]),(0,[(0,2,3),(1,4,0)]),(0,[(0,1,2),(3,4,3)]),(0,[(0,1,2),(0,1,3)]),(6,[(0,0,2)]),(0,[(3,1,3),(0,1,2)]),(0,[(3,0,3),(3,4,2)]),(0,[(3,1,2),(1,4,0)]),(6,[(3,0,2)]),(12,[(0,1,2)]),(4,[(3,0,3),(1,4,2)]),(14,[(3,0,1),(3,3,2)]),(0,[(3,1,2),(3,2,3)]),(0,[(3,1,2),(1,0,2)]),(1,[(3,2,3),(3,4,0)]),(1,[(2,0,2),(2,0,3)]),(14,[(1,0,1)]),(0,[(0,1,3),(1,0,2),(3,1,2)]),(0,[(1,0,2),(0,4,3)]),(6,[(0,1,2)]),(0,[(2,1,3),(0,2,3)]),(0,[(3,1,3),(0,2,3)]),(8,[(0,1,2),(1,3,0)]),(0,[(2,1,2),(1,4,0)]),(2,[(1,0,2),(1,0,1)]),(6,[(1,1,2)]),(5,[(0,0,2),(3,3,1)]),(0,[(1,0,2),(2,4,3)]),(0,[(1,0,3),(1,0,2)]),(0,[(1,0,3),(1,0,2),(3,1,2)]),(0,[(1,0,2),(1,4,3)]),(5,[(3,1,2),(2,1,2)]),(0,[(3,2,3),(2,4,0)]),(0,[(1,0,2),(3,4,3)]),(4,[(3,0,3),(3,4,2)]),(0,[(3,0,3),(3,1,2)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(0,[(1,0,2),(2,4,1)]),(0,[(0,1,3),(1,0,2),(0,2,3)]),(4,[(0,1,3),(0,2,3)]),(14,[(0,1,2),(1,3,0)]),(4,[(0,2,3)]),(4,[(0,2,3),(1,4,0)]),(4,[(0,2,3),(3,4,0)]),(4,[(3,2,3)]),(0,[(3,0,3),(0,1,3)]),(0,[(2,2,3),(0,1,3)]),(0,[(1,1,3),(1,0,2)]),(14,[(0,1,2)]),(0,[(1,1,3),(2,4,0)]),(4,[(2,0,3)]),(14,[(3,1,2)]),(6,[(2,0,1),(3,3,2)]),(0,[(2,1,3),(1,0,2),(0,2,3)]),(12,[(2,1,2)]),(6,[(0,1,2),(3,3,0)]),(6,[(3,0,1),(1,3,2)]),(0,[(1,0,2),(0,4,1)]),(8,[(1,0,1)]),(0,[(3,0,3),(3,1,3)]),(12,[(3,1,2)]),(6,[(1,0,2)]),(6,[(2,0,2)]),(1,[(2,0,2),(3,4,3)]),(9,[(0,1,2),(1,3,0)]),(1,[(1,2,3),(2,0,2)]),(0,[(1,2,3),(2,1,2)]),(1,[(2,0,2),(1,4,3)]),(0,[(1,2,3),(1,0,2)]),(5,[(0,1,2),(3,3,0)]),(0,[(1,0,2),(1,4,1)]),(5,[(1,0,2),(2,3,1)]),(8,[(3,1,2)]),(0,[(0,2,3),(1,1,2)]),(0,[(1,0,3),(0,4,1)]),(0,[(2,2,3),(3,4,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,6,7,10,12,13,14,15,17,19,20,22,25],[0,1,2,3,8,9,11,16,18,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,64,128,1024,4096,8192,16384,32768,131072,524288,1048576,4194304,33554432]
def s14_QM : List Nat := [1,2,4,8,256,512,2048,65536,262144,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 233 233 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[5,9,8,14,7,3,4,11,10,16,1,2,20,6,0,22],[55,27,17,19,12,25,116,15,34,13,113,52,70,26,47,28],[132,111,105,112,88,69,107,24,76,29,103,43,144,145,75,196],[197,30,35,48,61,149,89,40,130,131,63,205,49,201,172,23],[166,198,57,104,165,305,115,200,31,109,32,303,38,100,84,234],[243,256,51,79,83,235,304,312,379,199,45,241,249,251,264,269],[278,286,337,370,53,233,237,240,99,242,252,254,257,274,294,300],[311,371,372,56,37,50,247,248,250,255,261,268,273,276,279,280],[281,290,97,365,367,373,376,380,118,519,54,21,236,238,244,246],[258,259,260,263,270,271,277,282,283,287,291,293,208,301,313,346],[350,358,364,366,369,377,239,253,262,272,181,284,285,289,296,298],[62,302,307,310,314,321,323,330,336,338,356,357,359,360,381,382],[403,496,122,504,577,588,671,18,245,292,295,299,306,308,92,332],[333,334,335,339,345,349,351,355,362,374,384,390,398,417,421,456],[458,472,474,501,525,548,635,669,699,33,82,187,95,139,266,267],[275,288,324,326,328,329,340,344,348,352,354,361,363,406,407,415],[416,419,423,428,442,443,454,460,461,462,465]]
def s14_d_2 : List (List Nat) := [[w203,w11,w204],[w205,w32,w206],[w207,w11,w205],[w204,w32,w208],[w204,w32,w209],[w210,w32,w206],[w2,w211,w212],[w2,w213,w214],[w215,w32,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [91]) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 9 = s14_d_2.length := rfl
def s14_d_3_0 : List (List Nat) := [[w3,w217,w218,w219],[w220,w3,w217,w219],[w221,w3,w217,w219],[w222,w3,w32,w223],[w11,w204,w224,w32],[w203,w11,w3,w219],[w11,w204,w32,w225],[w2,w226,w227,w219],[w204,w3,w32,w206],[w24,w228,w2,w206],[w11,w205,w32,w229],[w205,w24,w2,w206],[w204,w24,w32,w206],[w207,w11,w204,w24],[w11,w230,w22,w219],[w204,w32,w231,w31],[w11,w204,w232,w32],[w11,w204,w32,w233],[w204,w32,w206,w219],[w11,w204,w32,w206],[w204,w32,w229,w206],[w204,w32,w206],[w234,w204,w32,w229],[w207,w11,w204,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_0 : LevelN true s14_T 3 s14_d_3_0 := levelStep_fast (nl := 9) (nx := s14_x_2) (decHints s14_P 24 [297022939510010060,6871263726352333343,6583010091136431537,376003]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_1 : List (List Nat) := [[w204,w4,w32,w206],[w3,w235,w2,w206],[w236,w3,w32,w206],[w237,w2,w206,w219],[w238,w32,w206,w219],[w11,w210,w32,w229],[w45,w32,w206,w219],[w239,w45,w2,w206],[w24,w210,w2,w206],[w240,w32,w206,w219],[w11,w32,w241,w219],[w207,w11,w240,w219],[w239,w3,w32,w206],[w207,w11,w239,w3],[w11,w32,w242,w219],[w207,w11,w243,w219],[w11,w244,w32,w229],[w11,w245,w32,w219],[w246,w24,w2,w206],[w247,w204,w59,w31],[w248,w32,w249,w219],[w250,w251,w204,w2],[w146,w204,w2,w211],[w252,w3,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_1 : LevelN true s14_T 3 s14_d_3_1 := levelStep_fast (nl := 9) (nx := s14_x_2) (decHints s14_P 14 [2244466479189707980,8033025489712586500,11]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_2 : List (List Nat) := [[w250,w253,w3,w2],[w254,w3,w2,w219],[w3,w255,w211,w32],[w250,w256,w3,w2],[w257,w3,w217,w219],[w163,w248,w211,w31],[w3,w248,w22,w211],[w248,w32,w227,w219],[w258,w3,w2,w259],[w258,w260,w3,w2],[w207,w205,w3,w2],[w207,w243,w204,w2],[w261,w204,w32,w229],[w204,w2,w262,w229],[w3,w217,w263,w264],[w2,w213,w36,w219],[w3,w2,w265,w211],[w236,w2,w211,w36],[w238,w266,w267,w2],[w268,w32,w227,w219],[w24,w2,w269,w227],[w246,w2,w22,w211],[w270,w2,w22,w219],[w243,w2,w22,w263]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_2 : LevelN true s14_T 3 s14_d_3_2 := levelStep_fast (nl := 9) (nx := s14_x_2) (decHints s14_P 7 [18171886717634398751,182]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_3 : List (List Nat) := [[w163,w271,w31,w272],[w270,w2,w273,w219],[w163,w274,w211,w31],[w211,w32,w216,w272],[w275,w3,w211,w32],[w215,w3,w232,w32],[w276,w2,w22,w211],[w277,w3,w2,w22],[w277,w3,w2,w278],[w279,w2,w22,w219],[w280,w2,w281,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_3 : LevelN true s14_T 3 s14_d_3_3 := levelStep_fast (nl := 9) (nx := s14_x_2) (decHints s14_P 3 [3204640815]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3 : List (List Nat) := ((s14_d_3_0 ++ s14_d_3_1) ++ (s14_d_3_2 ++ s14_d_3_3))
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := (LevelN_append (LevelN_append s14_l_3_0 s14_l_3_1) (LevelN_append s14_l_3_2 s14_l_3_3))
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 83 = s14_d_3.length := by decide +kernel
def s14_d_4_0 : List (List Nat) := [[w282,w3,w283,w31,w219],[w282,w3,w4,w284,w219],[w285,w282,w3,w31,w219],[w286,w282,w3,w4,w219],[w3,w287,w288,w31,w219],[w3,w289,w2,w218,w219],[w3,w290,w2,w218,w219],[w3,w291,w2,w264,w219],[w14,w3,w217,w264,w219],[w11,w292,w293,w31,w219],[w292,w204,w294,w2,w219],[w204,w295,w2,w31,w219],[w292,w204,w2,w22,w219],[w292,w204,w24,w2,w229],[w24,w228,w2,w15,w229],[w205,w24,w2,w15,w229],[w221,w204,w24,w2,w219],[w221,w204,w24,w2,w229],[w3,w2,w15,w296,w219],[w3,w15,w217,w264,w219],[w220,w3,w289,w2,w219],[w24,w2,w15,w241,w219],[w221,w240,w24,w2,w219],[w297,w3,w24,w2,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 14 [3675843993471744559,1106517917]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w246,w24,w2,w15,w229],[w3,w24,w2,w298,w229],[w3,w24,w2,w299,w229],[w300,w24,w2,w301,w229],[w221,w3,w302,w2,w219],[w3,w4,w2,w303,w301],[w279,w4,w2,w31,w219],[w304,w305,w2,w31,w219],[w305,w306,w4,w2,w219],[w3,w15,w217,w307,w219],[w221,w3,w308,w2,w219],[w221,w3,w309,w31,w219],[w204,w24,w2,w193,w223],[w3,w193,w32,w219,w223],[w222,w3,w24,w2,w223],[w3,w310,w2,w193,w219],[w311,w3,w193,w32,w219],[w204,w24,w2,w193,w312],[w3,w2,w193,w226,w219],[w222,w3,w24,w2,w312],[w11,w204,w193,w32,w219],[w11,w204,w24,w2,w224],[w11,w237,w2,w193,w219],[w11,w238,w193,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 18 [98808847730340403,12894030802176737631,0]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w240,w313,w2,w193,w219],[w3,w313,w193,w32,w219],[w314,w45,w2,w193,w219],[w11,w45,w193,w32,w219],[w11,w240,w193,w32,w219],[w11,w243,w193,w32,w219],[w11,w163,w193,w32,w219],[w11,w3,w88,w32,w219],[w315,w11,w3,w32,w219],[w11,w3,w224,w32,w219],[w11,w222,w3,w32,w219],[w3,w235,w2,w193,w219],[w237,w2,w193,w219],[w20,w3,w312,w248,w31],[w11,w3,w316,w32,w219],[w20,w3,w2,w317,w31],[w318,w3,w2,w317,w31],[w3,w24,w2,w317,w31],[w319,w3,w32,w31,w223],[w319,w24,w2,w227,w219],[w11,w204,w32,w31,w223],[w11,w204,w24,w2,w225],[w11,w3,w32,w225,w219],[w11,w3,w320,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 29 [13259088796442484496,3387092858559462074,13185638935751949005,1135952719018422220]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_3 : List (List Nat) := [[w11,w3,w32,w321,w219],[w11,w3,w217,w321,w219],[w322,w3,w2,w317,w31],[w3,w310,w2,w312,w31],[w322,w282,w3,w31,w219],[w11,w204,w312,w32,w31],[w3,w323,w24,w2,w312],[w135,w204,w24,w2,w312],[w135,w3,w2,w226,w219],[w3,w235,w2,w312,w31],[w3,w2,w312,w324,w219],[w322,w325,w3,w2,w31],[w3,w2,w224,w226,w219],[w326,w2,w226,w31,w219],[w327,w2,w226,w31,w219],[w3,w2,w328,w226,w219],[w3,w2,w226,w229,w219],[w246,w24,w2,w312,w31],[w24,w2,w312,w227,w219],[w11,w3,w323,w32,w219],[w11,w135,w204,w32,w219],[w240,w135,w313,w2,w219],[w11,w251,w3,w32,w219],[w11,w135,w243,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_3 : LevelN true s14_T 4 s14_d_4_3 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 28 [14050438858103688880,14048336700244159356,18088725180661303488,43]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_4 : List (List Nat) := [[w11,w329,w3,w32,w219],[w11,w204,w3,w32,w229],[w204,w3,w24,w2,w206],[w11,w204,w24,w248,w229],[w11,w329,w204,w32,w219],[w11,w228,w32,w31,w219],[w11,w24,w228,w2,w229],[w11,w205,w32,w31,w219],[w11,w205,w24,w2,w229],[w11,w230,w24,w31,w219],[w11,w204,w24,w32,w229],[w11,w330,w32,w31,w219],[w11,w230,w32,w31,w219],[w11,w204,w211,w32,w31],[w250,w11,w204,w32,w31],[w11,w204,w32,w229,w219],[w11,w204,w32,w229],[w204,w24,w2,w206,w219],[w11,w204,w24,w2,w206],[w204,w24,w2,w229,w206],[w204,w24,w2,w206],[w234,w204,w24,w2,w229],[w11,w204,w24,w229,w331],[w204,w24,w4,w2,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_4 : LevelN true s14_T 4 s14_d_4_4 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 73 [10095692689374708464,17294720745283633072,15632328910060254033,14121950385985750303,16357956689283191539,12897815669188326129,2519235208020025371,7839700417184726831,18213626494628711823,1306851]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_5 : List (List Nat) := [[w11,w204,w4,w32,w229],[w11,w3,w32,w264,w219],[w11,w3,w217,w264,w219],[w11,w3,w235,w2,w229],[w11,w3,w213,w31,w219],[w236,w11,w3,w32,w229],[w236,w3,w24,w2,w206],[w11,w237,w32,w31,w219],[w11,w332,w237,w2,w219],[w11,w237,w2,w229,w219],[w11,w333,w32,w31,w219],[w11,w238,w32,w229,w219],[w238,w24,w2,w206,w219],[w239,w3,w313,w2,w229],[w24,w313,w2,w227,w219],[w3,w24,w2,w334,w219],[w314,w24,w2,w227,w219],[w11,w210,w32,w31,w219],[w11,w45,w32,w229,w219],[w11,w239,w45,w2,w229],[w11,w24,w210,w2,w229],[w24,w45,w2,w206,w219],[w11,w335,w32,w31,w219],[w11,w240,w32,w229,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_5 : LevelN true s14_T 4 s14_d_4_5 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 54 [6195220931481255699,6903168744118144303,14366338417397229045,14732947498322104071,17419789207228071743,13766782300709924822,17366883046379193842,340677410619]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_6 : List (List Nat) := [[w240,w2,w336,w31,w219],[w240,w24,w2,w206,w219],[w11,w24,w2,w241,w219],[w337,w3,w32,w31,w219],[w11,w246,w32,w31,w219],[w11,w239,w3,w32,w229],[w3,w24,w32,w206,w219],[w11,w24,w32,w227,w219],[w207,w11,w3,w24,w219],[w11,w243,w91,w31,w219],[w11,w338,w243,w32,w219],[w11,w339,w32,w31,w219],[w11,w243,w22,w32,w219],[w11,w243,w32,w229,w219],[w11,w244,w32,w31,w219],[w11,w163,w22,w32,w219],[w11,w163,w32,w229,w219],[w3,w32,w231,w31,w219],[w11,w276,w32,w31,w219],[w11,w340,w32,w31,w219],[w11,w341,w32,w31,w219],[w11,w3,w32,w206,w219],[w3,w32,w229,w206,w219],[w3,w32,w206,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_6 : LevelN true s14_T 4 s14_d_4_6 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 49 [12957049968203347448,9653852081839112245,355815106150986687,1040232492924531807,17622830538630562127,18190024578512730307,9868502096447418114]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_7 : List (List Nat) := [[w234,w3,w32,w229,w219],[w11,w32,w229,w227,w219],[w11,w32,w227,w219],[w300,w11,w32,w229,w219],[w207,w11,w3,w32,w219],[w11,w246,w24,w2,w229],[w3,w24,w2,w206,w342],[w239,w3,w24,w2,w206],[w3,w343,w2,w229,w219],[w11,w24,w227,w331,w219],[w3,w4,w32,w206,w219],[w344,w3,w2,w328,w219],[w3,w345,w2,w264,w219],[w12,w3,w217,w264,w219],[w3,w2,w346,w347,w219],[w3,w323,w59,w32,w219],[w3,w323,w24,w2,w348],[w135,w204,w59,w32,w219],[w135,w204,w24,w2,w348],[w251,w3,w59,w32,w219],[w204,w4,w59,w248,w229],[w204,w4,w2,w229,w349],[w204,w348,w59,w21,w31],[w350,w204,w59,w21,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_7 : LevelN true s14_T 4 s14_d_4_7 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 43 [18096588879231711928,16645225103843066027,3401895295768589855,18090599618441265907,12848712802897410240,5]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_8 : List (List Nat) := [[w247,w3,w59,w31,w219],[w351,w3,w4,w2,w31],[w3,w2,w348,w328,w219],[w352,w3,w2,w32,w219],[w352,w3,w2,w219],[w135,w3,w2,w353,w219],[w354,w135,w3,w2,w219],[w135,w3,w355,w32,w219],[w3,w323,w355,w32,w219],[w3,w323,w24,w335,w2],[w356,w3,w24,w2,w219],[w357,w3,w24,w2,w219],[w3,w323,w24,w2,w211],[w356,w3,w2,w32,w219],[w357,w3,w2,w32,w219],[w3,w323,w2,w211,w32],[w250,w3,w323,w2,w32],[w135,w3,w248,w32,w219],[w240,w135,w228,w2,w219],[w135,w204,w24,w335,w2],[w24,w2,w248,w249,w219],[w319,w24,w2,w249,w219],[w204,w2,w22,w249,w219],[w204,w2,w358,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_8 : LevelN true s14_T 4 s14_d_4_8 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 19 [17361297463343850063,17415450037891070477,38919719861]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_9 : List (List Nat) := [[w204,w2,w32,w249,w219],[w359,w204,w4,w2,w229],[w135,w204,w248,w32,w219],[w360,w204,w24,w2,w219],[w360,w204,w4,w2,w229],[w205,w135,w228,w2,w219],[w135,w228,w2,w32,w219],[w205,w135,w24,w335,w2],[w251,w204,w24,w2,w219],[w135,w204,w24,w2,w211],[w251,w204,w2,w32,w219],[w135,w204,w2,w211,w32],[w250,w135,w204,w2,w32],[w257,w204,w24,w2,w219],[w135,w3,w2,w320,w219],[w135,w3,w2,w213,w219],[w135,w361,w2,w219],[w238,w251,w24,w2,w219],[w238,w251,w2,w32,w219],[w238,w257,w24,w2,w219],[w251,w45,w2,w32,w219],[w135,w210,w2,w32,w219],[w135,w45,w2,w211,w219],[w362,w135,w45,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_9 : LevelN true s14_T 4 s14_d_4_9 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 14 [3816008191313427295,9682985130987078959]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_10 : List (List Nat) := [[w257,w24,w45,w2,w219],[w135,w3,w268,w32,w219],[w240,w363,w24,w2,w219],[w240,w257,w24,w2,w219],[w240,w135,w364,w2,w219],[w253,w3,w24,w2,w219],[w251,w3,w2,w219,w342],[w3,w365,w2,w32,w219],[w135,w246,w2,w32,w219],[w366,w135,w3,w32,w219],[w256,w3,w24,w2,w219],[w253,w3,w2,w32,w219],[w251,w3,w32,w219,w272],[w251,w3,w2,w219,w367],[w250,w251,w3,w2,w219],[w135,w3,w255,w32,w219],[w3,w255,w32,w219],[w135,w274,w3,w32,w219],[w135,w3,w211,w32,w272],[w146,w3,w2,w211,w219],[w3,w368,w2,w32,w219],[w135,w276,w2,w32,w219],[w369,w3,w2,w32,w219],[w135,w340,w2,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_10 : LevelN true s14_T 4 s14_d_4_10 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 28 [17874627758056075499,14265047226594061069,9834188083029145851,15024940562224041311,3]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_11 : List (List Nat) := [[w250,w362,w135,w3,w2],[w256,w3,w2,w32,w219],[w362,w146,w3,w2,w219],[w370,w135,w3,w2,w219],[w371,w257,w3,w2,w219],[w370,w257,w3,w2,w219],[w135,w3,w372,w2,w219],[w257,w3,w4,w331,w219],[w257,w3,w373,w31,w219],[w257,w3,w374,w2,w219],[w329,w3,w248,w32,w219],[w204,w3,w248,w32,w229],[w3,w24,w248,w211,w31],[w243,w248,w32,w31,w219],[w163,w248,w32,w31,w219],[w3,w375,w248,w32,w219],[w3,w248,w22,w32,w219],[w3,w248,w211,w32,w31],[w250,w3,w248,w32,w31],[w3,w248,w32,w229,w219],[w24,w2,w248,w227,w219],[w376,w3,w248,w22,w219],[w280,w204,w24,w2,w229],[w377,w3,w2,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_11 : LevelN true s14_T 4 s14_d_4_11 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 23 [1728360844700151935,16571130186464473883,8873990151490369071,827]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_12 : List (List Nat) := [[w258,w3,w2,w378,w31],[w258,w3,w4,w2,w379],[w258,w380,w3,w4,w2],[w258,w381,w3,w2,w31],[w205,w3,w228,w2,w229],[w240,w3,w228,w2,w229],[w382,w3,w32,w31,w219],[w3,w228,w34,w32,w219],[w24,w228,w2,w30,w219],[w3,w383,w32,w31,w219],[w205,w3,w2,w32,w229],[w3,w24,w2,w384,w219],[w205,w24,w2,w30,w219],[w204,w3,w24,w2,w241],[w243,w204,w24,w2,w229],[w3,w24,w385,w32,w219],[w207,w204,w3,w24,w2],[w3,w2,w22,w386,w219],[w387,w163,w2,w31,w219],[w250,w387,w3,w2,w31],[w230,w3,w2,w22,w219],[w250,w243,w204,w2,w31],[w243,w204,w2,w32,w229],[w163,w204,w2,w211,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_12 : LevelN true s14_T 4 s14_d_4_12 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 21 [17725540445391745663,4552211645022466139,71321966253870907]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_13 : List (List Nat) := [[w163,w204,w2,w32,w229],[w204,w3,w2,w22,w211],[w204,w2,w32,w227,w219],[w204,w2,w32,w229,w227],[w300,w204,w2,w32,w229],[w204,w3,w32,w229,w331],[w207,w204,w3,w2,w32],[w388,w204,w24,w2,w219],[w389,w204,w24,w2,w229],[w261,w204,w24,w2,w229],[w300,w204,w390,w2,w229],[w204,w24,w2,w391,w229],[w392,w3,w393,w32,w219],[w392,w3,w22,w32,w219],[w3,w2,w22,w394,w219],[w395,w3,w2,w22,w219],[w3,w396,w2,w320,w219],[w3,w2,w397,w320,w219],[w3,w2,w211,w320,w31],[w398,w3,w2,w32,w219],[w399,w3,w217,w219],[w400,w3,w217,w264,w219],[w3,w217,w107,w264,w219],[w401,w3,w217,w264,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_13 : LevelN true s14_T 4 s14_d_4_13 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 48 [14755691463260372947,2297944340988626684,18100819009991665910,9866238344457867186,16107738792830430187,16107638608468345520,3408]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_14 : List (List Nat) := [[w163,w3,w217,w264,w219],[w235,w2,w30,w219],[w3,w235,w2,w229,w331],[w3,w2,w22,w320,w219],[w3,w2,w22,w213,w219],[w3,w2,w402,w213,w219],[w236,w3,w2,w22,w211],[w236,w3,w32,w229,w331],[w236,w207,w3,w2,w32],[w403,w24,w404,w2,w219],[w3,w404,w2,w265,w219],[w376,w3,w2,w324,w219],[w376,w3,w332,w405,w219],[w3,w405,w406,w31,w219],[w243,w405,w32,w31,w219],[w3,w407,w405,w32,w219],[w3,w405,w22,w32,w219],[w3,w405,w32,w229,w219],[w3,w2,w407,w408,w219],[w243,w2,w408,w31,w219],[w409,w3,w408,w31,w219],[w3,w2,w347,w408,w219],[w3,w2,w408,w229,w219],[w376,w3,w405,w22,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_14 : LevelN true s14_T 4 s14_d_4_14 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 30 [4033118048596512440,12897188378841053341,12892674403110080435,3876815]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_15 : List (List Nat) := [[w376,w3,w405,w347,w219],[w266,w361,w3,w2,w219],[w238,w266,w3,w410,w219],[w238,w266,w3,w2,w411],[w238,w266,w412,w3,w2],[w243,w237,w2,w31,w219],[w409,w3,w32,w31,w219],[w413,w3,w24,w2,w219],[w3,w332,w2,w408,w219],[w409,w3,w332,w2,w219],[w409,w3,w2,w229,w219],[w3,w414,w237,w2,w219],[w413,w3,w237,w2,w219],[w413,w3,w2,w219],[w415,w3,w237,w2,w219],[w280,w237,w2,w31,w219],[w3,w237,w416,w2,w219],[w300,w237,w2,w229,w219],[w417,w3,w237,w2,w219],[w3,w2,w22,w408,w219],[w333,w3,w2,w22,w219],[w333,w3,w2,w229,w219],[w238,w243,w2,w22,w219],[w4,w2,w418,w419,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_15 : LevelN true s14_T 4 s14_d_4_15 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 33 [14414322264940659634,2867863171516640298,6727388816957267116,34611454515]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_16 : List (List Nat) := [[w238,w280,w332,w2,w219],[w238,w420,w2,w31,w219],[w238,w280,w2,w22,w219],[w238,w2,w421,w31,w219],[w300,w238,w2,w22,w219],[w422,w3,w31,w331,w219],[w20,w279,w2,w31,w219],[w162,w243,w32,w31,w219],[w243,w45,w2,w22,w219],[w162,w3,w22,w32,w219],[w162,w3,w32,w229,w219],[w3,w32,w423,w31,w219],[w3,w210,w2,w32,w229],[w424,w45,w2,w31,w219],[w425,w3,w2,w31,w219],[w162,w239,w3,w2,w229],[w3,w24,w2,w426,w219],[w3,w427,w268,w32,w219],[w243,w268,w32,w31,w219],[w163,w268,w32,w31,w219],[w3,w268,w22,w32,w219],[w3,w268,w32,w229,w219],[w3,w24,w2,w269,w229],[w24,w2,w268,w227,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_16 : LevelN true s14_T 4 s14_d_4_16 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 20 [15050814226175823532,17599850888163688378,10964601188629773]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_17 : List (List Nat) := [[w205,w3,w24,w2,w241],[w3,w427,w335,w2,w342],[w3,w32,w428,w31,w219],[w76,w3,w24,w428,w219],[w429,w3,w24,w335,w219],[w430,w3,w24,w335,w2],[w24,w335,w2,w30,w219],[w431,w3,w24,w2,w219],[w3,w2,w32,w241,w219],[w240,w2,w32,w227,w219],[w207,w240,w3,w2,w219],[w3,w2,w432,w219,w342],[w240,w2,w30,w219,w342],[w433,w240,w3,w2,w219],[w3,w24,w2,w434,w219],[w435,w3,w24,w2,w219],[w270,w24,w2,w31,w219],[w243,w24,w2,w263,w31],[w436,w3,w2,w31,w219],[w3,w24,w2,w242,w219],[w437,w3,w24,w32,w219],[w3,w24,w34,w32,w263],[w3,w24,w438,w32,w219],[w337,w246,w32,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_17 : LevelN true s14_T 4 s14_d_4_17 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 30 [14027723874952601547,17722324181689846778,12861192553379590223,4206305697029]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_18 : List (List Nat) := [[w439,w246,w2,w32,w219],[w246,w2,w22,w32,w219],[w246,w2,w211,w32,w31],[w327,w2,w22,w32,w219],[w440,w3,w32,w31,w219],[w366,w3,w22,w32,w219],[w366,w3,w211,w32,w31],[w3,w2,w22,w211,w342],[w239,w3,w2,w22,w211],[w207,w239,w3,w2,w32],[w207,w239,w3,w2],[w24,w2,w211,w216,w219],[w441,w3,w24,w2,w211],[w3,w24,w2,w245,w219],[w339,w3,w2,w22,w219],[w250,w339,w3,w2,w31],[w270,w2,w32,w31,w219],[w243,w2,w22,w107,w219],[w243,w2,w32,w263,w31],[w243,w274,w32,w31,w219],[w442,w3,w2,w31,w219],[w3,w2,w32,w242,w219],[w207,w243,w3,w2,w219],[w3,w211,w107,w31,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_18 : LevelN true s14_T 4 s14_d_4_18 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 24 [9167969192064220989,17969094169824981942,12821782232308402445,4098871850826527]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_19 : List (List Nat) := [[w3,w32,w263,w31,w272],[w443,w3,w2,w31,w219],[w3,w2,w32,w263,w229],[w3,w32,w263,w423,w31],[w3,w2,w22,w32,w263],[w3,w2,w32,w444,w263],[w445,w3,w2,w22,w32],[w446,w3,w2,w32,w219],[w3,w268,w32,w273,w219],[w314,w163,w268,w31,w219],[w163,w2,w271,w31,w219],[w3,w32,w271,w31,w272],[w3,w2,w22,w271,w219],[w314,w163,w2,w22,w219],[w314,w270,w2,w31,w219],[w314,w163,w2,w273,w219],[w314,w163,w31,w219,w272],[w314,w163,w2,w229,w219],[w3,w2,w32,w334,w219],[w314,w2,w32,w227,w219],[w207,w314,w3,w2,w219],[w3,w244,w2,w32,w229],[w3,w447,w32,w31,w219],[w163,w274,w32,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_19 : LevelN true s14_T 4 s14_d_4_19 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 26 [17306207136056000507,1869028621609327885,1008733546356994463,94571185458901112,30712]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_20 : List (List Nat) := [[w163,w3,w211,w31,w272],[w424,w163,w2,w31,w219],[w448,w274,w3,w32,w219],[w274,w3,w22,w32,w219],[w274,w3,w211,w32,w31],[w3,w232,w211,w32,w272],[w215,w3,w211,w32,w31],[w3,w22,w211,w32,w272],[w3,w22,w211,w449,w219],[w2,w211,w32,w216,w219],[w207,w3,w2,w211,w219],[w441,w3,w2,w211,w32],[w362,w3,w2,w22,w211],[w276,w2,w211,w32,w31],[w277,w3,w2,w32,w31],[w3,w2,w22,w211,w367],[w337,w276,w32,w31,w219],[w450,w276,w2,w32,w219],[w276,w2,w22,w32,w219],[w451,w2,w22,w32,w219],[w250,w362,w3,w2,w22],[w362,w277,w3,w2,w31],[w250,w341,w3,w2,w31],[w250,w362,w3,w2,w278]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_20 : LevelN true s14_T 4 s14_d_4_20 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 27 [2157627922523850623,11477720486414679891,18167331728143773570,18209530200595373907,921923521]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_21 : List (List Nat) := [[w207,w362,w3,w2,w219],[w3,w32,w227,w331,w219],[w261,w3,w32,w229,w219],[w3,w2,w245,w32,w219],[w3,w2,w262,w229,w219],[w452,w3,w32,w229,w219],[w207,w3,w32,w331,w219],[w3,w24,w2,w453,w219],[w246,w24,w2,w30,w219],[w246,w24,w2,w454,w229],[w337,w246,w24,w2,w229],[w246,w24,w2,w453,w219],[w24,w2,w453,w219],[w3,w24,w2,w455,w219],[w456,w2,w30,w219,w342],[w24,w2,w455,w30,w219],[w24,w2,w455,w219],[w457,w433,w24,w2,w219],[w458,w433,w24,w2,w219],[w441,w433,w3,w2,w219],[w459,w24,w2,w30,w219],[w24,w460,w2,w30,w219],[w24,w2,w30,w461,w219],[w462,w2,w30,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_21 : LevelN true s14_T 4 s14_d_4_21 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 38 [9385227822227832779,15399793977861178175,13983214211153900499,2717964022868479482,59277049084]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_22 : List (List Nat) := [[w415,w3,w463,w2,w219],[w464,w465,w24,w2,w219],[w415,w3,w466,w2,w219],[w415,w467,w24,w2,w219],[w415,w468,w24,w2,w219],[w279,w24,w2,w31,w219],[w280,w469,w2,w31,w219],[w3,w469,w416,w2,w219],[w3,w372,w416,w2,w219],[w280,w24,w2,w470,w219],[w306,w3,w372,w2,w219],[w3,w372,w2,w229,w219],[w280,w3,w217,w31,w219],[w471,w4,w2,w31,w219],[w279,w472,w2,w31,w219],[w473,w279,w2,w31,w219],[w279,w4,w2,w474,w219],[w475,w279,w4,w2,w219],[w279,w2,w21,w31,w219],[w94,w279,w2,w31,w219],[w319,w476,w2,w22,w219],[w280,w477,w2,w301,w31],[w279,w477,w2,w31,w219],[w280,w4,w405,w478,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_22 : LevelN true s14_T 4 s14_d_4_22 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 8 [10950924220007762860]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_23 : List (List Nat) := [[w279,w4,w405,w31,w219],[w280,w479,w2,w478,w219],[w279,w4,w2,w478,w219],[w280,w4,w2,w480,w301],[w279,w4,w2,w480,w219],[w279,w4,w2,w301,w31],[w279,w479,w2,w31,w219],[w279,w481,w2,w31,w219],[w304,w279,w2,w31,w219],[w279,w4,w2,w419,w219],[w306,w279,w4,w2,w219],[w482,w304,w2,w419,w219],[w482,w420,w2,w31,w219],[w482,w280,w2,w22,w219],[w482,w483,w2,w31,w219],[w376,w306,w3,w217,w219],[w376,w484,w3,w2,w219],[w306,w280,w3,w217,w219],[w485,w3,w391,w31,w219],[w3,w2,w391,w397,w219],[w486,w4,w2,w31,w219],[w487,w3,w31,w331,w219],[w488,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_23 : LevelN true s14_T 4 s14_d_4_23 := levelStep_fast (nl := 83) (nx := s14_x_3) (decHints s14_P 4 [4135811697998207]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_4 : List (List Nat) := ((((s14_d_4_0 ++ (s14_d_4_1 ++ s14_d_4_2)) ++ (s14_d_4_3 ++ (s14_d_4_4 ++ s14_d_4_5))) ++ ((s14_d_4_6 ++ (s14_d_4_7 ++ s14_d_4_8)) ++ (s14_d_4_9 ++ (s14_d_4_10 ++ s14_d_4_11)))) ++ (((s14_d_4_12 ++ (s14_d_4_13 ++ s14_d_4_14)) ++ (s14_d_4_15 ++ (s14_d_4_16 ++ s14_d_4_17))) ++ ((s14_d_4_18 ++ (s14_d_4_19 ++ s14_d_4_20)) ++ (s14_d_4_21 ++ (s14_d_4_22 ++ s14_d_4_23)))))
set_option maxRecDepth 16384 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_4_0 (LevelN_append s14_l_4_1 s14_l_4_2)) (LevelN_append s14_l_4_3 (LevelN_append s14_l_4_4 s14_l_4_5))) (LevelN_append (LevelN_append s14_l_4_6 (LevelN_append s14_l_4_7 s14_l_4_8)) (LevelN_append s14_l_4_9 (LevelN_append s14_l_4_10 s14_l_4_11)))) (LevelN_append (LevelN_append (LevelN_append s14_l_4_12 (LevelN_append s14_l_4_13 s14_l_4_14)) (LevelN_append s14_l_4_15 (LevelN_append s14_l_4_16 s14_l_4_17))) (LevelN_append (LevelN_append s14_l_4_18 (LevelN_append s14_l_4_19 s14_l_4_20)) (LevelN_append s14_l_4_21 (LevelN_append s14_l_4_22 s14_l_4_23)))))
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 575 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w201,w204,w4,w2,w489],[w490,w3,w4,w248,w31,w219],[w490,w491,w3,w2,w31,w219],[w304,w490,w3,w2,w31,w219],[w306,w490,w3,w4,w2,w219],[w492,w282,w3,w4,w31,w219],[w282,w3,w4,w31,w219,w493],[w494,w282,w3,w4,w31,w219],[w282,w495,w3,w4,w31,w219],[w305,w3,w4,w248,w31,w219],[w496,w204,w4,w2,w31],[w497,w14,w3,w288,w31,w219],[w3,w4,w2,w264,w218,w219],[w3,w4,w2,w218,w219],[w14,w3,w289,w2,w264,w219],[w498,w3,w2,w499,w31,w219],[w204,w4,w2,w312,w15,w31],[w3,w4,w2,w312,w301,w31],[w11,w20,w204,w15,w31,w219],[w322,w11,w3,w15,w31,w219],[w11,w292,w4,w31,w219],[w292,w293,w3,w2,w31,w219],[w292,w4,w2,w248,w31,w219],[w319,w292,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 69 [17959448979515931596,3122192943456368960,14711449183091362335,10860913715926740769,17850984055439494649,13195330317158054082,1305532797629280963,1580151729]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w293,w204,w2,w15,w31,w219],[w292,w204,w500,w2,w31,w219],[w292,w293,w204,w2,w31,w219],[w292,w204,w2,w21,w31,w219],[w20,w292,w204,w2,w31,w219],[w292,w204,w24,w2,w31,w219],[w94,w292,w204,w2,w31,w219],[w292,w204,w4,w2,w229,w31],[w292,w293,w2,w15,w31,w219],[w292,w4,w2,w301,w31,w219],[w501,w204,w4,w2,w31,w219],[w329,w204,w24,w2,w15,w219],[w329,w204,w4,w2,w15,w229],[w24,w228,w2,w15,w31,w219],[w205,w24,w2,w15,w31,w219],[w204,w24,w2,w27,w219],[w204,w24,w2,w15,w229,w219],[w204,w24,w2,w15,w229],[w204,w502,w4,w2,w31,w219],[w221,w204,w4,w2,w31,w219],[w204,w24,w4,w2,w15,w229],[w221,w204,w4,w2,w229,w31],[w3,w2,w15,w503,w31,w219],[w300,w4,w2,w15,w264,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 73 [6871142663372886515,280053608650862836,17704506926861324891,1955225303942650819,6900635302886567963,1274854808788795924,3521554282299249649,13560584579474075916,8951]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w20,w3,w2,w15,w264,w219],[w3,w289,w2,w15,w264,w219],[w20,w3,w2,w15,w307,w219],[w24,w335,w2,w15,w31,w219],[w240,w2,w15,w31,w219,w342],[w240,w24,w2,w15,w229,w219],[w297,w3,w24,w2,w31,w219],[w3,w24,w504,w2,w31,w219],[w33,w3,w2,w31,w219,w342],[w33,w3,w24,w2,w229,w219],[w246,w24,w2,w15,w31,w219],[w3,w24,w2,w298,w31,w219],[w3,w24,w2,w15,w229,w342],[w239,w3,w24,w2,w15,w229],[w3,w24,w2,w299,w31,w219],[w3,w24,w2,w505,w301,w219],[w3,w24,w2,w301,w229,w219],[w3,w24,w2,w301,w229],[w300,w24,w2,w15,w229,w219],[w221,w3,w24,w2,w229,w219],[w221,w3,w24,w2,w219],[w506,w3,w4,w2,w301,w31],[w319,w476,w4,w2,w31,w219],[w376,w476,w4,w2,w301,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 109 [3080518411064651677,12962470355632648744,12745901675810004899,4571423758618074915,3845814551390076209,11795927763899251775,17443023690511050226,15755314869109371509,954510851121840175,16425096237066366928,8030468352773271313,34301]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w482,w280,w4,w2,w31,w219],[w376,w280,w4,w2,w301,w31],[w306,w3,w4,w2,w15,w219],[w304,w280,w2,w15,w31,w219],[w305,w280,w4,w2,w31,w219],[w306,w280,w4,w2,w15,w219],[w280,w4,w2,w301,w31,w219],[w376,w3,w4,w301,w248,w31],[w300,w4,w2,w301,w31,w219],[w507,w3,w4,w2,w505,w301],[w508,w3,w4,w2,w301,w229],[w300,w4,w2,w301,w229,w31],[w3,w24,w4,w2,w301,w229],[w300,w4,w2,w15,w307,w219],[w3,w302,w2,w15,w307,w219],[w221,w3,w4,w2,w307,w219],[w376,w3,w4,w2,w480,w219],[w300,w509,w2,w15,w31,w219],[w300,w510,w2,w15,w31,w219],[w300,w4,w2,w511,w31,w219],[w221,w3,w512,w2,w31,w219],[w221,w3,w513,w2,w31,w219],[w221,w3,w24,w4,w2,w219],[w319,w3,w24,w2,w193,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 32 [16083191904723486815,15165295914641197313,11381712932480498681,17316186312408763259,112278515]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_4 : List (List Nat) := [[w204,w4,w2,w193,w31,w223],[w3,w24,w2,w193,w219,w223],[w222,w3,w4,w2,w31,w223],[w311,w3,w24,w2,w193,w219],[w204,w4,w2,w193,w312,w31],[w3,w24,w2,w193,w312,w219],[w222,w3,w4,w2,w312,w31],[w11,w204,w24,w2,w193,w219],[w11,w204,w4,w2,w224,w31],[w11,w204,w4,w2,w193,w229],[w11,w238,w24,w2,w193,w219],[w3,w24,w313,w2,w193,w219],[w314,w3,w24,w2,w193,w219],[w11,w24,w45,w2,w193,w219],[w11,w240,w24,w2,w193,w219],[w11,w3,w24,w193,w32,w219],[w11,w3,w193,w32,w219],[w11,w3,w24,w2,w224,w219],[w11,w222,w3,w24,w2,w219],[w11,w3,w4,w193,w331,w219],[w204,w3,w24,w2,w193,w219],[w204,w24,w2,w193,w219],[w236,w3,w24,w2,w193,w219],[w238,w24,w2,w193,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_4 : LevelN true s14_T 5 s14_d_5_4 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 133 [17969098918007816953,1985646650256328869,6625427364298092879,17595284808477768328,3390301428210118691,18185277250548544757,18257466857491243065,9211283973084283399,193681105669087105,7130007540768671774,17473803776274333279,3126893624231419748,7714489150239799808,1953273013397205280,10311936218431707921,1226943658879622030,982385799424]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_5 : List (List Nat) := [[w222,w3,w24,w2,w219],[w280,w4,w2,w312,w31,w219],[w3,w4,w2,w312,w248,w31],[w11,w20,w3,w248,w31,w219],[w3,w4,w312,w248,w31,w219],[w11,w238,w4,w248,w31,w219],[w11,w3,w24,w248,w31,w219],[w11,w3,w24,w2,w316,w219],[w3,w4,w2,w317,w31],[w319,w20,w3,w2,w31,w223],[w319,w3,w24,w2,w31,w223],[w322,w319,w3,w2,w31,w219],[w319,w20,w3,w2,w312,w31],[w322,w319,w3,w2,w312,w31],[w319,w3,w24,w2,w312,w31],[w319,w496,w4,w2,w31,w219],[w319,w11,w3,w32,w31,w219],[w280,w4,w2,w248,w31,w219],[w319,w20,w280,w2,w31,w219],[w319,w280,w24,w2,w31,w219],[w319,w20,w3,w248,w31,w219],[w319,w3,w24,w248,w31,w219],[w319,w3,w24,w2,w316,w219],[w319,w135,w3,w24,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_5 : LevelN true s14_T 5 s14_d_5_5 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 47 [4266026069190674602,17852144680795616063,9186015000292981559,809297666609268723,12803909632148583995,1893613297525687]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_6 : List (List Nat) := [[w319,w491,w3,w2,w31,w219],[w3,w24,w514,w2,w31,w219],[w387,w3,w24,w2,w31,w219],[w319,w3,w24,w2,w229,w219],[w319,w4,w2,w31,w227,w219],[w319,w3,w4,w31,w331,w219],[w282,w3,w4,w31,w219,w223],[w11,w20,w204,w2,w31,w223],[w11,w204,w24,w2,w31,w223],[w11,w204,w4,w2,w225,w31],[w11,w3,w32,w31,w219,w223],[w11,w3,w24,w2,w225,w219],[w3,w4,w2,w288,w312,w31],[w11,w20,w3,w288,w31,w219],[w11,w497,w3,w288,w31,w219],[w11,w3,w24,w288,w31,w219],[w11,w3,w24,w2,w321,w219],[w11,w20,w3,w2,w321,w219],[w11,w3,w515,w2,w321,w219],[w3,w4,w2,w312,w317,w31],[w311,w20,w3,w2,w312,w31],[w311,w322,w3,w2,w312,w31],[w311,w3,w24,w2,w312,w31],[w11,w3,w310,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_6 : LevelN true s14_T 5 s14_d_5_6 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 61 [4895892454923543482,6614776243646823620,8046578621201692287,17761960170279095042,2263960081763905537,12799121902342701227,5184381458592004087,50102282238193660]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_7 : List (List Nat) := [[w311,w11,w3,w32,w31,w219],[w282,w3,w4,w312,w31,w219],[w322,w11,w12,w3,w31,w219],[w496,w4,w2,w312,w31,w219],[w322,w11,w238,w2,w31,w219],[w322,w11,w204,w2,w31,w219],[w11,w20,w204,w2,w312,w31],[w322,w11,w204,w2,w312,w31],[w11,w204,w24,w2,w312,w31],[w516,w11,w204,w4,w2,w31],[w11,w3,w2,w517,w31,w219],[w11,w3,w312,w32,w31,w219],[w11,w3,w2,w226,w31,w219],[w322,w518,w3,w2,w31,w219],[w491,w3,w2,w312,w31,w219],[w3,w323,w4,w2,w312,w31],[w135,w204,w4,w2,w312,w31],[w135,w3,w24,w2,w312,w219],[w20,w204,w3,w2,w312,w31],[w322,w204,w3,w2,w312,w31],[w204,w3,w24,w2,w312,w31],[w3,w4,w2,w312,w418,w31],[w236,w20,w3,w2,w312,w31],[w236,w322,w3,w2,w312,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_7 : LevelN true s14_T 5 s14_d_5_7 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 54 [1510599298780962587,5989212674018989747,17906070160960926507,5730818107739846226,12732717073872944134,17461564225106170867,17559732529563660225,23489]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_8 : List (List Nat) := [[w236,w3,w24,w2,w312,w31],[w519,w3,w2,w312,w31,w219],[w3,w2,w312,w520,w31,w219],[w521,w3,w2,w312,w31,w219],[w3,w2,w312,w517,w31,w219],[w322,w3,w2,w405,w31,w219],[w482,w322,w3,w2,w31,w219],[w322,w3,w2,w312,w31,w272],[w322,w376,w3,w2,w312,w31],[w3,w24,w2,w226,w31,w219],[w3,w2,w312,w226,w31,w219],[w3,w2,w226,w31,w219],[w522,w3,w24,w2,w31,w219],[w3,w24,w2,w312,w31,w342],[w239,w3,w24,w2,w312,w31],[w3,w24,w2,w224,w312,w219],[w3,w24,w2,w312,w229,w219],[w376,w3,w4,w312,w405,w31],[w476,w4,w2,w312,w31,w219],[w3,w477,w2,w312,w31,w219],[w3,w4,w2,w312,w480,w219],[w325,w3,w4,w2,w312,w31],[w376,w476,w4,w2,w312,w31],[w376,w280,w4,w2,w312,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_8 : LevelN true s14_T 5 s14_d_5_8 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 70 [3593647867997387135,4262915689899853771,13560865633572956939,5511512169540893472,14082611943432925663,4286366070008050151,12844793506493352575,10174158553803656064,9563578507333007947,3432535481334602]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_9 : List (List Nat) := [[w4,w2,w312,w31,w227,w219],[w523,w3,w2,w312,w31,w219],[w3,w4,w524,w312,w31,w219],[w300,w4,w2,w312,w31,w219],[w3,w4,w312,w31,w331,w219],[w11,w3,w323,w24,w2,w219],[w11,w135,w204,w24,w2,w219],[w11,w135,w204,w4,w2,w229],[w135,w3,w24,w313,w2,w219],[w314,w135,w3,w24,w2,w219],[w11,w240,w135,w24,w2,w219],[w11,w135,w3,w24,w32,w219],[w11,w135,w3,w32,w219],[w11,w135,w3,w4,w331,w219],[w11,w329,w3,w24,w2,w219],[w11,w491,w204,w2,w31,w219],[w11,w20,w238,w204,w2,w31],[w11,w204,w3,w32,w31,w219],[w11,w204,w3,w24,w2,w229],[w204,w3,w4,w2,w31,w206],[w344,w204,w3,w4,w2,w31],[w11,w20,w204,w248,w31,w219],[w11,w204,w24,w248,w31,w219],[w11,w204,w4,w248,w229,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_9 : LevelN true s14_T 5 s14_d_5_9 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 84 [43799535507191794,13976570132164853612,17559598672652468843,1006708383848395403,14448357923920969941,18426268830655187144,16211643771471380347,13763898540184284146,2160742363777855930,6575782980790279092,5081404142000]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_10 : List (List Nat) := [[w507,w11,w204,w4,w248,w31],[w11,w329,w204,w24,w2,w219],[w11,w329,w204,w4,w2,w229],[w11,w24,w228,w2,w31,w219],[w11,w205,w24,w2,w31,w219],[w11,w204,w24,w32,w31,w219],[w11,w204,w32,w31,w219],[w11,w204,w24,w2,w229,w219],[w11,w204,w24,w2,w229],[w204,w4,w2,w31,w206,w219],[w11,w204,w4,w31,w331,w219],[w11,w204,w4,w2,w31,w206],[w204,w4,w2,w229,w31,w206],[w204,w4,w2,w31,w206],[w234,w204,w4,w2,w229,w31],[w11,w204,w24,w4,w2,w229],[w11,w204,w4,w229,w31,w331],[w11,w344,w204,w4,w2,w31],[w11,w3,w24,w2,w264,w219],[w11,w20,w3,w2,w264,w219],[w11,w3,w289,w2,w264,w219],[w11,w3,w235,w2,w31,w219],[w236,w11,w3,w32,w31,w219],[w236,w11,w3,w24,w2,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_10 : LevelN true s14_T 5 s14_d_5_10 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 159 [12805316054354762523,241840305270595381,7634545930606204912,3472328681713040767,1023002230173839795,1009287154758318207,16076662157583562143,11095953706583979601,13600589619915660059,11519076800983539249,5329780884867340026,11092850350781111067,5406086406753688347,14757113758475833823,3918673505797598204,2157483641349273292,16122620613061794582,10949351295825190281,2241389603151936732,1974536739534932219,28976654782627711]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_11 : List (List Nat) := [[w236,w3,w4,w2,w31,w206],[w11,w496,w491,w2,w31,w219],[w496,w4,w2,w405,w31,w219],[w20,w238,w496,w2,w31,w219],[w519,w11,w238,w2,w31,w219],[w11,w24,w237,w2,w31,w219],[w11,w237,w2,w31,w219],[w11,w238,w24,w32,w31,w219],[w11,w238,w32,w31,w219],[w11,w238,w24,w2,w229,w219],[w238,w4,w2,w31,w206,w219],[w234,w238,w4,w2,w31,w219],[w11,w238,w4,w31,w331,w219],[w314,w3,w313,w2,w31,w219],[w11,w240,w313,w2,w31,w219],[w11,w3,w313,w32,w31,w219],[w240,w3,w313,w2,w31,w219],[w239,w3,w313,w2,w31,w219],[w3,w24,w525,w2,w31,w219],[w3,w24,w313,w2,w229,w219],[w11,w3,w24,w268,w31,w219],[w314,w11,w45,w2,w31,w219],[w314,w11,w3,w32,w31,w219],[w314,w243,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_11 : LevelN true s14_T 5 s14_d_5_11 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 106 [10352665254495883212,8003827897774311362,2530353490040779568,5418881119966891948,18094614149969760075,5406586684545434800,8006007741362780015,12943129152705053879,4255286594689455344,795878139744007071,13678473990999986058,6879263765385299395,16638480688795837]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_12 : List (List Nat) := [[w314,w3,w24,w268,w31,w219],[w3,w24,w2,w271,w31,w219],[w314,w3,w2,w31,w219,w342],[w314,w3,w24,w2,w229,w219],[w11,w45,w32,w31,w219],[w11,w239,w45,w2,w31,w219],[w11,w24,w210,w2,w31,w219],[w11,w24,w45,w2,w229,w219],[w11,w240,w3,w32,w31,w219],[w11,w240,w24,w268,w31,w219],[w11,w24,w335,w2,w31,w219],[w11,w240,w32,w31,w219],[w11,w240,w2,w31,w219,w342],[w11,w240,w24,w2,w229,w219],[w11,w243,w24,w32,w31,w219],[w11,w163,w24,w32,w31,w219],[w11,w3,w32,w31,w219,w342],[w11,w239,w3,w32,w31,w219],[w11,w3,w24,w32,w229,w219],[w11,w3,w91,w32,w31,w219],[w11,w243,w3,w32,w31,w219],[w11,w243,w32,w31,w219],[w11,w163,w32,w31,w219],[w11,w3,w211,w32,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_12 : LevelN true s14_T 5 s14_d_5_12 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 203 [2159400944367336507,17906557431850661895,231944158515497745,18138299296286514160,12930946736494459675,7205371984589893429,36223126476891967,16076376369671553579,797712181590230897,13840128144317728779,8205514529881132545,17546529163858939383,18239480763030942118,5708380705058934642,3509201499034546652,2157651446958112127,3137319676841181175,642778943293617295,486256878263852987,13525313393394647218,15168651014222642907,2157471533171958526,15384823302908002104,13717889405550398206,9358404163585687259,18138671772135333367,18076247959260669981,28200363293]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_13 : List (List Nat) := [[w11,w3,w32,w31,w219,w367],[w250,w11,w3,w32,w31,w219],[w362,w11,w3,w32,w31,w219],[w11,w3,w32,w229,w219],[w337,w3,w24,w2,w31,w219],[w3,w24,w2,w336,w31,w219],[w11,w246,w24,w2,w31,w219],[w11,w3,w24,w2,w229,w342],[w11,w239,w3,w24,w2,w229],[w11,w3,w24,w2,w206,w219],[w3,w24,w2,w229,w206,w219],[w3,w24,w2,w206,w219],[w234,w3,w24,w2,w229,w219],[w11,w24,w2,w229,w227,w219],[w11,w24,w2,w227,w219],[w300,w11,w24,w2,w229,w219],[w11,w3,w24,w229,w331,w219],[w3,w24,w4,w2,w206,w219],[w11,w4,w31,w227,w331,w219],[w300,w11,w4,w31,w331,w219],[w11,w452,w4,w31,w331,w219],[w11,w526,w4,w31,w331,w219],[w527,w344,w3,w2,w31,w219],[w528,w344,w3,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_13 : LevelN true s14_T 5 s14_d_5_13 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 168 [13527548701013951731,1004522748006042370,12913880477798888297,9224167201476976123,16071409728481073912,10961181703361851793,13011426371569836027,8572161647907424255,831477463958065375,8973719068347223869,10166030209970344,9724062710469817231,5257740853006900728,16130750489033826088,2157833840040214401,16106263766717722548,11505477728694091633,18059443928364283827,9336489067182332189,10732266654864151007,11508935924804364655,146281963296717503,16069609889923727394,17346170944214185105,761635294005026795,3538086872678686]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_14 : List (List Nat) := [[w12,w3,w289,w2,w264,w219],[w329,w204,w4,w2,w195,w219],[w257,w194,w3,w4,w2,w219],[w376,w3,w4,w529,w31,w219],[w3,w2,w346,w530,w31,w219],[w531,w3,w2,w346,w31,w219],[w376,w3,w4,w346,w31,w219],[w532,w3,w4,w416,w2,w219],[w376,w306,w3,w4,w2,w219],[w533,w3,w4,w59,w31,w219],[w3,w4,w2,w348,w31,w534],[w3,w4,w59,w355,w31,w219],[w3,w323,w24,w2,w59,w219],[w3,w323,w4,w2,w348,w31],[w135,w204,w24,w2,w59,w219],[w135,w204,w4,w2,w348,w31],[w135,w3,w59,w32,w219],[w135,w3,w24,w59,w219,w272],[w135,w3,w24,w2,w348,w219],[w535,w135,w3,w24,w2,w219],[w3,w4,w59,w248,w31,w219],[w204,w3,w4,w2,w348,w31],[w204,w3,w4,w2,w59,w229],[w204,w4,w59,w248,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_14 : LevelN true s14_T 5 s14_d_5_14 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 65 [13468329140483363295,13203212408202507715,3095607918334786337,17483500585728555884,2159544215586958444,10354516472434063434,14928007858330585288,15067420834744897014,15103]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_15 : List (List Nat) := [[w204,w4,w2,w31,w349,w219],[w204,w59,w21,w31,w219],[w204,w4,w2,w348,w59,w31],[w350,w204,w4,w2,w59,w31],[w204,w4,w2,w59,w229,w219],[w204,w4,w2,w59,w229],[w3,w4,w288,w59,w31,w219],[w236,w3,w4,w2,w348,w31],[w236,w3,w4,w2,w59,w229],[w238,w4,w2,w59,w229,w219],[w3,w4,w348,w59,w31,w272],[w3,w348,w59,w21,w31,w219],[w3,w4,w2,w348,w31,w536],[w535,w3,w4,w2,w348,w31],[w3,w2,w348,w537,w31,w219],[w538,w3,w2,w348,w31,w219],[w3,w4,w348,w524,w31,w219],[w3,w59,w21,w31,w219,w536],[w350,w3,w59,w21,w31,w219],[w350,w535,w3,w4,w2,w31],[w535,w3,w59,w21,w31,w219],[w535,w3,w4,w355,w31,w219],[w376,w3,w4,w524,w31,w219],[w535,w3,w4,w524,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_15 : LevelN true s14_T 5 s14_d_5_15 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 78 [9003225621440094051,10444324595525263839,2158832244141177103,16076508124423982986,1986353198314665633,12851966134681940763,16080049680552893283,2157420190837373345,146128401234082746,4268192117565808496]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_16 : List (List Nat) := [[w539,w3,w2,w32,w219],[w376,w539,w3,w24,w2,w219],[w135,w3,w2,w32,w219,w534],[w533,w135,w3,w24,w2,w219],[w135,w3,w24,w2,w355,w219],[w135,w3,w323,w2,w32,w219],[w3,w323,w24,w2,w355,w219],[w376,w3,w4,w355,w31,w219],[w535,w3,w323,w24,w2,w219],[w71,w3,w323,w2,w219],[w240,w3,w323,w24,w2,w219],[w3,w323,w24,w540,w2,w219],[w430,w3,w323,w24,w2,w219],[w3,w323,w24,w2,w32,w219],[w3,w323,w2,w32,w219],[w376,w3,w323,w24,w2,w219],[w204,w3,w24,w2,w249,w219],[w204,w3,w4,w2,w229,w249],[w135,w3,w24,w2,w248,w219],[w71,w135,w204,w3,w2,w219],[w135,w3,w24,w228,w2,w219],[w205,w135,w3,w24,w2,w219],[w240,w135,w204,w24,w2,w219],[w135,w204,w3,w2,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_16 : LevelN true s14_T 5 s14_d_5_16 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 145 [16108514846429416120,10126360234602237345,2016235523473604683,7780564285710600384,17301452087797866368,18424256319487675165,266189424355707677,26049629939204783,7791985878467603336,2157269361495870642,487991708201639739,1953982778395324848,2199922516126724123,16184562639859293068,14919892309638308512,13209010384201430713,15900536768956265907,1007875989780674319,17338013804209557434,4227552285]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_17 : List (List Nat) := [[w135,w204,w24,w2,w249,w219],[w4,w2,w248,w31,w249,w219],[w319,w4,w2,w31,w249,w219],[w204,w2,w21,w31,w249,w219],[w20,w204,w2,w31,w249,w219],[w204,w24,w2,w249,w219],[w204,w541,w2,w31,w249,w219],[w542,w204,w2,w31,w249,w219],[w67,w204,w4,w2,w249,w219],[w359,w204,w4,w2,w31,w219],[w204,w4,w2,w229,w249],[w135,w204,w24,w2,w248,w219],[w135,w204,w4,w2,w248,w229],[w360,w204,w4,w2,w31,w219],[w319,w135,w204,w24,w2,w219],[w319,w135,w204,w4,w2,w229],[w135,w204,w4,w2,w529,w219],[w71,w135,w204,w2,w219],[w135,w204,w24,w228,w2,w219],[w135,w24,w228,w2,w219],[w205,w135,w204,w24,w2,w219],[w205,w135,w24,w2,w219],[w135,w204,w24,w2,w32,w219],[w135,w204,w2,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_17 : LevelN true s14_T 5 s14_d_5_17 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 125 [16130519416243073250,1094587877185945265,16082621516620181753,2026041364296105393,3985448448365490959,3528869148502219611,6572362705580858867,1351607010050248499,4247952037529722353,17636623438667227615,12817176321488542749,1034555896851460542,17633217300222929691,16122027834591894320,16082620526269675457,14941590046802771121,16112786494934676923,13970002682253260737,2161060276301602289,13813019177379388348,995239381231317428]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_18 : List (List Nat) := [[w376,w135,w204,w24,w2,w219],[w257,w204,w4,w2,w31,w219],[w376,w135,w204,w4,w2,w229],[w135,w204,w4,w2,w331,w219],[w135,w3,w24,w2,w288,w219],[w135,w3,w235,w2,w219],[w236,w135,w3,w2,w32,w219],[w71,w135,w238,w2,w219],[w135,w24,w237,w2,w219],[w135,w238,w24,w2,w32,w219],[w135,w238,w2,w32,w219],[w376,w135,w238,w24,w2,w219],[w238,w257,w4,w2,w31,w219],[w135,w238,w4,w2,w331,w219],[w135,w45,w2,w32,w219],[w239,w135,w45,w2,w219],[w135,w24,w210,w2,w219],[w376,w135,w24,w45,w2,w219],[w135,w3,w24,w2,w268,w219],[w135,w3,w24,w335,w2,w219],[w240,w135,w3,w2,w32,w219],[w240,w135,w3,w2,w219,w342],[w240,w135,w24,w2,w268,w219],[w314,w240,w135,w24,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_18 : LevelN true s14_T 5 s14_d_5_18 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 159 [7717216061482020559,13600252712835741360,14323924868592029132,17924356322077974013,14614100186392165405,48603134362975477,7353800819501477036,17463741700248480802,18107842707093925149,12749607742137946591,12847958248867415217,193900306284941108,2157769260676361856,17857299792246930285,14449429474000537706,16094557878333943245,16108298286131427025,9641837488347032017,9619454736913794991,2432079033120005618,2158847860329557682,276892481011645]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_19 : List (List Nat) := [[w205,w240,w135,w24,w2,w219],[w240,w135,w24,w335,w2,w219],[w135,w24,w335,w2,w219],[w376,w240,w135,w24,w2,w219],[w251,w3,w24,w2,w32,w219],[w251,w3,w24,w2,w219],[w135,w243,w3,w24,w2,w219],[w135,w3,w2,w32,w219,w342],[w239,w135,w3,w2,w32,w219],[w135,w3,w24,w2,w211,w219],[w362,w135,w3,w24,w2,w219],[w135,w251,w3,w2,w32,w219],[w251,w3,w2,w32,w219],[w135,w243,w3,w2,w32,w219],[w314,w135,w3,w2,w32,w219],[w135,w3,w32,w219,w272],[w135,w3,w2,w211,w32,w219],[w135,w3,w2,w32,w219,w367],[w250,w135,w3,w2,w32,w219],[w362,w135,w3,w2,w32,w219],[w3,w365,w24,w2,w219],[w135,w246,w3,w24,w2,w219],[w135,w246,w24,w2,w219],[w366,w135,w3,w24,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_19 : LevelN true s14_T 5 s14_d_5_19 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 209 [5402294007876088591,14897543282576220383,16094540134342601418,2157787780575341777,12816963614524745821,11249412327691066867,17941529444471722463,2157751644231399949,18424755898680211709,39682650485567005,6565671777054672941,2585593403462373855,14990241174946444975,16275845354807656462,13970161626530053844,18362831405852728827,558115091050884637,8871100584736562168,10114554771372179707,10132569165989535518,13699370524157796236,16098994246857558156,2157379044530584801,18294148931763772862,18311058711897697821,9087691818810277816,17433961428623667679,16086609322846990109,7812769472403915249,17820603958127886472,12958471021543775088,6565718232604718789,811301253332847]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_20 : List (List Nat) := [[w135,w3,w255,w24,w2,w219],[w3,w255,w24,w2,w219],[w135,w274,w3,w24,w2,w219],[w135,w274,w24,w2,w219],[w376,w257,w3,w24,w2,w219],[w135,w257,w3,w24,w2,w219],[w257,w3,w24,w2,w219],[w376,w543,w3,w24,w2,w219],[w135,w280,w3,w24,w2,w219],[w135,w3,w24,w364,w2,w219],[w544,w257,w3,w4,w2,w219],[w545,w257,w3,w2,w31,w219],[w546,w257,w3,w2,w31,w219],[w306,w257,w3,w4,w2,w219],[w257,w3,w24,w4,w2,w219],[w257,w3,w4,w2,w229,w219],[w376,w135,w3,w4,w331,w219],[w135,w3,w4,w2,w391,w219],[w547,w3,w4,w248,w31,w219],[w547,w3,w4,w31,w219],[w300,w4,w2,w248,w31,w219],[w3,w4,w548,w248,w31,w219],[w329,w3,w24,w2,w248,w219],[w491,w3,w2,w248,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_20 : LevelN true s14_T 5 s14_d_5_20 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 84 [57363353661471259,12804219595352935458,2938817900782165494,16107019472503683266,8006836567072744689,2159988252512923871,16099079271925862349,17906063567438133152,9867911379258666998,2157426029037215547,9869422647336475567,12804217189409847439,5218887598515]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_21 : List (List Nat) := [[w3,w4,w405,w248,w31,w219],[w258,w3,w4,w2,w248,w31],[w204,w3,w248,w32,w31,w219],[w204,w3,w24,w2,w375,w219],[w204,w3,w24,w2,w248,w229],[w20,w376,w3,w248,w31,w219],[w3,w24,w248,w32,w31,w219],[w3,w248,w32,w31,w219],[w3,w24,w2,w386,w31,w219],[w549,w3,w24,w2,w31,w219],[w376,w3,w24,w248,w31,w219],[w3,w24,w2,w375,w248,w219],[w3,w24,w2,w248,w229,w219],[w325,w3,w4,w248,w31,w219],[w476,w4,w2,w248,w31,w219],[w376,w3,w248,w21,w31,w219],[w376,w476,w4,w248,w31,w219],[w376,w280,w4,w248,w31,w219],[w376,w94,w3,w248,w31,w219],[w550,w4,w2,w248,w31,w219],[w3,w477,w2,w248,w31,w219],[w3,w4,w2,w480,w248,w219],[w4,w2,w248,w31,w227,w219],[w306,w204,w4,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_21 : LevelN true s14_T 5 s14_d_5_21 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 75 [13969950479142815291,11464787101121191411,17873391897655767828,18383129568781524765,13258647814759108379,2318775125725347969,11795801811476218591,16113882623989490610,8881381156703827202,5777542468639842107,8881372522570298804,91]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_22 : List (List Nat) := [[w20,w280,w204,w2,w31,w219],[w280,w204,w24,w2,w31,w219],[w280,w204,w4,w2,w229,w31],[w204,w3,w24,w2,w316,w219],[w319,w329,w3,w24,w2,w219],[w319,w204,w3,w24,w2,w229],[w551,w204,w3,w4,w2,w31],[w238,w552,w204,w3,w2,w31],[w553,w258,w3,w4,w2,w31],[w204,w4,w2,w391,w31,w219],[w300,w20,w204,w2,w31,w219],[w204,w3,w4,w2,w548,w229],[w329,w204,w3,w2,w22,w219],[w71,w329,w204,w3,w2,w219],[w329,w3,w24,w228,w2,w219],[w205,w329,w3,w24,w2,w219],[w329,w204,w3,w2,w32,w219],[w329,w3,w2,w32,w219],[w376,w329,w3,w24,w2,w219],[w491,w204,w3,w554,w2,w31],[w555,w238,w204,w3,w2,w31],[w258,w556,w204,w3,w2,w31],[w20,w258,w204,w3,w2,w31],[w258,w556,w3,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_22 : LevelN true s14_T 5 s14_d_5_22 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 75 [6574779759135667123,13092497312714960463,14628029899493913009,13462655346836294434,16139523401100670387,17872543918821850097,10126532816699686957,4108091061886517275,22515]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_23 : List (List Nat) := [[w557,w258,w3,w4,w2,w31],[w258,w3,w4,w2,w558,w31],[w559,w258,w3,w4,w2,w31],[w258,w560,w3,w4,w2,w31],[w20,w258,w3,w2,w31],[w71,w204,w3,w2,w229],[w20,w204,w476,w2,w31,w219],[w20,w204,w2,w31,w227,w219],[w205,w3,w228,w2,w31,w219],[w204,w3,w24,w228,w2,w229],[w240,w3,w228,w2,w31,w219],[w3,w228,w2,w32,w31,w219],[w382,w3,w24,w2,w31,w219],[w3,w24,w228,w34,w2,w219],[w3,w24,w228,w2,w229],[w204,w3,w24,w335,w2,w31],[w205,w204,w3,w24,w2,w229],[w3,w24,w2,w383,w31,w219],[w205,w3,w24,w335,w2,w31],[w205,w3,w2,w32,w31,w219],[w205,w3,w24,w34,w2,w219],[w205,w3,w24,w2,w229],[w240,w204,w3,w24,w2,w229],[w330,w3,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_23 : LevelN true s14_T 5 s14_d_5_23 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 147 [3647966212125897266,14060866969644576241,13092210524192190005,5709210763826414001,8133389823122329405,16117521862320919351,207020576015859202,3143720686924460047,18252826703850046175,16153834841992790317,12625196930666066915,3872165351835745977,16085011648178238898,6578337643186139666,13676727466289402591,17703721800800853815,8133282876700184877,18176262279523929769,16382744225640045426,1360137610699288049,565424]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_24 : List (List Nat) := [[w230,w3,w24,w2,w31,w219],[w243,w204,w24,w2,w31,w219],[w204,w3,w24,w34,w32,w219],[w204,w3,w24,w2,w211,w31],[w204,w3,w24,w2,w32,w229],[w330,w3,w2,w32,w31,w219],[w3,w2,w32,w386,w31,w219],[w387,w3,w2,w32,w31,w219],[w230,w3,w2,w32,w31,w219],[w243,w204,w2,w32,w31,w219],[w163,w204,w2,w32,w31,w219],[w204,w3,w2,w211,w32,w31],[w250,w204,w3,w2,w32,w31],[w204,w3,w2,w32,w229,w219],[w204,w3,w2,w32,w229],[w204,w3,w24,w2,w385,w219],[w3,w24,w2,w385,w219],[w204,w24,w2,w30,w219],[w415,w204,w3,w24,w2,w219],[w204,w3,w24,w416,w2,w219],[w376,w204,w3,w24,w2,w229],[w204,w24,w2,w229,w227,w219],[w204,w24,w2,w227,w219],[w300,w204,w24,w2,w229,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_24 : LevelN true s14_T 5 s14_d_5_24 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 181 [3312136800543701632,3665681540499503105,9940341790319424943,833497939335123679,16136447988644706304,3099060245708847634,9273124035929772767,1005214293099355632,16132225882301521882,16140652564682063634,16073960529439173394,17303638343698592258,13897864555847016396,8439178434746265075,289039392784126687,16364729961593749376,13812786464180608497,17378820998853816753,13052240595600351967,17564283855449223999,1953255310338388525,9308366303517278640,16105482117354294811,17301452116009546002,81629605934563885,17514271489407643906,17357554952968527664,2567663995512107565,49]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_25 : List (List Nat) := [[w204,w24,w2,w229,w227],[w300,w204,w3,w24,w2,w229],[w300,w204,w24,w2,w229],[w204,w3,w24,w2,w229,w331],[w388,w204,w4,w2,w31,w219],[w67,w204,w4,w2,w227,w219],[w376,w306,w204,w4,w2,w219],[w261,w204,w4,w2,w31,w219],[w204,w3,w21,w31,w331,w219],[w389,w204,w4,w2,w229,w31],[w261,w204,w4,w2,w229,w31],[w204,w4,w2,w391,w229,w31],[w392,w3,w32,w31,w219],[w3,w2,w394,w32,w31,w219],[w395,w3,w2,w32,w31,w219],[w3,w2,w32,w561,w219],[w562,w3,w24,w2,w219],[w392,w3,w24,w393,w2,w219],[w3,w2,w296,w219],[w306,w3,w4,w2,w288,w219],[w497,w280,w3,w2,w31,w219],[w319,w497,w3,w2,w31,w219],[w3,w2,w288,w563,w31,w219],[w3,w2,w288,w320,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_25 : LevelN true s14_T 5 s14_d_5_25 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 156 [13451998249542114139,1565602162120900917,12839185508259331354,6562121772972323675,11458763988290518875,2512785812890152731,16088462679052005624,3311168469327464738,3313162833453145026,16297950081564489938,284340237452194731,13513820042373029675,52780097321074915,14992219322374558379,15145027894862941972,4524779012374015867,12877932214820320232,3310342783163427710,13368339]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_26 : List (List Nat) := [[w3,w2,w320,w31,w219],[w3,w24,w396,w2,w288,w219],[w564,w4,w2,w288,w31,w219],[w3,w2,w32,w264,w219],[w3,w4,w2,w391,w264,w219],[w3,w2,w217,w264,w219],[w3,w217,w264,w219],[w399,w3,w289,w2,w219],[w3,w235,w34,w2,w219],[w3,w235,w2,w229],[w3,w2,w32,w320,w31,w219],[w3,w2,w213,w32,w31,w219],[w3,w2,w213,w31,w219],[w236,w3,w2,w211,w32,w31],[w236,w3,w2,w32,w229],[w3,w24,w404,w2,w219],[w236,w24,w2,w30,w219],[w236,w3,w24,w2,w229,w331],[w403,w4,w404,w2,w31,w219],[w565,w3,w404,w2,w31,w219],[w566,w3,w4,w404,w2,w219],[w491,w3,w554,w405,w31,w219],[w376,w491,w3,w405,w31,w219],[w376,w491,w567,w3,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_26 : LevelN true s14_T 5 s14_d_5_26 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 247 [18173146127145836540,13818085659641852924,3313724296680123891,9814189095146465299,9525921415265550464,16125700518155098880,16107637437006528145,16971987881379988786,17884602756027003615,16734867042297484077,17200065143372983793,17397274432397806032,18220588083269195798,14753736019896054495,3809990093617220799,15912059501098630174,3313856982624133343,18432163309306248371,16071096039116059437,15122978735610518834,4168592397513569072,16072846369389489651,1963343896671810354,3745863934733365987,17982641375110251231,14998163169661161216,12686582100296250580,16095123447807915708,15018215066746346034,16079495205902552613,2607009917125393202,2855299667278696251,180]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_27 : List (List Nat) := [[w518,w238,w491,w2,w31,w219],[w238,w491,w280,w2,w31,w219],[w3,w2,w324,w219],[w376,w568,w3,w2,w31,w219],[w518,w491,w3,w2,w31,w219],[w491,w280,w3,w2,w31,w219],[w376,w3,w569,w405,w31,w219],[w20,w376,w3,w405,w31,w219],[w570,w3,w2,w405,w31,w219],[w3,w2,w405,w571,w31,w219],[w519,w3,w554,w405,w31,w219],[w519,w376,w3,w405,w31,w219],[w519,w319,w3,w2,w31,w219],[w3,w24,w405,w32,w31,w219],[w3,w405,w32,w31,w219],[w3,w24,w2,w408,w31,w219],[w3,w2,w405,w408,w31,w219],[w3,w2,w408,w31,w219],[w572,w3,w24,w2,w31,w219],[w376,w3,w24,w405,w31,w219],[w3,w24,w2,w407,w405,w219],[w3,w24,w2,w405,w229,w219],[w506,w3,w4,w405,w31,w219],[w280,w4,w2,w405,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_27 : LevelN true s14_T 5 s14_d_5_27 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 104 [17298186470231518163,5120788620457992064,6664407411304095547,4818727028752395960,3310147378349214502,4818582272398310260,16090117018732743560,17346658269927881282,18121565334929191981,16442070252113813372,14397800060269902651,17475142971840177079,3313034002135823405,5377407220]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_28 : List (List Nat) := [[w376,w3,w405,w21,w31,w219],[w376,w476,w4,w405,w31,w219],[w376,w280,w4,w405,w31,w219],[w376,w3,w405,w573,w31,w219],[w376,w94,w3,w405,w31,w219],[w574,w3,w2,w405,w31,w219],[w300,w4,w2,w405,w31,w219],[w3,w4,w405,w31,w331,w219],[w238,w266,w3,w2,w219],[w361,w3,w2,w31,w219],[w20,w238,w280,w2,w31,w219],[w300,w20,w238,w2,w31,w219],[w3,w237,w2,w32,w31,w219],[w409,w3,w24,w2,w31,w219],[w3,w24,w237,w34,w2,w219],[w3,w237,w2,w408,w31,w219],[w409,w3,w237,w2,w31,w219],[w409,w3,w2,w31,w219],[w3,w335,w237,w2,w31,w219],[w205,w3,w237,w2,w31,w219],[w3,w237,w34,w2,w219],[w376,w3,w237,w2,w31,w219],[w3,w237,w2,w229,w219],[w333,w3,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_28 : LevelN true s14_T 5 s14_d_5_28 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 177 [5971556656808326066,16106169257594403617,5497817127765656146,3831994606809996331,5497862900973494092,16103882928410102876,14395688828414374482,8970101719447226314,2950786903168504035,3133387493255566047,12426889267326791968,16121625723457511953,8977131998004848210,4818671681045406482,13244315606802836989,8961173884247078850,5971547876924514172,1929707920543506220,14393521003775377938,14397536178575584759,445279073031667991,1358381827258461681,16137573886780124658,14394457547231591250,704688407]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_29 : List (List Nat) := [[w238,w243,w24,w2,w31,w219],[w238,w3,w24,w34,w32,w219],[w3,w2,w32,w408,w31,w219],[w333,w3,w2,w32,w31,w219],[w333,w3,w2,w31,w219],[w238,w243,w2,w32,w31,w219],[w238,w3,w2,w32,w229,w219],[w415,w238,w3,w24,w2,w219],[w238,w280,w24,w2,w31,w219],[w238,w3,w24,w416,w2,w219],[w300,w238,w24,w2,w229,w219],[w575,w3,w2,w576,w31,w219],[w238,w465,w4,w2,w31,w219],[w238,w577,w4,w2,w31,w219],[w376,w238,w306,w4,w2,w219],[w238,w306,w3,w4,w2,w219],[w280,w4,w2,w418,w31,w219],[w238,w280,w569,w2,w31,w219],[w238,w280,w481,w2,w31,w219],[w304,w238,w280,w2,w31,w219],[w238,w280,w4,w2,w419,w219],[w238,w306,w280,w4,w2,w219],[w238,w306,w4,w2,w219],[w238,w280,w2,w21,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_29 : LevelN true s14_T 5 s14_d_5_29 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 100 [5971557303368176351,9226468448367160823,2355584981124641231,18090538532162369551,17753998426058505147,9011126336466640768,17594983907142886111,5475100552419762911,14052970234544779778,7124451764594945530,4157965106601506226,4063055656079389711,11316969264993915103,6980445479504339167,11316978351582691574,18147765832559401405,51278996735764013]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_30 : List (List Nat) := [[w94,w238,w280,w2,w31,w219],[w300,w578,w4,w2,w31,w219],[w300,w238,w509,w2,w31,w219],[w300,w238,w510,w2,w31,w219],[w238,w4,w2,w391,w31,w219],[w300,w238,w2,w21,w31,w219],[w238,w3,w21,w31,w331,w219],[w71,w3,w2,w227,w219],[w319,w20,w476,w2,w31,w219],[w20,w376,w3,w2,w480,w219],[w482,w20,w280,w2,w31,w219],[w20,w376,w306,w3,w2,w219],[w20,w306,w280,w3,w2,w219],[w300,w579,w3,w2,w31,w219],[w243,w45,w2,w32,w31,w219],[w162,w3,w32,w31,w219],[w3,w210,w2,w32,w31,w219],[w3,w45,w2,w211,w31,w219],[w362,w3,w45,w2,w31,w219],[w3,w45,w2,w32,w229,w219],[w162,w239,w3,w2,w31,w219],[w239,w3,w45,w34,w2,w219],[w239,w3,w45,w2,w229],[w314,w162,w3,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_30 : LevelN true s14_T 5 s14_d_5_30 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 118 [9195166513014137055,3312876664663546677,16729480627029515222,1106909879317990064,16070461997476857283,12714172883370114914,104390963311938416,3147187089287721136,3314578663608082227,9435247598741994279,3310708981784564191,3311127718689693527,13132332630286578551,6281942857950617359,17465205126627298771,2179109876156639245,9740720606776646792,39586696]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_31 : List (List Nat) := [[w580,w3,w24,w2,w31,w219],[w3,w24,w2,w581,w31,w219],[w162,w3,w24,w2,w229,w219],[w3,w24,w2,w423,w31,w219],[w582,w3,w24,w210,w2,w219],[w3,w24,w210,w34,w2,w219],[w3,w24,w210,w2,w229],[w415,w3,w24,w45,w2,w219],[w280,w24,w45,w2,w31,w219],[w3,w24,w583,w2,w31,w219],[w240,w3,w268,w32,w31,w219],[w3,w268,w32,w31,w219],[w3,w2,w268,w31,w219,w342],[w3,w24,w2,w269,w31,w219],[w584,w3,w24,w2,w31,w219],[w3,w24,w2,w268,w229,w219],[w205,w240,w3,w24,w2,w229],[w240,w3,w335,w2,w31,w342],[w3,w335,w2,w32,w31,w219],[w3,w24,w2,w428,w31,w219],[w3,w24,w414,w335,w2,w219],[w3,w24,w335,w34,w2,w219],[w240,w243,w2,w32,w31,w219],[w240,w163,w2,w32,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_31 : LevelN true s14_T 5 s14_d_5_31 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 148 [15050759659688069643,15962777927865541306,17447246919117337311,11885335734945617709,1018753795581172498,3062693086944239850,13435045952083493042,8859086735766384864,3652914884693134091,13965225797109624307,11724874287978248133,17330660100422988511,15050796012332443437,3665980609319611899,12863088907427962844,13850871186406710768,17853257243257860231,4674599041578321965,3311696998121680372,1004716330721237864,2358671293922799684,317465669328763]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_32 : List (List Nat) := [[w240,w3,w2,w32,w229,w219],[w240,w3,w34,w2,w219,w342],[w366,w240,w3,w2,w31,w219],[w240,w3,w24,w2,w432,w219],[w3,w24,w2,w432,w219],[w240,w24,w2,w30,w219],[w415,w240,w3,w24,w2,w219],[w585,w3,w24,w2,w31,w219],[w586,w3,w24,w2,w31,w219],[w240,w280,w24,w2,w31,w219],[w240,w3,w364,w2,w31,w219],[w240,w3,w24,w2,w241,w219],[w3,w24,w2,w241,w219],[w240,w24,w2,w227,w219],[w243,w24,w2,w107,w31,w219],[w243,w3,w24,w34,w32,w219],[w338,w243,w3,w24,w2,w219],[w339,w3,w24,w2,w31,w219],[w243,w3,w2,w31,w219,w342],[w243,w3,w24,w2,w229,w219],[w3,w24,w34,w32,w107,w219],[w3,w24,w2,w32,w263,w31],[w314,w163,w24,w2,w31,w219],[w314,w3,w24,w34,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_32 : LevelN true s14_T 5 s14_d_5_32 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 158 [1359956807670199007,3310642328186762483,16077150139550195640,9378752583959039618,6703616848979617884,9430300521018804317,2488289369557805708,15408242449776230848,15577372940234665461,14458851146225757688,16082195012137991087,1092251490268974545,7002519271238791715,17296217479779841871,9430294246728535565,9430309965226612464,17407220849061077642,4120224252661737773,8155440896355105723,7578983759091658107,10583302934230855695,545744645568459046]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_33 : List (List Nat) := [[w163,w3,w24,w34,w32,w219],[w246,w3,w2,w32,w31,w219],[w246,w2,w32,w31,w219],[w327,w2,w32,w31,w219],[w366,w3,w32,w31,w219],[w3,w2,w211,w32,w31,w342],[w239,w3,w2,w211,w32,w31],[w239,w3,w2,w32,w229],[w3,w24,w34,w211,w32,w219],[w362,w3,w24,w34,w32,w219],[w362,w3,w24,w2,w211,w31],[w424,w3,w24,w2,w31,w219],[w3,w24,w2,w232,w211,w219],[w341,w3,w24,w2,w31,w219],[w362,w3,w364,w2,w31,w219],[w3,w24,w2,w32,w227,w219],[w207,w3,w24,w2,w32,w219],[w207,w3,w24,w2,w219],[w314,w243,w2,w32,w31,w219],[w338,w243,w3,w2,w32,w219],[w339,w3,w2,w32,w31,w219],[w243,w2,w32,w107,w31,w219],[w243,w3,w32,w31,w219,w272],[w243,w3,w2,w31,w219,w367]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_33 : LevelN true s14_T 5 s14_d_5_33 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 176 [16275794893158747215,10583245308734725297,3311049197548196665,4292739458845625257,17527939045633614683,10583234466319993101,13596302343232270892,795778098780090544,10312655105305992989,11736302544591195707,3543754163647351600,16779528517545100003,8006619681646063091,16203783431444804529,18053480296716316146,18428570500138293805,125970425223030829,3039358555945083615,3312584445055700770,17947652759699820472,4192272287707664150,17112531826594524939,2157373819570363896,11736233491781705544,12262721736568090104,797693147072930527,34827967884206815]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_34 : List (List Nat) := [[w250,w243,w3,w2,w31,w219],[w243,w3,w2,w32,w229,w219],[w3,w32,w107,w31,w219,w272],[w3,w2,w211,w107,w31,w219],[w362,w3,w2,w107,w31,w219],[w3,w2,w32,w263,w31,w219],[w3,w2,w32,w263,w31],[w445,w3,w2,w32,w31],[w3,w2,w32,w107,w229,w219],[w314,w3,w268,w32,w31,w219],[w3,w2,w32,w271,w31,w219],[w314,w163,w2,w32,w31,w219],[w314,w163,w2,w31,w219],[w314,w3,w32,w31,w219,w272],[w314,w3,w2,w31,w219,w367],[w250,w314,w3,w2,w31,w219],[w314,w3,w2,w32,w229,w219],[w3,w244,w2,w32,w31,w219],[w163,w3,w32,w31,w219,w272],[w163,w3,w2,w211,w31,w219],[w362,w163,w3,w2,w31,w219],[w163,w3,w2,w32,w229,w219],[w274,w3,w32,w31,w219],[w3,w211,w32,w31,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_34 : LevelN true s14_T 5 s14_d_5_34 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 216 [17874244722385352719,18365418554611264045,16069609626905082413,12889175914962694578,2539644123769155056,12889025549975728351,1061507205670513649,2265873286497542879,1061490458767338999,13164830039522783967,16083475750241123899,13484475671546410208,3312676652486361010,17420129719830110091,16130477396617829165,15793551926804546434,12889239658833305352,14605982539981913022,15779226468614011829,18138107723751603131,13487205525110070317,17546832549980877488,12889156703740435501,3314212681135553714,17421263522350626876,16080102707928456237,17853077272702875330,16112804113269333037,18069250731322585664,18274531906456322605,17428704819509306079,9358317495321854083,9803757095930834425,17417711201153922045,3313702504508210221,17523993104348814220,16072852027307969581,18150033910022402226,16117798323488021549,909093495586754]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_35 : List (List Nat) := [[w424,w3,w2,w32,w31,w219],[w3,w211,w449,w32,w31,w219],[w3,w2,w232,w211,w32,w219],[w362,w3,w2,w211,w32,w31],[w3,w2,w211,w32,w31,w367],[w3,w2,w211,w32,w229,w219],[w276,w3,w2,w32,w31,w219],[w276,w2,w32,w31,w219],[w451,w2,w32,w31,w219],[w340,w3,w2,w32,w31,w219],[w250,w362,w3,w2,w32,w31],[w250,w362,w3,w2,w31],[w341,w3,w2,w32,w31,w219],[w362,w3,w2,w32,w229,w219],[w3,w2,w32,w229,w227,w219],[w3,w2,w32,w227,w219],[w300,w3,w2,w32,w229,w219],[w3,w32,w229,w331,w219],[w207,w3,w2,w32,w229,w219],[w207,w3,w2,w32,w219],[w3,w24,w2,w454,w31,w219],[w439,w246,w3,w24,w2,w219],[w246,w3,w24,w34,w2,w219],[w246,w3,w24,w2,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_35 : LevelN true s14_T 5 s14_d_5_35 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 234 [12406839596111903168,3311249099049853151,14042132974918623005,12955533612820913934,18126827069354729264,593015587024633133,2158306193817457375,3311232863438847416,3594949177171197341,16126050836236021235,3745863624494560978,14784740543165927647,2159476627421182754,3311127787514269640,3311059226456014813,16347798311753932737,53774854324685808,18243510058847535155,10511174905783048195,3310333940945563522,13082864539939844158,12908125753413742079,12335640513616580543,17298238253965828831,17513010087008737565,3327586957531236637,7074576198490009080,6775815047860994783,10375162726224637432,10511253027636150279,8227502311605939701,4408451804203354511,6589041829561361119,4374606997115953887,14921538073206188830,31830994]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_36 : List (List Nat) := [[w246,w24,w2,w454,w31,w219],[w337,w246,w24,w2,w31,w219],[w439,w246,w24,w2,w219],[w246,w24,w34,w2,w219],[w246,w24,w2,w229],[w327,w24,w34,w2,w219],[w3,w24,w2,w30,w219,w342],[w24,w2,w30,w219,w342],[w433,w3,w24,w2,w219],[w440,w3,w24,w2,w31,w219],[w362,w366,w3,w2,w31,w219],[w239,w3,w24,w2,w30,w219],[w239,w24,w2,w30,w219],[w3,w24,w2,w587,w219],[w456,w24,w2,w30,w219],[w24,w2,w587,w30,w219],[w588,w24,w2,w30,w219],[w403,w415,w3,w24,w2,w219],[w415,w3,w589,w24,w2,w219],[w464,w415,w3,w24,w2,w219],[w415,w465,w3,w24,w2,w219],[w415,w3,w24,w590,w2,w219],[w441,w415,w3,w24,w2,w219],[w448,w274,w3,w24,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_36 : LevelN true s14_T 5 s14_d_5_36 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 278 [13190953346033212221,9884824848239288117,6614604163743212255,10583215425115151165,13682744203299124665,15401384647807776181,15124017028772455859,16551814822978530803,2389935931053006385,12432483616992012994,15577379698627398926,15199136311390364383,6739022116545230977,3311782842544751056,3399646532526789151,9579965133153578482,1045355080241905834,12901628701385161805,10214862544767626748,6858401884374851036,9644614492910804258,1017915778985502136,6582991434850349661,9231284130616646400,14335766155965181426,2860506917901314177,3312537361343781725,2427469910489848671,15409107717014228507,13164171645386960373,3412926658710232326,2644143347105256189,17487246395970286303,17500930478920675117,3310632314653847036,188]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_37 : List (List Nat) := [[w376,w3,w24,w2,w316,w219],[w319,w476,w24,w2,w31,w219],[w319,w3,w24,w416,w2,w219],[w3,w476,w24,w416,w2,w219],[w376,w3,w469,w2,w31,w219],[w376,w3,w24,w2,w480,w219],[w482,w280,w24,w2,w31,w219],[w482,w3,w24,w416,w2,w219],[w280,w3,w24,w416,w2,w219],[w376,w3,w372,w2,w31,w219],[w376,w306,w3,w24,w2,w219],[w280,w3,w372,w2,w31,w219],[w3,w24,w372,w2,w31,w219],[w3,w372,w2,w31,w219],[w371,w280,w3,w2,w31,w219],[w306,w280,w3,w24,w2,w219],[w280,w3,w24,w2,w229,w219],[w3,w24,w364,w416,w2,w219],[w591,w3,w24,w2,w31,w219],[w362,w3,w24,w416,w2,w219],[w376,w3,w24,w2,w470,w219],[w376,w3,w24,w2,w227,w219],[w376,w3,w24,w229,w331,w219],[w3,w24,w2,w227,w331,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_37 : LevelN true s14_T 5 s14_d_5_37 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 85 [17500744756684316426,16136166501391785759,4463544109537034226,279218917328685072,12084006485706352305,14101676370196102203,18176596264978986943,3476209978229121020,17779735309450231288,278993051788229366,17338976360289382562,246488943995165]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_38 : List (List Nat) := [[w261,w3,w24,w2,w229,w219],[w300,w3,w390,w2,w229,w219],[w3,w24,w2,w391,w229,w219],[w452,w3,w24,w2,w229,w219],[w592,w3,w2,w593,w31,w219],[w403,w4,w2,w31,w594],[w592,w202,w2,w593,w31,w219],[w403,w589,w4,w2,w31,w219],[w464,w465,w4,w2,w31,w219],[w319,w3,w477,w2,w31,w219],[w319,w3,w4,w2,w480,w219],[w376,w3,w4,w312,w248,w31],[w319,w476,w4,w248,w31,w219],[w319,w476,w4,w2,w312,w31],[w376,w279,w4,w2,w31,w219],[w279,w3,w4,w2,w31,w219],[w319,w279,w4,w2,w31,w219],[w279,w476,w4,w2,w31,w219],[w279,w4,w2,w31,w219],[w319,w476,w2,w21,w31,w219],[w319,w94,w476,w2,w31,w219],[w319,w595,w4,w2,w31,w219],[w304,w3,w476,w2,w31,w219],[w306,w3,w476,w4,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_38 : LevelN true s14_T 5 s14_d_5_38 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 50 [9994581448191766699,18285227993722781148,10897424866965782792,13604468188082846735,18148334435540418034,17799315867565797165,16113947606452764733,4467274924119948035,279170666543177664,12]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_39 : List (List Nat) := [[w564,w476,w4,w2,w31,w219],[w376,w3,w477,w405,w31,w219],[w376,w3,w477,w2,w478,w219],[w376,w3,w477,w2,w480,w219],[w376,w3,w477,w2,w301,w31],[w482,w280,w477,w2,w31,w219],[w280,w3,w477,w2,w31,w219],[w376,w596,w3,w2,w31,w219],[w376,w3,w479,w405,w31,w219],[w376,w3,w4,w405,w478,w219],[w376,w3,w4,w405,w480,w219],[w376,w3,w4,w405,w301,w31],[w482,w280,w4,w405,w31,w219],[w376,w3,w479,w2,w478,w219],[w482,w280,w4,w2,w478,w219],[w376,w3,w479,w2,w480,w219],[w376,w3,w4,w2,w480,w301],[w482,w280,w4,w2,w480,w219],[w376,w94,w3,w2,w480,w219],[w280,w3,w4,w2,w480,w219],[w376,w3,w2,w480,w21,w219],[w376,w3,w597,w2,w480,w219],[w376,w598,w3,w2,w480,w219],[w482,w280,w4,w2,w301,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_39 : LevelN true s14_T 5 s14_d_5_39 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 40 [17311257241581469876,16087900691509412831,89492635269767187,2395337843504397812,1431938058667693023,1459974907562638837,4701192878630714872]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_40 : List (List Nat) := [[w482,w304,w3,w2,w31,w219],[w482,w306,w3,w4,w2,w219],[w482,w279,w4,w2,w31,w219],[w280,w279,w4,w2,w31,w219],[w482,w280,w479,w2,w31,w219],[w482,w280,w481,w2,w31,w219],[w482,w304,w280,w2,w31,w219],[w482,w280,w4,w2,w419,w219],[w482,w306,w280,w4,w2,w219],[w482,w280,w2,w21,w31,w219],[w482,w94,w280,w2,w31,w219],[w482,w577,w4,w2,w31,w219],[w280,w3,w4,w31,w331,w219],[w280,w4,w2,w470,w31,w219],[w376,w304,w3,w2,w419,w219],[w376,w304,w306,w3,w2,w219],[w376,w3,w599,w2,w31,w219],[w376,w3,w481,w2,w419,w219],[w376,w306,w3,w481,w2,w219],[w376,w94,w306,w3,w2,w219],[w376,w371,w306,w3,w2,w219],[w376,w600,w306,w3,w2,w219],[w376,w306,w3,w2,w21,w219],[w3,w481,w2,w419,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_40 : LevelN true s14_T 5 s14_d_5_40 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 51 [4465208489755216763,1431882164496228209,9312870169683508723,18092050011699876831,16105221852378394941,4465903832231966995,1432056986778984385,17383327230291164669,16109943073613133723,2584787176320072723,18229581718186860481]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_41 : List (List Nat) := [[w371,w306,w280,w3,w2,w219],[w376,w3,w4,w416,w331,w219],[w452,w4,w2,w31,w227,w219],[w261,w3,w4,w31,w331,w219],[w3,w4,w391,w31,w331,w219],[w3,w510,w2,w391,w31,w219],[w3,w509,w2,w391,w31,w219],[w3,w2,w391,w601,w31,w219],[w602,w3,w2,w391,w31,w219],[w452,w4,w2,w31,w603,w219],[w452,w3,w21,w31,w331,w219],[w3,w21,w31,w331,w603,w219],[w234,w526,w4,w2,w31,w219],[w234,w3,w21,w31,w331,w219],[w526,w3,w21,w31,w331,w219],[w604,w605,w3,w2,w31,w219],[w606,w4,w2,w607,w31,w219],[w608,w609,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_41 : LevelN true s14_T 5 s14_d_5_41 := levelStep_fast (nl := 575) (nx := s14_x_4) (decHints s14_P 33 [11185792631805510623,12948732794493434683,13237244645621251568,5926163922348555763,16078895359832033179,1916663587]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_5 : List (List Nat) := (((((s14_d_5_0 ++ s14_d_5_1) ++ (s14_d_5_2 ++ (s14_d_5_3 ++ s14_d_5_4))) ++ ((s14_d_5_5 ++ s14_d_5_6) ++ (s14_d_5_7 ++ (s14_d_5_8 ++ s14_d_5_9)))) ++ (((s14_d_5_10 ++ s14_d_5_11) ++ (s14_d_5_12 ++ (s14_d_5_13 ++ s14_d_5_14))) ++ ((s14_d_5_15 ++ (s14_d_5_16 ++ s14_d_5_17)) ++ (s14_d_5_18 ++ (s14_d_5_19 ++ s14_d_5_20))))) ++ ((((s14_d_5_21 ++ s14_d_5_22) ++ (s14_d_5_23 ++ (s14_d_5_24 ++ s14_d_5_25))) ++ ((s14_d_5_26 ++ s14_d_5_27) ++ (s14_d_5_28 ++ (s14_d_5_29 ++ s14_d_5_30)))) ++ (((s14_d_5_31 ++ s14_d_5_32) ++ (s14_d_5_33 ++ (s14_d_5_34 ++ s14_d_5_35))) ++ ((s14_d_5_36 ++ (s14_d_5_37 ++ s14_d_5_38)) ++ (s14_d_5_39 ++ (s14_d_5_40 ++ s14_d_5_41))))))
set_option maxRecDepth 16384 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_0 s14_l_5_1) (LevelN_append s14_l_5_2 (LevelN_append s14_l_5_3 s14_l_5_4))) (LevelN_append (LevelN_append s14_l_5_5 s14_l_5_6) (LevelN_append s14_l_5_7 (LevelN_append s14_l_5_8 s14_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_10 s14_l_5_11) (LevelN_append s14_l_5_12 (LevelN_append s14_l_5_13 s14_l_5_14))) (LevelN_append (LevelN_append s14_l_5_15 (LevelN_append s14_l_5_16 s14_l_5_17)) (LevelN_append s14_l_5_18 (LevelN_append s14_l_5_19 s14_l_5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_21 s14_l_5_22) (LevelN_append s14_l_5_23 (LevelN_append s14_l_5_24 s14_l_5_25))) (LevelN_append (LevelN_append s14_l_5_26 s14_l_5_27) (LevelN_append s14_l_5_28 (LevelN_append s14_l_5_29 s14_l_5_30)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_31 s14_l_5_32) (LevelN_append s14_l_5_33 (LevelN_append s14_l_5_34 s14_l_5_35))) (LevelN_append (LevelN_append s14_l_5_36 (LevelN_append s14_l_5_37 s14_l_5_38)) (LevelN_append s14_l_5_39 (LevelN_append s14_l_5_40 s14_l_5_41))))))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1002 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w610,w204,w3,w2,w31,w219],[w610,w238,w3,w2,w31,w219],[w201,w204,w3,w4,w2,w219],[w201,w3,w4,w2,w219,w489],[w236,w201,w3,w4,w2,w219],[w238,w201,w3,w4,w2,w219],[w319,w490,w3,w4,w2,w31,w219],[w238,w490,w3,w4,w2,w31,w219],[w490,w280,w3,w4,w2,w31,w219],[w490,w204,w3,w4,w2,w31,w219],[w490,w204,w3,w4,w2,w31],[w236,w490,w3,w4,w2,w31],[w282,w3,w4,w31,w219],[w14,w3,w4,w248,w31,w219],[w14,w204,w4,w2,w31,w489],[w496,w3,w4,w2,w31,w219],[w14,w3,w611,w2,w31,w219],[w14,w3,w4,w288,w31,w219],[w14,w3,w4,w2,w264,w219],[w3,w4,w2,w499,w31,w219],[w491,w14,w3,w2,w31,w219],[w319,w3,w4,w2,w15,w31,w219],[w3,w4,w2,w312,w15,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 496 [4013606888264117003,11063974774120745811,3108240976139989531,2471122568614031883,5425468826511025333,13236556188063576546,6452346734062965169,11110170212139776273,1085385629501011889,12766432510978663156,8615633026735100242,6425606945791252377,1085811779121670929,1020942824663861172,13020271085211047793,13021048975786054852,7611631724110552932,6570471889618966125,7320272723671081193,6454135150844139067,13236564845387142553,7608077209560396216,2186417023082739382,14049945671274864171,4468103122860027951,1053331239913659947,10549254533519070239,16812487827003085124,6216756065076036160,1918909908216658699,4980819854593644133,10442925095430236964,10914771576924801803,17849692945728564582,7393165863302537107,13364880180147878741,5043345036720705769,15643652526478817177,7306321268569454518,4542789673607803460,12802067243140886716,2356720370960799060,1496005477639787714,7116897168810783943,4563383685880033093,205]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w11,w204,w4,w2,w15,w31,w219],[w11,w20,w3,w15,w31,w219],[w11,w3,w4,w15,w31,w219,w272],[w11,w376,w3,w4,w15,w31,w219],[w11,w3,w4,w2,w301,w31,w219],[w11,w3,w4,w15,w31,w219,w223],[w11,w3,w4,w312,w15,w31,w219],[w11,w204,w4,w15,w31,w219],[w3,w4,w2,w248,w15,w31,w219],[w292,w204,w3,w4,w2,w31,w219],[w292,w3,w4,w2,w31,w219],[w20,w204,w3,w2,w15,w31,w219],[w204,w3,w4,w2,w301,w31,w219],[w204,w4,w2,w248,w15,w31,w219],[w319,w204,w4,w2,w15,w31,w219],[w292,w204,w4,w2,w15,w31,w219],[w292,w204,w4,w2,w31,w219],[w292,w4,w2,w15,w31,w219],[w612,w204,w4,w2,w15,w31,w219],[w329,w204,w4,w2,w15,w31,w219],[w20,w204,w2,w15,w31,w219],[w204,w24,w2,w15,w31,w219],[w376,w204,w4,w2,w15,w31,w219],[w204,w4,w2,w27,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 291 [12839519293522525269,6124928664248144562,4347262909150277376,10689808234482830996,6858748673584814486,2397041756166067349,7247472978027711249,283977130359706964,6225411340151098123,3179792909380796644,6081061409979633953,2747067211277835839,3703636057830015295,4927499015573691238,15217528989459674975,6124979972428914476,1458036459176071874,356141003189829377,12804633290152882011,3425869325694924113,6887676950650925490,2451348942359031818,1013786121228983067,1235096044754050671,12682518141363119701,2192995394339845189,13092211946111572238,5]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := [[w100,w204,w4,w2,w31,w219],[w204,w4,w2,w301,w15,w31,w219],[w204,w4,w2,w15,w229,w31,w219],[w204,w4,w2,w15,w229,w31],[w507,w204,w4,w2,w15,w31],[w3,w611,w2,w15,w31,w219],[w3,w4,w2,w288,w15,w31,w219],[w3,w4,w2,w613,w31,w219],[w3,w4,w2,w15,w264,w219],[w236,w20,w3,w2,w15,w31,w219],[w20,w238,w2,w15,w31,w219],[w376,w238,w4,w2,w15,w31,w219],[w20,w3,w2,w301,w15,w31,w219],[w20,w3,w2,w301,w31,w219],[w614,w20,w3,w2,w15,w31,w219],[w482,w20,w3,w2,w31,w219],[w240,w24,w2,w15,w31,w219],[w33,w3,w24,w2,w31,w219],[w3,w24,w2,w15,w31,w219,w342],[w239,w3,w24,w2,w15,w31,w219],[w3,w24,w2,w27,w219],[w3,w24,w2,w301,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 456 [4613481803110702068,13785823804462799652,6567642527390778947,5644910198733926,2590051308240221231,12817617209967844113,8111356688339909,1562996577014061851,3815178480118218529,2979123305269824397,15183090262143593255,831798436652403096,12256925395835358011,4968281188857042241,14265628008441172284,3104778673917991421,2500108386956970893,2689252932806976043,2172056957825844562,2532583630121100627,2241415111231867678,10040974528254013943,10172253986702231310,12829363551525714101,154442772131815651,2471151432278438414,4674470340292828928,801843944689214963,1279335161467642034,12682331589218015246,4268041019814097440,2480343469008857626,14470768339067871761,6887145061026778897,2535121881925618479,3615932186412363887,13261936331048468523,8005957750295180286,4261033142686654766,3321425481152725480,13803263593960841232,121722496132244976,1909869228189621019,1245237745862975914]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := [[w3,w24,w2,w15,w229,w219],[w274,w3,w4,w2,w15,w31,w219],[w274,w4,w2,w15,w31,w219],[w3,w4,w2,w301,w15,w31,w272],[w3,w4,w2,w301,w31,w272],[w376,w476,w4,w2,w15,w31,w219],[w376,w280,w4,w2,w15,w31,w219],[w280,w3,w4,w2,w15,w31,w219],[w280,w4,w2,w15,w31,w219],[w376,w3,w4,w2,w301,w15,w31],[w376,w3,w4,w2,w301,w31,w219],[w376,w3,w4,w2,w301,w31],[w614,w376,w3,w4,w2,w15,w31],[w3,w4,w2,w615,w31,w219],[w3,w4,w2,w301,w248,w31,w219],[w319,w3,w4,w2,w301,w31,w219],[w3,w4,w2,w505,w301,w31,w219],[w508,w3,w4,w2,w301,w31,w219],[w3,w4,w2,w301,w229,w31,w219],[w3,w4,w2,w301,w229,w31],[w507,w3,w4,w2,w301,w31],[w3,w616,w2,w15,w31,w219],[w3,w4,w2,w15,w307,w219],[w3,w4,w2,w480,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelN true s14_T 6 s14_d_6_3 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 354 [716655142060974833,17372635636199149330,4560707377638244,2157525965577721985,10575859382377283474,3714215441874079061,16457391204931803931,6141909274709244081,17492457817397738635,13880368152605053953,10916453597619886578,13056462351592673503,12881074868112459448,6072341102272812726,17920884205145112390,4355534027595244721,10055160397226001803,7244981963221965595,12732714872140226660,12254542754038735379,17621279257792681025,1889246228010759507,5418357116927311729,4357877647236002671,12804038043844744294,5184156771733697009,11619544606480997137,8211122330096836090,1275000698258397979,11326035464149440497,15902406046928663100,7366814434423756792,15077175370297994002,18299002669191648767,1613345314955161868,2167887363242339812,135574133253660491]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := [[w300,w4,w2,w15,w229,w31,w219],[w300,w4,w2,w15,w31,w219],[w221,w3,w4,w2,w229,w31,w219],[w221,w3,w4,w2,w31,w219],[w617,w4,w2,w15,w31,w219],[w3,w4,w2,w618,w31,w219],[w11,w3,w4,w2,w619,w31,w219],[w190,w3,w4,w2,w31,w219,w223],[w190,w3,w4,w2,w312,w31,w219],[w190,w11,w238,w4,w2,w31,w219],[w3,w4,w2,w619,w31,w219],[w190,w204,w4,w2,w31,w219],[w190,w238,w4,w2,w31,w219],[w319,w3,w4,w2,w193,w31,w219],[w3,w4,w2,w193,w31,w219,w223],[w311,w3,w4,w2,w193,w31,w219],[w3,w4,w2,w193,w312,w31,w219],[w11,w204,w4,w2,w193,w31,w219],[w11,w238,w4,w2,w193,w31,w219],[w11,w3,w24,w2,w193,w219],[w11,w3,w4,w2,w224,w31,w219],[w11,w222,w3,w4,w2,w31,w219],[w11,w3,w4,w2,w193,w229,w219],[w204,w3,w4,w2,w193,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelN true s14_T 6 s14_d_6_4 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 361 [16123764037997162500,17294130154623726145,16253800779958911044,5978148780727416560,16071963136110752831,13045533441278588225,7666819942450292118,2159113943316029862,3521558382574498164,1664954466117145948,1953249768852297998,1824438409671424779,10901889814884925866,12756810553621787657,13116183959916099866,12950579775056615796,5410254130486381424,1382620891862181707,12761231676502776721,3682451022178005431,13022457394375015697,13811304178434617620,479549926125596938,13015287481755179783,6950918419979914004,11505564071805710538,9154818575620991749,13544576471768505310,9195218002269000159,5899545216244730364,918604570862420231,16088810613206157727,8042350807318444881,10925649261871797572,13828294999973109232,11464357674533434781,5989818]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := [[w204,w4,w2,w193,w31,w219],[w236,w3,w4,w2,w193,w31,w219],[w238,w4,w2,w193,w31,w219],[w3,w24,w2,w193,w219],[w222,w3,w4,w2,w31,w219],[w11,w280,w4,w2,w31,w219],[w11,w3,w4,w2,w248,w31,w219],[w11,w3,w4,w248,w31,w219],[w11,w3,w4,w2,w316,w31,w219],[w319,w3,w4,w2,w31,w223],[w319,w3,w4,w2,w312,w31,w219],[w319,w3,w4,w2,w312,w31],[w319,w11,w238,w4,w2,w31,w219],[w319,w11,w20,w3,w2,w31,w219],[w319,w11,w3,w24,w2,w31,w219],[w319,w280,w4,w2,w31,w219],[w319,w3,w4,w2,w248,w31,w219],[w319,w3,w4,w248,w31,w219],[w319,w3,w4,w2,w316,w31,w219],[w319,w135,w3,w4,w2,w31,w219],[w319,w238,w3,w4,w2,w31,w219],[w319,w20,w3,w2,w31,w219],[w319,w3,w24,w2,w31,w219],[w319,w3,w4,w2,w229,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelN true s14_T 6 s14_d_6_5 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 357 [1193614093713432799,1970027649718923697,7375600662437016590,1970213846888700699,1305870305364373510,13020382680000290830,5410020652689904436,16145659854367121853,13398586000823935139,9816589544068279281,3351488050684356667,12948887665097400799,8768763193869409184,10740647198315372423,6458090459985697083,7722683068466632089,13085412994354403707,1050386226993559543,17757580199325962383,2952550009094437656,14703849052354887913,8871244227419085260,11461264606765842367,9725444571839286172,13867110360947341647,7726012958467107888,17424316945704878479,10966146043022875540,8895724441495838655,10020115887115860015,16111530629095029051,17849689146402453361,17493739120038185894,13237407856070200228,8205289602226958775,16869219484958446074,17416749410191613424,5700179970527796148,14193438336955871676,570511]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_6 : List (List Nat) := [[w11,w12,w3,w4,w31,w219,w223],[w11,w204,w4,w2,w31,w223],[w11,w20,w3,w2,w31,w219,w223],[w11,w3,w24,w2,w31,w219,w223],[w11,w376,w3,w4,w2,w31,w223],[w11,w392,w3,w4,w2,w31,w219],[w11,w3,w4,w2,w225,w31,w219],[w11,w274,w4,w2,w31,w219],[w11,w3,w620,w2,w31,w219],[w11,w3,w4,w2,w288,w31,w219],[w11,w3,w4,w288,w31,w219],[w11,w3,w4,w2,w321,w31,w219],[w11,w3,w4,w2,w321,w219],[w311,w3,w4,w2,w312,w31],[w311,w11,w20,w3,w2,w31,w219],[w311,w11,w3,w24,w2,w31,w219],[w11,w12,w3,w4,w312,w31,w219],[w11,w238,w4,w2,w312,w31,w219],[w11,w204,w4,w2,w312,w31,w219],[w11,w204,w4,w2,w312,w31],[w11,w20,w3,w2,w312,w31,w219],[w322,w11,w3,w2,w312,w31,w219],[w322,w11,w3,w2,w31,w219],[w11,w3,w24,w2,w312,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_6 : LevelN true s14_T 6 s14_d_6_6 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 339 [14643848454743224799,908248954980570059,12790750681404326121,11478335828596891127,13020782818457504607,2158211441488305658,12704905876134596680,17474493954781788074,13345104933931796509,10377869524118084504,13596571336204400564,14297097849647435964,14389222472060702352,14508379144479816137,6240190467380065682,7722641576893692773,9808267700655033497,10860720320278013819,11203152371064449948,893568249654712219,2159388926210912489,9358249779919970216,16103633173648367509,13240444224722681217,12114102502609765048,13876117234429468147,11487442528895507961,16075913290487815988,5268637134353678993,13334143327736375638,3429404156794221652,17848907258966445201,8906182691538303804,9358344732748412719,8012664389949309629,9880323164386106104,11251339615961943819,10228506829777919900,5481148165929221815,14952223507459145519,17964693938306096626,2159917884524001309,78038709690313]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_7 : List (List Nat) := [[w11,w3,w4,w2,w405,w31,w219],[w11,w3,w4,w2,w312,w31,w272],[w11,w376,w3,w4,w2,w312,w31],[w516,w11,w3,w4,w2,w31,w219],[w518,w3,w4,w2,w312,w31,w219],[w238,w3,w4,w2,w312,w31,w219],[w194,w3,w4,w2,w312,w31,w219],[w135,w3,w4,w2,w312,w31,w219],[w204,w3,w4,w2,w312,w31,w219],[w204,w3,w4,w2,w312,w31],[w236,w3,w4,w2,w312,w31],[w20,w3,w2,w312,w31,w219],[w322,w3,w2,w312,w31,w219],[w3,w24,w2,w312,w31,w219],[w3,w4,w2,w312,w405,w31,w219],[w482,w3,w4,w2,w312,w31,w219],[w3,w4,w2,w312,w31,w272],[w376,w3,w4,w2,w312,w31,w219],[w376,w3,w4,w2,w312,w31],[w3,w4,w2,w224,w312,w31,w219],[w516,w3,w4,w2,w312,w31,w219],[w3,w4,w2,w312,w229,w31,w219],[w11,w282,w3,w4,w31,w219],[w236,w11,w12,w4,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_7 : LevelN true s14_T 6 s14_d_6_7 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 353 [16810698713607722084,12878536035192035680,10715639571390876532,13156506500754169643,13862157895556223780,11718893386834664688,3643633540971301111,10850214623622852841,12875675408226398075,8879678591390674167,16112006027530558299,16103602295952479905,2446052163342694561,16071987301341416268,17461111840337607329,525596405068713836,11664246197802520432,14817370045502768330,2158528101616836404,16139245148077683594,8034068478918783153,17483500742183515896,2157422909811973946,14919100782609555243,12817045855838007480,16077370320846790134,1987486745874696369,17640214770222739935,14957779948122384925,15789044930264822986,5425598743395118399,14174328537253797708,10735449906080325104,12817126551460786869,4272601789755039231,13020383570320640857,14173322667097706324,16108001441518198260,14469912459770901441,2157718861275175844,13096995048685804364,16149392723116796532,2184969158866886545,5267290095669805204,1177161405588]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_8 : List (List Nat) := [[w11,w3,w323,w4,w2,w31,w219],[w11,w135,w204,w4,w2,w31,w219],[w11,w135,w3,w24,w2,w219],[w11,w135,w3,w4,w2,w229,w219],[w11,w329,w3,w4,w2,w31,w219],[w11,w238,w204,w4,w2,w31,w219],[w11,w238,w204,w4,w2,w31],[w11,w20,w204,w3,w2,w31,w219],[w11,w204,w3,w24,w2,w31,w219],[w11,w204,w3,w4,w2,w229,w31],[w507,w11,w204,w3,w4,w2,w31],[w11,w204,w4,w2,w248,w31,w219],[w11,w204,w4,w248,w31,w219],[w11,w553,w204,w4,w31,w219],[w11,w329,w204,w4,w2,w31,w219],[w11,w20,w204,w2,w31,w219],[w11,w204,w24,w2,w31,w219],[w11,w376,w204,w4,w2,w31,w219],[w11,w204,w4,w2,w229,w31,w219],[w11,w204,w4,w2,w229,w31],[w507,w11,w204,w4,w2,w31],[w11,w3,w4,w2,w499,w31,w219],[w11,w20,w3,w2,w31,w219,w489],[w11,w3,w611,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_8 : LevelN true s14_T 6 s14_d_6_8 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 393 [850969866775823881,8943568621463911449,9633089780500530351,16152755959252078338,13969932737721840304,17351510079243813387,7984683097816883420,16604204606846759056,17623911829885286321,1217260601175336529,14930899011303699097,216665153456175094,2157225936191465969,3251020021411983868,410209427840553439,15122873272601877313,8888057533651686501,1970520452494709215,17775562031558455193,11004991634201484573,1945721832782531451,1953262279314224313,15122941252220488649,12806181456759182139,8875235031403198961,6164140490420329339,217019069797224192,6264996910262325555,2159917883502723551,123798270715748301,17086077645337002416,13238245006664392475,12804263563721830625,13343635688585057889,4475998457577735781,17645630079984077963,3422205713036828189,13163840411240870327,13627311937599439281,2170156371828218651,12736427934678457115,12736485463769079649,11321470783761626721,14029931528144486427,849996205366387897,2490708750336177954,13387450929445984575,7]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_9 : List (List Nat) := [[w11,w3,w4,w2,w264,w31,w219],[w11,w3,w4,w2,w264,w219],[w236,w11,w20,w3,w2,w31,w219],[w236,w11,w3,w24,w2,w31,w219],[w236,w11,w3,w4,w2,w229,w31],[w11,w496,w3,w4,w2,w31,w219],[w11,w491,w3,w2,w31,w219],[w11,w20,w238,w3,w2,w31,w219],[w11,w238,w496,w4,w2,w31,w219],[w11,w496,w4,w2,w31,w219],[w238,w496,w4,w2,w31,w219],[w11,w238,w491,w2,w31,w219],[w11,w238,w4,w2,w405,w31,w219],[w11,w20,w238,w2,w31,w219],[w11,w238,w24,w2,w31,w219],[w11,w376,w238,w4,w2,w31,w219],[w11,w238,w4,w2,w229,w31,w219],[w11,w3,w24,w313,w2,w31,w219],[w3,w24,w313,w2,w31,w219],[w314,w11,w3,w24,w2,w31,w219],[w314,w3,w24,w2,w31,w219],[w11,w24,w45,w2,w31,w219],[w11,w240,w3,w24,w2,w31,w219],[w11,w240,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_9 : LevelN true s14_T 6 s14_d_6_9 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 456 [13387349635452307719,8771243619114687986,12761244653900445457,16126860265320453814,10059963545069010401,3205705101372051631,16113015379201208323,17562334020756310145,13155012441218849309,4693297414792142593,13885196581239809679,4958238506873851460,15122825745960901666,1005706735742856000,512831896610267127,4749808112307048927,5906141349628822699,2400170053343471138,2608447593507910111,1778676463600669892,2561125782386580978,12913144708795064235,5425467746507994306,2464342801896112213,17428670243162070801,1153486653877067254,5425605127106498331,16505237089108970274,1012145472673881584,11262340613027258139,2160530701827371487,3098511740348727807,18289311648059678620,14541523902260878365,12763397069379222009,4268068778748277680,15987034436427514591,5777554069477655263,5899465497230832304,9236318026538692085,15637306721303392543,12949397999085274040,14540920343393194483,207019876565146353,11249077272826726859,2416196527581224715,13915053579508248850,16112791622862437849,206920254866198018,12732169832363056415,5777546647559134976,16121793690256616192,18383113892936745234,8439167118343867292,13842975835814966152,16131082410642050561,2025565597995746066,17420426681908165499,1859885]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_10 : List (List Nat) := [[w11,w3,w24,w32,w31,w219],[w11,w3,w32,w31,w219],[w11,w3,w24,w2,w31,w219,w342],[w11,w239,w3,w24,w2,w31,w219],[w11,w3,w24,w2,w229,w219],[w11,w621,w4,w2,w31,w219],[w11,w376,w476,w4,w2,w31,w219],[w11,w476,w4,w2,w31,w219],[w11,w376,w280,w4,w2,w31,w219],[w11,w3,w4,w2,w31,w206,w219],[w3,w4,w2,w229,w31,w206,w219],[w3,w4,w2,w31,w206,w219],[w234,w3,w4,w2,w229,w31,w219],[w234,w3,w4,w2,w31,w219],[w11,w4,w2,w229,w31,w227,w219],[w11,w4,w2,w31,w227,w219],[w300,w11,w4,w2,w229,w31,w219],[w300,w11,w4,w2,w31,w219],[w11,w3,w4,w229,w31,w331,w219],[w11,w3,w4,w31,w331,w219],[w11,w344,w3,w4,w2,w31,w219],[w344,w3,w4,w2,w31,w219],[w608,w3,w4,w2,w31,w219],[w11,w622,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_10 : LevelN true s14_T 6 s14_d_6_10 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 507 [16496688592044399616,13763012603419495324,16112465270261626892,1359977416247329042,16126530312249143847,3312890291832815313,17358295706479074449,16499975971670110509,8001101301649511135,2158096262865886713,5745433337276850121,16131038311802076094,13826578329502610129,17429182405958114811,16078464133361500717,206896331538498338,3828868284375338683,3310661478127906291,195944927399375218,12827060271142092063,2148744217108909744,18019710447190405163,206954674060825133,18096272140376998284,5730908578854715949,3310166477706752828,2512975804057522273,16275794777163902463,16118134536182570480,3310905145233967890,3314986734233771906,384009250998985899,12817033566966458688,17302563981764911007,17445452184720524716,873123974512101645,5342077634617886468,5001980910227037685,16275778284536586053,18066959502655036918,13455273694690222893,7229503059761607600,16098868357295942250,16409159472585242593,7393407996938357648,7745011711696545386,3665897308645981035,17603182552833628851,2512747643311087416,4612812215855813167,3310201659718632448,10779745688403536707,10923886726467291392,1042502734641938911,16275732194879811057,17296560009543626233,6637730322027147483,3311347710831686112,5044276902393667427,16093162116956207557,4288321794851518258,13450416621210635067,5407730560243932660,12281801116705557401,12356499807467711127,4613186054564102692,1151609807945]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_11 : List (List Nat) := [[w11,w617,w4,w2,w31,w219],[w124,w204,w3,w2,w31,w219],[w204,w3,w623,w4,w2,w31,w219],[w204,w3,w4,w2,w613,w31,w219],[w12,w3,w611,w2,w31,w219],[w12,w3,w4,w2,w264,w219],[w204,w4,w2,w195,w31,w219],[w3,w4,w2,w624,w31,w219],[w135,w194,w204,w4,w2,w219],[w135,w194,w3,w4,w2,w219,w272],[w376,w135,w194,w3,w4,w2,w219],[w3,w4,w2,w529,w31,w219],[w376,w612,w3,w4,w2,w31,w219],[w3,w4,w2,w346,w31,w219],[w20,w625,w3,w2,w31,w219],[w376,w625,w3,w4,w2,w31,w219],[w194,w3,w4,w2,w248,w31,w219],[w20,w194,w204,w3,w2,w31,w219],[w194,w204,w4,w2,w248,w31,w219],[w329,w194,w204,w4,w2,w219],[w20,w194,w204,w2,w31,w219],[w376,w194,w204,w4,w2,w31,w219],[w194,w3,w4,w2,w288,w31,w219],[w236,w20,w194,w3,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_11 : LevelN true s14_T 6 s14_d_6_11 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 391 [11049132471222625637,12733841848262758405,10039704527107698866,1027255083353511307,12836495087053836611,12867359227807255328,14813448456250992430,11177399748623569906,7356367008607703451,16099079064571142605,11758318092661283122,7214231201334893329,12732152995674131990,1275001755172843699,2425914391640727978,10481383919056951570,6435900403571961332,809253166382806811,12088556340887652411,3665773215870177658,4254577058767724636,856578865961448159,1919082294941049147,13189683608543786327,13043023168583463600,14251442071218050228,3665704383623272309,14053209516045454175,1987795757935474437,3665784484901478721,13238246672975389082,1971199064733319601,5430315306719064923,8216544178512927515,14082786202762649823,5]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_12 : List (List Nat) := [[w20,w238,w194,w2,w31,w219],[w376,w238,w194,w4,w2,w31,w219],[w194,w274,w4,w2,w31,w219],[w626,w376,w3,w4,w2,w31,w219],[w376,w3,w627,w4,w2,w31,w219],[w532,w376,w3,w4,w2,w31,w219],[w376,w628,w3,w4,w2,w31,w219],[w376,w194,w3,w4,w416,w2,w219],[w3,w4,w2,w59,w31,w219,w534],[w3,w323,w4,w2,w59,w31,w219],[w135,w204,w4,w2,w59,w31,w219],[w135,w3,w24,w2,w59,w219],[w135,w3,w4,w59,w31,w219,w272],[w135,w3,w4,w2,w348,w31,w219],[w535,w135,w3,w4,w2,w31,w219],[w204,w3,w4,w2,w59,w31,w219],[w204,w4,w2,w59,w31,w219],[w236,w3,w4,w2,w59,w31,w219],[w238,w4,w2,w59,w31,w219],[w3,w4,w59,w31,w219,w272],[w3,w4,w2,w348,w59,w31,w219],[w3,w4,w2,w348,w31,w219],[w3,w4,w2,w59,w31,w219,w536],[w350,w3,w4,w2,w59,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_12 : LevelN true s14_T 6 s14_d_6_12 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 354 [12347827064411503964,15074430084517157888,10498799385055051035,12805902087780458937,1040811709299627953,16073833603765498667,301168986390466626,2607003810150459386,1947650387681166047,17437967877855698752,7745001974706689069,4818729948286939716,2162290943125208008,16114055399368568306,2197766800971147074,14324616565499289376,8404893317226080502,16097041490951230980,8554487110985787458,4654106333495142650,18393509492795843657,4612162462892623149,1959947312614546212,10498371282861245467,17417218915999896287,17807481099813606701,3310831847601108269,1963573717823780485,1085723893934895330,17294285660905084085,3310743882173779536,5833363349167214517,3831984803695035663,17777165614124389087,3311364390118217005,17559733635397115876,12731784856682100013,5427987837516821683,16103367359444612276,17470134614469230162,290230857344427053,3904045088773262144,18838676751]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_13 : List (List Nat) := [[w535,w3,w4,w2,w59,w31,w219],[w535,w3,w4,w2,w31,w219],[w3,w4,w2,w59,w229,w219],[w3,w4,w2,w524,w31,w219],[w3,w4,w524,w31,w219],[w539,w3,w24,w2,w219],[w376,w539,w3,w4,w2,w31,w219],[w135,w3,w24,w2,w219,w534],[w533,w135,w3,w4,w2,w31,w219],[w135,w3,w4,w2,w355,w31,w219],[w135,w3,w323,w24,w2,w219],[w3,w323,w4,w2,w355,w31,w219],[w3,w4,w2,w355,w31,w219],[w535,w3,w323,w4,w2,w31,w219],[w20,w3,w323,w2,w31,w219],[w3,w323,w24,w2,w219],[w67,w3,w323,w4,w2,w219],[w376,w3,w323,w4,w2,w31,w219],[w204,w3,w4,w2,w31,w249,w219],[w135,w3,w4,w2,w248,w31,w219],[w20,w135,w204,w3,w2,w31,w219],[w135,w204,w3,w24,w2,w219],[w67,w135,w204,w3,w4,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_13 : LevelN true s14_T 6 s14_d_6_13 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 462 [16514125213640966879,12948887665097597663,5971626489054375408,12250102495893894334,5971585286961028983,698192438599429622,461460979762399088,803737374659255872,4909269989132055099,1685154725163741665,8206365844818932138,1087106876947964194,4268886749296325813,2450008912500601403,13035834245611512539,13050117417948460740,9379417885335805746,9429249158547663650,16114621283664323180,7784648837365140322,2833246508206665200,16124626053422571431,3310175529001399362,16080146616436303830,15784596353849173314,16725856335105239771,3310744586248445697,17739104326488537318,4254559191867000326,517335297862602267,16097041499582397095,804749152598734434,3474652950218351147,12837229765808837152,16080281056998788721,13992036141895459698,6281954907203273254,16138136824006066399,17758502025315856754,9712042451513407277,9225750139231804300,6129867559834955255,5796941223620483857,17358114950879933151,16097174783973889837,17415904301873151298,12714267288843298746,2367049381895610805,9398127444876209858,18135724013446329055,1958910665665159348,16072826734302207474,3312837853614829698,14773191]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_14 : List (List Nat) := [[w135,w204,w3,w4,w2,w229,w219],[w135,w204,w3,w4,w2,w229],[w135,w204,w4,w2,w31,w249,w219],[w204,w4,w2,w31,w249,w219],[w135,w204,w4,w2,w248,w31,w219],[w319,w135,w204,w4,w2,w31,w219],[w135,w612,w204,w4,w2,w219],[w20,w135,w204,w2,w31,w219],[w135,w204,w24,w2,w219],[w67,w135,w204,w4,w2,w219],[w376,w135,w204,w4,w2,w31,w219],[w135,w204,w4,w2,w229,w219],[w135,w204,w4,w2,w229],[w135,w3,w4,w2,w288,w31,w219],[w236,w20,w135,w3,w2,w31,w219],[w236,w135,w3,w24,w2,w219],[w236,w67,w135,w3,w4,w2,w219],[w236,w135,w3,w4,w2,w229],[w20,w135,w238,w2,w31,w219],[w135,w238,w24,w2,w219],[w67,w135,w238,w4,w2,w219],[w376,w135,w238,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_14 : LevelN true s14_T 6 s14_d_6_14 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 475 [3310457719414154765,7358673842511875495,12615059036006162876,12991015742675737364,6563348136279798805,13346468015313461828,9430335506906110869,17888130791586607349,17907120480531116931,9430279431940923267,6980398648867741546,5081177755609476592,1526140087470403062,15577372062647185844,12935146455296803551,13156616031302069745,16253934018705351061,3310626977793554354,12805285011584129833,2313449100531578289,3310622595089490354,2716333746220371224,15790302137254626015,10583258111052799835,18195350753120955893,8731900994551281709,6564886159195411167,10583207800476556140,10583277823282745785,3312029969895502258,3310622578638019480,13343595680171930793,6581216952983805709,11364377799114679899,10583263804524665370,1277102485596648892,6563348962703510875,12761894120522210067,9430285961941180773,1881057528478510589,16551209897661782811,3203517243215688113,1006462911275336117,2446062382807627594,17926236210369245804,7839342570117065005,2792762193719533088,1977234962358889612,13608501217131469595,5971547573436014001,16299127384011007513,2327036139559762897,3979290188492832,3036072375185251106,13670643795975135906,3313175580180622836,7803485451535010570,15325768228280655691,5457537338522086907,6498118894278205866,82781970766804]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_15 : List (List Nat) := [[w135,w238,w4,w2,w229,w219],[w71,w135,w3,w2,w219],[w135,w24,w45,w2,w219],[w240,w135,w3,w24,w2,w219],[w240,w135,w24,w2,w219],[w135,w3,w24,w2,w32,w219],[w135,w3,w2,w32,w219],[w135,w3,w24,w2,w219,w342],[w239,w135,w3,w24,w2,w219],[w135,w3,w24,w2,w219,w272],[w376,w135,w3,w24,w2,w219],[w135,w3,w255,w4,w2,w31,w219],[w3,w255,w4,w2,w31,w219],[w135,w274,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_15 : LevelN true s14_T 6 s14_d_6_15 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 459 [16578213320098212458,15842275536552747280,2005969766962806269,9259469565035985025,2162417073975123998,6668859256721928927,3036171489385685727,16095451251873425518,15933218311189178530,2948501760175475852,8277340892431249422,16321294407573096142,2432755802929308096,17477396424335016415,2948600920419129901,2020759433778240526,16108404350567690975,9404222467753243314,12889052046655652482,578760392461287428,3311749774037910030,11736257176118622315,12889245992017866231,3039357533726027559,17909458886579456000,7830402888286378797,3317256127121305452,12889171982596836856,7124578259716222460,17429061597348945803,13813349280174174428,13330576362986548735,14041942712981315579,16081278885812964864,10140011483227878338,17782507281586855182,7812776283767069741,2792931255778722527,7820151007487062636,9489663345370793664,16108294226290688223,14466169768520842866,16783524382918623366,9838726882819605202,614398892919721100,7786172088095781552,7826180771682894444,3312053141642068703,2792913658426911932,10126000714719031436,15865603145922429152,3313118789150622431,17878496613862679053,12876601041443826989,3312523830822301698,11736267576608743338,16116027594631810564,5815189115488594370,12804953406812003099,7718637237678749889,50514074023]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_16 : List (List Nat) := [[w135,w274,w4,w2,w31,w219],[w629,w376,w3,w4,w2,w31,w219],[w376,w257,w3,w4,w2,w31,w219],[w135,w257,w3,w4,w2,w31,w219],[w257,w3,w4,w2,w31,w219],[w535,w376,w3,w4,w2,w31,w219],[w376,w543,w3,w4,w2,w31,w219],[w135,w280,w3,w4,w2,w31,w219],[w544,w376,w135,w3,w4,w2,w219],[w376,w135,w3,w4,w2,w229,w219],[w300,w135,w3,w4,w2,w219],[w135,w3,w4,w2,w331,w219],[w518,w204,w4,w2,w31,w219],[w630,w204,w3,w2,w31,w219],[w631,w204,w3,w4,w2,w219],[w632,w3,w4,w248,w31,w219],[w612,w3,w4,w2,w248,w31,w219],[w329,w3,w4,w2,w248,w31,w219],[w238,w204,w3,w4,w2,w248,w31],[w238,w3,w4,w2,w248,w31,w219],[w204,w3,w4,w2,w248,w31,w489],[w20,w204,w3,w2,w248,w31,w219],[w204,w3,w24,w2,w248,w31,w219],[w204,w3,w4,w554,w248,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_16 : LevelN true s14_T 6 s14_d_6_16 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 321 [7607056628774395755,17417884527833553558,3106106862775028781,12744977739739966963,16111894519330188798,16115893442092056002,795814619018600130,7372590174436515643,7374546234640248309,3313121964166688245,3312036692296952666,3312044242844412924,13046729139723463565,16103308878127427958,3310318546903343570,3311951130873689917,11200871949990551481,12795037332393554151,16112169659427913849,8575024146661899410,6213671894343610480,6168059461726999603,12805899472365467904,8877477991097217201,11003304342824990003,13332633131993149881,3110713634288284081,11064072788260784983,15194914901223642127,12806339518375210491,3310388915515537329,12790173322371763181,2174659052292629656,16347862440708691339,13173555964009989778,18434041532083280696,4480514843324022045,14508792476188599007,3]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_17 : List (List Nat) := [[w376,w204,w3,w4,w248,w31,w219],[w204,w3,w4,w2,w375,w31,w219],[w633,w204,w3,w4,w2,w31,w219],[w204,w3,w4,w2,w248,w229,w31],[w507,w204,w3,w4,w2,w248,w31],[w274,w3,w4,w2,w248,w31,w219],[w20,w3,w2,w248,w31,w219],[w3,w24,w2,w248,w31,w219],[w3,w4,w554,w248,w31,w219],[w376,w3,w4,w2,w248,w31,w219],[w376,w3,w4,w248,w31,w219],[w3,w4,w2,w375,w248,w31,w219],[w633,w3,w4,w2,w248,w31,w219],[w482,w3,w4,w2,w248,w31,w219],[w3,w4,w2,w248,w229,w31,w219],[w280,w204,w4,w2,w31,w219],[w204,w3,w4,w2,w316,w31,w219],[w319,w553,w3,w4,w31,w219],[w319,w329,w3,w4,w2,w31,w219],[w319,w20,w204,w3,w2,w31,w219],[w319,w204,w3,w24,w2,w31,w219],[w319,w204,w3,w4,w2,w229,w31],[w507,w319,w204,w3,w4,w2,w31],[w552,w204,w3,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_17 : LevelN true s14_T 6 s14_d_6_17 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 305 [13350669696057565417,12805339441439583733,6786358952052484849,10474072685820360113,809253251775510873,13057412511657827131,13186670425725969656,17415472748454159704,1985575001912434618,12550952417717324571,3310393934946704253,1777263413683216318,10055298938005484032,17162647206019144475,18438545131923913867,13178340715927984514,10588770998909751528,13703882713331184985,16108066029887025887,15194988714908316914,17500845207631017902,17613347183818321397,2008093052041658157,11040965597251387393,7606348828910380595,3312317059341416854,7908090012702531487,6615556926335293861,5408432632026076598,16109861282575268235,1657801540367916176,5723224048005935839,18226875948758665402,16131662906356834106,6565107925427027842,17500716769918170545,804749170853228030,10055222065959678763,13310585512314470517,13985804532462001]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_18 : List (List Nat) := [[w553,w238,w204,w3,w4,w2,w31],[w553,w204,w3,w4,w2,w31,w489],[w376,w553,w204,w3,w4,w31,w219],[w300,w204,w4,w2,w31,w219],[w204,w3,w4,w2,w529,w31,w219],[w20,w612,w204,w3,w2,w31,w219],[w204,w3,w4,w2,w548,w31,w219],[w329,w204,w3,w2,w21,w31,w219],[w20,w329,w204,w3,w2,w31,w219],[w329,w204,w3,w24,w4,w2,w219],[w329,w204,w3,w24,w2,w219],[w67,w329,w204,w3,w4,w2,w219],[w329,w204,w3,w4,w2,w229,w219],[w329,w204,w3,w4,w2,w229],[w3,w4,w2,w548,w31,w219],[w329,w3,w24,w2,w219],[w376,w329,w3,w4,w2,w31,w219],[w491,w204,w3,w2,w31,w219],[w204,w3,w4,w2,w405,w31,w219],[w20,w238,w204,w3,w2,w31,w219],[w238,w204,w3,w4,w554,w2,w31],[w376,w238,w204,w3,w4,w2,w31],[w20,w238,w204,w3,w2,w31],[w258,w204,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_18 : LevelN true s14_T 6 s14_d_6_18 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 381 [10602715511412093540,13120309291809571807,10849738709467215715,15937669232408794729,4553207357308901753,1971040728930170808,278950161174992023,5890377219400906179,4629127451890717082,5782049865048203824,13200643352363399439,11212689227309757873,12887936239736150935,14825201403631972045,13294694231128901318,12759188070154972657,17396398309601768885,4465767176080429117,13587771764398733920,16083439614846243260,12815874529861940227,17705264020145239477,12948050807884438416,12281796735356404656,9951292832779773111,2378155726518893326,13969904023207000193,9945038177754536735,12703251430701275982,2453090409629292289,1021741813953860388,945176359365560943,16073694532390293057,17956579894176821730,5314315688463098753,2645183400897278612,1018854915528778290,17455497357254861659,16347945573939273789,17456314024148066194,2224189]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_19 : List (List Nat) := [[w258,w3,w4,w2,w31],[w20,w204,w3,w2,w31,w489],[w71,w204,w3,w2,w31,w219],[w204,w3,w2,w74,w31,w219],[w20,w376,w204,w3,w2,w31,w219],[w20,w204,w3,w2,w229,w31,w219],[w20,w204,w3,w2,w229,w31],[w507,w20,w204,w3,w2,w31],[w204,w3,w24,w228,w2,w31,w219],[w3,w24,w228,w2,w31,w219],[w205,w204,w3,w24,w2,w31,w219],[w205,w3,w24,w2,w31,w219],[w240,w204,w3,w24,w2,w31,w219],[w204,w3,w24,w2,w32,w31,w219],[w204,w3,w2,w32,w31,w219],[w204,w3,w24,w34,w2,w219],[w376,w204,w3,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_19 : LevelN true s14_T 6 s14_d_6_19 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 452 [1242413040363512294,1446745307901727711,1307473115825693726,17453070482581361122,2720961774188949565,3580892815937395470,1009290108923294491,16077317637570692063,13096717482397383794,12803766958224781537,6665336433243007745,1953279069807909707,12912296985169245020,3312137900834468273,17798789172700569503,6570247949360529725,12912298836880372507,2427921441676725761,13092445366537837403,3581244763464937905,3594347505383623438,8087899021765590515,4184933812543549747,17513145116547694067,16102354341772517269,4463317134167358834,17308411934065024913,12488265219075710509,17441046161170190094,1431922268516114749,17510626465542091583,4036315530921218365,1431919359969039071,16085464921453490233,17560582166965823856,16115551703057773117,13723276854418587089,12912985473125264885,3871249459161461559,13992880902304572383,1205579174558031678,16072065305806036760,568261742451096595,4466761169657930719,11690780385069990034,17432504236791901681,3310202704192848445,17294299451717786430,16069756061415891517,17910883822813806899,15122835877782069309,4463687217794904498,3310621277229357875,3683411454233656201,3737743318918197471,4464813113913589236,16230401771851946867,16076587596880618463,1160551075949951283,2430311982245983665,17013451591536155419,1950355625745445403,12623010321510642655,4463080299768790513,232263133618096]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_20 : List (List Nat) := [[w204,w3,w24,w2,w229,w219],[w204,w3,w24,w2,w229],[w204,w3,w4,w2,w385,w31,w219],[w3,w4,w2,w385,w31,w219],[w403,w3,w4,w2,w31,w219],[w204,w4,w2,w30,w31,w219],[w202,w204,w4,w2,w31,w219],[w62,w204,w3,w2,w31,w219],[w415,w204,w3,w4,w2,w31,w219],[w544,w204,w3,w4,w2,w31,w219],[w67,w204,w3,w4,w2,w229,w219],[w67,w204,w3,w4,w2,w229],[w204,w4,w2,w634,w31,w219],[w555,w204,w3,w2,w31,w219],[w376,w204,w476,w4,w2,w31,w219],[w204,w476,w4,w2,w31,w219],[w376,w280,w204,w4,w2,w31,w219],[w204,w3,w4,w416,w2,w31,w219],[w376,w204,w3,w4,w2,w229,w31],[w204,w4,w2,w229,w31,w227,w219],[w204,w4,w2,w31,w227,w219],[w300,w204,w4,w2,w229,w31,w219],[w204,w3,w4,w2,w31,w331,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_20 : LevelN true s14_T 6 s14_d_6_20 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 515 [887171940505303091,1509604253781372344,17527444823536099807,7151136964029203423,3737762351418323507,17383325099974603037,3310624435621405663,1918794788928413534,1275388562309853722,15785646517829628479,4890667568807010081,17542433130976064019,16076543581025427773,4464832917376447555,7317037176931965827,10079616850584100383,17417705897307343755,13310855690942387005,13371664156722702968,8838219210899567536,11245237140851496121,12876384089449139067,91553993976231202,11762822939365491728,7318655488620598306,10441193012346443413,1657453961612014263,12732153024071907249,13056809651125006514,13310585908291393720,4991557507727897009,6588928999873003001,1109079516327926640,1274829880792457458,6994964750701632347,6582873878000509174,6564870661879175963,4794966085643097371,804749127773688865,10055222065959678763,13310586405667668085,2247785513359389105,3311337730637351232,7369039509645697022,4691850045796114212,3399645164614295801,7796820963068676373,16068943646054879323,16374515682277981074,4105016625540258665,17377161011259554833,17610268549310509885,7233926034684150845,6558435088811320378,4476002684401371376,444468873171679]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_21 : List (List Nat) := [[w204,w4,w2,w229,w31,w227],[w300,w204,w3,w4,w2,w229,w31],[w300,w204,w4,w2,w229,w31],[w204,w3,w4,w2,w229,w31,w331],[w3,w2,w74,w31,w219,w489],[w20,w392,w3,w2,w31,w219],[w3,w2,w32,w31,w219,w489],[w3,w24,w34,w2,w219,w489],[w392,w3,w24,w2,w31,w219],[w3,w24,w2,w561,w219],[w202,w4,w2,w31,w219,w489],[w562,w3,w4,w2,w31,w219],[w635,w392,w3,w4,w2,w31,w219],[w392,w3,w4,w393,w2,w31,w219],[w3,w2,w503,w31,w219],[w636,w3,w2,w31,w219],[w280,w3,w4,w2,w288,w31,w219],[w319,w3,w4,w2,w288,w31,w219],[w20,w3,w2,w288,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_21 : LevelN true s14_T 6 s14_d_6_21 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 488 [6598039141814219076,14757191043061248347,7015224738601440689,7009214213653160289,3918769252357894369,2160676547818010895,1747227723685040510,4890643506784483391,2157240007729198515,4465617539857210270,2464789386632452932,13741242477706259371,12732714855165890226,8072458593299542563,13455553584882144053,3596881742672051135,16128584282276037379,17527521425545637056,576552970489164861,15072054893343748867,12322115397455322644,1174783167332161550,12322131515199369232,1306240913632264555,1167285603228651169,3734678137952476707,1333366829140257570,2383021106767467026,2571855450911668353,1288891583577359282,12327684855868034586,1924467690512519595,12733155287590080528,7372861095349892019,17435419852913336565,1704350408792675645,17848697138523798196,14684970367552768915,8209700441698323251,12921917551328048075,16968634569399779006,9286616946063609527,14636287398556695326,12915393444801360843,6043667244545416844,17671092762532457620,13597323016785188893,12914928660216853424,8350615669226271430,87185152]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_22 : List (List Nat) := [[w497,w3,w2,w288,w31,w219],[w3,w24,w2,w288,w31,w219],[w3,w4,w396,w2,w288,w31,w219],[w566,w3,w4,w2,w288,w31,w219],[w3,w24,w2,w264,w219],[w3,w4,w2,w31,w637,w219],[w300,w3,w4,w2,w264,w219],[w20,w3,w2,w264,w219],[w3,w289,w2,w264,w219],[w3,w4,w2,w264,w637,w219],[w399,w3,w4,w2,w264,w219],[w236,w20,w238,w3,w2,w31],[w236,w3,w2,w74,w31,w219],[w236,w20,w3,w2,w229,w31],[w3,w235,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_22 : LevelN true s14_T 6 s14_d_6_22 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 411 [8448175914155293875,17930329710703539039,9132938572230255933,121715422301434851,4463923985217531755,14642059117407231877,12144611563263454003,4463844791905987179,7758105527383739317,7743829199019821879,9348942799188322328,4465463148488038561,9240968313917663429,10910991649506998280,11200664337482906266,12732714871725520795,11994790560594639283,11173002306855070630,1637574401675131319,8149145119770895886,11186511048267795961,16092758612455253895,16365645515216829665,2160707147726855793,16361171419510530014,16786391348631506563,13741300629547400700,868615014319724918,11212624384658880951,7353651924100934519,7727747840108728721,2021537618437432855,9729532180584577463,2544883374270936759,12907862862020600371,3112249795801213697,3873627328590395435,1954059431670362827,7718673551676422835,18176025304414251810,2742112652307324892,6043617663427534044,16077344563168747065,6980540785271632480,17520706737175662066,48440893]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_23 : List (List Nat) := [[w236,w3,w2,w32,w31,w219],[w236,w3,w24,w34,w2,w219],[w236,w3,w24,w2,w229],[w3,w4,w404,w2,w31,w219],[w236,w4,w2,w30,w31,w219],[w236,w202,w4,w2,w31,w219],[w236,w67,w3,w4,w2,w229],[w236,w3,w4,w2,w229,w31,w331],[w491,w3,w2,w405,w31,w219],[w491,w567,w3,w2,w31,w219],[w519,w238,w3,w2,w31,w219],[w238,w491,w3,w554,w2,w31,w219],[w376,w238,w491,w3,w2,w31,w219],[w3,w2,w520,w31,w219],[w568,w3,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_23 : LevelN true s14_T 6 s14_d_6_23 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 421 [16083199671022924211,17610164380588962659,14212788887855060541,3726999995637787443,16649230793107891131,3941606515125504971,1102680097413358559,13029063587570007536,13164268462774042102,4464951797681688838,13167598220614986646,15470164777976669884,6787597398336975668,1625542940207165665,8520233466410966319,11326389949608408291,1108155671405744837,16072004656816173238,1517135567814442083,8819920223959506795,14224153050770106987,16280761907725906626,16145772035539387762,4463386923468186096,6453962701671572118,3195155562410514702,17359425443905705817,16144959891993033664,1305798639407276528,12760493330231683870,16086028770277979830,12840308867692886627,4760880065203647008,16282269665611157854,796610169192795377,14043385979803405132,17524850941988245060,4464405408924845217,1019435356156273415,12619973662335574815,5495745330678737880,17596338066422653919,4464274973949957949,2524054283265977127,3696468751744371678,13217540936957045023,1011918135024085886,8349448863180791266,7700]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_24 : List (List Nat) := [[w491,w3,w554,w2,w31,w219],[w376,w491,w3,w2,w31,w219],[w20,w238,w3,w2,w405,w31,w219],[w519,w238,w3,w2,w405,w31,w219],[w238,w3,w4,w554,w405,w31,w219],[w376,w238,w3,w4,w405,w31,w219],[w20,w3,w2,w405,w31,w219],[w519,w3,w2,w405,w31,w219],[w3,w24,w2,w405,w31,w219],[w3,w4,w554,w405,w31,w219],[w376,w3,w4,w2,w405,w31,w219],[w376,w3,w4,w405,w31,w219],[w3,w4,w2,w407,w405,w31,w219],[w638,w3,w4,w2,w405,w31,w219],[w319,w3,w4,w2,w405,w31,w219],[w3,w4,w2,w405,w229,w31,w219],[w639,w238,w3,w2,w31,w219],[w238,w640,w3,w4,w2,w219],[w376,w238,w567,w3,w4,w31,w219],[w376,w641,w3,w4,w2,w31,w219],[w238,w642,w3,w2,w31,w219],[w71,w238,w3,w2,w31,w219],[w238,w3,w2,w74,w31,w219],[w20,w376,w238,w3,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_24 : LevelN true s14_T 6 s14_d_6_24 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 456 [3696365347522527755,279018065889642511,13024941514786541116,3923725186321396256,4463974461846524275,5900333389086673991,10012105336741972770,16096397593942417228,4254532094299862899,5425495095366431666,8349407949690840354,4264390656441909368,14000603443282670559,4466290858632416809,17526498881141913543,8349407765309085501,16072022484844410046,17344070109164859523,5412802851435681597,1550328198115668449,9502343426849022376,13507385226187981846,6128355731348254948,16111695807992315380,12123115213691205747,1241662352441340132,16124925145576852299,4993183361091368067,6358510497905373771,11214290124775989524,13050919315553851159,8772875594180804087,31889175434658783,12732251376423319463,2676463237459927602,86098680907769600,1492229765949677936,1495499317564902165,4991312972473046193,8142797712104827660,3108823713101062835,5480356837580351426,6650731177199263580,804242134210916834,12690638744640696499,6665332604756821172,6632163930301129907,339089515739394275,13270748332645112875,5425460260336569860,2465091172222848076,17462906717782362955,3678436014397]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_25 : List (List Nat) := [[w20,w238,w3,w2,w229,w31,w219],[w3,w24,w237,w2,w31,w219],[w3,w237,w2,w31,w219],[w238,w3,w24,w2,w32,w31,w219],[w238,w3,w2,w32,w31,w219],[w238,w3,w24,w34,w2,w219],[w376,w238,w3,w24,w2,w31,w219],[w238,w3,w24,w2,w229,w219],[w3,w4,w2,w576,w31,w219],[w202,w238,w4,w2,w31,w219],[w62,w238,w3,w2,w31,w219],[w415,w238,w3,w4,w2,w31,w219],[w544,w238,w3,w4,w2,w31,w219],[w67,w238,w3,w4,w2,w229,w219],[w518,w238,w3,w4,w2,w31,w219],[w518,w238,w4,w2,w31,w219],[w555,w238,w3,w2,w31,w219],[w376,w238,w476,w4,w2,w31,w219],[w376,w238,w280,w4,w2,w31,w219],[w238,w280,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_25 : LevelN true s14_T 6 s14_d_6_25 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 517 [2429418221166633183,12759280705013584863,2409177246072877616,10655290369583013650,17330940990250449973,3043091214005987645,1698946884664769450,17428667916681883923,2526837227680567591,10655279490010439548,4275620227064610297,17526764961820188987,4017740665754601789,12817800058920058355,1041421180333538800,3677200356917919218,17521867818083940495,4464399496076470845,11808363159826942967,17628179363850108403,337935096247704125,16090160025768278912,18107649995086625265,12746237235479895883,17459085867140461028,16102970051716151869,149264201708281235,5413645250148177072,2644258552715234066,4464387816745509855,16076060523587371658,17314156885225372323,17518460809837061677,101399094900160829,17371469193523929618,1014077641328865053,1492014404491427315,1609110074392908993,13025448837458431758,5337111955234484403,1925664096735256906,8146496129686651955,5425589674025503575,12732532852095912721,6103702626903401266,1023937678302539783,17800244268547463508,11234860338728176189,1277359400462781399,3952675407323641515,1674763769381958723,5488492795626324053,5418432002299988779,279064878708471091,17586060681765866301,11101317728969256193,895647044905483764,6968158321814790011,9]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_26 : List (List Nat) := [[w238,w280,w4,w2,w31,w219],[w238,w3,w4,w416,w2,w31,w219],[w300,w238,w4,w2,w229,w31,w219],[w300,w238,w4,w2,w31,w219],[w238,w3,w4,w2,w31,w331,w219],[w71,w3,w2,w229,w219],[w20,w274,w3,w2,w31,w219],[w20,w621,w3,w2,w31,w219],[w319,w20,w376,w3,w2,w31,w219],[w20,w376,w3,w476,w2,w31,w219],[w20,w3,w476,w2,w31,w219],[w482,w20,w376,w3,w2,w31,w219],[w20,w376,w280,w3,w2,w31,w219],[w20,w280,w3,w2,w31,w219],[w20,w3,w2,w31,w227,w219],[w300,w20,w3,w2,w31,w219],[w20,w3,w622,w2,w31,w219],[w20,w617,w3,w2,w31,w219],[w3,w45,w2,w32,w31,w219],[w239,w3,w45,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_26 : LevelN true s14_T 6 s14_d_6_26 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 495 [8349439779216285452,12961141586443910642,12961286499240459763,17755357829468470773,16112258733238618941,5464836955054913971,13218517236091969469,4463941015509286389,16130554605262331835,11173966120722984177,4465633626219811227,10655369044843290603,11736344473653347328,137636032290086726,2162827519733762056,7007023838873771912,16369189550115652067,529376044602047664,3682567406454395760,2534131450390915851,8071103965655511822,3310763809302525266,14114109647226882926,12331466056660626465,3626085160999510699,16108024246035415157,14114044505457887347,16069903259610002099,804760108066190531,13166194013737669599,1010696734399751158,17492760722666800095,17902414502509387565,12838367442254629949,6317180840802640506,12696245492506930002,8120191399634943472,65021181151636311,13216775765909991474,12859065422845966198,9377253272079502112,6103031834013797928,12732645916372246535,13076070242637230258,1953190062531760561,12672301122997400439,13814998270876711865,13524322545354071951,13524322533888622043,3106341217079329227,10218861874715935711,17490611614287870139,13532259131873799229,4306531058393867228,14474619770271478322,4466941053439544781,4463317767135545564,1002496356572396]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_27 : List (List Nat) := [[w162,w3,w24,w2,w31,w219],[w3,w24,w210,w2,w31,w219],[w3,w24,w45,w34,w2,w219],[w376,w3,w24,w45,w2,w31,w219],[w3,w24,w45,w2,w229,w219],[w240,w3,w24,w2,w268,w31,w219],[w3,w24,w2,w268,w31,w219],[w314,w240,w3,w24,w2,w31,w219],[w205,w240,w3,w24,w2,w31,w219],[w240,w3,w24,w335,w2,w31,w219],[w3,w24,w335,w2,w31,w219],[w240,w3,w2,w32,w31,w219],[w240,w3,w2,w31,w219,w342],[w240,w3,w24,w34,w2,w219],[w376,w240,w3,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_27 : LevelN true s14_T 6 s14_d_6_27 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 520 [16112765711314628784,17359708269914996947,17524020580530760973,4466965832166092093,15979861764529233036,797331829539725085,16073947335485360945,4463923959430195618,4464426085415789468,2888447691004645405,4463932735109283314,15071332582396322173,10220963507143184157,4252104012259909390,1014666083186040080,16072112584589655544,1933134002684558275,16081817787939040760,17402807128688762898,14114054630283988029,1333648781647671567,15569842315158565179,17420081885673275677,16071959567471033101,15402733705751297954,2017806195698299336,10217891238239773407,10164827565517310861,10389225760431005468,2063408099022019612,18248008716343258026,1165852994034525151,1004797260961135489,12771631508777573464,4066996303383348097,2179163545268331487,17600313415559239667,1381248222507512381,1023864345217720075,3310285504536850955,12450814683678485553,1202710699276743391,3739077457250849759,17646192964168584691,1007267405018234173,7943772714865044173,15266922020730622175,12826282648779223499,1004549128488751563,4463968984326941672,3310639487890758718,9335467187846242113,2020721173853298460,4674611622385517000,12732179602092532160,15050901324157500912,3332086741451214334,17893133309762015795,3612137102908583181,16419911833242975729,806711741219308427,4465545795953854475,2584786642810210526,2918640895277716693,17298075601024728568,9807857575861913600,2305348194915771359,2251236674200616445,581162211933634033,1261302571]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_28 : List (List Nat) := [[w240,w3,w24,w2,w229,w219],[w243,w3,w24,w2,w32,w31,w219],[w243,w3,w24,w2,w31,w219],[w3,w24,w2,w32,w107,w31,w219],[w314,w3,w24,w2,w32,w31,w219],[w163,w3,w24,w2,w32,w31,w219],[w3,w2,w32,w31,w219,w342],[w239,w3,w2,w32,w31,w219],[w3,w24,w34,w32,w219],[w3,w24,w2,w211,w32,w31,w219],[w3,w24,w2,w211,w31,w219],[w362,w3,w24,w2,w32,w31,w219],[w362,w3,w24,w2,w31,w219],[w3,w24,w2,w32,w229,w219],[w243,w3,w2,w32,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_28 : LevelN true s14_T 6 s14_d_6_28 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 494 [865499330670236040,17431287077501091320,1261820856702803517,17572907624917512072,11402535790748496518,13900421994396905704,17870858368940290321,16100700685529480253,10321671038599821299,12810492299825303775,795730519891250896,17449746370573045632,1295834874383663677,16103515448920632590,8868145183552567843,18090938889667862395,14470768456876674877,17305945908315027905,3310902365637570365,16068929205788991360,2233979685148149120,2887616113116164225,2379271849105159135,3313510092400095697,17519088281019424176,810733642139775053,2090567649809931531,2146952450191412723,3243439458986511864,216929431647912835,16358124104154286859,12898365215428588240,3310938133401436930,12734406092983688353,17881839133721985744,9359447930784547853,16086297015905963507,5615994094900607219,4463083727612010256,17429188943668502570,4180711549227208781,8092394606236315659,11591992983432327179,17558477195538545374,3313192199267713597,12466161325181231019,12901407634907738288,16117554287370875648,12704083535823670532,11551155985337929955,15128629422101147871,12746295588153515810,17560586839890240211,15776905250078961741,9359374122761401133,1359815088227009503,5616481513870671355,16177070615415355393,9813598861614656384,9237129678253215219,16393688543757917982,792894239759265793,12752148756744417567,16112205976770048224,16135813973394275875,1504127376378748178,16946477017848696310,1292849109198320607,16135677619506712557,8912895039532758736,18020273824187552991,176]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_29 : List (List Nat) := [[w3,w2,w32,w107,w31,w219],[w314,w3,w2,w32,w31,w219],[w163,w3,w2,w32,w31,w219],[w3,w32,w31,w219,w272],[w3,w2,w211,w32,w31,w219],[w3,w2,w32,w31,w219,w367],[w250,w3,w2,w32,w31,w219],[w362,w3,w2,w32,w31,w219],[w3,w2,w32,w229,w219],[w246,w3,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_29 : LevelN true s14_T 6 s14_d_6_29 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 444 [13813080699388759739,15964202930552756447,18136503515229392571,16123253845880094221,3098682163893878036,4302047386346512315,16121499417247229151,4463562169328399124,1004549128501050317,5616886159606754152,13527460116786256946,12889051798378390751,2045282882050179535,8871062182927171807,14493955251531883743,52651264190430129,18089166260359860155,1061620592852842496,16072990764664651999,3737983272577004580,1004936993983822771,9803768099635116936,18168892175484633311,8164458493573583437,803012246886880479,4550006913030610734,3809818650254110750,4468418601917558320,16302450258723298819,16123253884368248763,17596653481190153252,3461899556221904445,3473646622390562992,545181309532582829,11592033732969103533,3809954772246461150,15768849278795903797,8236512062056050161,5616959938883673885,2104187413923050371,12744993766203274014,16380522017387756730,3470870906363851472,12683160530802380336,3521877225090255664,3313366054804721144,8133362723457392418,10308235094002511355,16408599124266913271,18211632963474886129,3809828908047780728,3809970221666399036,15784537114624601661,3310949281025698603,16081741076810227506,15784539664587896002,4849799361207525165,3809978549347241459,18020273245996843742,17933982398603530829,17875998515283358541,3707375045897590317,1011058641370309599,1006569924073768159,4962742823856168825,16204881591191003012,17673496031807976240,16072970559821992493,4404012508626691652,10439162780734848863,14042066380344226041,2327782541763671478,6600322084551772979,864308723]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_30 : List (List Nat) := [[w246,w24,w2,w31,w219],[w327,w24,w2,w31,w219],[w3,w24,w34,w2,w219,w342],[w366,w3,w24,w2,w31,w219],[w3,w24,w2,w229,w342],[w239,w3,w24,w34,w2,w219],[w239,w3,w24,w2,w229],[w3,w24,w2,w30,w219],[w24,w2,w30,w219],[w415,w3,w24,w2,w219],[w274,w3,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_30 : LevelN true s14_T 6 s14_d_6_30 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 375 [15727941626740593123,6589040655462364595,3329009906425218271,17802663691132462027,17535660382378581872,2387209142292173901,5616887178620703265,4962707180301116224,4465352097791155742,17906405437583187886,15081741809263408205,9354232386921188852,577825158267948334,2090180491997403144,12908809609327861640,3112844082538295472,12731723614402963997,4090076730444608256,2104248712791645981,3310267896973878045,16084681794559417730,2175775421812849988,5548699814018935688,4674604750443098248,10287311749100261384,16077434319332988127,1046190709063714880,9359432468815476971,4463323041803395971,15646313469648627964,16321799898764623490,3737751158864625136,16302470077920251434,5618509150855368178,7299756850587672645,17903301596133851618,5617642767199503693,16115372545897525893,10184010038887000916,4674724653535483103,15267062964069376136,15795213638211354104,17892101895028077780,1945752060770377728,9801607336133623835,13529621550972739585,17459877072423628273,3511970214115]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_31 : List (List Nat) := [[w3,w24,w2,w643,w219],[w319,w376,w3,w24,w2,w31,w219],[w376,w3,w476,w24,w2,w31,w219],[w482,w376,w3,w24,w2,w31,w219],[w376,w280,w3,w24,w2,w31,w219],[w280,w3,w24,w2,w31,w219],[w376,w3,w24,w364,w2,w31,w219],[w3,w24,w364,w2,w31,w219],[w362,w376,w3,w24,w2,w31,w219],[w376,w3,w24,w416,w2,w219],[w3,w24,w416,w2,w219],[w376,w3,w24,w2,w229,w219],[w3,w24,w2,w229,w227,w219],[w3,w24,w2,w227,w219],[w300,w3,w24,w2,w229,w219],[w3,w24,w2,w229,w331,w219],[w3,w4,w2,w587,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_31 : LevelN true s14_T 6 s14_d_6_31 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 447 [135996954845774312,2198803918962745472,16080680856633082016,2760131189386709986,2478351119289530175,1949264723716206955,7268533288031315167,2910696550757769654,17970734065754437439,1978201072002639437,7268763954034564875,49750035862076926,9801888811115577395,7723460029174448416,11808349359854247694,5617878485368747705,17425284509954435863,5617101300214802253,3255523990428316215,807020863612276211,4320905780811991859,12818120974829400123,3257211173230260272,17610445867254576351,17470834635672880717,5616235359333009229,5570392755597926231,3737739211963623424,9816590077549401308,16186184039080910907,4049722828894881015,16097921098595606752,3653175778226338402,9303877307703025411,17357190866659323377,17531933980878693181,9749714747355464328,11664755644916893867,16316328084085354778,16353482789606272498,4465323763324739458,8428491160579910412,13208964386598826232,16762928508399209978,137480794920144368,11610579809238480095,3665659584778013978,17312926739293802880,1463102135205704765,5616326143685080040,17425040424704014471,2616011435743855677,8421458658894145536,5001445584440798727,12848241001740771173,7299755706628157624,12254550435490910690,70721]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_32 : List (List Nat) := [[w4,w2,w587,w30,w31,w219],[w588,w4,w2,w30,w31,w219],[w202,w3,w4,w2,w31,w219,w594],[w202,w3,w4,w2,w593,w31,w219],[w3,w4,w2,w593,w31,w219],[w403,w202,w4,w2,w31,w219],[w202,w4,w2,w31,w219,w594],[w644,w202,w4,w2,w31,w219],[w202,w4,w2,w593,w31,w219],[w403,w415,w3,w4,w2,w31,w219],[w415,w3,w589,w4,w2,w31,w219],[w464,w415,w3,w4,w2,w31,w219],[w415,w465,w3,w4,w2,w31,w219],[w465,w3,w4,w2,w31,w219],[w577,w3,w4,w2,w31,w219],[w67,w3,w4,w2,w227,w219],[w448,w274,w3,w4,w2,w31,w219],[w550,w3,w4,w2,w31,w219],[w482,w319,w3,w4,w2,w31,w219],[w319,w376,w280,w4,w2,w31,w219],[w319,w376,w3,w4,w248,w31,w219],[w376,w3,w4,w2,w316,w31,w219],[w319,w376,w3,w4,w2,w312,w31],[w319,w376,w476,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_32 : LevelN true s14_T 6 s14_d_6_32 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 457 [5616309941744380082,12793399111039705733,16434832408787939560,16280761907631415793,16145772035539387762,5616308428075033072,1030795510443795093,6455370298392537361,5425514067323883857,17963534437125459813,5492996588529842624,13020945275414317883,12877795296237868116,13351931548498703730,16667254939767642295,17949970955372297113,13903944724868554688,8841996719764217515,6303084733863465072,11149073816659384620,13166192914612358926,5458638402405844166,13207733624390089035,5416563116784923842,5425033254301644107,598409567945131231,5239664575339880340,9574534907950105823,10428539400004596401,12210778461433302587,13665011527132346638,12733776998551696071,8473158807985382329,8749217570362391209,1695739119405078393,1661829462955908984,6312658424923480491,5618688154130295317,12733662120580445958,7396713420372405152,18162447164294739834,2904249670536038299,16094193402316644123,3399637309872534258,13423424562268753397,17348392526497822465,5617283308501420109,1007112097725865848,52425]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_33 : List (List Nat) := [[w319,w3,w476,w4,w2,w31,w219],[w319,w476,w4,w2,w31,w219],[w319,w544,w3,w4,w2,w31,w219],[w319,w3,w4,w416,w2,w31,w219],[w482,w376,w476,w4,w2,w31,w219],[w280,w3,w476,w4,w2,w31,w219],[w544,w3,w476,w4,w2,w31,w219],[w3,w476,w4,w416,w2,w31,w219],[w376,w3,w645,w4,w2,w31,w219],[w482,w376,w3,w477,w2,w31,w219],[w376,w3,w477,w2,w31,w219],[w482,w376,w3,w4,w405,w31,w219],[w482,w376,w3,w4,w2,w478,w219],[w482,w376,w3,w4,w2,w480,w219],[w376,w3,w4,w2,w480,w31,w219],[w376,w3,w4,w2,w480,w219],[w482,w376,w3,w4,w2,w301,w31],[w482,w376,w280,w4,w2,w31,w219],[w482,w280,w3,w4,w2,w31,w219],[w482,w280,w4,w2,w31,w219],[w482,w544,w3,w4,w2,w31,w219],[w482,w3,w4,w416,w2,w31,w219],[w544,w280,w3,w4,w2,w31,w219],[w280,w3,w4,w416,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_33 : LevelN true s14_T 6 s14_d_6_33 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 230 [18051799051643946207,16140388647061928013,2035060254259869316,10439287690660832479,16100450065147886796,17538388070390275716,2279097524834661633,1083482887007629904,8361620542381819578,9574496101885955568,5616996846452732594,5617841271857274697,3508903032523801640,5616895966453371251,10727477821407710345,10727478989710511609,17416784587791093243,9198969422451042637,16084691829263385018,16072103381930209444,1256533375731057060,16085254739756788535,16100974817891861380,5425554521123059024,17772575410621883615,1005627975758740045,5617559797893898069,9965889944254789065,4728700710047506324,16099094668741477599,18060805706895795364,16120720613665913421,4466890092686736804,11880260856515452808,16139297970718725112,4463829051006382260,8792217578583154492,8769833245370419099,13033162668152418331,17799528062844434869,645553285965]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_34 : List (List Nat) := [[w376,w304,w280,w3,w2,w31,w219],[w376,w304,w3,w2,w31,w219],[w376,w280,w3,w4,w2,w419,w219],[w376,w306,w280,w3,w4,w2,w219],[w376,w306,w3,w4,w2,w31,w219],[w376,w306,w3,w4,w2,w219],[w304,w280,w3,w2,w31,w219],[w280,w3,w4,w2,w419,w219],[w306,w280,w3,w4,w2,w31,w219],[w306,w280,w3,w4,w2,w219],[w306,w3,w4,w2,w219],[w280,w3,w4,w2,w229,w31,w219],[w376,w3,w595,w4,w2,w31,w219],[w376,w577,w3,w4,w2,w31,w219],[w544,w376,w3,w4,w31,w331,w219],[w376,w3,w4,w31,w331,w219],[w544,w376,w3,w4,w416,w2,w219],[w376,w3,w4,w2,w470,w31,w219],[w564,w376,w3,w4,w2,w31,w219],[w376,w3,w4,w416,w2,w229,w219],[w564,w3,w4,w2,w31,w219],[w376,w3,w4,w2,w31,w227,w219],[w300,w376,w3,w4,w2,w31,w219],[w376,w3,w4,w229,w31,w331,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_34 : LevelN true s14_T 6 s14_d_6_34 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 346 [5616762400131744991,16109572888942927739,16999807909679202180,3718651624415269879,5616187607635343679,10418197686098649003,10037955898732819679,16081007828960323248,7740893876810808164,11203172799786311575,5617878469657556891,11808284557603823579,4681127616067620351,6043684720832941931,10660918522281348597,17392677011592244119,8907761161309493545,678652381169239263,12961246937453983417,16115769216752596917,8421615542971383652,11059464431180625840,10688132182344375191,17985265518566766955,8659988617608522557,3312797299332802439,8880518695585320847,17586346498246286199,17500820614168419224,5616769065912061435,13033304091938522344,5964137654553114292,11212656087642605312,16157513929323765504,16091449776890785264,8091445384108311236,10847948800121580337,5617396836488574112,10500717830189315884,8726699869828786810,4630702658187542775,3098946724023890634,6301907686958111075]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_35 : List (List Nat) := [[w3,w4,w2,w31,w227,w331,w219],[w261,w3,w4,w2,w229,w31,w219],[w261,w3,w4,w2,w31,w219],[w3,w4,w2,w391,w229,w31,w219],[w300,w3,w4,w2,w31,w331,w219],[w300,w3,w510,w2,w31,w219],[w300,w3,w4,w2,w391,w31,w219],[w3,w4,w2,w391,w31,w219],[w452,w3,w4,w2,w229,w31,w219],[w452,w3,w4,w2,w31,w331,w219],[w452,w3,w4,w2,w31,w219],[w3,w4,w2,w31,w331,w603,w219],[w234,w3,w4,w2,w31,w331,w219],[w526,w3,w4,w2,w31,w331,w219],[w605,w3,w4,w2,w31,w219],[w617,w3,w4,w2,w646,w31,w219],[w3,w4,w2,w646,w31,w219],[w606,w3,w4,w2,w647,w31,w219],[w606,w3,w4,w2,w31,w219],[w3,w4,w2,w647,w607,w31,w219],[w608,w3,w4,w2,w647,w31,w219],[w609,w3,w4,w2,w647,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_35 : LevelN true s14_T 6 s14_d_6_35 := levelStep_fast (nl := 1002) (nx := s14_x_5) (decHints s14_P 344 [16112546604689601247,6431158187796232308,5619159587184290560,12733158677830492055,4640398296047727539,4890664739283418612,7736144002308602300,6651244471406690629,11176037814885439232,11355479974996319095,8641057394962380695,8920291628599974783,6455563580024420487,8761642512345718635,17439028117002171765,14186122271473261373,7726782351634641848,4972262475038169451,507909361591705466,5618711460947615559,6301955602596469180,1049815167179745943,16089889082856643451,17841972036437408964,5619864374575389773,16088602654610529260,15339073851871854020,4903077744510808240,2399051104041638561,7307536906006367249,12804772451354522037,322487199715719569,1025572429656575479,8723095849956061369,13166193081293563479,8722517501319968694,17623382348583952816,11597]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_6 : List (List Nat) := (((((s14_d_6_0 ++ s14_d_6_1) ++ (s14_d_6_2 ++ s14_d_6_3)) ++ ((s14_d_6_4 ++ s14_d_6_5) ++ (s14_d_6_6 ++ (s14_d_6_7 ++ s14_d_6_8)))) ++ (((s14_d_6_9 ++ s14_d_6_10) ++ (s14_d_6_11 ++ s14_d_6_12)) ++ ((s14_d_6_13 ++ s14_d_6_14) ++ (s14_d_6_15 ++ (s14_d_6_16 ++ s14_d_6_17))))) ++ ((((s14_d_6_18 ++ s14_d_6_19) ++ (s14_d_6_20 ++ s14_d_6_21)) ++ ((s14_d_6_22 ++ s14_d_6_23) ++ (s14_d_6_24 ++ (s14_d_6_25 ++ s14_d_6_26)))) ++ (((s14_d_6_27 ++ s14_d_6_28) ++ (s14_d_6_29 ++ s14_d_6_30)) ++ ((s14_d_6_31 ++ s14_d_6_32) ++ (s14_d_6_33 ++ (s14_d_6_34 ++ s14_d_6_35))))))
set_option maxRecDepth 16384 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_0 s14_l_6_1) (LevelN_append s14_l_6_2 s14_l_6_3)) (LevelN_append (LevelN_append s14_l_6_4 s14_l_6_5) (LevelN_append s14_l_6_6 (LevelN_append s14_l_6_7 s14_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_9 s14_l_6_10) (LevelN_append s14_l_6_11 s14_l_6_12)) (LevelN_append (LevelN_append s14_l_6_13 s14_l_6_14) (LevelN_append s14_l_6_15 (LevelN_append s14_l_6_16 s14_l_6_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_18 s14_l_6_19) (LevelN_append s14_l_6_20 s14_l_6_21)) (LevelN_append (LevelN_append s14_l_6_22 s14_l_6_23) (LevelN_append s14_l_6_24 (LevelN_append s14_l_6_25 s14_l_6_26)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_27 s14_l_6_28) (LevelN_append s14_l_6_29 s14_l_6_30)) (LevelN_append (LevelN_append s14_l_6_31 s14_l_6_32) (LevelN_append s14_l_6_33 (LevelN_append s14_l_6_34 s14_l_6_35))))))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 755 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := [[w610,w3,w2,w31,w219],[w201,w3,w4,w2,w219],[w490,w3,w4,w2,w31,w219],[w14,w3,w4,w15,w31,w219],[w14,w204,w3,w4,w2,w31,w219],[w14,w3,w4,w2,w31,w219,w489],[w236,w14,w3,w4,w2,w31,w219],[w238,w14,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 373 [12699600347450785291,2248319798718910944,16335083744444571220,2736832969994870353,16054047472705778661,804966688422113126,424758020160568107,16509680624459188750,6876272404988894723,16509680829340173043,16562256315633966599,3106993223500948151,136266882175197214,11441840591056770334,5345554155707820793,7609428723667507604,3110596001277344014,42038265322902907,4735897345709392923,13236563878967197549,1460057651987263921,12352642237940738862,5422172618075980788,6076116944624988702,15058231026914689451,8903865717063259798,11048906396413808943,2970568441211883744,13335388952848470731,4854719392440234742,13164804248816929068,3107007857477203639,1154140087163757582,2244115202129021844,7371026933400605764,7862793762716789807,136370]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := [[w11,w3,w4,w2,w15,w31,w219],[w11,w3,w4,w15,w31,w219],[w204,w3,w4,w2,w15,w31,w219],[w204,w4,w2,w15,w31,w219],[w236,w3,w4,w2,w15,w31,w219],[w238,w4,w2,w15,w31,w219],[w20,w3,w2,w15,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 380 [14105343431037595877,3122228125210371059,5765138265362737957,6853922689428443216,16510955661707971655,5579853558699791280,6864644734788578091,2499499041753869896,72389921497359026,284623231412544572,4904421351224253941,16466838226774278722,5472452181370344464,6939837299456812098,17693397129825816902,5757564461057138498,10020022907603854321,3765891255606678258,10590547818246542066,1781279115381253058,3814921587481162161,17610136968933733396,17598959582512504773,17660850803506356882,1009121186015427682,13920136894482215228,5269532905556807235,4994000592670835009,4630920206007747886,2604856425438973504,2167623352525595108,5066058439995374667,3121756770337166436,16157555415091718923,16153938244958020275,6219227539853757427,503997842300670965,528834796666674]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := [[w3,w24,w2,w15,w31,w219],[w3,w4,w2,w15,w31,w219,w272],[w376,w3,w4,w2,w15,w31,w219],[w3,w4,w2,w27,w31,w219],[w100,w3,w4,w2,w31,w219],[w3,w4,w2,w301,w15,w31,w219],[w3,w4,w2,w301,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 424 [3089488998742036769,1300154770523338225,17928877434784911538,17300824327878315335,1307997726952169539,6193946886776295985,2250676060251226341,8491894510468171,4347030156564831787,7366870427016163808,7366875549152784188,5151840850910659524,16336947643247927054,17746130883612464065,17430370945586316433,13069269453471016293,64524111330673122,7601904027671281438,5787304605239120374,4702689384531820704,4260600115002162689,721264728047087728,1252389309423421966,4270454832120230368,5063750500139401396,4922231945645732319,4746924712199315486,6076579857053049995,12891820145173795044,3671856606695533346,4347093008871523317,4331971640147575140,5142909238017855716,17587705836192686159,4585775525552473092,11813982010587875066,4548954961508282891,2158784609959813354,10082665791402769859,13977116741018000145,2160067661174535023,13954386136136566771,19144179]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := [[w614,w3,w4,w2,w15,w31,w219],[w482,w3,w4,w2,w31,w219],[w3,w4,w2,w15,w229,w31,w219],[w507,w3,w4,w2,w15,w31,w219],[w190,w11,w3,w4,w2,w31,w219],[w190,w3,w4,w2,w31,w219],[w11,w3,w4,w2,w193,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelN true s14_T 7 s14_d_7_3 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 387 [16335164081403127108,4347035972043482048,5169872616358519796,4549168045287025678,9168274138590233635,4688498339967407129,12989423916757027614,5353269108545962160,3306948295926079252,5412787862857813790,1009087920778201916,16160958216223670593,1256505521708855569,734332117406420379,8579603925702674047,11530363674837324820,1632537555651461390,1027120040673263974,400023406609166652,16074409500107740752,17564370604323490625,1228930404518465799,7080185538273741424,3139255930428593761,5330305449017309995,10883280558389573376,11500291297594283423,825204622660947463,15562020703292555280,17406820450564052759,11212691899783176423,17915070858278264855,4614778971611067,5899467060966395397,16081118605571312631,10439432240933833552,15851353331882280688,0]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := [[w3,w4,w2,w193,w31,w219],[w319,w11,w3,w4,w2,w31,w219],[w319,w3,w4,w2,w31,w219],[w11,w3,w4,w2,w31,w219,w223],[w311,w11,w3,w4,w2,w31,w219],[w11,w3,w4,w2,w312,w31,w219],[w3,w4,w2,w312,w31,w219],[w11,w12,w3,w4,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelN true s14_T 7 s14_d_7_4 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 476 [361696033658378007,13398586000817391370,825204416555576305,16658253591555277751,6982558191335639553,11054527153511855975,10374034574071798943,8867184212473479312,14522412370212394937,12747734456179693808,8570859696707703224,4286032239571302779,10941864210656113593,17478312313234235831,10394193287892242188,9437588347272935819,18358842791673232267,17040474115508239219,10019536221406727035,12370010540320554831,12347167924857650355,893561619657506731,16861265533854597391,5821314963830541995,11893442699770283276,14031468562747947855,15129075107285222064,10347561234870307919,16110659527885633939,9358357845029551985,14684894303984557553,7608077166260599955,7722563487735418006,6349499888299609241,1221817732388572027,5434144957015522671,868335526691856203,791911478341791945,2267595347605108043,10961190304775189695,1128184627840163321,13267025124752683697,5841124864860914143,17334882697473184175,5481155150122778694,13020205469442051916,17751207488225938516,3239655895189899549,13082826204220801999,17634286204185801924,1221514602925001488,1221518663804378891,1085636635879248351,14492008879695656129,3335845237910450975,17712460473524412172,17810080637238163242,5407780184067723048,16334808568463760885,6076775340694904321,4877150189747317694,128880653280]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := [[w11,w194,w3,w4,w2,w31,w219],[w11,w135,w3,w4,w2,w31,w219],[w11,w204,w3,w4,w2,w31,w219],[w11,w204,w4,w2,w31,w219],[w11,w3,w4,w2,w31,w219,w489],[w236,w11,w3,w4,w2,w31,w219],[w11,w238,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_5 : LevelN true s14_T 7 s14_d_7_5 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 439 [2810334517651984608,16211112101401199730,5848816442308894201,288671899952611585,8111055369658274878,10511327573478255114,310754020873735685,16158919889537417412,16179777528448449776,7590358441787006449,17372992019694704982,16806574882743032233,10416817113421492912,8904824422309860697,13369859493281961913,18132019079601966993,8928982186395138956,10765178757326021087,6873042218495743382,8439175173050569464,17768503118607979887,10932905469657712669,16108129784870673909,5412746828897932209,17850227265313153503,18352022637833531370,16933164592236555037,12806180947342831483,17920350112160723144,5382287328596957981,14919411867801895394,16432580807446441802,4805940908622279153,10829191184853058859,16931738862707168662,10798257481349737369,16184060855745212895,11044228292464992144,16616516745322312227,12622539277685689488,873126241359206067,16072269677399753183,1459696539088667585,16335088394191777566,311903915041747520,1446469442224690192,17441390829206888260,2186269]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_6 : List (List Nat) := [[w11,w238,w4,w2,w31,w219],[w11,w20,w3,w2,w31,w219],[w11,w3,w24,w2,w31,w219],[w11,w3,w4,w2,w31,w219,w272],[w11,w376,w3,w4,w2,w31,w219],[w11,w3,w4,w2,w229,w31,w219],[w507,w11,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_6 : LevelN true s14_T 7 s14_d_7_6 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 436 [2590120295253539791,1290272080776131058,17729652269318405311,11249413865880188957,17367007460174704468,17434080580073404957,1354738097274871628,1246141532879188466,13973822810582960971,3115131100382046992,17424248859222205707,9358256283099811683,16164181291210186234,16144931045434843827,14636124508337610227,6611811314688901599,16139808084335059038,52287077353320657,2157393480277175809,9358262801060556566,17409993797965831989,98267704202312989,16869913153323794702,922975973003407839,12889439701075566064,16185125594456890370,6192980231001766648,17878710966566002181,10837046142304378636,16525384002547330918,5279220472339283968,135864475836342028,5734579723247337957,5269007507557318351,17650135076209306453,5544091528498672095,5607508532084577743,5819181493299106271,2157230090030567904,23938910847356795,18239006165008234935,3323086007815954911,17359688225944494559,4623405228716251,2159860979056369481,11105298201746464622,17992407774918582751,13385465277031853085,16070251373368118770,868637299814824161,12546448872634893024,16275886758626583007,16109592325368581276,14195444718228262625,765613558971444736,801062253386032652,16144311752799670028,0]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_7 : List (List Nat) := [[w124,w3,w2,w31,w219],[w3,w623,w4,w2,w31,w219],[w12,w204,w3,w4,w2,w31,w219],[w236,w12,w3,w4,w2,w31,w219],[w3,w4,w2,w195,w31,w219],[w135,w194,w3,w4,w2,w219],[w612,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_7 : LevelN true s14_T 7 s14_d_7_7 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 342 [12699600347450785291,3818522458741166560,7841970267707432532,5084315506402274116,12876832231564528852,45212881789170355,4469793072925771493,4941280358619356660,4704379117295128258,2500256786231027265,2180380005133498549,1234420763052622219,15051788775757444301,78017137430617900,14637794173620702478,5536722829305983556,1351658561296346126,721994310679019026,16149368342859304453,4468609916414790419,723582009474775479,16869922448548081424,2179816994559140784,16244773087885533418,16460408096942988865,9159741229325410817,13203270664074004720,5829803193706941299,1015870777910497511,2195987991721611739,16208937818305098008,1586905603867]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_8 : List (List Nat) := [[w625,w3,w4,w2,w31,w219],[w194,w204,w3,w4,w2,w31,w219],[w194,w204,w4,w2,w31,w219],[w236,w194,w3,w4,w2,w31,w219],[w238,w194,w4,w2,w31,w219],[w20,w194,w3,w2,w31,w219],[w194,w3,w4,w2,w31,w219,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_8 : LevelN true s14_T 7 s14_d_7_8 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 433 [12948148758769656225,2157594804359346963,8206017710003380671,16104468607583399905,16256721107851787505,5628921050636022961,2463779171832851065,10439641223483462033,11605951001399861873,4724717538532333838,1245545768347964433,11126733446547890043,5700978317404117526,1269371819934184185,207050930780182166,3314009525322324880,6627343684141637904,13236393480486519519,12804034696316433853,2143065822612676849,1849407838345092059,17327479286444962199,4931882401929969709,16580358377726681873,16103487197450341904,1446801451284043010,16222583624646150676,5410536264841684979,1235678307733343730,17632121594467652114,3130203081007909856,16667266975699529911,3523792952269020673,17428780890378334439,17709564268050918911,23409887755132973,9083592089723149813,135373411196173839,1125354415796117262,2162256637182619134,11592530289756219175,160]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_9 : List (List Nat) := [[w376,w194,w3,w4,w2,w31,w219],[w135,w3,w4,w2,w59,w31,w219],[w3,w4,w2,w59,w31,w219],[w539,w3,w4,w2,w31,w219],[w135,w3,w4,w2,w31,w219,w534],[w135,w3,w323,w4,w2,w31,w219],[w3,w323,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_9 : LevelN true s14_T 7 s14_d_7_9 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 441 [16073804664347886303,10685203258201414402,11164680822337794599,17654201984165732464,1004829823997964424,3318677043766923022,4629946862767312399,3311518113996230880,1359821025526678768,1237909553492918848,1009390017381941472,18143810009617690858,2162854005620293933,17659422546422204933,9308364771784155437,2357385930884448768,176330742322739003,11575342381418274880,1360000423516364544,3314107126608224108,801150214083571953,4661423817208052548,2180343511078794309,16285295862261826645,16243959538650243697,16437605030141119346,4703645735771710496,13911141767848945182,2822149801875615307,8155499341001403889,8133913338965855168,2604324969330614695,13550840079268720116,1217278826493358564,16100982127123883227,8233735300335469586,1258499987623567122,1964205661437445851,14145160002975440372,12733711495910356043,2512905435433066321,8798370613769088507,2512866071621865031,3252408016465426220,8204176603125329329,17450869919842181855,1536375]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_10 : List (List Nat) := [[w135,w204,w3,w4,w2,w31,w219],[w135,w204,w4,w2,w31,w219],[w236,w135,w3,w4,w2,w31,w219],[w135,w238,w4,w2,w31,w219],[w20,w135,w3,w2,w31,w219],[w135,w3,w24,w2,w219],[w67,w135,w3,w4,w2,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_10 : LevelN true s14_T 7 s14_d_7_10 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 432 [17592222208258944500,7369593513793835309,8003791472088628443,4774453436138068233,4931193039067345947,3665684788482559409,4840790303682982178,3310451608844971505,4838030692700851571,1964964035660092127,7225669656087830001,17956659972865678299,1881153206392431405,2814171540194441947,12858023068575129435,2719526403985059325,16370005966748496475,18283980287406488603,14821869582726136877,8267533789786069835,13550945422052437488,14155145630403716209,1217304946744901954,3310465971212313788,3313454518153323076,3335555759445643620,6981726094960227394,2174589790663271524,16322221462845342431,17634905065869225494,802170372629832749,146123388921541303,5899748990599622768,16102377987238810336,17452256894796041250,8371613588274725677,12843001761734097120,3310708818121261187,3312435867727093554,16133070330919856338,3665658113029058370,3310783640208879091,10340637337237450884,17308791286667278346,361695710916134189,11736566409315419399,5796538503061860366,16297954306581127280,3665722486313457431,4470177631043772190,1966567]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_11 : List (List Nat) := [[w135,w3,w4,w2,w31,w219,w272],[w376,w135,w3,w4,w2,w31,w219],[w135,w3,w4,w2,w229,w219],[w632,w204,w3,w4,w2,w31,w219],[w204,w3,w4,w2,w248,w31,w219],[w3,w4,w2,w248,w31,w219],[w319,w204,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_11 : LevelN true s14_T 7 s14_d_7_11 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 462 [17303161774474965760,13549063945473528109,17754428589912407142,9159749152454501677,16121907198623989984,17333229391265417554,847486138661750061,45212638547852476,5971690839893234399,4696689618313358844,5291523907012989663,3310352924584324596,3110635908136333334,16097741868149047379,16137292402381094690,6137826828237146690,1053884291547382496,508945100952770417,8509119488612263793,1689019313652068622,16092256408571142007,16121788868120671794,538662889441924674,13548921450688612327,17987035586005183984,7124476008519128621,3310630738278845334,3110596001277344118,672612520937699707,10500591921046196656,1953290221629708653,9668657448998485052,7124502095995045625,18114286556065935801,2159831135620548141,7579350315283111707,16110270800897984060,16104228151026240866,11060266937089146466,1329370130675692255,8277412019590082033,17608946031110073844,7382208527458074418,13759023908701098799,16085798476950925745,10049551606205693026,4286595052823448445,17575246632070602621,12806180947369127046,18046732445936987640,16114365568923131834,13059493323031412082,13961003673291251544,2463612893033763251,3240647992467357075,9725971693172593615,17950101830609115471,11067024035471243309,9430392042008752863,3311978472336272884,120]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_12 : List (List Nat) := [[w553,w204,w3,w4,w2,w31,w219],[w612,w204,w3,w4,w2,w31,w219],[w329,w204,w3,w4,w2,w31,w219],[w329,w3,w4,w2,w31,w219],[w238,w204,w3,w4,w2,w31,w219],[w238,w204,w3,w4,w2,w31],[w204,w3,w4,w2,w31,w489]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_12 : LevelN true s14_T 7 s14_d_7_12 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 409 [10036605233917689227,9430318485854532454,15460688478116297112,6167713959957885644,1945584898407971211,10058824410749043423,9430285948506994873,1984833546509671642,11606253133623167771,9430417919990488985,13382333103662009245,2139651524252268921,15789218144961238905,3312311343370679007,7330190979476741096,16108023619966524230,7224224100484251522,8771243770530981595,8726630473085935387,17707972706543802647,2141760887507733277,17407220740258905276,17360729581985409325,7578983759104133421,8122074396881312731,8731907205767608123,15815087268066447591,1662296783052281623,16689063805251689905,1362206332116197250,11037744050466157019,5675173309200822647,10037277682251783972,7124495728296465428,11664116472217305852,7071154089123275803,1612826525192466214,2370614019676680422,16255793405520378142,2442099200890913345,16581710540689870622,12118616870613491232,4729588164834845153,2757925087109398318,2189279461397159710,130479448545]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_13 : List (List Nat) := [[w20,w204,w3,w2,w31,w219],[w204,w3,w24,w2,w31,w219],[w204,w3,w4,w34,w2,w31,w219],[w67,w204,w3,w4,w2,w31,w219],[w204,w3,w4,w554,w2,w31,w219],[w376,w204,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_13 : LevelN true s14_T 7 s14_d_7_13 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 455 [3135051467946324147,17514196043765915443,3792839585421802029,17830560054419753806,9116094167859021869,10583302524964548635,17460257811821738236,18383122713253239325,16078745610734404319,10583193259987647538,3714092601973651708,4009012265443762911,3310341315095047667,11736303860592074650,8277605317292526396,1791027163363290616,16105878182567193307,3592234166748321938,7718605307579330843,15795018831727024913,3311008903698658015,13957678749880344554,12758894415643029742,15842285998373450173,12815891294856590047,17679287924122476797,16108133087707876141,12282876988080305842,8876023895106629911,12806188625996675257,4524061750843543313,13267476457073074059,1984698868902342129,13308445564000495243,3976105632665792945,5711044208381069575,17015076830131198868,1088576825601863955,8438368388009129650,6562157288242604571,3310625331678681947,10024479584950481379,15793557313435670705,17679217555314973467,1032710298907151108,10055296816736400095,5274679087909051221,4999804327090642827,2579139707222592395,13308976023697878155,12761144048223367608,14552526894099490993,17967484861406416734,3183468913488038957,2139040713546411513,3110633734366047729,18135898040210480979,49291060563861492,5977181505577390815,8012712085068165599,11736288330056392462,1038285051648486901,6603487]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_14 : List (List Nat) := [[w204,w3,w4,w2,w229,w31,w219],[w204,w3,w4,w2,w229,w31],[w507,w204,w3,w4,w2,w31],[w20,w3,w2,w31,w219,w489],[w3,w24,w2,w31,w219,w489],[w3,w4,w34,w2,w31,w219,w489],[w67,w3,w4,w2,w31,w219,w489]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_14 : LevelN true s14_T 7 s14_d_7_14 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 478 [5762124759101454182,8364497439494207754,3702371593581816539,17708962191733816415,5513214618295168045,301175704788130779,2551902695738774502,7331212766465602339,17922288982498151926,3311942039060339674,16094473504159786572,8277364720790272816,11649139720367648244,10583419136794286913,1971199158619846070,12797855749873063409,3313174741538173981,3665668254496539068,1007452676446289334,12818847316649663411,12759738843804143101,1971199825662816493,7002655085622402481,14684884778058933262,12805847961203241395,1959570596383300125,15785570726500567025,16085662561503916257,2007421336476760226,16081845067448523537,12901443705620020674,3076622842479979186,3485543260765171187,3311080527139905195,1216820112522404844,1306362827922092306,18171447463591940401,12831330459783667939,1288906975964238608,5625859956899062048,1376441297138799327,1086560677791875393,12331888438778469910,8147243581660258219,1109762489321697579,3310615588398780758,11646778477259055437,2498129153296175404,8177048605721014547,1301274279490754144,12333972581969013534,12037578712515956961,23830945]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_15 : List (List Nat) := [[w392,w3,w4,w2,w31,w219],[w3,w4,w2,w561,w31,w219],[w3,w611,w2,w31,w219],[w3,w4,w2,w288,w31,w219],[w3,w4,w2,w264,w31,w219],[w3,w4,w2,w264,w219],[w236,w238,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_15 : LevelN true s14_T 7 s14_d_7_15 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 363 [4260602449605451039,1683552348381328306,2679190323219790362,4702115154488898596,17018526762074780646,7980623873094901554,1451328851586165534,4702906219282174996,797831592260034916,15194889041130230706,1517173291089006882,4497458212268092951,18280637656397192715,12732774003546468125,13317952643100650992,13597315500394377696,18406738768288492604,6210412182570478841,12971175423530160863,16126039954272679606,14630854591837583136,15194875984514965307,4376886268961534140,3200700675426148299,7757089637498349163,2190207806856834554,1689389849077552919,8146185792723684730,8122254153481679846,16106969827422287675,7575300317963030754,1290095605396756254,7651169770643968269,16099227578685568862,3327580506964230065,3312276639676055143,1004557039868287806,7939272072884250258,18330888645930942055,16347818337647780865,129149047335]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_16 : List (List Nat) := [[w236,w20,w3,w2,w31,w219],[w236,w3,w24,w2,w31,w219],[w236,w3,w4,w34,w2,w31,w219],[w236,w67,w3,w4,w2,w31,w219],[w236,w3,w4,w2,w229,w31],[w238,w491,w3,w2,w31,w219],[w491,w3,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_16 : LevelN true s14_T 7 s14_d_7_16 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 426 [807036254975897779,4310753213131207435,16101266075550168334,10245111787522241506,17492194116899095011,3329078076904263725,16387240507932664543,3509413464938262002,219281231322472206,12263727300152733171,3544580357757612961,940708896536178958,17357750456646033169,16098994539014110765,17513705338343333090,17837457346246336045,6154017222859363597,3198337411661874703,1084987866540589285,14555121566411200374,3895351310807936498,16081276899010851522,1255215454431392080,13912399968341879596,17727857444486821554,16335135779419289376,12013165873762607344,3943258338693877518,1093297262088579875,1301351373722793570,7715441506872140017,15809441649759482383,12769510799654132198,4693297458479983388,3909932690837684493,4375777961189629899,1287517055833912267,2263955112142625971,16582022890557085362,16446914889709724736,4904670755407474160,3310675820683104991,11249413407375434335,3959472342681141572,3311237205644488179,17429135010704526223,3311293703433090246,3724245956031689897,6198915807]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_17 : List (List Nat) := [[w238,w3,w4,w2,w405,w31,w219],[w3,w4,w2,w405,w31,w219],[w238,w567,w3,w4,w2,w31,w219],[w641,w3,w4,w2,w31,w219],[w20,w238,w3,w2,w31,w219],[w238,w3,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_17 : LevelN true s14_T 7 s14_d_7_17 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 452 [4896221091743080932,3311293703577160510,17610310693378998969,3310722000157089626,2734494073408905935,18387633172701594657,12980544210034291169,1942816478824428612,4667058720882300485,2242796872021439051,806693758924693683,4463945994466296799,4759217523112677920,3476203544315513614,16091429586841062156,16102343251710801411,279034838488513681,17632736864597049032,5705482663443424305,4939112885105505620,17459099160354795750,278964460436365373,1462295776099460283,16089972928403657188,12731986304523967491,1517907942376094496,1270474076837975822,1244141667561325122,2387209582396522772,13695247584465154673,5479510623787171316,17500718989549231915,1019153967347343541,89496687247113715,4466711971415400931,145442458798977536,5472150142229280604,14032123480336458994,17817048424535567861,4027026427689814317,2395335644482317899,1431881946024266547,147223567883386355,3310464589088439793,3598642053793358130,2454792539750863378,3522132771665285665,279001160899182067,1662917955346638015,1431889680155233054,7705]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_18 : List (List Nat) := [[w238,w3,w4,w34,w2,w31,w219],[w67,w238,w3,w4,w2,w31,w219],[w238,w3,w4,w554,w2,w31,w219],[w376,w238,w3,w4,w2,w31,w219],[w238,w3,w4,w2,w229,w31,w219],[w71,w3,w2,w31,w219],[w3,w2,w74,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_18 : LevelN true s14_T 7 s14_d_7_18 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 401 [5410323397716652513,5857791482475975647,4689593776431229457,16234092033268298049,1431945885908164850,16244833437478505260,1016990941070431409,5405453248134136139,278999637876336625,1431885957289888559,6300832932019091054,15109887506399711563,1015916716998570267,16072806870921032207,3310394992117554963,5429359094860215151,17500722433949909263,5428327712168998078,4950664574625860352,16479816993762976735,17632477313828834033,12760024175812420157,3410431216579404980,9436525476337110876,4464232571554964447,4464865079172783954,17514046738634052065,16084591634006379789,16086926038468090866,12318853527447401731,17525451383686553344,3313034005271400437,17371473984615409385,1242541292141904189,112658093683350427,16866393035794682900,4750436774556299536,16233545774703440193,17415665011903442417,1807033148792578365,2167321361632851121,4470686735011877855,12175165062280949936,17933597865053233887,16077289792984887869,4465568481637430434,16192657529245466625,503440048]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_19 : List (List Nat) := [[w20,w3,w2,w31,w219,w272],[w20,w376,w3,w2,w31,w219],[w20,w3,w2,w229,w31,w219],[w507,w20,w3,w2,w31,w219],[w3,w24,w45,w2,w31,w219],[w240,w3,w24,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_19 : LevelN true s14_T 7 s14_d_7_19 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 335 [13034178047605284395,2185286716186931888,16081857444152488416,1034104109096918307,4263513752540482347,17573806471994744363,3737972563679109693,16078763262469160432,17429016688666563379,6002824499122362925,13189759560534056974,802730379805395826,4845293649552074542,11736225462350986743,4465849953783786998,8493924001068896289,16648526578538559232,5797045250239446512,16172459736333046496,2177669499398921844,3317765207259903712,2387489598002368801,12732293050399907602,2513211124997622544,16073663837678546443,2495462732536490547,1310849527589190459,4463979627299421681,1288225077166207443,17312927628351511563,1420887618691732541,12700396733430055135,2178795399009924019,12758147182112228319,16090549975310778848,16073650595180910033,3592234227143249474,3317838175496352014,820849136054059231,9313689295459842062,1820544450735059740,21028632]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_20 : List (List Nat) := [[w3,w24,w2,w32,w31,w219],[w3,w2,w32,w31,w219],[w3,w24,w2,w31,w219,w342],[w239,w3,w24,w2,w31,w219],[w3,w24,w34,w2,w219],[w3,w24,w2,w31,w219,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_20 : LevelN true s14_T 7 s14_d_7_20 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 346 [6070272546700201483,4463187206103632651,4463564476188450724,3315181755439374292,1431920287413195487,49733157377138869,4463314342806228491,16146880143767243525,11545888006266282036,6043590172966169088,17317816061711556147,4463204798356809021,6043713318346284917,16139262729136320010,16192151361946517442,9286173990661881344,18182121565624447935,17362852100934980925,7223195324731360829,18354452626554166539,17501873456271827981,1216837379289191997,13782104523209588211,9442653361154077408,4081402550076859359,4072771248261574702,3726797654038307807,16193320192154725179,3509202622192213808,4036163415576871691,12950287914904533819,11469839268860261088,12181672634099768816,17343557754411677931,16192763787504977213,16999811226966821680,7196532860080787679,16123799227329973944,7196481054109108035,16072553156971552266,265777251100785890,17883232630070065934,3314907119311406653,16099807792869368799,1022664990033589330,194464802963206145,4170389377520808675,11589518806011282176,3768623328]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_21 : List (List Nat) := [[w376,w3,w24,w2,w31,w219],[w3,w24,w2,w229,w219],[w3,w4,w2,w30,w31,w219],[w4,w2,w30,w31,w219],[w202,w3,w4,w2,w31,w219],[w202,w4,w2,w31,w219],[w62,w3,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_21 : LevelN true s14_T 7 s14_d_7_21 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 278 [16077679006110868447,12909354964121227379,6286449433382436336,766421383557501919,1010904043091123978,17789280392282586611,9312866999251981613,2162693200450598112,16132806426036302815,4465327480482335043,3312599002753785751,16083263762801549106,16097340546543910370,9816589394211995747,9673155333188433979,4463120557247028992,5035180882926824071,6075323869991252703,3101620301499935550,3111434717107499067,724527471904793886,308010922991894538,4463114517822563614,17429139816828821670,16509638743929710397,12876832244449194672,10379119346645359184,4464921042727908063,16167454144452615960,16110452147668311957,12961428288468619506,2184776547852767714,4464338125375533536,16335646831746998104,12732718349144841809,2162261213311131827,424958211674190559,30]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_22 : List (List Nat) := [[w415,w3,w4,w2,w31,w219],[w544,w3,w4,w2,w31,w219],[w67,w3,w4,w2,w229,w219],[w3,w4,w2,w634,w31,w219],[w518,w3,w4,w2,w31,w219],[w555,w3,w2,w31,w219],[w274,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_22 : LevelN true s14_T 7 s14_d_7_22 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 332 [5225265644105597919,13276042720851887071,804802015278074667,16501365647509480869,12334780899321307824,12699690339164812815,16509680760746401538,14428960666568572425,31537789014864055,1142497507342228999,137252096958210290,11736576608135153630,436291737319964686,15581882354235240454,2377252852577726695,4471814804023931407,12748069886539138535,5670840363434004962,12876832231564502302,1001239663232660144,5063816466542496270,12948606160162070020,11574497738027611058,17478997272490330368,3312747187357494032,5846761941979696214,12817348245285232702,793725021715674080,17527924946100151582,806397349921628733,3311712200477588427,11104602728277048679,3919650163243105786,17992426004726725811,3312709238248803128,1007877497260531589,14284841649551831934,13308671802931459019,1583462577]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_23 : List (List Nat) := [[w621,w3,w4,w2,w31,w219],[w3,w4,w2,w643,w31,w219],[w3,w648,w4,w2,w31,w219],[w648,w4,w2,w31,w219],[w649,w3,w4,w2,w31,w219],[w649,w4,w2,w31,w219],[w3,w650,w2,w31,w219],[w3,w4,w2,w651,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_23 : LevelN true s14_T 7 s14_d_7_23 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 267 [4878589422079787238,4975988439875891380,5072571667738937870,7053785232245218882,2171054781747028542,8205592012789780966,7434884980555084814,13189763163692982302,136847473726392067,6221342344097697290,424849278873364134,12876832231564633694,45212881789170355,7342308181810238950,5901437355203373854,16509745318718595134,12876832244449194672,13107164455402233424,280734343429510626,5900474064791791166,16590702359871610910,16149435339296366161,809252906259390049,16335090616224493630,4468667173935521361,8159908326]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_24 : List (List Nat) := [[w319,w376,w3,w4,w2,w31,w219],[w376,w3,w476,w4,w2,w31,w219],[w3,w476,w4,w2,w31,w219],[w482,w376,w3,w4,w2,w31,w219],[w376,w280,w3,w4,w2,w31,w219],[w280,w3,w4,w2,w31,w219],[w544,w376,w3,w4,w2,w31,w219],[w376,w3,w4,w416,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_24 : LevelN true s14_T 7 s14_d_7_24 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 444 [1087968905616462815,8277379986179697469,4124716755234831098,6430566113653068767,17335445102502777823,17849945996360489277,17415904179260230900,16302466943259744573,903829945468216287,17839848192048731103,16127666878138329405,1004901198581529491,4463380127141448965,9198951854068444121,3620314395244830199,1050428700265460403,17316586129410305520,12323271345912672829,16491370365328403405,12987045087528365555,11823167711911086915,17429586298033726628,15758624365545128765,665954268675439292,3481528429939969871,4464185700084005151,279012336711491338,16072787022986948085,4464654785026323363,4463229817633644394,16107755151059535017,17565104107236227491,17632924753558874685,13339388583915806609,10655240800864351172,13348097891224510283,17988467121486013407,4464992325520292816,17492770006372150218,17357643787023620413,16093162443910670909,1962989857655356418,11481475605144450015,4773238098877029874,15055942431482445071,13397229198333734188,17848813412257167280,7625402692622043965,12275473339179674729,4465173061623340969,8905027096303982987,14553813157997942713,9430414899069499692,3198186808464611024,17848666784576376699,15057704779225751504,12882180354975710479,13381285006367183558,4465603665000314582,12876841634449514411,4466924175993593650,18200136299677081835,17842025308385946173,17356997119544844320,10655235384895608365,15726002155101437433,4463173857590229431,12961289556193210603,3502392391628504575,4463113470073811755,7281955419313209447,127190407215898710]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_25 : List (List Nat) := [[w3,w4,w416,w2,w31,w219],[w376,w3,w4,w2,w229,w31,w219],[w3,w4,w2,w229,w31,w227,w219],[w3,w4,w2,w31,w227,w219],[w300,w3,w4,w2,w229,w31,w219],[w300,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_25 : LevelN true s14_T 7 s14_d_7_25 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 420 [8277694370450719975,16096135613516739040,267695294471960355,137128923201734478,11574339033505334794,16073809903822102608,11893450707994114483,14114015837644237322,17565128914890000129,3310817386167225405,4463122975829263948,15798053289494642823,8143042501387617541,2167379411589799409,1268939728571272727,1267549927344600987,511065564114284823,6994320506577215233,1633136992346794522,5035551248147696230,2171549123624756244,16332090679216059359,2171777405796223810,17604821996447593185,4466075910607178813,11835989391885755452,11203180057002788426,1165902312105771495,15468200502040254017,16676299424400909920,12406837423622746384,2584799813010178783,17836426326009870776,15051327307462192189,13137245970039206256,12734987735806882739,16113250407773238672,17843720019860960225,8794801515365019181,16111418618395290033,3904041506535708641,8729065801719668631,8769972884229644187,1259239449067720973,8413814183741486775,369]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_26 : List (List Nat) := [[w3,w4,w2,w229,w31,w331,w219],[w3,w4,w2,w31,w331,w219],[w3,w622,w4,w2,w31,w219],[w617,w3,w4,w2,w31,w219],[w3,w4,w2,w647,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_26 : LevelN true s14_T 7 s14_d_7_26 := levelStep_fast (nl := 755) (nx := s14_x_6) (decHints s14_P 315 [14114118770604514800,1360613885670813818,43636520606548703,16149468512583090919,8485871344173320050,46855278485852384,17429064396480866823,14114076920381480477,15266993640045362687,14042016740427046386,11690764918890171896,826376279492172544,13230295571701906331,436202510056119817,7639517884184135178,4703128131142427662,4269606735026996766,16072860264335883076,7233988584246953171,7151137738021562022,8855798779494670626,17694844402574007051,13610405387783068989,12006850008056952657,17998620067082893158,13204104467711127069,13230295040314445305,6802424943068541213,16104095951609248183,16117606762248272083,136829844385037537,4295039261292410686,11592334039537574880,281007300512448672]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_7 : List (List Nat) := ((((s14_d_7_0 ++ (s14_d_7_1 ++ s14_d_7_2)) ++ (s14_d_7_3 ++ (s14_d_7_4 ++ s14_d_7_5))) ++ ((s14_d_7_6 ++ (s14_d_7_7 ++ s14_d_7_8)) ++ ((s14_d_7_9 ++ s14_d_7_10) ++ (s14_d_7_11 ++ s14_d_7_12)))) ++ (((s14_d_7_13 ++ (s14_d_7_14 ++ s14_d_7_15)) ++ ((s14_d_7_16 ++ s14_d_7_17) ++ (s14_d_7_18 ++ s14_d_7_19))) ++ ((s14_d_7_20 ++ (s14_d_7_21 ++ s14_d_7_22)) ++ ((s14_d_7_23 ++ s14_d_7_24) ++ (s14_d_7_25 ++ s14_d_7_26)))))
set_option maxRecDepth 16384 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_0 (LevelN_append s14_l_7_1 s14_l_7_2)) (LevelN_append s14_l_7_3 (LevelN_append s14_l_7_4 s14_l_7_5))) (LevelN_append (LevelN_append s14_l_7_6 (LevelN_append s14_l_7_7 s14_l_7_8)) (LevelN_append (LevelN_append s14_l_7_9 s14_l_7_10) (LevelN_append s14_l_7_11 s14_l_7_12)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_13 (LevelN_append s14_l_7_14 s14_l_7_15)) (LevelN_append (LevelN_append s14_l_7_16 s14_l_7_17) (LevelN_append s14_l_7_18 s14_l_7_19))) (LevelN_append (LevelN_append s14_l_7_20 (LevelN_append s14_l_7_21 s14_l_7_22)) (LevelN_append (LevelN_append s14_l_7_23 s14_l_7_24) (LevelN_append s14_l_7_25 s14_l_7_26)))))
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 186 = s14_d_7.length := by decide +kernel
def s14_d_8_0 : List (List Nat) := [[w14,w3,w4,w2,w31,w219],[w3,w4,w2,w15,w31,w219],[w11,w3,w4,w2,w31,w219],[w12,w3,w4,w2,w31,w219],[w194,w3,w4,w2,w31,w219],[w135,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_0 : LevelN true s14_T 8 s14_d_8_0 := levelStep_fast (nl := 186) (nx := s14_x_7) (decHints s14_P 395 [13059096780939759445,6510697517505623379,13411453978102996741,12894333697676759522,12961428293230719583,6064988747682697698,16146220376931651935,5040892426323304257,12851935419340550837,2368676985078788784,1008279509448836094,10305065795786320866,15273134554857464572,18190024552453513969,89898220020261891,4263514429899212127,18315861442518006571,4584840849168261645,7566574258967533311,12879326285821600703,4825012097011534066,1512769283361379829,17489084780281328191,14914391328631752,5961797424950054699,17349542860580409424,13065142501503226069,4490228515139703731,12789957229525621338,7129726337277645282,5900476237508568564,13203165110977290334,5797812138291497747,6851793721285552122,17575870799663444351,17938175901090877223,4512668363944491440,658052219896822199,2572746298785440895,5832993040035172363,17745985672646895610,11575926715849580289,8643562146618057343,3593725584143821300,8280580375471585797,8001804745325847154,514424739]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_1 : List (List Nat) := [[w204,w3,w4,w2,w31,w219],[w3,w4,w2,w31,w219,w489],[w236,w3,w4,w2,w31,w219],[w238,w3,w4,w2,w31,w219],[w20,w3,w2,w31,w219],[w3,w24,w2,w31,w219],[w3,w4,w34,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_1 : LevelN true s14_T 8 s14_d_8_1 := levelStep_fast (nl := 186) (nx := s14_x_7) (decHints s14_P 434 [4317892027740123366,14059663761370824463,2158121298947813855,15829508715764905459,17852189699035080698,18379169106721967877,5757556764362616816,1142747753555649265,13254346952305678842,13830834899519600575,17365536298931125960,13384676544442470380,12978800647010516413,2606940555050611871,16097013044864099828,2368650825841927489,1004886385563770676,4278620012143633986,5829437919364978479,11594137616876210678,7184286357088432870,16097383845414528571,7396786485523801681,14684884777794228703,3746536788719548147,12928039226997411085,2158292152038329852,17430832773114088373,7309111755715448283,4270454441768957006,1593699561720494578,1328357148817575871,17363557685336676938,6866915234450507250,17587956160023962868,17769498677480226601,428414743033016837,17466654734749345391,18275438018687865112,16407370673979221532,830055072031764656,9175292265796143915,8032724911008903171,10733633673816770804,17883524780456440287,17503806542853442403,18109501695292727175,535659683831024486,8583281166340787771,8205288517982139642,17358313509316534186,17806658195393410500,18284459429126382565,17657298801885492504,12344264024439109113,6200993044802448174,2207578824525340430]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_2 : List (List Nat) := [[w67,w3,w4,w2,w31,w219],[w3,w4,w554,w2,w31,w219],[w3,w4,w2,w31,w219,w272],[w652,w3,w4,w2,w31,w219],[w376,w3,w4,w2,w31,w219],[w3,w4,w2,w229,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_2 : LevelN true s14_T 8 s14_d_8_2 := levelStep_fast (nl := 186) (nx := s14_x_7) (decHints s14_P 376 [17343890974008440304,16864577299906015350,8072145989946772049,17671894749035309867,5899806288841179051,373417937394693098,5900474081330723333,4491638999567425294,13045609597321605600,16517884772214979411,11935635412022410755,6926068102835688709,6075095266672947974,2158040892094095839,1005065263079679608,3098660107721845732,820699716251435231,17358655707373654966,11594137462979684090,2187484841616733413,13065142458822459871,5643484271281394611,13138680295393174954,280663957501268450,656948192441656894,6409345607086764847,18083520266966529567,6971483416856046347,14961134056286375694,3110855880179523059,20254468721303471,3124828979922334575,8205552978765201327,5960073958491598858,7607106871939649616,891453174797940486,16120949303175767287,17503845747670252689,2086696487742644119,8072453805726103984,4674634944800339723,17656844368363724711,11709886199824902429,12218792893271367470,178675366]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_3 : List (List Nat) := [[w507,w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_3 : LevelN true s14_T 8 s14_d_8_3 := levelStep_fast (nl := 186) (nx := s14_x_7) (decHints s14_P 57 [6968804687547789542,3034852573336286779,548202693222093030,16603072112685872479,16864132837914155777,210097011350445667]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8 : List (List Nat) := ((s14_d_8_0 ++ s14_d_8_1) ++ (s14_d_8_2 ++ s14_d_8_3))
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := (LevelN_append (LevelN_append s14_l_8_0 s14_l_8_1) (LevelN_append s14_l_8_2 s14_l_8_3))
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 20 = s14_d_8.length := rfl
def s14_d_9 : List (List Nat) := [[w3,w4,w2,w31,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 20) (nx := s14_x_8) (decHints s14_P 34 [1583612587204877883,3441589520061606703,17560578517303550704,4559325821124098869,3432358453340783611,175]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)

def stop_T : Nat := 1440908115930229248
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,24,26),(2,25,29),(3,1,9),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,10,[0,5,4,1,3],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,10,[0,5,4,1,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,11,13,15,16,18,19,24,25,28,34,35,38,41,45,60],[0,1,2,3,5,6,7,8,12,26,27,29,33,39,43,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,2048,8192,32768,65536,262144,524288,16777216,33554432,268435456,17179869184,34359738368,274877906944,2199023255552,35184372088832,1152921504606846976]
def stop_QM : List Nat := [1,2,4,8,32,64,128,256,4096,67108864,134217728,536870912,8589934592,549755813888,8796093022208,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w31,w219,w653]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [208864]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17005835957779322367
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [9, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 34) (p2 := 39) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128900__k13

theorem PEqualNP.Outside.V_meta_128900__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17005835957779322367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17005835957779322367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128900__k13.upper, PEqualNP.Outside.V_meta_128900__k13.lower⟩
