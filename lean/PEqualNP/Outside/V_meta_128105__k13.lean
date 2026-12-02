import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128105__k13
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
def w2 : Nat := 18446462603027742720
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18374966859414961920
def w5 : Nat := 17294086455919964160
def w6 : Nat := 12297641735351828480
def w7 : Nat := 18216212550151634124
def w8 : Nat := 17361376567555522560
def w9 : Nat := 5787213827046133840
def w10 : Nat := 3689292520605548544
def w11 : Nat := 2459565876494606882
def w12 : Nat := 18229670572478745804
def w13 : Nat := 3472328296227680304
def w14 : Nat := 187647121205930
def w15 : Nat := 768438411859724970
def w16 : Nat := 12144141700101089416
def w17 : Nat := 18062513142518968320
def w18 : Nat := 6148820867675914240
def w19 : Nat := 12297817657212313600
def w20 : Nat := 17216961135462248174
def w21 : Nat := 12249977906276641280
def w22 : Nat := 67555025218437360
def w23 : Nat := 18062524867779689130
def w24 : Nat := 9838301035402668714
def w25 : Nat := 17216923606038006988
def w26 : Nat := 11574427654092267680
def w27 : Nat := 18229723555195321596
def w28 : Nat := 9838263505978427528
def w29 : Nat := 1152640029898506240
def w30 : Nat := 12659337080509235200
def w31 : Nat := 5787390436101386480
def w32 : Nat := 922126094231669964
def w33 : Nat := 18446726485818470400
def w34 : Nat := 723578337436019370
def w35 : Nat := 13889313184910721216
def w36 : Nat := 18084954904991541930
def w37 : Nat := 18446687779573189836
def w38 : Nat := 47851476196393130
def w39 : Nat := 17524614461899665408
def w40 : Nat := 230528005979701248
def w41 : Nat := 17908837185407744136
def w42 : Nat := 3472275313511104512
def w43 : Nat := 868082074056920076
def w44 : Nat := 723401728380766730
def w45 : Nat := 17216698429492559872
def w46 : Nat := 1075813776603614958
def w47 : Nat := 18215934597048041472
def w48 : Nat := 15914838024376868060
def w49 : Nat := 13455066839855529984
def w50 : Nat := 153687682371944994
def w51 : Nat := 12153149036796881064
def w52 : Nat := 768426686599004160
def w53 : Nat := 13527593556008217258
def w54 : Nat := 2459528347070365696
def w55 : Nat := 3674993371882992384
def w56 : Nat := 6072070850050544708
def w57 : Nat := 12374484404011728896
def w58 : Nat := 13455272147882261178
def w59 : Nat := 18374686483949813760
def w60 : Nat := 6072256152119606476
def w61 : Nat := 12297791853048793224
def w62 : Nat := 17678035916428738560
def w63 : Nat := 15987159432502824140
def w64 : Nat := 18082228416801733360
def w65 : Nat := 14974187289516638208
def w66 : Nat := 12153113714985830536
def w67 : Nat := 18084855562397962320
def w68 : Nat := 14911082941339586286
def w69 : Nat := 6124988953138320640
def w70 : Nat := 18446650250148948650
def w71 : Nat := 5832250510525092080
def w72 : Nat := 17361464872083148880
def w73 : Nat := 17678299799219466240
def w74 : Nat := 18062249259728240640
def w75 : Nat := 15986934255957377024
def w76 : Nat := 9982979173465631402
def w77 : Nat := 264913582878960
def w78 : Nat := 18442521884633399280
def w79 : Nat := 9847833801217706154
def w80 : Nat := 13902824189954408688
def w81 : Nat := 17447774138291909154
def w82 : Nat := 3689345297163694080
def w83 : Nat := 13455254486976735914
def w84 : Nat := 4919131752989213764
def w85 : Nat := 17316604797659443280
def w86 : Nat := 14757432788391882478
def w87 : Nat := 18432388630850633676
def w88 : Nat := 18085043209519168250
def w89 : Nat := 15046755950319947984
def w90 : Nat := 3038287259199220266
def w91 : Nat := 14699973487531969536
def w92 : Nat := 9982943851654580874
def w93 : Nat := 11683078652985254434
def w94 : Nat := 18084778983131056810
def w95 : Nat := 153872984441006762
def w96 : Nat := 12144144045153233578
def w97 : Nat := 17289262675069488332
def w98 : Nat := 11596945995831746800
def w99 : Nat := 17361588498421825728
def w100 : Nat := 8102064036053536848
def w101 : Nat := 14902110926454845166
def w102 : Nat := 12321567108377804800
def w103 : Nat := 13889366167627297008
def w104 : Nat := 17506321826814554866
def w105 : Nat := 16204198715729174752
def w106 : Nat := 70932776479359228
def w107 : Nat := 1080880403494997760
def w108 : Nat := 12295014589755599520
def w109 : Nat := 18220526501204086864
def w110 : Nat := 18229459466246163660
def w111 : Nat := 18067016742147387392
def w112 : Nat := 17650807902529930308
def w113 : Nat := 18369883817158569984
def w114 : Nat := 17908839530459888298
def w115 : Nat := 18369619934367842304
def w116 : Nat := 1013009672410427118
def w117 : Nat := 144715667487203874
def w118 : Nat := 12144234351135620300
def w119 : Nat := 18369900232523579118
def w120 : Nat := 67818908009165040
def w121 : Nat := 17361377598347673840
def w122 : Nat := 11574251045037015040
def w123 : Nat := 3689330050029789730
def w124 : Nat := 3674937296789962752
def w125 : Nat := 1229764173535182848
def w126 : Nat := 280375465148160
def w127 : Nat := 17364456273855836410
def w128 : Nat := 6076574518398440532
def w129 : Nat := 18158790778715962368
def w130 : Nat := 17577817561837401072
def w131 : Nat := 11577242446809702570
def w132 : Nat := 17207390840222969548
def w133 : Nat := 8102099357864587376
def w134 : Nat := 16927600444109941482
def w135 : Nat := 3074316605982386858
def w136 : Nat := 3526372316402430192
def w137 : Nat := 3458817291183992832
def w138 : Nat := 11529390970613309440
def w139 : Nat := 13835269164735971328
def w140 : Nat := 17307597460963651632
def w141 : Nat := 18084767257870336000
def w142 : Nat := 17650825494715978820
def w143 : Nat := 5940901509418078834
def w144 : Nat := 17298590124267859984
def w145 : Nat := 18220716218499529948
def w146 : Nat := 17216944720097239040
def w147 : Nat := 17506057050670629410
def w148 : Nat := 18424208487676375040
def w149 : Nat := 6149084750466641920
def w150 : Nat := 17940239237504338056
def w151 : Nat := 3472462960632310442
def w152 : Nat := 17307597254805221376
def w153 : Nat := 17940274421876435080
def w154 : Nat := 9838254125769850880
def w155 : Nat := 17216958790410104012
def w156 : Nat := 2459563531442462720
def w157 : Nat := 4919141133197790412
def w158 : Nat := 17289037498524041216
def w159 : Nat := 3399936244479623168
def w160 : Nat := 17447771793239764992
def w161 : Nat := 17506092235042726434
def w162 : Nat := 2531867416101847040
def w163 : Nat := 15914820363471342796
def w164 : Nat := 12659491613432581260
def w165 : Nat := 8589302374813881600
def w166 : Nat := 1157478087220277296
def w167 : Nat := 1075811431551470796
def w168 : Nat := 4919281870686178508
def w169 : Nat := 15914873346187918588
def w170 : Nat := 13455119822572105776
def w171 : Nat := 12143956398032027648
def w172 : Nat := 868294004923223244
def w173 : Nat := 18229688233384271068
def w174 : Nat := 6148908828606156800
def w175 : Nat := 5787249148857184368
def w176 : Nat := 12731852758595969184
def w177 : Nat := 6302506204995715072
def w178 : Nat := 18292777265707941888
def w179 : Nat := 3612504973555937826
def w180 : Nat := 5796221163741925488
def w181 : Nat := 5787214514240901360
def w182 : Nat := 3616990980998308386
def w183 : Nat := 6076556857492915268
def w184 : Nat := 1157442765409226768
def w185 : Nat := 17072245467975044300
def w186 : Nat := 5787125522518507520
def w187 : Nat := 18446550907555369040
def w188 : Nat := 2464313421675560960
def w189 : Nat := 12249790989299875840
def w190 : Nat := 6125175870115086080
def w191 : Nat := 6149008514797120170
def w192 : Nat := 14771525306237779968
def w193 : Nat := 14757448241684217084
def w194 : Nat := 17361553176610775200
def w195 : Nat := 12297652773417781770
def w196 : Nat := 17216925813651197646
def w197 : Nat := 12297642465496268970
def w198 : Nat := 17216923752066895086
def w199 : Nat := 2314885530818453536
def w200 : Nat := 11719107999768421026
def w201 : Nat := 17940362863843014904
def w202 : Nat := 18384537154654240546
def w203 : Nat := 18377781652132396810
def w204 : Nat := 2814792717434890
def w205 : Nat := 12288259087233755784
def w206 : Nat := 1084258154755919628
def w207 : Nat := 6147507294877799760
def w208 : Nat := 3029279922503428618
def w209 : Nat := 9259542123273814144
def w210 : Nat := 9799982325021313024
def w211 : Nat := 8574984534393648896
def w212 : Nat := 15924971278159633664
def w213 : Nat := 5497853135693827148
def w214 : Nat := 6845575888801652480
def w215 : Nat := 4957412933946328268
def w216 : Nat := 4539697694678990592
def w217 : Nat := 14916149568230969088
def w218 : Nat := 2497847057451721386
def w219 : Nat := 18422818335611355050
def w220 : Nat := 57421771435671756
def w221 : Nat := 18229445395933298688
def w222 : Nat := 12302333050820930234
def w223 : Nat := 18229723349036891340
def w224 : Nat := 17650817282738506956
def w225 : Nat := 18374139949361270510
def w226 : Nat := 11755415376964591616
def w227 : Nat := 18085032171453214960
def w228 : Nat := 22519028934246640
def w229 : Nat := 13511005043687472
def w230 : Nat := 12605204747216924398
def w231 : Nat := 18220716149780053196
def w232 : Nat := 13455260353902063616
def w233 : Nat := 13455260560060493872
def w234 : Nat := 5918383167678599714
def w235 : Nat := 17605912643734127684
def w236 : Nat := 18139355811178868736
def w237 : Nat := 11578754644665434112
def w238 : Nat := 13527405908887011328
def w239 : Nat := 17908827805199167488
def w240 : Nat := 15914838161815821564
def w241 : Nat := 13527599422933544960
def w242 : Nat := 18293041148498669568
def w243 : Nat := 12659513002369720320
def w244 : Nat := 17316604454062059520
def w245 : Nat := 11068065208937851562
def w246 : Nat := 614753074539924138
def w247 : Nat := 11683076307933110272
def w248 : Nat := 14450075015834041002
def w249 : Nat := 4304045595145472682
def w250 : Nat := 1130122031756410880
def w251 : Nat := 13775712468136176
def w252 : Nat := 9838265851030571690
def w253 : Nat := 935636893116927180
def w254 : Nat := 4919319400110419694
def w255 : Nat := 17216713882784894478
def w256 : Nat := 17216699451694776558
def w257 : Nat := 16131612394020339712
def w258 : Nat := 2459530554683556354
def w259 : Nat := 2459528493099253794
def w260 : Nat := 17072020291429597184
def w261 : Nat := 16131837570565786828
def w262 : Nat := 8319081243147980880
def w263 : Nat := 17207128280282169344
def w264 : Nat := 16204163393918124224
def w265 : Nat := 17207353456827616460
def w266 : Nat := 13522676909374845696
def w267 : Nat := 8463671076683317248
def w268 : Nat := 2315037856128608938
def w269 : Nat := 13522620834281816064
def w270 : Nat := 8093092021168795728
def w271 : Nat := 8598779065535889408
def w272 : Nat := 723437050191817258
def w273 : Nat := 8574947150998295808
def w274 : Nat := 3038251937388169738
def w275 : Nat := 9847871184613059242
def w276 : Nat := 9838298827789478056
def w277 : Nat := 14767002937602273006
def w278 : Nat := 12288221703838402696
def w279 : Nat := 9838300889373780616
def w280 : Nat := 262705969688302
def w281 : Nat := 2449995581255328256
def w282 : Nat := 37529424241186
def w283 : Nat := 17072280789786094828
def w284 : Nat := 6872211557990727680
def w285 : Nat := 6196671613727866880
def w286 : Nat := 15982393049595305420
def w287 : Nat := 18446556061516125440
def w288 : Nat := 11574515958619894000
def w289 : Nat := 13522827173100698538
def w290 : Nat := 6148895926524396612
def w291 : Nat := 14700029562624999168
def w292 : Nat := 12297917687000660730
def w293 : Nat := 18422724877122972330
def w294 : Nat := 48038393173158570
def w295 : Nat := 18432332555757604044
def w296 : Nat := 12297922840961417130
def w297 : Nat := 14757451334060670924
def w298 : Nat := 18446744069414584320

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
def s0_d_1 : List (List Nat) := [[w0,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w35,w1],[w0,w35],[w43,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2893606913523066920
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32]
def s1_QM : List Nat := [1,2,4,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,3,2]]
def s1_d_1 : List (List Nat) := [[w28,w26],[w44,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w28,w0,w3],[w44,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [4896]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w1,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w20,w3],[w44,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w1,w105],[w48,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w1,w20,w3],[w11,w1,w3],[w26,w1,w3],[w9,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 2170205185142300190
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16]
def s4_QM : List Nat := [1,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,1,2,5]]
def s4_d_1 : List (List Nat) := [[w20,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w20,w3],[w20,w3],[w11,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 3 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 3) (nx := s4_x_2) (decHints s4_P 5 [274960]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 7957419012188434030
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64]
def s6_QM : List Nat := [1,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1]]
def s6_d_1 : List (List Nat) := [[w200,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w26,w0,w1],[w44,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 552825289704212396
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[3,2,0],true),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[1,3,0],false),(71777214294589695,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(3,[(0,1,2)]),(3,[]),(0,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(0,[(2,0,1)]),(4,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128,256,512,1024]
def s7_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,4,1,5,0,9,3,13,10,11,7,6,12,8,14,16],[17,18,19,15,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44]]
def s7_d_3 : List (List Nat) := [[w0,w64,w27,w4],[w0,w127,w27,w4],[w51,w201,w27,w4],[w106,w51,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [4]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 4 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w0,w1,w3,w104,w4],[w0,w1,w3,w4,w202],[w0,w1,w3,w4,w203],[w204,w0,w1,w3,w4],[w38,w44,w1,w3,w4],[w0,w1,w3,w64,w4],[w21,w0,w3,w27,w4],[w43,w21,w0,w3,w4],[w21,w0,w1,w3,w87],[w21,w0,w1,w3,w78],[w0,w1,w3,w127,w4],[w38,w0,w3,w27,w4],[w38,w43,w0,w3,w4],[w38,w0,w1,w3,w87],[w38,w55,w0,w1,w3],[w38,w0,w1,w3,w78],[w38,w107,w0,w1,w3],[w51,w0,w1,w3,w4],[w51,w1,w3,w4],[w106,w0,w1,w3,w4],[w51,w0,w3,w27,w4],[w51,w3,w27,w4],[w128,w3,w27,w4],[w0,w3,w129,w27,w4],[w106,w0,w3,w27,w4],[w205,w0,w1,w3,w4],[w206,w0,w1,w3,w4],[w79,w0,w1,w3,w4],[w79,w1,w3,w4],[w0,w1,w3,w130,w4],[w108,w0,w1,w3,w4],[w108,w1,w3,w4,w78],[w108,w1,w3,w4],[w207,w1,w3,w4,w78],[w131,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 4) (nx := s7_x_3) (decHints s7_P 66 [12916773663894017538,1885359681409389360,4932050877133636624,5911856349887284260,6710018]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 35 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w11,w0,w1,w3,w4],[w44,w0,w1,w3,w4],[w21,w0,w1,w3,w4],[w38,w0,w1,w3,w4],[w0,w1,w3,w27,w4],[w0,w3,w27,w4],[w43,w0,w3,w4],[w0,w1,w3,w4,w87],[w55,w0,w1,w3,w4],[w0,w1,w3,w4,w78],[w107,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 35) (nx := s7_x_4) (decHints s7_P 243 [3688538882145596208,8193511181293519362,1162495300572668693,6578410174773663115,8768792286824215915,13453152946467418929,13925167498849533115,72389660023921696,1230627439165571586,336438144639585340,89511774843429120,2167000746945536286,2440989633627777824,13993583580354257184,3293538783224409034,4597838557320577536,1518014349217828151,1230892410107810069,4648411061]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 11 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 11) (nx := s7_x_5) (decHints s7_P 26 [4252369033928718384,1707263405923283083,155]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 434041037028460038
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8,16,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w88,w27],[w44,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w3,w27],[w44,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12306]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3327647950551526958
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32]
def s9_QM : List Nat := [1,16,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 465566715463730806
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(1,[]),(2,[]),(1,[(2,0,2)]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16,32,64,512,1024]
def s10_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,0,5,6,3,7,1,4,11,10,8]]
def s10_d_2 : List (List Nat) := [[w0,w48,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w48,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 1 [3]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w1,w20,w3,w4],[w0,w1,w3,w88,w4],[w13,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 7 [118833249]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 18 [732153662550384945,1118]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 480766596137879212
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(14757395258967641292,3,[3,2,0],true),(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(71777214294589695,3,[0,1,2],false),(12297829382473034410,4,[1,2,3],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(3,[(2,0,2)]),(4,[]),(5,[]),(0,[(2,1,2)]),(2,[(2,0,1)]),(0,[]),(5,[(2,0,1)]),(3,[]),(3,[(1,0,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(2,[(0,0,2)]),(5,[(1,0,1)]),(2,[(2,0,2)]),(2,[(0,0,1)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7,9,10],[0,1,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128,512,1024]
def s11_QM : List Nat := [1,2,16,64,256,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 18 18 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[5,2,8,10,0,1,4,6,15,19,9,14,16,12,18,22],[23,3,7,20,21,13,24,26,27,11,17,25,28,29,30,31],[32,33,34,35,36,37]]
def s11_d_2 : List (List Nat) := [[w38,w64,w27],[w43,w51,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [68]) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w38,w44,w43,w1],[w38,w44,w43],[w38,w44,w43,w4],[w0,w64,w27,w4],[w21,w0,w64,w27],[w51,w21,w1,w3],[w51,w21,w3,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 6 [2492742459]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 7 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w1,w3,w104,w4],[w38,w44,w1,w3],[w44,w43,w0,w4],[w0,w1,w3,w64,w4],[w21,w0,w3,w27,w4],[w43,w21,w0,w3,w4],[w21,w0,w1,w132,w3],[w21,w0,w1,w3,w64],[w21,w0,w1,w3,w27],[w21,w0,w3,w27],[w43,w21,w0,w3],[w38,w0,w1,w3,w27],[w38,w0,w3,w27],[w38,w43,w0,w3],[w51,w0,w1,w3,w4],[w51,w0,w3,w27,w4],[w0,w3,w129,w27,w4],[w79,w0,w1,w3,w4],[w0,w1,w3,w130,w4],[w131,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 7) (nx := s11_x_3) (decHints s11_P 102 [8338256409237285653,11005296086756775865,13453425551931457203,13198655252066927438,4746992519366345796,12982500607331146667,1966579564146096242,13268162345782716279,25792221115]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 20 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w11,w0,w1,w3,w4],[w44,w0,w1,w3,w4],[w21,w0,w1,w3,w4],[w21,w0,w1,w3],[w38,w0,w1,w3],[w0,w1,w3,w27,w4],[w0,w3,w27,w4],[w43,w0,w3,w4],[w55,w0,w1,w3,w4],[w107,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 20) (nx := s11_x_4) (decHints s11_P 213 [16147149942668001281,2752649356091859282,1168880345233667040,3683385943929856341,217918146016031920,301183038766410678,3472347608775439390,13957713807298388062,14749377136378073460,3702263548916936210,15801870325230240293,13077360545353679544,12865409891373932882,13836498597189493189,3536792529642725688,7071268606515873297,35856931]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 10 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 10) (nx := s11_x_5) (decHints s11_P 28 [12901045676051282689,14633059457470673156,897586]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 2938643597002025160
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s12_B s9_B s9_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(0,[(2,0,1)]),(1,[]),(2,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(1,[(2,1,2)]),(0,[(0,0,2)]),(3,[]),(2,[(2,0,2)]),(2,[(2,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,2048,8192]
def s12_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,4,3,9,1,2,12,14,6,17,18,13,15,16,19,20],[24,26,21,22,28,30,5,7,8,23,25,27,40,10,29,31],[34,35,42,43,48,51,11,32,33,36,37,38,39,41,44,45],[46,47,49,50,52,53,54,55,56,57,58,59]]
def s12_d_2 : List (List Nat) := [[w16,w35,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w133,w0,w1,w5],[w28,w26,w35,w4],[w22,w28,w26,w1],[w28,w0,w35,w5],[w0,w1,w89,w5],[w11,w0,w35,w5],[w71,w0,w1,w5],[w35,w1,w134,w5],[w90,w35,w1,w5],[w135,w1,w3,w4],[w0,w35,w5,w7],[w32,w0,w35,w5],[w136,w0,w1,w5],[w208,w1,w3,w4],[w0,w80,w1,w5],[w32,w55,w0,w3],[w135,w1,w5,w3],[w16,w1,w5,w3],[w32,w137,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 1) (nx := s12_x_2) (decHints s12_P 6 [6579264]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 19 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w209,w0,w1,w3,w4],[w133,w0,w1,w3,w4],[w210,w0,w1,w3,w4],[w211,w0,w1,w3,w4],[w28,w26,w1,w3,w4],[w28,w21,w1,w3,w4],[w28,w0,w35,w3,w4],[w13,w28,w0,w3,w4],[w28,w0,w1,w5,w3],[w22,w28,w0,w1,w3],[w0,w1,w89,w3,w4],[w0,w1,w212,w3,w4],[w11,w0,w35,w3,w4],[w11,w0,w1,w5,w3],[w22,w11,w0,w1,w3],[w213,w0,w1,w3,w4],[w138,w0,w1,w3,w4],[w214,w0,w1,w3,w4],[w26,w0,w35,w1,w4],[w22,w26,w0,w1],[w215,w0,w1,w3,w4],[w71,w0,w1,w3,w4],[w21,w0,w91,w1,w3],[w21,w0,w1,w5,w3],[w35,w1,w134,w3,w4],[w90,w0,w1,w3,w4],[w90,w35,w1,w3,w4],[w90,w1,w3,w4],[w0,w139,w1,w3,w4],[w216,w0,w1,w3,w4],[w0,w35,w1,w5,w4],[w0,w35,w1,w5],[w92,w0,w1,w3,w4],[w0,w1,w217,w3,w4],[w218,w0,w1,w3,w4],[w136,w0,w1,w3,w4],[w0,w91,w1,w5,w3],[w79,w0,w1,w3,w4],[w0,w80,w1,w3,w4],[w55,w0,w1,w5,w3],[w15,w0,w1,w3,w4],[w32,w0,w1,w3,w4],[w138,w0,w1,w5,w3],[w15,w0,w1,w5,w3],[w0,w139,w1,w5,w3],[w0,w1,w5,w3,w7],[w32,w0,w1,w5,w3],[w137,w0,w1,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 19) (nx := s12_x_3) (decHints s12_P 108 [121793706554229349,5958426280999721798,2069122684808210521,6146045380457931424,1964893504061654962,2715770694090690569,198176829147099387,6600943088700340748,13168167625824973884,10]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 48 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w28,w0,w1,w3,w4],[w11,w0,w1,w3,w4],[w26,w0,w1,w3,w4],[w21,w0,w1,w3,w4],[w0,w35,w1,w3,w4],[w13,w0,w1,w3,w4],[w0,w91,w1,w3,w4],[w55,w0,w1,w3,w4],[w0,w1,w5,w3,w4],[w0,w1,w5,w3],[w22,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 48) (nx := s12_x_4) (decHints s12_P 237 [2457577197347938851,5457161238294440739,16938382002135114619,486313731873381923,3115384400222368610,8220415251212010018,12837830541094669363,3369362588075954733,3458952923870727676,10122969361004171712,5553272798305198848,1250916382302810939,3574787047582335425,1238833838559427874,1255448944500742849,12398862806289297860,5464268520337522177,72021163390141645,8863374204610676928,103374507437003]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 11 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 11) (nx := s12_x_5) (decHints s12_P 26 [3107802266291276582,10020644733943130368,0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 4389950722111454444
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(0,[]),(1,[(0,0,2)]),(2,[]),(1,[(2,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s13_QM : List Nat := [1,2,16,256,512,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s13_d_2 : List (List Nat) := [[w1,w140,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [4]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w1,w140,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 1 [3]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w91,w1,w3,w4],[w0,w1,w3,w4,w87],[w220,w0,w1,w3,w4],[w55,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 12 [2624495559938]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 20 [2166231558243877376,65116275]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 574217714356717560
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,32,64,128,256,512,1024]
def s14_QM : List Nat := [1,2,4,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1760]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12304021926451391168
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [64,128,512,2048,8192,32768]
def s15_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12451517064844979404
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 786453085251308266
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,64,128,512,2048]
def s17_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 465749603761171660
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (2459565876494606882,4,[4,2,3],false) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (71776119077928960,4,[2,0,1],false) := mkSlice (w := 16) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (3472328296227680304,4,[0,4,3],false) := mkSlice (w := 4) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (4222189076152335,4,[1,0,4],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (67555025218437360,4,[1,4,0],false) := mkSlice (w := 4) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_13 : SliceProp true s18_R s18_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_14 : SliceProp true s18_R s18_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_15 : SliceProp true s18_R s18_T (3689348814741910323,7,[0,4,2,3],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_16 : SliceProp true s18_R s18_T (14699973487531969536,3,[4,2,0],true) := mkSlice (w := 10) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_17 : SliceProp true s18_R s18_T (71777214294589695,6,[2,1,4,0],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_18 : SliceProp true s18_R s18_T (12297829382473034410,5,[2,3,1,4],false) := mkSlice (w := 1) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_19 : SliceProp true s18_R s18_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_20 : SliceProp true s18_R s18_T (280375465148160,3,[0,1,2],false) := mkSlice (w := 8) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_21 : SliceProp true s18_R s18_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_22 : SliceProp true s18_R s18_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_23 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,4,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_24 : SliceProp true s18_R s18_T (6148820867675914240,3,[1,2,3],false) := mkSlice (w := 16) s18_B s9_B s9_L (by decide +kernel)
def s18_Z : List SliceD := [(2459565876494606882,4,[4,2,3],false),(3674993371882992384,4,[0,2,4],false),(71776119077928960,4,[2,0,1],false),(3472328296227680304,4,[0,4,3],false),(11574427654092267680,4,[1,3,4],false),(17361641481138401520,7,[0,1,3,4],false),(4222189076152335,4,[1,0,4],false),(1080880403494997760,4,[1,0,4],false),(67555025218437360,4,[1,4,0],false),(13889313184910721216,3,[4,3,0],true),(264913582878960,3,[0,1,3],false),(12249977906276641280,4,[1,2,4],false),(18374686483949813760,4,[0,1,2],false),(18446462603027742720,6,[0,1,2,3],false),(18374966859414961920,7,[0,1,2,4],false),(3689348814741910323,7,[0,4,2,3],false),(14699973487531969536,3,[4,2,0],true),(71777214294589695,6,[2,1,4,0],false),(12297829382473034410,5,[2,3,1,4],false),(3689292520605548544,3,[0,2,3],false),(280375465148160,3,[0,1,2],false),(14757395258967641292,4,[4,2,3,0],true),(281470681808895,4,[0,1,2,3],false),(6148914691236517205,4,[1,4,2,3],false),(6148820867675914240,3,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_24
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(0,0,1),(0,0,2)]),(2,[(2,0,2),(1,3,1)]),(3,[]),(2,[]),(4,[]),(5,[]),(1,[]),(6,[]),(7,[(0,1,2)]),(2,[(1,0,1)]),(8,[(0,1,2)]),(9,[]),(4,[(1,0,1)]),(1,[(0,0,2)]),(10,[]),(2,[(1,0,2)]),(11,[(1,0,1)]),(12,[]),(1,[(0,0,1)]),(13,[]),(14,[]),(11,[]),(15,[]),(16,[]),(17,[]),(18,[]),(2,[(2,0,1),(1,3,2)]),(14,[(3,1,3),(1,4,2)]),(8,[]),(2,[(2,0,1)]),(14,[(0,0,3),(1,4,2)]),(6,[(0,1,2)]),(6,[(3,1,2)]),(7,[]),(5,[(1,1,2),(0,4,0)]),(19,[]),(20,[]),(0,[]),(3,[(2,0,1)]),(5,[(1,1,3),(0,0,3)]),(2,[(2,0,2)]),(15,[(0,2,3),(0,0,1)]),(21,[]),(5,[(0,0,3),(1,4,2)]),(14,[(1,1,2),(0,0,3)]),(5,[(1,1,2),(0,0,3)]),(5,[(2,0,3),(1,1,3)]),(6,[(2,1,2)]),(15,[(0,2,3),(0,4,0)]),(15,[(0,2,3),(0,4,1)]),(22,[]),(5,[(3,1,3),(3,4,0)]),(17,[(2,1,3),(3,4,2)]),(17,[(3,1,3)]),(15,[(0,2,3),(0,1,2)]),(5,[(2,0,2),(1,4,3)]),(1,[(2,0,1)]),(14,[(1,1,2),(0,4,0)]),(15,[(0,2,3),(1,4,1)]),(5,[(2,0,1)]),(13,[(1,0,1)]),(23,[]),(17,[(1,1,3)]),(15,[(0,2,3),(3,4,0)]),(15,[(2,0,1),(0,2,3)]),(15,[(2,0,1),(2,2,3)]),(24,[]),(0,[(2,1,2)]),(5,[(2,0,1),(1,4,2)]),(17,[(0,1,3)]),(14,[(2,0,1)]),(5,[(1,1,3),(0,4,0)]),(14,[(1,1,2)]),(5,[(0,0,3)]),(14,[(3,2,3)]),(5,[(2,0,3)]),(14,[(0,0,3)]),(13,[(1,0,2)]),(5,[(3,1,3)]),(5,[(1,1,3)]),(14,[(3,1,3)]),(14,[(3,1,3),(3,4,0)]),(15,[(2,2,3),(0,0,1)]),(13,[(3,0,2)]),(13,[(3,1,2)]),(5,[(2,1,2),(0,0,3)]),(5,[(1,2,3),(0,0,3)]),(13,[(1,1,2)]),(15,[(2,0,1),(0,1,2)]),(15,[(0,1,2),(0,0,1)]),(3,[(1,0,1)]),(13,[(3,1,2),(1,4,0)]),(7,[(2,1,2)]),(5,[(2,0,3),(3,1,3)]),(14,[(2,0,2)]),(15,[(0,2,3)]),(1,[(2,0,2)]),(5,[(3,1,3),(1,4,2)]),(5,[(1,1,2),(0,4,3)]),(14,[(1,1,2),(0,4,3)]),(17,[(2,1,3)]),(5,[(1,1,2),(2,4,0)]),(5,[(1,2,3),(0,4,0)]),(15,[(0,1,2),(1,4,0)]),(15,[(0,1,2),(3,4,0)]),(15,[(2,0,1)]),(15,[(0,0,1)]),(15,[(0,1,2)]),(15,[(0,0,2),(0,0,1)]),(15,[(0,0,2)]),(15,[(0,0,3),(3,4,2)]),(15,[(0,0,3),(0,0,1)]),(14,[(2,0,3)]),(14,[(0,0,3),(1,4,1)]),(15,[(0,0,1),(0,4,2)]),(15,[(0,0,1),(3,4,2)]),(15,[(0,1,3),(0,4,0)]),(15,[(0,0,1),(3,4,3)]),(15,[(3,1,2),(0,0,1)]),(15,[(2,0,1),(3,4,2)]),(5,[(1,1,2)]),(15,[(0,2,3),(3,4,1)]),(5,[(3,2,3)]),(5,[(2,0,2)]),(5,[(2,1,2)]),(15,[(2,2,3)]),(5,[(1,2,3)]),(15,[(3,1,2),(3,4,0)]),(15,[(0,1,3),(3,4,2)]),(15,[(3,1,3),(3,4,0)]),(15,[(3,1,3),(3,4,2)]),(15,[(0,0,3)]),(15,[(3,1,2)]),(15,[(0,1,3)]),(15,[(3,1,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,6,7,10,11,13,15,17,18,20,21,22,25,26],[1,4,5,8,9,12,14,16,19,23,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,64,128,1024,2048,8192,32768,131072,262144,1048576,2097152,4194304,33554432,67108864]
def s18_QM : List Nat := [2,16,32,256,512,4096,16384,65536,524288,8388608,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 136 136 65535 14 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,268439552]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[5,8,38,4,26,25,20,3,22,6,12,23,21,15,0,62],[43,7,51,9,18,29,67,34,30,74,13,37,24,107,41,36],[96,77,32,54,76,60,61,10,79,48,63,17,40,84,42,16],[85,11,55,80,33,70,81,106,71,52,2,136,35,137,39,72],[139,146,148,153,157,164,167,140,144,145,147,151,165,166,172,181],[199,219,229,82,121,142,149,163,168,169,171,177,179,186,209,220],[269,64,65,154,31,173,180,194,202,206,210,211,215,224,225,49],[228,233,235,252,253,254,73,143,152,155,158,160,162,175,178,182],[189,193,195,198,208,212,227,232,237,238,257,258,105,138,141,150],[156,161,174,176,184,187,188,190,196,197,46,200,207,47,217,221],[222,226,230,234,236,239,242,244,245,246,248,261,263,68,272,303],[88,89,108,159,170,183,185,191,201,205,216,218,231,247,249,250],[251,259,262,264,266,282,287,288,289,294,295,302,308,309,316,317],[324,99,44,192,203,213,214,223,50,240,241,243,255,256,260,265],[267,268,66,271,273,274,275,277,278,280,285,286,304,312,313,314],[356,363,366,373,103,45,204,59,276,279,284,290,291,292,293,297],[298,299,305,307,318,319,322,323,329,330,332]]
def s18_d_3 : List (List Nat) := [[w0,w30,w39,w7],[w9,w6,w39,w7],[w23,w7,w109,w2],[w0,w17,w141,w7],[w128,w17,w7,w2],[w0,w17,w7,w221],[w222,w17,w7,w2],[w16,w6,w5,w12],[w16,w6,w5,w223],[w6,w5,w142,w7],[w93,w6,w5,w110],[w6,w0,w41,w12],[w93,w6,w5,w12],[w14,w0,w41,w12],[w0,w111,w7,w2],[w0,w49,w111,w7],[w16,w49,w5,w7],[w143,w41,w7,w2],[w16,w41,w141,w7],[w19,w1,w5,w112],[w19,w1,w5,w224],[w41,w36,w12,w2],[w34,w41,w12,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 8 [18247195967285681979,932861]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 23 = s18_d_3.length := rfl
def s18_d_4_0 : List (List Nat) := [[w0,w45,w5,w8,w7],[w0,w1,w5,w8,w113],[w32,w0,w45,w5,w8],[w46,w0,w144,w7,w2],[w46,w0,w8,w7,w2],[w46,w0,w5,w145,w2],[w46,w29,w0,w1,w8],[w0,w1,w5,w225,w2],[w19,w1,w20,w5,w8],[w0,w1,w146,w5,w8],[w11,w6,w0,w5,w12],[w14,w11,w0,w5,w12],[w0,w8,w81,w7,w2],[w0,w5,w81,w12,w2],[w0,w1,w5,w147,w2],[w11,w19,w1,w5,w8],[w19,w1,w48,w5,w2],[w0,w30,w1,w5,w39],[w10,w0,w30,w5,w7],[w0,w30,w7,w148,w2],[w40,w0,w30,w5,w7],[w82,w0,w30,w1,w5],[w15,w9,w1,w17,w2],[w9,w0,w17,w7,w2],[w10,w9,w6,w7,w4],[w9,w6,w1,w5,w39],[w10,w9,w6,w5,w7],[w40,w9,w6,w7,w4],[w9,w6,w17,w7,w2],[w9,w1,w17,w7,w2],[w9,w17,w7,w2],[w40,w9,w6,w5,w7],[w9,w149,w6,w1,w5],[w82,w9,w6,w1,w5],[w226,w0,w1,w5,w2],[w9,w0,w39,w7,w2],[w9,w23,w47,w7,w2],[w40,w9,w23,w7,w2],[w15,w143,w1,w5,w2],[w0,w1,w5,w109,w2],[w0,w5,w7,w109,w2],[w31,w0,w17,w7,w2],[w31,w0,w1,w41,w2],[w13,w0,w17,w7,w2],[w10,w60,w0,w3,w4],[w6,w0,w3,w39,w7],[w10,w60,w0,w5,w3],[w40,w60,w0,w3,w4],[w0,w17,w227,w7,w2],[w6,w0,w8,w17,w7],[w15,w0,w1,w8,w17],[w0,w17,w7,w27,w2],[w0,w17,w88,w7,w2],[w16,w3,w17,w7,w2],[w56,w3,w17,w7,w2],[w228,w0,w17,w7,w2],[w229,w0,w17,w7,w2],[w6,w0,w1,w5,w94],[w16,w6,w1,w5,w8],[w32,w6,w0,w8,w7],[w6,w0,w5,w7,w12],[w40,w60,w0,w5,w3],[w16,w6,w5,w8,w7],[w56,w6,w5,w8,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 23) (nx := s18_x_3) (decHints s18_P 64 [69436359273854775,17442169438147424271,1081128901726210848,4260677424501564914,13551108143212104587,7870243436619314678,14121238923572836895,783894414039580895]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w32,w6,w230,w5,w8],[w32,w93,w6,w5,w8],[w32,w6,w0,w5,w110],[w6,w0,w1,w8,w41],[w6,w0,w1,w5,w150],[w28,w6,w0,w5,w12],[w34,w6,w1,w5,w12],[w93,w6,w1,w5,w8],[w6,w0,w1,w5,w110],[w32,w6,w0,w5,w12],[w0,w1,w72,w41,w2],[w14,w49,w1,w5],[w151,w10,w0,w1,w5],[w14,w0,w1,w8,w41],[w14,w0,w1,w5,w150],[w14,w28,w0,w5,w12],[w0,w5,w73,w231,w2],[w0,w49,w5,w7,w2],[w0,w49,w1,w5,w33],[w0,w49,w1,w5,w111],[w0,w49,w5,w7],[w16,w58,w5,w7,w2],[w19,w58,w1,w5,w2],[w0,w232,w1,w5,w2],[w0,w65,w23,w7,w2],[w13,w16,w23,w7,w2],[w13,w0,w57,w5,w7],[w19,w233,w1,w5,w2],[w24,w0,w5,w12,w2],[w0,w3,w114,w7,w2],[w24,w3,w23,w7,w2],[w83,w1,w5,w39,w2],[w0,w152,w39,w7,w2],[w0,w23,w7,w12,w2],[w234,w16,w3,w7,w2],[w16,w8,w23,w7,w2],[w95,w3,w23,w7,w2],[w96,w3,w23,w7,w2],[w0,w1,w5,w74,w12],[w52,w0,w1,w5,w94],[w0,w1,w5,w235,w2],[w0,w1,w5,w153,w2],[w16,w0,w5,w12,w2],[w16,w41,w88,w7,w2],[w0,w5,w153,w7,w2],[w16,w5,w36,w7,w2],[w0,w5,w8,w7,w115],[w0,w5,w147,w7,w2],[w0,w57,w5,w8,w7],[w0,w57,w3,w236,w7],[w237,w0,w57,w5,w7],[w0,w5,w142,w7,w2],[w28,w19,w1,w5,w8],[w19,w238,w1,w5,w3],[w84,w19,w1,w5,w8],[w19,w1,w3,w239,w2],[w154,w19,w1,w5,w8],[w19,w1,w155,w5,w8],[w156,w19,w1,w5,w8],[w157,w19,w1,w5,w8],[w19,w1,w240,w5,w2],[w0,w1,w5,w112,w33],[w0,w241,w1,w5,w8],[w29,w0,w1,w8,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 23) (nx := s18_x_3) (decHints s18_P 89 [18379173549596610555,15186094756255436656,4254529122140664767,13821700389161120059,17429978116883750664,4556261255133739987,11613528957341653181,4571605594299659473,973608441319853564,1151528676999526971,17921335346620577470,995]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_2 : List (List Nat) := [[w29,w0,w1,w5,w112],[w1,w8,w41,w36,w2],[w28,w5,w36,w12,w2],[w66,w1,w5,w36,w2],[w34,w1,w8,w41,w2],[w34,w28,w5,w12,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_2 : LevelN true s18_T 4 s18_d_4_2 := levelStep_fast (nl := 23) (nx := s18_x_3) (decHints s18_P 7 [4548423673735002383,15]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := (s18_d_4_0 ++ (s18_d_4_1 ++ s18_d_4_2))
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append s18_l_4_0 (LevelN_append s18_l_4_1 s18_l_4_2))
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 134 = s18_d_4.length := by decide +kernel
def s18_d_5_0 : List (List Nat) := [[w0,w1,w158,w5,w2],[w0,w45,w3,w7,w4,w2],[w0,w1,w3,w113,w4,w2],[w0,w45,w5,w3,w7,w2],[w0,w1,w5,w3,w113,w2],[w0,w1,w45,w5,w3,w33],[w0,w1,w45,w5,w8],[w50,w46,w0,w3,w4,w2],[w46,w0,w1,w8,w4,w2],[w46,w0,w3,w7,w2],[w0,w20,w5,w8,w7,w2],[w50,w46,w0,w5,w3,w2],[w46,w0,w1,w5,w144,w2],[w46,w29,w0,w1,w3,w2],[w46,w0,w1,w5,w8,w2],[w19,w1,w20,w5,w3,w2],[w0,w1,w146,w5,w3,w2],[w0,w1,w20,w5,w8,w33],[w29,w0,w1,w20,w5,w8],[w116,w0,w1,w5,w8,w2],[w159,w0,w1,w5,w2],[w24,w25,w3,w4,w2],[w0,w1,w3,w160,w4,w2],[w0,w1,w5,w3,w160,w2],[w0,w75,w3,w7,w4,w2],[w0,w75,w5,w3,w7,w2],[w0,w1,w5,w3,w242,w2],[w11,w31,w0,w1,w5,w2],[w11,w6,w0,w1,w5,w8],[w11,w6,w0,w3,w12,w4],[w11,w0,w1,w5,w72,w2],[w14,w11,w0,w1,w5,w8],[w14,w11,w0,w3,w12,w4],[w0,w3,w81,w7,w2],[w0,w1,w5,w8,w81,w2],[w50,w0,w1,w5,w8,w2],[w11,w0,w5,w8,w7,w2],[w11,w19,w1,w5,w3,w2],[w11,w0,w1,w5,w8,w33],[w29,w11,w0,w1,w5,w8],[w0,w1,w5,w8,w161,w2],[w117,w0,w1,w5,w8,w2],[w11,w0,w5,w8,w12,w2],[w11,w0,w5,w12,w2],[w0,w48,w5,w2,w37],[w162,w0,w1,w5,w2],[w0,w48,w5,w7,w2],[w0,w1,w48,w5,w2,w33],[w29,w0,w1,w48,w5,w2],[w0,w163,w5,w2],[w0,w30,w1,w97,w5,w2],[w0,w1,w97,w5,w2],[w0,w30,w1,w5,w37],[w10,w0,w30,w1,w5],[w15,w0,w30,w1,w5,w2],[w0,w30,w1,w5,w148,w2],[w0,w30,w1,w5,w7,w2],[w0,w30,w5,w7,w2],[w32,w0,w30,w5,w2],[w0,w30,w1,w5,w33],[w29,w0,w30,w1,w5],[w6,w0,w1,w5,w67,w2],[w9,w0,w1,w5,w17,w2],[w52,w9,w0,w1,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 134) (nx := s18_x_4) (decHints s18_P 392 [6994091435190034912,9296009191950971257,3107759318171185632,13220476963061275024,17431810888906903462,4274761506840705728,9295488957537086236,17924593883417639455,18307001905631161761,651367263298785232,13356146776208419481,1081624461114541841,4967738342192320326,2047908208516509455,13236632425052180394,88689973561520563,88666748496866682,732855354985750391,11795972763036290976,11532041489864174080,1215878000528133626,4299656413445274284,13164039764357222401,8794755677000726435,7718637463043287611,266479966420181681,16184700808988371456,12876844339094008497,13262884484003249586,3160308315456729314,13447769095648513456,8841337617256233897,1918834586980430139,1217015747622026001,987380387841260347,194095678239083952,653323973088238366,10084677432872873774,13404144]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w15,w9,w6,w1,w5,w2],[w9,w6,w0,w5,w7,w2],[w9,w6,w0,w1,w5,w33],[w29,w9,w6,w0,w1,w5],[w9,w6,w1,w5,w67,w2],[w13,w6,w1,w67,w4,w2],[w6,w1,w5,w67,w2],[w9,w6,w1,w25,w5,w2],[w9,w6,w1,w5,w37],[w10,w9,w6,w1,w5,w4],[w10,w9,w6,w1,w5],[w9,w6,w1,w7,w4,w2],[w9,w6,w7,w4,w2],[w9,w6,w1,w5,w17,w2],[w9,w1,w5,w17,w2],[w52,w9,w1,w5,w2],[w9,w6,w1,w5,w7,w2],[w9,w6,w5,w7,w2],[w32,w9,w6,w5,w2],[w9,w6,w1,w5,w33],[w29,w9,w6,w1,w5],[w9,w1,w5,w73,w2],[w9,w18,w5,w7,w2],[w0,w164,w1,w5,w2],[w9,w61,w1,w5,w2],[w10,w9,w0,w7,w4,w2],[w9,w0,w1,w5,w39,w2],[w40,w9,w0,w1,w5,w2],[w15,w10,w9,w1,w5,w2],[w10,w9,w0,w5,w7,w2],[w9,w0,w47,w7,w4,w2],[w40,w9,w0,w7,w4,w2],[w9,w23,w7,w2],[w9,w1,w5,w74,w2],[w9,w0,w1,w5,w62,w2],[w15,w9,w1,w68,w5,w2],[w50,w15,w9,w1,w5,w2],[w52,w15,w9,w1,w5,w2],[w15,w9,w1,w5,w62,w2],[w9,w1,w5,w62,w2],[w9,w0,w1,w5,w47,w2],[w9,w16,w0,w5,w7,w2],[w50,w9,w0,w5,w7,w2],[w9,w0,w5,w47,w7,w2],[w40,w9,w0,w5,w7,w2],[w0,w243,w1,w5,w2],[w9,w19,w0,w1,w5,w2],[w9,w19,w1,w5,w2],[w82,w9,w0,w1,w5,w2],[w10,w71,w6,w1,w3,w4],[w10,w98,w6,w1,w3,w4],[w165,w6,w1,w3,w4],[w31,w0,w1,w25,w5,w2],[w166,w6,w0,w1,w5,w2],[w6,w0,w1,w25,w5,w8],[w167,w0,w1,w3,w4,w2],[w167,w0,w1,w5,w3,w2],[w0,w1,w25,w5,w8,w2],[w31,w6,w0,w1,w5,w37],[w31,w6,w0,w7,w4,w2],[w168,w31,w0,w1,w5,w2],[w31,w0,w1,w5,w17,w2],[w31,w6,w0,w5,w7,w2],[w32,w31,w6,w0,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 134) (nx := s18_x_4) (decHints s18_P 401 [14768425516414348141,14186563256429608763,13970214200269286924,3110582934323769580,12947852999191146555,17910179868322282931,4263613569585766404,359641129614773803,12950039919882717360,14739027870801442755,2200862406619376427,2173984674823057695,10028156872001530624,3160142643404545931,2447910971570375819,1142660360092486539,12951438712699413435,918990182495598771,13310593058066858123,12879646085704573437,2454869671196850,12330340109787136204,12950298313001919415,11798780154597779859,5749755161066855198,13254646068374241024,13271860847592549281,16409394940402668787,16153015689162732021,13308902926491826353,6862125741256671234,3160240458215699383,11357281791488240588,13448032500868422912,17403584288138410771,1126732649226464049,1922401184247291323,15275304723847122945,12257199054887819,13025503007110892427,878802313509815352,10498084501579657626,4263566345347144597,12876547869453891767,1346628564964577976,4268137773517748407]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w31,w6,w0,w1,w5,w33],[w31,w6,w0,w1,w12,w4],[w0,w1,w169,w5,w2],[w31,w28,w0,w1,w5,w2],[w6,w0,w170,w1,w5,w2],[w42,w6,w0,w1,w5],[w13,w0,w1,w17,w4,w2],[w13,w0,w1,w5,w17,w2],[w52,w13,w0,w1,w5,w2],[w13,w6,w0,w5,w7,w2],[w13,w6,w0,w1,w5,w33],[w29,w13,w6,w0,w1,w5],[w6,w0,w1,w5,w99],[w6,w0,w1,w3,w39,w4],[w10,w6,w0,w3,w7,w4],[w6,w0,w1,w5,w3,w39],[w10,w6,w0,w5,w3,w7],[w60,w0,w1,w3,w4,w2],[w171,w0,w3,w7,w4,w2],[w60,w0,w3,w7,w4,w2],[w16,w6,w3,w7,w4,w2],[w56,w6,w3,w7,w4,w2],[w40,w6,w0,w3,w7,w4],[w6,w0,w1,w5,w12,w4],[w6,w0,w3,w17,w7,w2],[w6,w0,w1,w5,w8,w17],[w15,w0,w1,w3,w17,w2],[w0,w1,w3,w17,w7,w2],[w0,w3,w17,w7,w2],[w0,w1,w5,w8,w17],[w52,w0,w1,w5,w8],[w15,w6,w0,w1,w5,w8],[w60,w0,w1,w5,w3,w2],[w16,w6,w1,w5,w3,w2],[w6,w0,w1,w5,w8,w7],[w171,w0,w5,w3,w7,w2],[w60,w0,w5,w3,w7,w2],[w16,w6,w5,w3,w7,w2],[w56,w6,w5,w3,w7,w2],[w6,w0,w5,w8,w7],[w40,w6,w0,w5,w3,w7],[w32,w6,w0,w5,w8],[w149,w6,w0,w1,w5,w3],[w82,w6,w0,w1,w5,w3],[w6,w1,w5,w36,w2],[w6,w0,w1,w5,w12,w2],[w168,w6,w0,w1,w5,w8],[w28,w6,w0,w1,w5,w8],[w6,w1,w5,w8,w36],[w34,w6,w0,w1,w5,w8],[w34,w6,w1,w5,w8],[w32,w6,w0,w1,w5,w8],[w6,w0,w1,w5,w8,w12],[w6,w0,w1,w5,w12],[w172,w6,w0,w1,w5,w8],[w34,w6,w1,w3,w12,w4],[w0,w1,w5,w173,w2],[w28,w0,w1,w5,w72,w2],[w14,w49,w1,w3,w4],[w14,w58,w1,w5,w2],[w14,w42,w0,w1,w5],[w151,w10,w0,w1,w3,w4],[w14,w10,w76,w1,w3,w4],[w14,w42,w10,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 134) (nx := s18_x_4) (decHints s18_P 451 [13164789299198069643,8075815132411372214,9808043027169243136,3425862148562828331,10020842920947968881,3459665785649135755,18099838776154173907,12979224875706479364,8177181522172003576,3871469173947217749,14394562115632102307,4183650744159928519,18122206962990660479,1293148767919468690,9798530466877471327,4350289169146322827,9942364439816265491,13309019751812641675,12910469569191829048,17501880041433962898,4967498220964096868,8426449253826538115,8597782324768718175,18060929339929001905,17524948350174540676,3726635971726488503,9580203935775536123,18125770203956720927,17325260853099410463,4259904682731196375,3726931773594253175,4263749930677406467,8071502490000632780,3098986902436264826,10081290361519708663,193717149857677355,194420800037797385,7999158965997898635,8697347484792100081,4263548918552509999,6845624864347160379,16144835938163045117,10860063133958076189,17872675876989170425,18230572505477480451,18234577899082740400,13835317725446814973,18036668277973253838,5061540]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_3 : List (List Nat) := [[w14,w28,w0,w1,w5,w8],[w14,w0,w1,w5,w8,w12],[w14,w0,w1,w5,w12],[w14,w172,w0,w1,w5,w8],[w0,w1,w63,w5,w8,w2],[w13,w0,w1,w5,w73,w2],[w13,w18,w0,w5,w7,w2],[w118,w0,w3,w7,w4,w2],[w18,w16,w3,w7,w4,w2],[w0,w1,w5,w244,w73,w2],[w118,w0,w1,w5,w3,w2],[w18,w16,w1,w5,w3,w2],[w118,w0,w5,w3,w7,w2],[w18,w16,w5,w3,w7,w2],[w18,w0,w1,w5,w12,w2],[w0,w49,w1,w5,w2],[w0,w49,w1,w5],[w0,w58,w5,w7,w2],[w0,w58,w1,w5,w2,w33],[w29,w0,w58,w1,w5,w2],[w83,w1,w5,w2],[w0,w1,w65,w5,w23,w2],[w15,w0,w1,w65,w5,w2],[w0,w65,w5,w7,w2],[w13,w0,w23,w7,w2],[w13,w0,w1,w5,w74,w2],[w13,w0,w1,w5,w62,w2],[w13,w16,w0,w5,w7,w2],[w13,w56,w0,w5,w7,w2],[w13,w0,w5,w47,w7,w2],[w13,w19,w0,w1,w5,w2],[w13,w19,w1,w5,w2],[w13,w174,w1,w5,w2],[w175,w61,w0,w1,w5,w2],[w245,w1,w3,w4,w2],[w76,w53,w1,w3,w4,w2],[w42,w0,w53,w1,w5,w2],[w10,w0,w176,w1,w5,w2],[w24,w0,w3,w12,w4,w2],[w42,w24,w0,w1,w5,w2],[w10,w100,w0,w1,w5,w2],[w100,w24,w0,w1,w5,w2],[w0,w1,w3,w114,w4,w2],[w24,w0,w3,w7,w4,w2],[w0,w1,w5,w3,w114,w2],[w246,w0,w1,w5,w3,w2],[w24,w1,w5,w3,w23,w2],[w15,w24,w1,w5,w3,w2],[w24,w0,w5,w3,w7,w2],[w24,w0,w1,w5,w8,w2],[w10,w83,w1,w5,w2],[w10,w0,w5,w12,w2],[w42,w0,w1,w5,w39,w2],[w247,w0,w1,w5,w3,w2],[w0,w3,w39,w7,w2],[w0,w1,w5,w152,w39,w2],[w96,w0,w1,w5,w3,w2],[w0,w248,w1,w5,w3,w2],[w10,w0,w3,w23,w7,w2],[w249,w0,w1,w5,w3,w2],[w0,w57,w1,w3,w7,w4],[w177,w0,w3,w7,w4,w2],[w0,w3,w7,w115,w4,w2],[w0,w3,w7,w178,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_3 : LevelN true s18_T 5 s18_d_5_3 := levelStep_fast (nl := 134) (nx := s18_x_4) (decHints s18_P 376 [17011204163844913823,17361727309019422029,5614929138126179661,4283212878655418189,13300696469066718523,15638654957718173871,4551782463238242305,16660767765991225088,284254729121886898,7057899172242437088,12786132157977824043,8610833781335462163,15125131486861899633,13821561133589354239,13414884204499172610,12714699696690553251,13218477959529250675,1314789044255962899,3105081568670725105,4546177065968670480,4280376532216820083,13497159813904301471,13309202023820220600,4295589879922302472,8342685131764048825,14213143842730486697,6246907925625402035,6518662611376632314,12713845843641704218,10311734273301017267,12295876170941702561,15183735623553120811,6317060239488871332,17380551201198832265,5708969158040269252,8015028173758969052,1047917179415319]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_4 : List (List Nat) := [[w0,w57,w3,w7,w4,w2],[w0,w57,w3,w7,w4],[w95,w0,w3,w7,w4,w2],[w96,w0,w3,w7,w4,w2],[w16,w1,w3,w23,w7,w2],[w0,w1,w8,w23,w7,w2],[w16,w3,w23,w7,w2],[w0,w8,w23,w7,w2],[w0,w3,w23,w47,w7,w2],[w40,w0,w3,w23,w7,w2],[w179,w0,w1,w5,w8,w2],[w0,w1,w5,w23,w12,w2],[w0,w1,w5,w8,w74],[w0,w1,w68,w5,w85,w2],[w0,w1,w68,w5,w8,w2],[w50,w0,w1,w5,w85,w2],[w52,w0,w1,w5,w85,w2],[w0,w1,w5,w85,w62,w2],[w15,w0,w1,w5,w145,w2],[w15,w250,w0,w1,w5,w2],[w52,w15,w0,w1,w5,w8],[w15,w0,w1,w5,w94,w2],[w0,w1,w5,w94,w2],[w15,w1,w5,w36,w2],[w15,w0,w1,w5,w12,w2],[w180,w16,w0,w1,w5,w2],[w16,w0,w1,w5,w8,w2],[w0,w57,w1,w5,w3,w7],[w0,w5,w7,w12,w2],[w95,w0,w1,w5,w3,w2],[w16,w0,w3,w41,w7,w2],[w180,w16,w0,w5,w7,w2],[w177,w0,w5,w3,w7,w2],[w16,w0,w5,w8,w7,w2],[w0,w5,w8,w7,w119,w2],[w0,w5,w3,w7,w115,w2],[w0,w5,w3,w7,w178,w2],[w50,w0,w5,w8,w7,w2],[w0,w57,w5,w3,w7,w2],[w0,w57,w5,w3,w7],[w56,w0,w5,w8,w7,w2],[w0,w5,w36,w7,w2],[w95,w0,w5,w3,w7,w2],[w251,w0,w5,w47,w7,w2],[w96,w0,w5,w3,w7,w2],[w181,w19,w0,w1,w5,w2],[w28,w19,w1,w5,w3,w2],[w84,w19,w1,w5,w3,w2],[w19,w0,w1,w5,w8],[w154,w19,w1,w5,w3,w2],[w19,w1,w155,w5,w3,w2],[w156,w19,w1,w5,w3,w2],[w157,w19,w1,w5,w3,w2],[w181,w19,w1,w5,w2],[w19,w1,w5,w8],[w252,w0,w1,w5,w3,w2],[w28,w0,w1,w5,w8,w33],[w84,w0,w1,w5,w8,w33],[w29,w28,w0,w1,w5,w8],[w29,w84,w0,w1,w5,w8],[w28,w1,w5,w8,w36,w2],[w0,w1,w5,w36,w12,w2],[w182,w0,w1,w5,w8,w2],[w0,w1,w101,w5,w8,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_4 : LevelN true s18_T 5 s18_d_5_4 := levelStep_fast (nl := 134) (nx := s18_x_4) (decHints s18_P 432 [18109833854551569771,1897899410849217294,12787714127647948795,3691609794305659103,1423057488717757243,12818366021827158331,2251720089077353747,12814134784189461427,15738738443866469306,14881129683706868,9812187946342548144,3652884089109285171,13335455552899315515,13382731822312156066,17378167149783102210,2073431540083248294,14742958951076203169,77320612871386041,12219125559344474736,8053267059485118673,8004655208414032827,7715078812848077483,1835984492333962938,1214423446360641751,8031028397289074957,17778734659792766205,2951845062644954086,16411046052525555617,1007479159571560689,1553584701329587195,4256945218550232819,4268229626642756065,8339182941123096849,17398938043619046715,4578873514302216916,12818269255329429208,4197075564131252922,10046740972280122142,6884717354278113967,7893518191613753040,13311999181401404335,432151135230933128,16767995557953025679,3533065383967006257,9868146621259446159,6555428218746260209,11647354282397694576,1904]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_5 : List (List Nat) := [[w34,w28,w1,w5,w8,w2],[w34,w84,w1,w5,w8,w2],[w34,w0,w1,w5,w12,w2],[w66,w0,w1,w5,w8,w2],[w66,w0,w1,w5,w12,w2],[w183,w0,w1,w5,w12,w2],[w253,w0,w1,w5,w12,w2],[w66,w1,w3,w36,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_5 : LevelN true s18_T 5 s18_d_5_5 := levelStep_fast (nl := 134) (nx := s18_x_4) (decHints s18_P 33 [17296684667981180673,105182614720425766,17776166709331718570,90]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := ((s18_d_5_0 ++ (s18_d_5_1 ++ s18_d_5_2)) ++ (s18_d_5_3 ++ (s18_d_5_4 ++ s18_d_5_5)))
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append (LevelN_append s18_l_5_0 (LevelN_append s18_l_5_1 s18_l_5_2)) (LevelN_append s18_l_5_3 (LevelN_append s18_l_5_4 s18_l_5_5)))
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 328 = s18_d_5.length := by decide +kernel
def s18_d_6_0 : List (List Nat) := [[w254,w6,w0,w1,w3,w4,w2],[w22,w0,w1,w105,w2],[w0,w1,w158,w3,w4,w2],[w184,w0,w1,w5,w2],[w0,w1,w45,w5,w3,w4,w2],[w0,w1,w45,w5,w3,w2],[w22,w0,w1,w45,w3,w2],[w0,w1,w45,w8,w3,w4],[w77,w0,w1,w45,w3,w4],[w0,w20,w3,w7,w4,w2],[w46,w0,w1,w3,w4,w2],[w29,w0,w1,w20,w3,w4,w2],[w0,w1,w20,w5,w8,w4,w2],[w0,w20,w5,w3,w7,w2],[w46,w0,w1,w5,w3,w2],[w0,w1,w20,w5,w3,w2,w33],[w29,w0,w1,w20,w5,w3,w2],[w0,w1,w20,w5,w8,w2],[w116,w0,w1,w8,w3,w4,w2],[w116,w0,w1,w3,w4,w2],[w0,w1,w255,w3,w4,w2],[w120,w0,w1,w20,w3,w4,w2],[w0,w1,w256,w3,w4,w2],[w0,w1,w20,w121,w3,w4,w2],[w0,w1,w257,w3,w4,w2],[w159,w0,w1,w3,w4,w2],[w0,w1,w89,w5,w2],[w11,w0,w25,w3,w4,w2],[w54,w24,w1,w3,w4,w2],[w54,w0,w25,w3,w4,w2],[w54,w0,w1,w5,w3,w4,w2],[w54,w0,w1,w5,w3,w2],[w22,w54,w0,w1,w3,w2],[w11,w0,w86,w3,w4,w2],[w0,w1,w75,w5,w3,w4,w2],[w0,w1,w75,w5,w3,w2],[w22,w0,w1,w75,w3,w2],[w11,w31,w0,w1,w3,w4,w2],[w11,w6,w0,w1,w5,w3,w2],[w22,w11,w6,w0,w1,w3,w2],[w11,w6,w0,w1,w8,w3,w4],[w11,w0,w1,w72,w3,w4,w2],[w14,w11,w0,w1,w5,w3,w2],[w14,w22,w11,w0,w1,w3,w2],[w14,w11,w0,w1,w8,w3,w4],[w50,w0,w1,w3,w4,w2],[w11,w0,w3,w7,w4,w2],[w29,w11,w0,w1,w3,w4,w2],[w11,w0,w1,w5,w8,w4,w2],[w0,w1,w5,w3,w81,w2],[w50,w0,w1,w5,w3,w2],[w15,w11,w0,w1,w5,w3,w2],[w11,w0,w5,w3,w7,w2],[w11,w0,w1,w5,w3,w2,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 328) (nx := s18_x_5) (decHints s18_P 1096 [360321513351833099,7052821355888240720,11025412268945065060,16141173761718819664,121626879641651329,12038527625187036990,6319218033498907047,9279803080951575833,4396591924457725448,3141700566950933930,2245891808591085584,4469963952230608906,4928677460820273063,8897873733836102491,13093160428887607424,8575022356161343493,2288327465614226362,6581365122996220279,12912399972501403317,863653948437150373,11025287653078555403,8906151600785043896,9799844341628304230,14650267070487072015,868262411160720251,16932192850118408323,8842713818732472913,11760322884027130138,14195445398040443420,11025286901238048095,16153060748725809401,604309937888165027,12321882684131508168,612753641827415537,3106000636194521131,15424559093757543155,16424627910913039015,17906368196235145696,1026655334104051584,11052032178013604619,220405242957339478,5407515880582067742,20710751894571408,14750884242603118635,1490891247143160671,14130918239426531737,770479148623203471,49552013916596220,16235953523292003163,5879749145747691811,8205934489925655323,265730077601329312,1256811059960967227,6862942334520240039,12732251239662886421,12838251856090833444,13448351820996261040,17701998716553065652,2717107754334768115,11626754877206755868,11806814943197637017,14605660339034628554,2502340656378870433,13020581763360688994,1525512049175175344,12875914964297784153,3115195650610016947,10453616881720207931,12803982989556029739,17487600990974292410,2786067432895612711,3724603862912340555,4011035167458097707,11597084884449016247,8838159383336733473,8591477461084021232,13479223047634237354,12805063688808935652,7371153762978319249,12354976280276257659,13066426540601972151,17525112904724821685,12160217846931241476,14632541548949763514,16409080418986475979,4298912479224100208,2880263449202066747,17950005729443781546,12511759745159323543,1953341340703574698,4298901031575794490,6294535979596949706,11923063479797141626,12081884657485750156,13141279022806336785,12067989625184692419,11741925715622900218,14513648]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w29,w11,w0,w1,w5,w3,w2],[w11,w0,w1,w5,w8,w2],[w0,w1,w8,w3,w161,w4,w2],[w117,w0,w1,w8,w3,w4,w2],[w117,w0,w1,w3,w4,w2],[w11,w0,w8,w3,w12,w4,w2],[w11,w0,w3,w12,w4,w2],[w258,w0,w1,w3,w4,w2],[w120,w11,w0,w1,w3,w4,w2],[w259,w0,w1,w3,w4,w2],[w11,w0,w1,w121,w3,w4,w2],[w0,w1,w260,w3,w4,w2],[w9,w26,w6,w1,w4,w2],[w0,w1,w185,w3,w4,w2],[w0,w1,w261,w3,w4,w2],[w26,w0,w1,w25,w3,w4,w2],[w10,w26,w6,w0,w1,w3,w4],[w26,w6,w1,w25,w3,w4,w2],[w31,w26,w6,w1,w4,w2],[w26,w6,w1,w3,w4,w37],[w10,w26,w6,w1,w3,w4],[w26,w0,w1,w86,w3,w4,w2],[w14,w10,w26,w0,w1,w3,w4],[w26,w61,w1,w3,w4,w2],[w0,w48,w3,w4,w2,w37],[w162,w0,w1,w3,w4,w2],[w0,w1,w48,w5,w4,w2],[w0,w1,w48,w5,w2],[w0,w163,w3,w4,w2],[w186,w0,w1,w5,w2],[w9,w0,w1,w5,w2,w187],[w9,w0,w30,w1,w5,w2],[w0,w30,w1,w97,w3,w4,w2],[w0,w1,w97,w3,w4,w2],[w0,w30,w1,w3,w4,w37],[w10,w0,w30,w1,w3,w4],[w0,w30,w1,w5,w4,w2],[w0,w30,w1,w5,w2],[w6,w0,w1,w3,w67,w4,w2],[w9,w6,w0,w1,w5,w2],[w9,w6,w1,w3,w67,w4,w2],[w6,w1,w3,w67,w4,w2],[w9,w6,w1,w25,w3,w4,w2],[w13,w9,w6,w1,w4,w2],[w9,w6,w1,w3,w4,w37],[w10,w9,w6,w1,w3,w4],[w9,w6,w1,w5,w4,w2],[w9,w6,w1,w5,w2],[w14,w9,w0,w1,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 328) (nx := s18_x_5) (decHints s18_P 1031 [536578281659640634,13285402374026395408,516562842329744115,12093044269389906032,17825121819696493391,16478722886992592932,7391844167629497776,8308871936891794617,8888922363379585303,17422968941979583579,13049621215550614034,770715500959388081,12805169227586489228,192284423686828625,6561939318066163852,16163895928568197211,2289841484808257,813756313695167044,1968366654374523873,434035582504207643,5886685378103704382,5425436777463722161,4632993130967483392,13483223906534535168,13474826307928570667,13513927120386728635,4633078445368916875,3684620180168358843,7595602431237504555,13372513730729129401,2613691026702922756,12894309701472508702,1322696623184679338,14566244442238046617,2261253047861745,1636693090627389201,1153414915199566264,1804413411593844760,5739589251297379248,11647355040644021108,11797807298820422463,71575316899763231,137480784297593314,121627143233813310,4268052617619368704,15793562058584351019,16995228255152684464,13203273948174289161,265777308036513299,11435395921567809793,4268130279472795792,12831101938229583383,12846032103059992757,12993361791316744997,4928814471906476208,15788911255138840754,4662431233621482335,821493589303407627,3110673360664703611,9300245612081973401,1765711220900895515,13296904842426453211,17298391055905700098,2518268714487558341,11225205833056041567,17915055435346403115,13501751186082970468,17487887461007028915,454405359252752853,12889420896628493919,2271205591340223922,500052406595944469,17357925741975417312,2615394308550402002,16713619390674940594,16356162035299270879,3109883178629930539,2443398542897803074,2934292942810132095,16304212330301767903,10077681116920271538,3108244897606699147,2462116782135216171,14736537464910049970,9812089642281894024,10055311981050527868,13308140402960533563,11293893755650212536,626153196162321967,4263526703872085424,626351280217562923,12722452579745741568,13776277320052355768,987466082369535410,15787152145485192171,15793571595745624539,15784619555764944304,219]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_2 : List (List Nat) := [[w9,w18,w1,w5,w2],[w0,w164,w1,w3,w4,w2],[w9,w61,w1,w3,w4,w2],[w9,w0,w1,w5,w2,w37],[w262,w0,w1,w3,w4,w2],[w10,w9,w0,w1,w5,w4,w2],[w10,w9,w0,w1,w5,w2],[w9,w0,w1,w7,w4,w2],[w9,w0,w7,w4,w2],[w9,w1,w5,w23,w2],[w15,w9,w0,w1,w5,w2],[w15,w9,w1,w5,w2],[w9,w0,w1,w5,w7,w2],[w9,w0,w5,w7,w2],[w32,w9,w0,w5,w2],[w9,w0,w1,w5,w2,w33],[w29,w9,w0,w1,w5,w2],[w0,w1,w263,w3,w4,w2],[w71,w6,w1,w3,w4,w2],[w10,w71,w0,w1,w3,w4,w2],[w21,w0,w1,w25,w3,w4,w2],[w10,w21,w6,w0,w1,w3,w4],[w21,w6,w1,w25,w3,w4,w2],[w10,w21,w6,w1,w3,w4],[w188,w0,w1,w3,w4,w2],[w98,w6,w1,w3,w4,w2],[w10,w98,w0,w1,w3,w4,w2],[w10,w0,w102,w1,w3,w4],[w188,w0,w102,w1,w3,w4],[w69,w6,w1,w25,w3,w4,w2],[w10,w69,w6,w1,w3,w4],[w165,w0,w1,w3,w4,w2],[w122,w0,w1,w25,w3,w4,w2],[w31,w0,w1,w25,w3,w4,w2],[w189,w0,w1,w25,w3,w4,w2],[w190,w0,w1,w25,w3,w4,w2],[w10,w6,w0,w25,w3,w4],[w6,w0,w1,w264,w3,w4,w2],[w166,w6,w0,w1,w3,w4,w2],[w6,w0,w1,w25,w5,w3,w2],[w22,w6,w0,w1,w25,w3,w2],[w6,w0,w1,w25,w8,w3,w4],[w77,w6,w0,w1,w25,w3,w4],[w10,w0,w25,w3,w4,w2],[w0,w1,w25,w5,w3,w4,w2],[w0,w1,w25,w5,w3,w2],[w22,w0,w1,w25,w3,w2],[w0,w1,w25,w8,w3,w4,w2],[w0,w1,w25,w3,w59,w4,w2],[w24,w6,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_2 : LevelN true s18_T 6 s18_d_6_2 := levelStep_fast (nl := 328) (nx := s18_x_5) (decHints s18_P 1050 [16160868401287268608,3102482437946719922,10820916094335400763,13049620872284545686,12974626712715547057,5413936077835586045,18281253427257894450,12335257912874372899,819614511377652539,12951402392347455547,4601287093354607549,8338199046945520386,10554145172350557403,12805169226250062633,13988827651425831761,13164452795613310244,13419320215820497094,1791785795320824307,7763548380390028911,6049378076121053995,4283471574426659643,12818288944399220151,1256807418707096756,10462974355400936215,953370856261753209,4297824725155647803,13217814981666225115,10379000547160686013,16149376439755543008,450080553656509361,521075534561585950,265721654537834992,73095789738459152,12802345129822154542,18252807830751900659,1157608715425930003,4313106274600357904,16232373909869958463,1232696619072292532,12698762519718901919,1230522224033627907,15846468854876986171,1963426615662432219,2169696066479738718,3962463141605130143,2167270551313963835,1673957829926301871,13203271231114525553,2030910224161929075,12334816099031792446,72347108576729727,7061007800647220657,986333388680977371,12759250763716301019,16074104749578902301,193676727487761216,12817767337140387248,11462177765011330554,2139510178037559993,6572171672407247745,9836855891250715025,254038349881509997,10054347962201978576,9598172979295651971,885832693869398917,9849587015371738179,14064988760702924392,1968522815566715680,217379705022457115,4085367706594182656,1153352642067450099,13045558421653878544,7316186655410490192,2460164049719144630,2464069709709967651,6409269066257384115,3004614032195011618,1954776789624759439,1968522809195934235,10318321951229130011,1804577545781460517,5886400818688815122,14390803697980114210,194412075877052971,3140124150112848786,4125018744798050938,2859956374415844336,13093296407077076802,2355957698208527541,6605104038608095154,5886685308299205458,15756471805499030812,11070220273405049507,13471667383662809513,11768151712302480049,8077647534767485083,7720846449019222791,7076047041916352037,13423906200277529782,13526476486487028260,1979]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_3 : List (List Nat) := [[w34,w6,w1,w3,w4,w2],[w6,w0,w1,w185,w3,w4,w2],[w13,w31,w6,w0,w1,w4,w2],[w31,w6,w0,w1,w3,w4,w37],[w31,w6,w0,w1,w5,w4,w2],[w31,w6,w0,w1,w5,w2],[w31,w6,w0,w1,w8,w4],[w0,w1,w169,w3,w4,w2],[w31,w0,w1,w5,w2],[w6,w0,w1,w265,w3,w4,w2],[w191,w6,w0,w1,w3,w4],[w191,w0,w1,w3,w4],[w6,w0,w170,w1,w3,w4,w2],[w42,w6,w0,w1,w3,w4],[w13,w6,w0,w1,w5,w4,w2],[w13,w6,w0,w1,w5,w2],[w6,w0,w266,w1,w3,w4,w2],[w6,w0,w80,w1,w3,w4,w2],[w6,w0,w1,w192,w3,w4],[w6,w0,w1,w5,w3,w37],[w22,w6,w0,w1,w3,w37],[w6,w0,w1,w99,w3,w4],[w6,w53,w1,w3,w4,w2],[w10,w6,w53,w1,w3,w4],[w10,w24,w6,w0,w1,w3,w4],[w10,w24,w6,w1,w3,w4],[w6,w0,w103,w1,w3,w4],[w10,w6,w0,w1,w5,w3,w4],[w10,w6,w0,w1,w5,w3],[w22,w10,w6,w0,w1,w3],[w6,w0,w1,w3,w17,w4,w2],[w0,w1,w3,w17,w4,w2],[w52,w0,w1,w3,w4,w2],[w6,w0,w1,w3,w7,w4,w2],[w6,w0,w3,w7,w4,w2],[w29,w6,w0,w1,w3,w4],[w6,w0,w1,w5,w8,w4],[w6,w0,w1,w5,w3,w17,w2],[w0,w1,w5,w3,w17,w2],[w52,w0,w1,w5,w3,w2],[w15,w6,w0,w1,w5,w3,w2],[w6,w0,w1,w5,w3,w7,w2],[w6,w0,w5,w3,w7,w2],[w32,w6,w0,w5,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_3 : LevelN true s18_T 6 s18_d_6_3 := levelStep_fast (nl := 328) (nx := s18_x_5) (decHints s18_P 1102 [13021701146460687200,57362710063558900,8915926024989670331,2335030235673676619,13502392782363800753,14633515739443146847,10050742406825161163,17491611701529346091,3160135141377452947,84169750693984319,9185355508218378416,12875794326351447537,8897713953504966242,1822713990932794380,12805159466570570558,10381106718324658769,1950536795631456656,873423105854341121,12876883208488812801,1956896824628526525,9638767345605643,288767066706699912,11403650947057065568,8552164250422740450,8871382610349880388,3110715737409030187,8264867479850519564,7740300038838994977,8552179061554445345,3137749732646032369,1705309290605622575,4325910508163561647,13473273710930227260,10040413332381807717,6148639838526929667,3687088287573572436,2123222010017577864,2106342247324954719,12912580795397310799,4159552808635904825,2098003597382072451,2099353194556238592,3714268525716259979,17549270346981276445,4630826464075549659,2860984094192591944,2500196153610973819,12836960029129780003,7384579905381169959,5488528380229004108,10028156601833881676,3137649430580913803,3396708131165368363,3130002225327960883,5976526014400113408,3110706079532788523,16933304986659138355,1012333734721825597,13380950968577820459,13198690934745903801,5044246288794989234,17524445503311022891,12735618855585657746,4115042884983828661,1957688807473592623,813844260980020553,13022469601564904219,3328921756740694449,13020319231964838699,5405433820119692469,17380371042873326900,6604793932737591285,13598261455921209179,17920052546458309942,18103977594318733220,3678300964861507059,7172117866705405253,13058104758054761270,9453913456688444082,13889157543617563033,14667975703077794560,14051378612239338544,9185639766476467072,17871053593787364176,17843133290416112600,3689913963859905412,8696303490912170447,17949997000551250554,14931888092627450233,3654577034343285555,3652896153950300955,16362688730893069107,4507877495113511601,933137061948765491,2087324417146679557,17866767211979518325,16930045845820998863,17566559946675703680,10338778161526158124,4592582964531753239,10076803477087141811,18100864790315266927,13456744636501718515,15509677757745626936,3698356701359845859,12759119370380173077,3499168522008474419,17549176675939597107,13180]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_4 : List (List Nat) := [[w6,w0,w1,w5,w3,w33],[w29,w6,w0,w1,w5,w3],[w6,w0,w1,w5,w8,w2],[w6,w0,w1,w5,w8],[w6,w1,w3,w36,w4,w2],[w6,w0,w1,w3,w12,w4,w2],[w6,w1,w8,w3,w36,w4],[w34,w6,w0,w1,w8,w3,w4],[w34,w6,w1,w8,w3,w4],[w6,w0,w1,w8,w3,w12,w4],[w6,w0,w1,w3,w12,w4],[w6,w0,w1,w193,w3,w4],[w92,w1,w3,w4,w2,w70],[w13,w0,w1,w5,w2,w70],[w123,w0,w1,w5,w3,w2],[w22,w123,w0,w1,w3,w2],[w0,w1,w5,w194,w2],[w0,w1,w86,w5,w3,w2],[w22,w0,w1,w86,w3,w2],[w0,w1,w3,w173,w4,w2],[w0,w1,w5,w72,w2],[w14,w58,w1,w3,w4,w2],[w14,w92,w1,w3,w4,w2],[w14,w42,w0,w1,w3,w4],[w14,w13,w0,w1,w5,w2],[w14,w54,w10,w0,w1,w3,w4],[w14,w42,w10,w0,w1,w3,w4],[w14,w0,w103,w1,w3,w4],[w14,w10,w0,w1,w5,w3],[w14,w22,w10,w0,w1,w3],[w14,w0,w1,w5,w8],[w14,w0,w1,w8,w3,w12,w4],[w14,w0,w1,w3,w12,w4],[w10,w0,w63,w3,w4,w2],[w0,w1,w63,w5,w3,w4,w2],[w0,w1,w63,w5,w3,w2],[w22,w0,w1,w63,w3,w2],[w0,w1,w63,w8,w3,w4,w2],[w0,w1,w63,w3,w59,w4,w2],[w13,w18,w0,w1,w5,w4,w2],[w13,w18,w0,w1,w5,w2],[w18,w0,w80,w1,w3,w4,w2],[w18,w24,w1,w3,w4,w2],[w0,w1,w3,w73,w4,w2],[w18,w0,w1,w3,w7,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_4 : LevelN true s18_T 6 s18_d_6_4 := levelStep_fast (nl := 328) (nx := s18_x_5) (decHints s18_P 1033 [17372793295489553715,3419654853867283229,1005200124607068349,7796746048205664117,12911823775151130307,12777604198489928498,3141809064392069810,8300894678714364975,11066101930394828623,3459522760953508576,3112879231830536238,13420492913436124035,17488550308713012722,17296366421100639208,1121118339631969053,21378625654751923,4021629933502553331,5977043955424141099,5165631144140916915,5196592804597744776,6337288160631284836,8897710187538774907,197890130155603888,28776349607301168,8911770130971308902,13024142028266322811,9167630884974588594,17448263397500741621,14394710267065771277,15447558685894162615,13143898250696177905,3653181002810917554,9778081948192912995,13238256044500759224,2162373376734143019,1158484795073450207,4331904015752693504,5623240839177176891,8302114954594112309,9345022566965916640,16173331201126336539,16225910278466700081,1945584726344543747,8285060878274462177,3698364185977790624,11184408685375494677,12082933135254952755,31974974470883247,819855510010041527,10744211371001503505,1157462419247593830,1369942255025000465,12759228881744027486,1006836100377981201,14950618466162451653,13295154745913254987,1492012313778786580,3529616716238823953,13746636777039051550,14303411441054435255,4389982640460563652,12099830868587541441,14916782883787227514,11474306026740846348,4355809750101976005,17461614583599991612,8367112808688477213,5505162688992521036,3725581816402053213,8367109639987492651,4266013740575858668,13381165354451940155,14505269226317817,2220924164959283,230531351957750239,15924380712163868908,3329743338493312719,6337080895832248008,14899118264531551871,7877041854426826206,9398773823187003126,3167352428119080,13043088256707637986,12240930138662442277,744143259888115771,18226219936396185745,11725931454994167936,1329166322821171600,482028098023022543,3136842908576029985,1212627118188396587,13709484189987495600,12839826109435784003,7147981943348113963,9657501237079356086,13266297231680156640,124288807289297809,5141803971388979483,1041562649474139]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_5 : List (List Nat) := [[w18,w0,w3,w7,w4,w2],[w0,w1,w5,w3,w73,w2],[w18,w0,w1,w5,w3,w7,w2],[w18,w0,w5,w3,w7,w2],[w32,w18,w0,w5,w3,w2],[w18,w0,w1,w5,w8,w2],[w34,w18,w1,w3,w4,w2],[w18,w0,w1,w3,w12,w4,w2],[w0,w49,w1,w3,w4,w2],[w0,w49,w1,w3,w4],[w0,w58,w1,w5,w2],[w267,w0,w1,w3,w4,w2],[w83,w1,w3,w4,w2],[w76,w0,w1,w3,w4,w2],[w76,w1,w3,w4,w2],[w42,w0,w1,w5,w2],[w268,w0,w1,w3,w4,w2],[w0,w1,w65,w5,w4,w2],[w0,w1,w65,w5,w2],[w13,w0,w1,w5,w23,w2],[w15,w13,w0,w1,w5,w2],[w13,w0,w5,w7,w2],[w13,w0,w1,w5,w2,w33],[w29,w13,w0,w1,w5,w2],[w0,w269,w1,w3,w4,w2],[w270,w0,w1,w4,w2],[w271,w0,w1,w3,w4,w2],[w175,w61,w0,w1,w3,w4,w2],[w61,w0,w1,w5,w3,w2],[w22,w61,w0,w1,w3,w2],[w0,w1,w5,w99,w2],[w272,w0,w1,w3,w4,w2],[w54,w53,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_5 : LevelN true s18_T 6 s18_d_6_5 := levelStep_fast (nl := 328) (nx := s18_x_5) (decHints s18_P 945 [4746612982884561203,4268177968815893343,3691614346080619933,17645160188142829491,2157280519410169158,16076499370067339220,6138469003386007889,3625924409171618419,4746788763149131579,4283226389577152526,4590383941285518007,8042649636780061619,4589700166660201973,2178462075436530491,8148055382887216051,3331429192606775099,8141646110027936227,16947073506477084720,5899490326185975299,3703660594154996406,12683456019121811558,5072493479913419893,14950594275837457988,12805151629764594507,16173866587791705169,16430227365740945027,16293603301451228290,1155065588014350341,17501147100124870112,5899562808319735053,17387968603872505352,13143669428953654557,1970212071390884119,5439023493031032091,17870457181948901243,6560356105004827933,7444927050396273483,5430799157065108342,1102074911796186043,13105891955819896339,14203773705153918391,8150127402980335873,14106733270042913310,12080643702862338547,5951824322845176289,4501265026594970395,8164588076895351040,12787715444112563063,5899452140231314204,8265164982130646525,13323887531653691287,9303876840434249337,959793485939868033,1226700870423162369,12699026569142837255,17295980304325374902,9303876499574373431,1241933636696350193,6635897306523754353,8149669360297932561,1226700869954822001,4367072992232349169,2157753599822782268,1923347454810638934,12642667843231497233,531951681510699978,12080643793170448444,8193931259627684113,8838098765374125867,1273130789251387708,6995146926014001841,11025007741336061285,9808279393261001552,12817559459700584929,11415423614439855846,1842266278556554853,7724600379892150709,232324467455103593,16112071934395764906,4680148898633816417,15263230355693321019,11217089718606076723,8575303462340912027,1705302076344564384,1257036304827355198,1240520770544824599,1267606695783895323,12805257208653372171,17463585078345361745,47883868868159005]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_6 : List (List Nat) := [[w42,w0,w53,w1,w3,w4,w2],[w124,w0,w53,w1,w3,w4,w2],[w10,w0,w176,w1,w3,w4,w2],[w10,w0,w53,w1,w5,w3,w2],[w22,w10,w0,w53,w1,w3,w2],[w125,w24,w1,w3,w4,w2],[w42,w24,w0,w1,w3,w4,w2],[w124,w24,w0,w1,w3,w4,w2],[w10,w100,w0,w1,w3,w4,w2],[w10,w24,w0,w1,w5,w3,w2],[w22,w10,w24,w0,w1,w3,w2],[w100,w24,w0,w1,w3,w4,w2],[w273,w24,w0,w1,w3,w4,w2],[w24,w0,w1,w5,w3,w4,w2],[w24,w0,w1,w5,w3,w2],[w22,w24,w0,w1,w3,w2],[w24,w0,w1,w8,w3,w4,w2],[w24,w0,w1,w3,w59,w4,w2],[w10,w83,w1,w3,w4,w2],[w10,w76,w0,w1,w3,w4,w2],[w10,w76,w1,w3,w4,w2],[w10,w0,w3,w12,w4,w2],[w42,w10,w0,w1,w5,w2],[w274,w0,w1,w3,w4,w2],[w10,w275,w0,w1,w3,w4,w2],[w0,w1,w3,w39,w4,w2],[w40,w0,w1,w3,w4,w2],[w15,w10,w0,w1,w3,w4,w2],[w10,w0,w3,w7,w4,w2],[w10,w0,w1,w5,w3,w39,w2],[w0,w1,w5,w3,w39,w2],[w40,w0,w1,w5,w3,w2],[w10,w0,w1,w5,w3,w23,w2],[w15,w10,w0,w1,w5,w3,w2],[w10,w0,w5,w3,w7,w2],[w10,w0,w1,w5,w8,w2],[w34,w10,w0,w1,w3,w4,w2],[w0,w1,w3,w74,w4,w2],[w15,w0,w1,w68,w3,w4,w2],[w0,w1,w68,w3,w4,w2],[w0,w1,w3,w62,w4,w2],[w16,w0,w1,w3,w7,w4,w2],[w16,w0,w1,w3,w4,w2],[w56,w0,w1,w3,w7,w4,w2],[w0,w1,w3,w47,w7,w4,w2],[w0,w1,w3,w47,w4,w2],[w16,w0,w3,w7,w4,w2],[w0,w3,w7,w119,w4,w2],[w50,w0,w3,w7,w4,w2],[w56,w0,w3,w7,w4,w2],[w0,w3,w47,w7,w4,w2],[w40,w0,w3,w7,w4,w2],[w0,w1,w5,w12,w4,w2],[w0,w1,w3,w23,w7,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_6 : LevelN true s18_T 6 s18_d_6_6 := levelStep_fast (nl := 328) (nx := s18_x_5) (decHints s18_P 1155 [14275836699680271348,16080983185058871327,13406197803109100897,3133081075670457842,2495603743363180983,6736246713182477179,10552321915205312379,32052050130572484,8102502940622839722,5415907973666974627,1004895452957815985,1825279951139812630,3971610635888865717,5124521345067680242,1257031621900589247,8205390424549294193,2157983656468915127,2159387518974766983,16726275676400512407,8185591637685727984,7430951665196246784,835169183199638706,9299934491936302376,8205308528835093016,5430052474435443370,6587627943585872743,14684850095218449227,1034530619284501937,1250693479078275707,17849872797966732043,818435460755999319,16908516258630561975,16115981096196709873,8205306386655980641,8636342907411329452,10451530214643149690,12817571722885707033,5439053905586711361,3894237210394707124,1966977044090761995,10606863388742816185,12912019489978819001,6598258964502459460,11665302930496625435,12919428113716956235,7284415403834851253,6011121789610317363,4193936415697140343,16124889951264531895,17465205077927678560,4521342167560609638,6683284617626246970,4193520714436130099,16109860871842165171,2157235720600916576,13374162235949724424,3722844334959076257,17296638861265351587,13166036144740833309,853336193643706930,18085228309542040031,11904112355898132253,8598812276964173585,11763032180802093535,16068890969477720695,11058889744029268337,17490348395686246263,3705111689506305821,6215103047932193143,801838870252828244,5886685328555180578,11655819460468246596,13962207827540134731,1953250218492605631,3914397436456888245,13092161149652395317,5886685385196115376,6582951219018691403,813827365212042682,1011985557434488139,7256788898268534859,3335936853159491510,3987013147726687675,267318376709521887,13092868307199940439,3698312171465493316,12733131009588663731,12353671838771141456,13416468892267647191,2158133033737878710,13096380692050873688,18073035327084228533,1034696772988939536,13449836949470469115,16094940059885982437,8482172375238129281,7735871023787390891,9358255018066275275,10096045599785422247,4300369297309326250,3692881005577464661,15725329778384953339,4268106207001787296,17829585945166331823,5047971933860133800,6299219997872297747,18112170602035884891,13056805543396630363,10350216790176216757,3870196968273686977,10312324715168693555,13913812897976161499,14635514715706929600,16410186628096662299,2158268017500961553,13815552380562521032,13203212086431126458,1333592375810145139,9358213410081958715,496999055293]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_7 : List (List Nat) := [[w0,w3,w23,w7,w2],[w179,w0,w1,w5,w3,w2],[w0,w1,w5,w8,w23,w2],[w0,w1,w5,w3,w74,w2],[w15,w0,w1,w68,w5,w3,w2],[w0,w1,w68,w5,w3,w2],[w50,w15,w0,w1,w5,w3,w2],[w15,w0,w1,w5,w85,w2],[w52,w15,w0,w1,w5,w3,w2],[w15,w0,w1,w5,w3,w62,w2],[w0,w1,w5,w3,w62,w2],[w15,w0,w1,w5,w8,w2],[w16,w0,w1,w5,w3,w7,w2],[w16,w0,w1,w5,w3,w2],[w56,w0,w1,w5,w3,w7,w2],[w0,w1,w5,w8,w7,w2],[w0,w1,w5,w3,w47,w7,w2],[w0,w1,w5,w3,w47,w2],[w16,w0,w5,w3,w7,w2],[w0,w5,w3,w7,w119,w2],[w50,w0,w5,w3,w7,w2],[w56,w0,w5,w3,w7,w2],[w0,w5,w8,w7,w2],[w0,w5,w3,w47,w7,w2],[w40,w0,w5,w3,w7,w2],[w32,w0,w5,w8,w2],[w19,w0,w1,w5,w3,w2],[w19,w1,w5,w3,w2],[w174,w1,w5,w3,w2],[w82,w0,w1,w5,w3,w2],[w0,w1,w5,w8,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_7 : LevelN true s18_T 6 s18_d_6_7 := levelStep_fast (nl := 328) (nx := s18_x_5) (decHints s18_P 1022 [6651556828452465425,12952268684144933717,1241774212765335487,17414026814085507899,13100900649609721885,10511185149754064819,14195351867048719152,12914752574708516264,2962788605523271170,9358254892099961088,8158585121411292957,16145703836555796224,3460050801496428978,5982193204419494659,12080648843284382464,651055140107748019,3395156193645203755,1185561133799684006,11798019504267961903,11068277025653062826,7574485149211078938,18031114359261605242,6421559884196575517,9880327133597241823,4785184425614235,7478736657832721,3112269707415723505,14492017692417495519,1031098586640544435,17489851384092361013,3111480125453174182,361742875235607007,3112993091130405171,1155157870755410195,16077321331621597663,1157426402363915409,17370915896064709087,8598902213534878237,4587668844233490805,3521608146225139956,4896837441336183466,2159926013391517559,18134583012521379866,13407491222993218875,4898468145865379059,1221216428405478463,4187771153272894807,9249267407120907178,2126226227897700221,6697118659700977979,5340690407322906995,18022868557328430049,15704583476155429299,1703301116694754975,17306183221816527915,6005508264533449245,3707998696729949495,12266173233683311505,1540151204899331573,18091375447251841295,12536765848955047931,1223308939322360287,18240106237825645050,1099998509826659613,4256176121502174705,11658407295912753916,12368884236486167292,11664229209749811617,8799505410950865723,14564064203272988587,11658407296034835707,6033322504598760076,13234812329611474373,18100881420038680863,18157172268105376223,11988828102247932127,12745099670376348475,18089585248646181823,1275045558712655633,11664228605631782673,6778448812329082365,2178250052243677565,13172759489430983135,8445773172815109631,16076362615767685619,2176471032598565809,4200484041254379066,3682457573512868319,3584802606285971258,8635427135574156195,8318455812755804541,2177436754506366483,12282221594051785441,12817131950134604631,17302666069711063173,15690412588681781154,16368606342474996726,17549291030851853299,12330285897159510813,15614511844591120863,9096622396033309686,8511232335021043083,16941965152339211235,16081795592929280739,16154445057034696801,11903949773102579873,17796665895835773201,17526236459369183439,1279549466915834909,16423253397984899934,770418168566087186]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_8 : List (List Nat) := [[w29,w0,w1,w5,w8],[w0,w1,w5,w8,w36,w2],[w0,w1,w5,w36,w2],[w34,w0,w1,w5,w8,w2],[w0,w1,w5,w8,w12,w2],[w0,w1,w5,w12,w2],[w0,w1,w3,w36,w12,w4,w2],[w182,w0,w1,w8,w3,w4,w2],[w0,w1,w101,w8,w3,w4,w2],[w34,w0,w1,w3,w12,w4,w2],[w34,w0,w1,w101,w3,w4,w2],[w0,w1,w101,w3,w4,w2],[w66,w0,w1,w8,w3,w4,w2],[w66,w0,w1,w3,w12,w4,w2],[w66,w0,w1,w3,w4,w2],[w183,w0,w1,w3,w12,w4,w2],[w195,w0,w1,w196,w3,w4,w2],[w0,w1,w196,w3,w4,w2],[w276,w0,w1,w3,w4,w2],[w0,w1,w277,w3,w4,w2],[w278,w0,w1,w3,w4,w2],[w197,w0,w1,w198,w3,w4,w2],[w0,w1,w198,w3,w4,w2],[w279,w0,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_8 : LevelN true s18_T 6 s18_d_6_8 := levelStep_fast (nl := 328) (nx := s18_x_5) (decHints s18_P 489 [1808495499035273459,4331884839913570783,72339395934449633,13969903329589799758,9331858778725225397,10605987644592492545,11474626019778757552,4268034887320153601,17658036758651809281,1266039918015814849,2162257168063798775,2159689187316056217,5472634130397204892,12977268902144924,12402339161868291965,14932229934943051249,9084519879715942685,8155924906076508647,13969902856547409393,5328496190568767660,16115960971072064845,18048876384708555937,13745512845836138269,16111480988765342998,13969985127130724448,5415304221357814901,1582365922007603979,6592176898994275339,338156347047231671,5407498565970688719,798739514592545537,1968522826347819185,1819655505843746075,1664005424182968799,5425654605129561524,1490938543328661771,5429934534597652917,5022031778517414927,13020105211098816347,5879753554800282468,13021237637888154395,5857791181992277600,11868586690357828379,13063618629386062667,12805169228669455184,5814404105810373457,5408272964235366581,13383243119626750853,12733095979896583348,7369326169408738484,11029514845664098980,13141703046629903185,2282686518212736432,8]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := (((s18_d_6_0 ++ s18_d_6_1) ++ (s18_d_6_2 ++ s18_d_6_3)) ++ ((s18_d_6_4 ++ s18_d_6_5) ++ (s18_d_6_6 ++ (s18_d_6_7 ++ s18_d_6_8))))
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append (LevelN_append (LevelN_append s18_l_6_0 s18_l_6_1) (LevelN_append s18_l_6_2 s18_l_6_3)) (LevelN_append (LevelN_append s18_l_6_4 s18_l_6_5) (LevelN_append s18_l_6_6 (LevelN_append s18_l_6_7 s18_l_6_8))))
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 384 = s18_d_6.length := by decide +kernel
def s18_d_7_0 : List (List Nat) := [[w11,w0,w20,w3,w4,w2],[w6,w0,w1,w20,w3,w4,w2],[w14,w0,w1,w20,w3,w4,w2],[w0,w1,w105,w3,w4,w2],[w184,w0,w1,w3,w4,w2],[w0,w1,w45,w20,w3,w4,w2],[w0,w1,w45,w3,w4,w2],[w280,w0,w1,w20,w3,w4,w2],[w125,w0,w1,w3,w4,w2],[w0,w1,w20,w5,w3,w4,w2],[w0,w1,w20,w5,w3,w2],[w22,w0,w1,w20,w3,w2],[w0,w1,w20,w8,w3,w4,w2],[w77,w0,w1,w20,w3,w4,w2],[w0,w1,w20,w3,w59,w4,w2],[w126,w0,w1,w20,w3,w4,w2],[w199,w11,w0,w1,w3,w4,w2],[w199,w0,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_0 : LevelN true s18_T 7 s18_d_7_0 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 931 [503911542247542283,17343961075579520992,4775013970111943680,154288678255476766,4919732101106140164,13549961335785685472,5535561941849604804,9512730667163892766,9358555094830531716,50823873951966248,802771048872558660,2891594635325518336,1946030372790348321,148484511462592592,306858611790962704,7233982029489091668,5834413996633236980,810846137683445472,5458965426960642532,9548761526264405510,2605475184652304868,288428751039260596,802849939967476868,3179579577981873196,12882461161905373826,9347317445059186711,9238567353120525339,941018178748353055,810842222349813883,4749078804301613858,5206231685124735556,5224703626569890888,1965047495923089966,16285295815285883316,289406883690216969,855965153738402878,6127860265130855260,11024905647207220228,12803763543481548809,18158522506738095361,8138154060492553404,13857541350234034112,6642257892737001226,16163495959732463527,242918466884536721,18428764842526507776,121630750285033683,504436695526021888,1080875431598533854,2848834788002050,12393976830501380251,289374992195760304,11027362772041332783,7351778910306873360,8138005611288464320,12731750916523165711,3126734268959602101,4442627210237424,914248973684522503,846677168146674352,832555170314762240,9535678056217906011,13266291158488423300,652757824379244977,13277887943211206908,6076561341378049456,10072440207760947212,6389342933340416798,10072578220693461787,9561740282592567432,2327846112640414152,11881141387947352354,1274889376530200442,16286407553021202715,5414648442689430017,1563412218499244066,33054337798401]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_1 : List (List Nat) := [[w0,w1,w89,w3,w4,w2],[w281,w11,w0,w1,w3,w4,w2],[w54,w11,w0,w1,w3,w4,w2],[w54,w0,w1,w3,w4,w2],[w282,w11,w0,w1,w3,w4,w2],[w0,w1,w75,w3,w4,w2],[w11,w26,w0,w1,w3,w4,w2],[w11,w21,w0,w1,w3,w4,w2],[w11,w6,w0,w1,w3,w4,w2],[w14,w11,w0,w1,w3,w4,w2],[w11,w0,w1,w5,w3,w4,w2],[w11,w0,w1,w5,w3,w2],[w22,w11,w0,w1,w3,w2],[w11,w0,w1,w8,w3,w4,w2],[w77,w11,w0,w1,w3,w4,w2],[w11,w0,w1,w3,w59,w4,w2],[w126,w11,w0,w1,w3,w4,w2],[w0,w1,w283,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_1 : LevelN true s18_T 7 s18_d_7_1 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 1074 [13610601600499364578,12849365544449286688,7346042115816823585,1157443800496664849,5441059400676223006,2174029963419855360,2532348256460122913,2647221902200515150,16293047410308201503,12817890110432027827,17707267594142764580,5411801427234991121,13034070163965718981,5414648687814134564,6567851736133950242,12474721013858432434,8915926026341301115,16281158255864103499,5421808146504613963,16313767049721750706,2747391906860116644,3021392122858310606,13989624866339627305,3112533536710563826,8915926026341301115,801844770582343938,2891629997806601250,12835294170161918539,337852469863530672,6133905214700528706,815346909308459787,5912693207050830882,12837554766202741941,9563476566298898608,12864745964172485698,801841265885885124,2644319082518365218,2244112794148546150,5450182402006626860,2644258550322597000,9651864319400626980,12733377138949261499,2244112794149201072,5405146405732921902,3603525407854595208,12845425187438768770,13488020245211915332,12865699281151424651,13373909776027744452,12806578296872870163,34198329771776193,12744352177834378423,6560438485666809264,13514177168760314908,10804379094193176507,2102118271782060,1898480752933157722,18020293247557540544,16174662615717591984,12685162409458961521,14390683544163743219,12441096511103436709,12449630271262469341,12329760162585513087,14377381720467677624,33633892611837402,2881494115773120928,2163824723626670747,8072422158498733575,5404450440910514087,3183874463704412689,7384527610754732321,17897098985344075643,9154645925725670322,632906156254539959,13477807814522305216,13502462572691677371,13092162803106471755,8072922834521534645,7760207705970118663,13459794443439733686,12370007768373637131,3006632905446610097,7744896664031311189,818260147008400264,13528207177066515547,3149506358894364811,12989706371262534226,499912412228858036,13452683556879392187,7762911337418700058,196901349177977736,2308984316930039842,2310381931191083522,12834329626455048704,5783197106516810533,6944788052541374896,54522485216]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_2 : List (List Nat) := [[w9,w26,w0,w1,w4,w2],[w122,w0,w1,w3,w4,w2],[w284,w0,w1,w3,w4,w2],[w26,w6,w0,w1,w3,w4,w2],[w26,w6,w1,w3,w4,w2],[w14,w26,w0,w1,w3,w4,w2],[w18,w26,w1,w3,w4,w2],[w26,w0,w1,w3,w4,w2,w37],[w10,w26,w0,w1,w3,w4,w2],[w0,w1,w48,w3,w4,w2],[w186,w0,w1,w3,w4,w2],[w9,w0,w1,w3,w4,w2,w187],[w9,w0,w30,w1,w3,w4,w2],[w0,w30,w1,w3,w4,w2],[w9,w6,w0,w1,w3,w4,w2],[w9,w6,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_2 : LevelN true s18_T 7 s18_d_7_2 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 982 [16328251131116435865,2442308855776806915,11092659562431506526,1274829947035234577,72389666687090693,13509442153499373643,16213241237586672571,13542336212886751489,360297904516149248,1175404387175084059,11387276597744749515,7352523404245408945,577380101597956361,16713426321092796491,1765710445790888523,15199719128378133316,13474845607864873035,5446699453431811631,13744193316109728006,453561760780431412,341535658903794864,5443527677706832363,15424264330927931516,3673726423545208715,16999697430854183867,13525067157449126576,11054525504105397176,2643682451025236043,306675856312998144,6938648461015560224,13475971524888363110,4774448925993994831,13141364053152912,2314956190547723330,13249637570404231200,2356989750595337090,13482570483151629106,12859783248617760257,11509876542347082683,16121527334803360586,10489370722514484832,342578901577898427,13021107949982975408,13218664724580342715,12928545018338457008,3399059874790225511,15914800979567682815,10667665500202607682,16293533354219946562,810132945647444498,2675615483291574450,18410622991787763234,1733903563625365558,12818380276019961416,6060509966316617904,17870457181948930884,298403350301827169,16946274461397845124,10709193582774649924,10417635466294977172,4630336236063441896,11435397997417220168,2171267368775619732,8034454876302346640,10692347362074435076,4934617291867308610,17851318218744022061,9588472608111768083,9372556266751244315,12768821713004843538,1291141901798303486,11264615958347579664,7225045404749145156,9266439779587176036,309955644696445982,9231856161389430856,1799688807950190367,4055549651908043812,3153911907246026052,5172527876155179698,14015874935904993860,13742522242538876199,3164639346817996542,9834885404781883627]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_3 : List (List Nat) := [[w14,w9,w0,w1,w3,w4,w2],[w9,w18,w1,w3,w4,w2],[w13,w9,w0,w1,w4,w2],[w9,w0,w1,w3,w4,w2,w37],[w10,w9,w0,w1,w3,w4,w2],[w9,w0,w1,w5,w4,w2],[w9,w0,w1,w5,w2],[w0,w1,w132,w3,w4,w2],[w71,w0,w1,w3,w4,w2],[w285,w0,w1,w3,w4,w2],[w21,w6,w0,w1,w3,w4,w2],[w21,w6,w1,w3,w4,w2],[w18,w21,w1,w3,w4,w2],[w10,w21,w0,w1,w3,w4,w2],[w0,w1,w286,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_3 : LevelN true s18_T 7 s18_d_7_3 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 960 [11025342862846768173,9548761663183003264,4814423055514494020,5224704316744524356,9431667799897708180,13106764191352775748,2199692475747057198,8350248900303653666,11056742904156494226,12547360754805902121,17447140815022204479,3633045568093889209,7080294403287705122,15164221283506480710,2604481305829869298,13185898499619499556,4765513749204405645,4909274499921159364,2416200549216887874,12891006316614650654,2464585766695740198,13988975262615908978,9266611215532017405,1946031919989264255,9807462300805234824,9261661465867716736,10878445484037898632,2166951731593838720,11272294205106612248,11067738507551302041,1950123857464980400,17613301269222396336,4107123435332713396,17358263661262472335,12795838938952036774,12617466701684651763,1981779667266447393,9405017015619584178,4490558503474320722,6149816514850959922,9693578938329117963,9360075531692285528,9995752024723984411,9823926961186343816,9225624388751616104,1731650890937730384,3744195472786524848,2184263503135527007,9475776044348113336,13066376937558510472,4504133296432946001,9359920600205408945,13122173535268219669,3618686838196885073,2898216333629212672,1016552444687333007,5441676884258866515,12625986932518979656,3582080805359831091,17651920533379554182,573285939162919736,4018537792130834251,15548827466582832840,10321749533352463862,9812841949664150327,1982714151782592131,9224359983008219572,3013473877470233672,3472424861369051176,4072864318412234368,13046929440310053717,12923936111656587697,7720126551720687408,3617010045301748331,2428578349418032083,4774411901698421771,10728205784828749141,2473896011577496210,98465548751495778,124161]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_4 : List (List Nat) := [[w98,w0,w1,w3,w4,w2],[w0,w1,w3,w4,w287],[w0,w102,w1,w3,w4,w2],[w0,w102,w1,w3,w4],[w69,w6,w0,w1,w3,w4,w2],[w69,w6,w1,w3,w4,w2],[w69,w18,w1,w3,w4,w2],[w10,w69,w0,w1,w3,w4,w2],[w6,w0,w1,w25,w3,w4,w2],[w0,w1,w25,w3,w4,w2],[w54,w6,w0,w1,w3,w4,w2],[w122,w6,w0,w1,w3,w4,w2],[w31,w6,w0,w1,w3,w4,w2],[w31,w0,w1,w3,w4,w2],[w189,w6,w0,w1,w3,w4,w2],[w190,w6,w0,w1,w3,w4,w2],[w18,w6,w0,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_4 : LevelN true s18_T 7 s18_d_7_4 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 1021 [196332002325648,1177015126879177505,4901112947805282400,153193067711889893,5400434245379641378,4774411891970999269,16506258051219931200,2190182142445952609,2603560397349204453,4842573303171515396,76757009599499044,3337647927858370825,10318348394483225090,5764906594851364441,6053968352365538398,2442375970031612446,4943715738442420512,5072817364073194532,1953244886415455939,4915753777314931781,4071781958181729352,9840088122870876595,14316700456450208819,3582643755108273184,2536208847847040068,14053139603358954035,7040331847249703687,4937141933797827611,3595028371670852708,17459423459531426786,4910421231521226781,2172172199413158450,2464114351280955915,17520887261996197478,13532133613037085266,802240102184725540,17420426588041423023,17397201153280385706,5416647012721393604,15851456257017543499,7377678713485045504,1288006398312641602,2462380964440378873,803429686975409183,2504595294707658367,6567851421746967228,10329891619999524274,6580253129744691626,13092741219612302363,14626560268994480928,14668131395641735921,14480397372898790337,2465865016697105483,2643928933206373554,14173325774126992172,5438977004163871264,13527607883867863986,12740451964321239047,16478671279267466020,16934857796183886576,13019908497524987056,13239369367818388658,3139017443166892722,3219839704748962918,7362088242856020811,1005063025623640955,13596907155374558023,14030042488845828124,14924070103651387335,12745959417824064178,10403644492269484279,1231771740027314576,4634515254344278283,11740962353988080016,15000084087940579584,3255305651230540034,76843838163980587,11212610365791791873,9836761742655577330,12778697812425526067,13296125313232345786,12876771240895001268,2752882885755267127,7379221866105479948,1004525570076404787,14432776022816108903,3711893201234675846,9814201259467681992,9512732866189354691,4620273067307198084,9252082494782826056,2150]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_5 : List (List Nat) := [[w18,w6,w0,w1,w3,w4],[w18,w0,w1,w3,w4,w2],[w6,w0,w1,w3,w4,w70],[w13,w6,w0,w1,w3,w4,w2],[w55,w6,w0,w1,w3,w4,w2],[w6,w0,w1,w3,w4,w37],[w10,w6,w0,w1,w3,w4,w2],[w10,w6,w0,w1,w3,w4],[w6,w0,w1,w5,w3,w4,w2],[w6,w0,w1,w5,w3,w2],[w22,w6,w0,w1,w3,w2],[w6,w0,w1,w8,w3,w4,w2],[w6,w0,w1,w8,w3,w4],[w77,w6,w0,w1,w3,w4],[w6,w0,w1,w3,w59,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_5 : LevelN true s18_T 7 s18_d_7_5 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 1057 [4638217527781013094,16725808137992684676,423934610288684609,4662426435833980478,4734439092518472004,7053906832181716069,10260290797243084388,16097781937495474658,6784187259297877025,5411196312557200102,5436349363748200305,12936645042721014967,15408985210918401976,17985665043881373884,2516142297766236444,2476237795560407019,12808035024511352864,13244923034834874862,9562342036920292182,7377795737009979448,1204068245917191987,13989679137551044983,9404117670416234439,12855077100313129667,14968590475679478464,18136526086603512626,3646547048576823858,7145438186431464166,7145516859744269868,12881620637917262303,13020102284185483184,7822554070613352263,13143231630400292790,795865392767940528,3126121249666463611,3110630966656643883,796709864179721851,4809606566913379116,718243216066068290,9279591380092156715,13471041307872905339,12877958161502487163,17509484207708549319,875826135965835954,3179754831740031730,3655180223760692127,14939907957957189491,3549363398733061946,6138709549439168853,383680196757887852,16972073801174233904,229739685083298159,18353061503163415794,38344313591481159,14477806550933464627,14088160495717837574,18279955526507575350,4746604289333341179,13058259546323295734,17431449234281771026,17308185897582198860,13195266442782585052,18360946996111529214,1058604571724461085,11469315435849170923,3734642921563410100,16137556344533041631,12736664540883910737,7818367737602448266,11207466525750232776,13812518028981476232,648847595596141042,2661685713753346745,65777246702463744,11180742096022671024,6983846134598455083,11059452325766676342,1259769397573077392,2159392782175485105,3687088332052581141,7473637979130561510,16083117345579886518,8891929766671859521,13425476212507522662,16935702874659141559,899326277187713289,16086993144851878111,289727770414412625,13838444309750218987,1006363061656614839,14397638635889327013,9779580314973618368,368720407792708364,7234575846563819712,7522958812120211262,8578789637498059582,13491018337946210491,12696750159966505904,3718736610868507401,13515139092840034539,1989277332236080823,16265230907004270619,13381112770538788144,3646552743502715705,7379070693082675126,140929128]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_6 : List (List Nat) := [[w13,w0,w1,w3,w4,w2,w70],[w123,w0,w1,w3,w4,w2],[w0,w1,w5,w3,w2,w70],[w22,w0,w1,w3,w2,w70],[w0,w1,w194,w3,w4,w2],[w6,w0,w1,w3,w4,w2],[w0,w1,w86,w3,w4,w2],[w0,w1,w72,w3,w4,w2],[w14,w18,w0,w1,w3,w4],[w14,w13,w0,w1,w3,w4,w2],[w14,w10,w0,w1,w3,w4],[w14,w0,w1,w5,w3,w2],[w14,w22,w0,w1,w3,w2],[w14,w0,w1,w8,w3,w4],[w0,w1,w63,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_6 : LevelN true s18_T 7 s18_d_7_6 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 909 [10745011145412985890,2404190326651822624,2725278599520347681,16085734215877009454,14801962091740662353,2388708850365893410,7287301501719030057,2604279344900793867,4496248423126934564,16576714348822863347,280153378464685573,17501111427091521326,5764695613627217181,40766721285435440,9259434381329600656,13249730957176582174,17501111963849821705,698216274414585117,306320161077477954,3135695598141508,7000880951184130226,16615555952152694862,12565853116252094610,5407454005796454578,1982067977955641601,12971751229752755795,3179581187295822734,16969821999182787202,16281124885615799136,17343973884498334914,6567627223370736131,10786582791615882674,3583090389716917146,13713987740572715877,8133323235461560761,651264445636423432,798234450961481729,702580305256914417,5844284394714325985,1159146875313645206,7234683285331140865,3234855844353033422,15453670414318035038,1204068245909655829,2408136146884860316,3527486318230697138,14089566547305684811,15142745054979552734,14541240083323146789,5827478828894002675,821450317586900589,7371339543047173606,16505117339540659702,2560780839942217548,11178829624940056350,2158124288493931810,16947954014763064214,16380562936401097587,2157562392625550162,3472333520027779094,16155508007914962995,7052527107185593905,5636733467667410485,11176670949970539420,8352941024373027755,87709808841580443,11207208222468978953,8861316616893446584,11177382018354778864,16112535535420702876,16962255711105563233,468143916544558054,3593943542489942831,15428765395740002736,12942220100714284671,3713702344515795385,4909778780616913820,2604840569407218754,153654698096993316,5913950417032313314,801836594148090290,17870408528126931650,16072133377254233885,146506609]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_7 : List (List Nat) := [[w288,w0,w1,w3,w4,w2],[w13,w18,w0,w1,w3,w4,w2],[w55,w18,w0,w1,w3,w4,w2],[w10,w18,w0,w1,w3,w4,w2],[w18,w0,w1,w5,w3,w4,w2],[w18,w0,w1,w5,w3,w2],[w22,w18,w0,w1,w3,w2],[w18,w0,w1,w8,w3,w4,w2],[w18,w0,w1,w3,w59,w4,w2],[w0,w58,w1,w3,w4,w2],[w92,w0,w1,w3,w4,w2],[w42,w0,w1,w3,w4,w2],[w0,w1,w65,w3,w4,w2],[w13,w0,w1,w5,w4,w2],[w13,w0,w1,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_7 : LevelN true s18_T 7 s18_d_7_7 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 988 [2377901370178299024,360763075261121547,4630830870046509313,2314889791961039876,2162095069610058024,4909241844271055233,7384558149868463170,12828945590055019131,15123823251377889574,39393791672721445,4774982347561284933,7143385337241479204,13047616462587109942,9382372974330532273,14004799701329806114,16080019199271583922,2560352119785154417,795767674899576422,3110969411291492978,194418283777499698,16082448033029152512,11027485922902952049,5772237041495463168,584909416901575429,2158234801314062392,4072176681982505639,218565320328282120,8070458357474952067,17293910533105119312,3318785553616375905,8205333387648409091,16158477716647517692,2175379543050390514,1947808706627837424,17573079283254854880,16181591792695645981,13380953021116976817,8081460974682243769,11024830620648408068,292371141449748489,6918373729628027652,9815146452507030118,461057073211442691,1777662603684608102,6161401152326567252,5224939201527421829,11179735861520185416,9360316657586340658,16095381481752634596,12973543730537841249,1964049185569851712,7221554929886774356,9358339330638374468,680239357497994756,826288013933939497,6301018680720840459,8225123091227244405,14637005698763260530,7052438645310114578,8607067673730351651,16270129625458739056,8655339127455211329,1951499105471070687,8581428061888909745,13096288895597261537,1231091676528848503,16244889674793451999,2194513616654585457,13221263787155045553,8750701778838452592,8599372188708440953,10267224048364550001,1844637568768613553,1228200352851013815,8149107058749938551,2384405436372737905,17373962384123695633,1228203355813985351,1636914113775997111,14657877691871293895,1086636206789978897,16075347157822577013,6655331246588131713,2013645723916164887,6663286025285685727,1569324637114827231,1726024290783]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_8 : List (List Nat) := [[w0,w289,w1,w3,w4,w2],[w79,w0,w1,w3,w4,w2],[w0,w80,w1,w3,w4,w2],[w0,w1,w192,w3,w4,w2],[w61,w0,w1,w3,w4,w2],[w290,w0,w1,w3,w4,w2],[w0,w1,w5,w3,w2,w37],[w22,w0,w1,w3,w2,w37],[w0,w1,w99,w3,w4,w2],[w54,w10,w0,w1,w3,w4,w2],[w10,w0,w53,w1,w3,w4,w2],[w0,w53,w1,w3,w4,w2],[w125,w10,w0,w1,w3,w4,w2],[w10,w24,w0,w1,w3,w4,w2],[w24,w0,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_8 : LevelN true s18_T 7 s18_d_7_8 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 939 [3333760136024835413,5278289905573803019,4662663026955736137,16509673168231895519,2658564161887608353,2191857883096509195,6021839465418943385,12731875509111825675,2470538816049078502,5932738979079565931,2186130842339920670,1923413837922117298,7758412709568308651,6132415538970454900,8205333272011822443,5816147590607735670,7713357290628516654,8605103091146470926,4491979350508430699,4964851238231430507,3595309266665649003,7717880083215431887,16623319618409949963,13050113083936697238,12329361915840367441,14173605110170936293,16110705455588379426,5988550672391542161,13991595964006184550,3745290969786829602,12838674855392127410,11212671274622804777,4910061901468635615,1965047495923089588,6968769615784919476,2182044873016861796,16590700166213002822,10194134757650442869,3932169339165162351,8707555085467530032,3692321895324546503,8318679933212877723,4139152722536378675,13166162922112251769,1975843746313614198,15540368402164398771,1052491193297459064,4499267118574309855,4006967662916368283,8836598579932371383,8579710891005657361,13195096322629362061,1691338540689362192,1274829946881447703,16073656448223766885,6575862275097327761,12945445098029275980,3067478174211389110,13428503622464785243,7358309710636102085,12186162642250573234,10511160517426160706,16306558748174106635,821356223436141220,802321482350694879,2157827587297388043,4624706771465920489,7233919263574187854,1965051893969338548,7225533779845398964,14245482140264177844,3633043872063364642,11664083016046790578,2434342632510137776,17633197977015311150,18139286133444817568,14024736236100131357,7353071263588057588,7740337154898217995,13092164660701629219,2861127989972433573,13087987501538980539,2759409975480328436,7646541845527350027,2157704371878450353,2358679264742286714,17099021152116616402,2644396884508746930,15189846402087219679,11664193421177961260,2161405259958845145,13527865363852409786,33275]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_9 : List (List Nat) := [[w42,w10,w0,w1,w3,w4,w2],[w10,w0,w103,w1,w3,w4,w2],[w0,w103,w1,w3,w4,w2],[w124,w10,w0,w1,w3,w4,w2],[w10,w0,w291,w1,w3,w4,w2],[w10,w0,w1,w5,w3,w4,w2],[w10,w0,w1,w5,w3,w2],[w22,w10,w0,w1,w3,w2],[w10,w0,w1,w8,w3,w4,w2],[w10,w0,w1,w3,w59,w4,w2],[w0,w1,w3,w23,w4,w2],[w15,w0,w1,w3,w4,w2],[w0,w1,w3,w7,w4,w2],[w0,w3,w7,w4,w2],[w29,w0,w1,w3,w4,w2],[w0,w1,w5,w8,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_9 : LevelN true s18_T 7 s18_d_7_9 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 1066 [6570085411185867127,16094558823141777887,13220095389495308465,16551188086251920885,8199870820797373552,14590384848617994167,8596426979087687153,14636073559577180841,814073092652888523,808034064607677286,13449093908841302886,8363943029652920247,12906738957214488490,6992808982664399948,1274829947035236193,9063336683060530037,8149001462510720791,1975790638624872209,8591101943628034595,6613850468842386234,13092434342992585183,12933048863659834326,13024907933932284726,6138876518332479158,2027582367730457451,3586962121017733314,3941611977221497011,4080787929036960195,17535692166105158963,11032852692661918493,3580847804328531249,8060359978481055573,3868789141395062076,8197047249620414943,7365486242654548858,18031911244735998835,17627615650791940016,2159671594033846813,1953993050608761499,8190250877917339121,14636131105396730398,11469497261497286083,12817146870163698484,3996319587392248957,17488009365273982835,12808719741425806109,13649211365815072442,11199287606392567479,724958455516535659,1877609249609458143,8636913021175371671,11969997960702274524,8266840324449756971,6586156142819784603,1204444178993974033,8199870820831041915,12733500441214527414,6560472569556629429,17522212259906137703,17908484093640436509,13065816333074483741,815346909386420656,12841569401130039733,12901576229613108009,7616565222612298544,5900844591835145910,811741135755367518,2172236014058255428,360821869442056628,5283202100914378014,5426367261831119327,2254944545550753547,17406579692937110260,13050030483199227149,7161589951341630801,72140077605707707,3479908467451461640,17525246807213346867,1159101919359494941,5718411497798311504,16133848217622240372,4752903286239917249,14939947666443256287,12356389839591830331,3700962005037278487,12733676259995769655,1663396105499144630,16110795839317316951,16094566972542285761,17414172890057561521,13970073813870829352,14939947666451996155,16549350606018310972,6637842619916718577,2188399633340571125,3509204898632965619,11146885214422294323,5887642004805589419,9219143799917599125,3595309266671963642,3595309266662995359,1923342391821067550,17802585421219453617,14632503127809555861,16221461464868789425,1282150077833158133,10498278976608342499,12759176999900090777,1233055087141654961,203]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_10 : List (List Nat) := [[w0,w1,w5,w3,w23,w2],[w15,w0,w1,w5,w3,w2],[w0,w1,w5,w3,w7,w2],[w0,w5,w3,w7,w2],[w32,w0,w5,w3,w2],[w0,w1,w5,w3,w2,w33],[w29,w0,w1,w5,w3,w2],[w0,w1,w5,w8,w2],[w0,w1,w8,w3,w36,w4,w2],[w0,w1,w3,w36,w4,w2],[w34,w0,w1,w8,w3,w4,w2],[w34,w0,w1,w3,w4,w2],[w0,w1,w8,w3,w12,w4,w2],[w0,w1,w3,w12,w4,w2],[w0,w292,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_10 : LevelN true s18_T 7 s18_d_7_10 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 983 [6876818532930048480,17657802653439221845,973304383182019869,2158125489558859271,10383895448981099963,4403940512357265552,6124948271075816160,17785241994490503925,12776808225331707165,15122833602803457793,4053767005515395512,445782824592727838,16069130808154458719,995094243551743088,1208950349749355315,6679365134164328927,923764666553142773,18064494855491477249,1537149270138144693,16131082380815864311,17365068664228851409,6653820356859474924,8842696899342833493,3700962005887086940,8455824228973673015,4547256134223466981,2265716202957009339,18022898704475627001,12778209479570598685,17573572978764648954,16099838659789803037,6421945976062425921,12966305308075775429,10518915229790630315,8486925874274820575,3989194608966223196,17401188640207295943,16093022959299448723,17804891095455129200,14696739828947474189,4547157265293709797,4314975307686862650,16275780574751023583,17414284023570710109,2158195311248607517,3536263813799826926,3580707711068660191,6150010173207980827,3707363006292958707,12804601484862496243,17678065708978379441,6516954702255466253,1941521717075292446,18064288101796421107,5900587553184790285,3536826769929080309,1116112814989177311,15122873272548313080,2158053112065945884,368731402899943743,1017235134517526323,16073819988797415903,10961182588858660081,12759173964708655997,10444374416658658065,289357444430225305,16077854319889285422,1159661369158608625,17368529298994502080,11024829549008396061,5228186784848504326,811178096195657540,5064656526212379716,12994131783797669897,5063282490510416705,8525189978497556105,11270698001373946880,16212977424841177446,13386195487716351475,1154294889017630487,1229513141289688561,5458114237033286475,7030277764797561903,6958150604100979537,17314934701158020683,12686300405773111317,4646394483759348,16121684994028194577,1157443366713827249,17428674713030013387,7273541125718089206,1662246497278041584,8205852602068073326,15497254782776207719,6591008805060744984,18298652052764319579,17428863443495808797,2157877190165573967,2160991008089014133,8988260296195249944,12817063625667604939,16108549821967332880,1790054508422627265,15353260076243949335,12811361536883514264,7053906832181716588,291399461806292580,6060509966320833684,16599747511471138374,98975233]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_11 : List (List Nat) := [[w195,w0,w1,w3,w4,w2],[w0,w1,w193,w3,w4,w2],[w0,w1,w3,w4,w293,w2],[w294,w0,w1,w3,w4,w2],[w0,w1,w3,w4,w295,w2],[w120,w0,w1,w3,w4,w2],[w0,w296,w1,w3,w4,w2],[w197,w0,w1,w3,w4,w2],[w0,w1,w297,w3,w4,w2],[w0,w1,w121,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_11 : LevelN true s18_T 7 s18_d_7_11 := levelStep_fast (nl := 384) (nx := s18_x_6) (decHints s18_P 641 [206884305194235494,76755261223990449,1278091818316142857,21115804752373349,1433851995446378497,1058660792788521216,17638166913997999793,1462796822444187693,7517034864181973367,14662801981370210126,5841462770411847265,7593269431221558219,5036851503252441961,2171267850929782878,5972407198826578405,5899878534117347358,4734442444556671829,17992084699813201478,13378805857221554221,13282552713747698074,1750638779023373953,9478311073078635192,12914549004015677851,4493098926615502425,16508712655253101419,4677468266890656177,12352155155726807963,6465399622589967953,1849591428059339550,5815648000983871915,13164222580839389982,12326547528447430929,1538420560475762961,1087634641727361307,12818684974905394425,12914549004072235833,14651805177134267993,4495688771134440421,10706186660569432244,13143286138350687556,5901437698755140449,16072022494955327518,1005744500383806722,6129850690057603880,1973058662395761077,5875711049238858598,16581780675776210494,13165118054447455825,12996104492390200757,2184716045519704565,12352155155722228198,1849742157299465809,13117689736955909457,2190364731686394721,16070805545603166693,5900069189863936896,16216084230974858782,6454037933914988115,5854214841830173029,1659190885]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7 : List (List Nat) := (((s18_d_7_0 ++ (s18_d_7_1 ++ s18_d_7_2)) ++ (s18_d_7_3 ++ (s18_d_7_4 ++ s18_d_7_5))) ++ ((s18_d_7_6 ++ (s18_d_7_7 ++ s18_d_7_8)) ++ (s18_d_7_9 ++ (s18_d_7_10 ++ s18_d_7_11))))
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := (LevelN_append (LevelN_append (LevelN_append s18_l_7_0 (LevelN_append s18_l_7_1 s18_l_7_2)) (LevelN_append s18_l_7_3 (LevelN_append s18_l_7_4 s18_l_7_5))) (LevelN_append (LevelN_append s18_l_7_6 (LevelN_append s18_l_7_7 s18_l_7_8)) (LevelN_append s18_l_7_9 (LevelN_append s18_l_7_10 s18_l_7_11))))
def s18_x_7 := toC16 s18_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_7 : 185 = s18_d_7.length := by decide +kernel
def s18_d_8_0 : List (List Nat) := [[w0,w1,w20,w3,w4,w2],[w11,w0,w1,w3,w4,w2],[w26,w0,w1,w3,w4,w2],[w9,w0,w1,w3,w4,w2],[w21,w0,w1,w3,w4,w2],[w69,w0,w1,w3,w4,w2],[w6,w0,w1,w3,w4,w2],[w0,w1,w3,w4,w2,w70],[w14,w0,w1,w3,w4,w2],[w18,w0,w1,w3,w4,w2],[w13,w0,w1,w3,w4,w2],[w55,w0,w1,w3,w4,w2],[w0,w1,w3,w4,w2,w37],[w10,w0,w1,w3,w4,w2],[w0,w1,w5,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_0 : LevelN true s18_T 8 s18_d_8_0 := levelStep_fast (nl := 185) (nx := s18_x_7) (decHints s18_P 978 [9512731476963040779,17343560240106370180,17622748417255934720,17536827951120931008,18307080758491047073,801367019953815648,12686391710068999263,9435774358045840368,6193893961668648511,16192832265489099023,17486386977082900720,805052661315261029,13988142698741763998,15988335911048622330,2242511902240266623,1946990116329949199,6847184516458807729,2251395214627704311,211816458241224723,1004808264919626992,9122938135291965414,4751872967570037937,13282402964803338484,7235735685458041665,16803485747678542175,5431141448100906114,9160647288088859983,7970297551269699372,6291335943015858561,2005779231867734869,1008348186702860725,4475323178010671176,12326474790777881845,9165748891358966187,1993716608058216893,6128085576681829710,2184726424403154325,2607073907536411638,17397174580425262084,3322268950769972372,80531881253085989,283923341710859009,13398405468048194127,18410455765834709551,17656628106342352182,1509285507965923169,17451426477881052972,17397243098043010981,14136625466246100628,4552132262987222706,4590564878464279234,1801078590191399413,7811616610459216975,9548761525765195462,17438611136082964324,821450303524209267,16577274693144516342,13137816596633790194,6969014702854333793,17768554744858963871,15449130247344510646,11284898051331663356,6966838153912728415,7177501115021106381,2952595258279292718,7377301769542397795,17585198713579446452,4735627680430723140,2607196344240003099,4643076316269334276,12638899558931443528,7098784079317959264,193514162356196342,9291355254711283535,13333815957528865015,9157350422811578848,3355710276358248048,17816180691244358751,11064794051369078726,6679343021634941311,12803937765877395285,5827857682540352848,12326880730320033365,9507998485864100267,16263935651326152203,17429126140981783313,7177501115285343506,134877525962548031,13307914844967264446,7595794860305021369,12805517266136230246,18284538591019987168,819864863403478986,1287921508756749999,13626693296379111673,14828998210292268827,8066786804306512381,10235437294834595062,18148874004154343606,7410952215504870584,17678137758839692477,1973969620664382732,13088572352090005941,5815566948407365456,14208323912084696725,7301775982090449717,11065821141412672853,1968321205121228687,27]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8_1 : List (List Nat) := [[w0,w1,w5,w3,w2],[w22,w0,w1,w3,w2],[w0,w1,w8,w3,w4,w2],[w77,w0,w1,w3,w4,w2],[w0,w1,w3,w59,w4,w2],[w126,w0,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_1 : LevelN true s18_T 8 s18_d_8_1 := levelStep_fast (nl := 185) (nx := s18_x_7) (decHints s18_P 310 [9375919775042375516,15345769177447748815,17710070582837182063,10013129863815610909,6710890493566304092,13357143362981826719,2301619170319408017,18324996190177267186,4034786419763490600,1114625418930843871,14923796870386921719,2203473085664009719,8027319927601675441,8643145568638596351,17423242861197390091,1274889876836148855,7968134347929243931,7142135505439037846,7115512273000330854,7040845189814487910,18239492683861039509,4567155570169698317,2189254966918061670,17762442251950712041,1926046851123781445,2169421430234281301,13049948139731445871,2169421152772022096,17696144701157441759,12350578689213961529,17678065716531672347,6543537524545246537,296663173280631637,17302680294668743963,16262968480733650839,16581720679640014433,1968550114043318705,46]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8 : List (List Nat) := (s18_d_8_0 ++ s18_d_8_1)
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := (LevelN_append s18_l_8_0 s18_l_8_1)
def s18_x_8 := toC16 s18_d_8
theorem s18_n_8 : 21 = s18_d_8.length := rfl
def s18_d_9 : List (List Nat) := [[w0,w1,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_9 : LevelN true s18_T 9 s18_d_9 := levelStep_fast (nl := 21) (nx := s18_x_8) (decHints s18_P 42 [17983540763445694219,18023183545945296720,6985286482722099139,824423435190606603,11330805493301377823,6192940142956615695,27]) s18_cfg s18_l_8 s18_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 10 := lowSearch s18_B s18_l_9 (by decide +kernel)

def s19_T : Nat := 2180935105374122144
def s19_R : List Nat := [0,1,2,3,4,5]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,32,34),(2,1,5),(3,4,12),(4,5,21),(5,2,34)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,10,[3,5,0,4,2],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,10,[3,5,0,4,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[5,12,27,30,38,43,57,58],[1,4,6,11,21,22,26,36,41,49,56,62])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32,4096,134217728,1073741824,274877906944,8796093022208,144115188075855872,288230376151711744]
def s19_QM : List Nat := [2,16,64,2048,2097152,4194304,67108864,68719476736,2199023255552,562949953421312,72057594037927936,4611686018427387904]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_10 : List (List Nat) := [[w0,w1,w3,w4,w2,w298]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_10 : LevelN true s19_T 10 s19_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [204768]) s19_cfg (LevelN_nil true s19_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 11 := lowSearch s19_B s19_l_10 (by decide +kernel)

def T_raw : Nat := 2180935105374122144
def wit : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s19_T) (V := 13) (p0 := 34) (p1 := 51) (p2 := 59) (p3 := 63) (by decide +kernel) (by decide +kernel) s19_B (by change LowN true s19_R s19_T 11; exact s19_L) h hlt

end PEqualNP.Outside.V_meta_128105__k13

theorem PEqualNP.Outside.V_meta_128105__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2180935105374122144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2180935105374122144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128105__k13.upper, PEqualNP.Outside.V_meta_128105__k13.lower⟩
