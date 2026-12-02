import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128899__k13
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
def permN (_l : List Nat) (v : Nat) : Nat := v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b := by
  intro l hl a b h
  exact h
def symOK (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  rw [show (s.map (permN l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def mkKwM (q : KwD) : KwM := q
def kwOK (_T : Nat) (_q : KwD) : Bool := false
def kwFast (_l : List Nat) (_q : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases q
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
abbrev LN := LevelN
theorem LA {u T k d1 d2} (h1 : LevelN u T k d1) (h2 : LevelN u T k d2) : LevelN u T k (d1 ++ d2) := LevelN_append h1 h2
def s512 : List Nat → List Nat
  | [] => []
  | w :: ws => let b := 0x10000000000000000; let w1 := Nat.div w b; let w2 := Nat.div w1 b; let w3 := Nat.div w2 b; let w4 := Nat.div w3 b; let w5 := Nat.div w4 b; let w6 := Nat.div w5 b; let w7 := Nat.div w6 b; Nat.mod w b :: Nat.mod w1 b :: Nat.mod w2 b :: Nat.mod w3 b :: Nat.mod w4 b :: Nat.mod w5 b :: Nat.mod w6 b :: w7 :: s512 ws
def DH (pal : List (List Nat)) (t : Nat) (ws : List Nat) : List Nat := rdNib pal 0 t (unpack16 (s512 ws)) []
def spW (wt : List (List Nat)) : List Nat → List Nat → List (List Nat)
  | [], acc => if acc.isEmpty then [] else [acc.reverse]
  | 0 :: xs, acc => acc.reverse :: spW wt xs []
  | x :: xs, acc => spW wt xs (get16D wt x :: acc)
def DS (wt pt : List (List Nat)) (tk : Nat) (ws : List Nat) : List (List Nat) := spW wt (DH pt tk ws) []
def WT : List (List Nat) := [[0,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffffffff00000000,0x3333000033330000,0xffff0000ffff0000,0xf0f0f0f000000000,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xffaaffaaffaaffaa,0x5500550055005500,0x3300330033003300,0xe0e0e0e0e0e0e0e0,0x3030303030303030],[0xfcfcfcfcfcfcfcfc,0xbbbb0000bbbb0000,0xf000f000f000f000,0xf3f3f0f0f3f3f0f0,0xc0c0c0c0c0c0c0c0,0x2222222222222222,0xb0b0b0b0b0b0b0b0,0xfafafafafafafafa,0xf0f00000f0f00000,0xc0c0c0c0c0c0c0c,0xc0c0f0f0c0c0f0f0,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xecececececececec,0x3322332233223322,0xf0a0f0a0f0a0f0a0],[0xa0a0a0a0a0a0a0a,0xbbaabbaabbaabbaa,0xe0e0e0e0e0e0e0e,0xbbbbaaaabbbbaaaa,0xddccddccddccddcc,0x8888888888888888,0xeaeaeaeaeaeaeaea,0x5050505050505050,0xf0f0f0f0,0x88cc88cc88cc88cc,0xfcccfcccfcccfccc,0xfaaafaaafaaafaaa,0x5544554455445544,0xa0a0a0a0a0a0a0a0,0x3f3f00003f3f0000,0xeeaaeeaaeeaaeeaa],[0x6666666666666666,0xbabababababababa,0xcc00cc00cc00cc,0x4c4c4c4c4c4c4c4c,0x5454545454545454,0xcc00ff00cc00ff00,0xfcfcfcfc00000000,0x8888aaaa8888aaaa,0xccc0ccc0ccc0ccc,0xfafafafa00000000,0x5444544454445444,0x3232323232323232,0xbb00bb00bb00bb00,0xf000f000f000f00,0xf4f4f4f4f4f4f4f4,0xe0e0f0f0e0e0f0f0],[0xf3f3f0f000000000,0x1313000013130000,0x1010101010101010,0xf300f300f300f300,0xf3f30000f3f30000,0xf3a2f0a0f3a2f0a0,0x3030303000000000,0xcc88cc88cc88cc88,0xf3f3f3f300000000,0x33ff000033ff0000,0x303000003030000,0xf000f00000000000,0x1111000011110000,0xee00ee00ee00ee00,0x1100110011001100,0xfeeefeeefeeefeee],[0xeee0eee0eee0eee,0xf444f444f444f444,0xcececececececece,0xaeeeaeeeaeeeaeee,0xeecceecceecceecc,0xfbaafbaafbaafbaa,0x1f1f00001f1f0000,0xc0c0c0c000000000,0xf0fff0ff00000000,0x3300000033000000,0xc4c0c4c0c4c0c4c,0xc8c8c8c8c8c8c8c8,0x2a2a2a2a2a2a2a2a,0xeeeeffff00000000,0xececececcccccccc,0x3030000030300000],[0xe0f0e0f0e0f0e0f0,0x3c3c3c3c3c3c3c3c,0x7700770077007700,0xdd00dd00dd00dd00,0x5f005f005f005f00,0x44cc44cc44cc44cc,0xaa00aa00aa00aa00,0xc0f0c0f0c0f0c0f0,0xeeaaffaaeeaaffaa,0xfcfcffff00000000,0xfcccfccccccccccc,0xf3a2f3a2f3a2f3a2,0x7777000077770000,0xaaeeaaeeaaeeaaee,0xffeeffeeffeeffee,0xee00ee00ee00ee],[0x3222322232223222,0xf500f500f500f500,0x6666444466664444,0x5444544444444444,0xbabababaaaaaaaaa,0xfaaafaaaaaaaaaaa,0xeaeaeaeaaaaaaaaa,0x3737000037370000,0xf300f000f300f000,0xc0c0f0f000000000,0xf1f1f0f0f1f1f0f0,0xafaaafaaafaaafaa,0xb3b30000b3b30000,0x7733000077330000,0xbbaa0000bbaa0000,0xfcfcfcfccccccccc],[0x4c4c4c4ccccccccc,0xa0a0a0aaaaaaaaa,0xa0f0a0f0a0f0a0f0,0x2222000022220000,0xe4e0e4e0e4e0e4e,0x6060606060606060,0xfcecfcecfcecfcec,0xf8f8f8f8f8f8f8f8,0xf030f030f030f030,0xccfcccfcccfcccfc,0xe0a0e0a0e0a0e0a,0x7070707070707070,0xf000f000f000f0,0xc4c4c4c4c4c4c4c4,0xcfcccfcccfcccfcc,0xe2e2e0e0e2e2e0e0],[0xe0e0f0f000000000,0xf1f1f1f100000000,0xababaaaaababaaaa,0xf3330000f3330000,0x3f3f0000ffff0000,0xccc0ccccccccccc,0xf4f4f4f400000000,0xb3b3a0a0b3b3a0a0,0xf5f5f5f500000000,0xfafafafaaaaaaaaa,0xfaaafaaa00000000,0x1313000033330000,0xcecececeeeeeeeee,0xfefefefefefefefe,0xc0c0c0ccccccccc,0xcc0ccc0ccc0ccc0c],[0xaafaaafaaafaaafa,0xf0a0f0a0f0a0f0a,0xc0ccc0ccc0ccc0cc,0x5454444454544444,0xf3f0f3f0f3f0f3f0,0xfcfcccccfcfccccc,0xc0ccccc0c0ccccc,0xeaaafaaaeaaafaaa,0xc080f0a0c080f0a0,0xf888faaaf888faaa,0xfbaafaaafbaafaaa,0xfeeefeeeeeeeeeee,0xeee0eeeeeeeeeee,0xf444f44444444444,0xececffff00000000,0xf3a2f0a000000000],[0xeaeafafaaaaaaaaa,0xfbaa0000fbaa0000,0xaeeeaeeeeeeeeeee,0xbabaaaaababaaaaa,0xbbaaaaaabbaaaaaa,0xfefefefe00000000,0xf100f100f100f100,0xf333f000f333f000,0xe0e0e0e000000000,0x1010101000000000,0x1e1e1e1e1e1e1e1e,0xbfbf0000bfbf0000,0x5151505051515050,0xb0b0b0b000000000,0xbb330000bb330000,0xeaeafafaeaeafafa],[0xb3f3a0f0b3f3a0f0,0xf5f0f5f000000000,0x5d0c5d0c5d0c5d0c,0xb0a0b0a0b0a0b0a,0xd0d0f0f0d0d0f0f0,0xdd00ff00dd00ff00,0x7700550077005500,0x3030000000000000,0xf3f3f0f033330000,0x303000033330000,0xc0f0f0f0c0f0f0f0,0x5f005f00ff00ff00,0x3232323222222222,0xc4c4c4c444444444,0xf500f50055005500,0xf300f30033003300],[0xcfcccfccffccffcc,0xb3b3000033330000,0xf3f3000033330000,0xb8b8b8b8b8b8b8b8,0xe2e2e2e2e2e2e2e2,0xd0d0d0d0d0d0d0d0,0x4040404040404040,0x7777444477774444,0x5f5f00005f5f0000,0xdcdcdcdcdcdcdcdc,0x50f050f050f050f0,0xecfcecfcecfcecfc,0x5f0f00005f0f0000,0x7733550077335500,0xf5f0f5f0f5f0f5f0,0xaeaeaeaeaeaeaeae],[0x30f030f030f030f0,0xa0a0a0a000000000,0x5050505000000000,0xf000f00ff00ff00,0x1f0a1f0a1f0a1f0a,0xece0ece0ece0ece,0x1f0e1f0e1f0e1f0e,0x11ee11ee11ee11ee,0x1144114411441144,0xbbeebbeebbeebbee,0x7744774477447744,0xbb88bb88bb88bb88,0x22ee22ee22ee22ee,0xee22ee22ee22ee22,0xf0e0f0e0f0e0f0e0,0xeefeeefeeefeeefe],[0xee0eee0eee0eee0e,0x44f444f444f444f4,0xcacacacacacacaca,0xfac8fac8fac8fac8,0xfa32fa32fa32fa32,0xf5c4f5c4f5c4f5c4,0xace0ace0ace0ace,0x3f2a3f2a3f2a3f2a,0xcf8acf8acf8acf8a,0xf8fcf8fcf8fcf8fc,0x33cc33cc33cc33cc,0x2232223222322232,0x4454445444544454,0xeeaeeeaeeeaeeeae,0xff88ff88ff88ff88,0xff22ff22ff22ff22],[0xff44ff44ff44ff44,0xffa0ffa0ffa0ffa0,0xff0aff0aff0aff0a,0xcceecceecceeccee,0xcc44cc44cc44cc44,0xff0cff0cff0cff0c,0xf0fcf0fcf0fcf0fc,0xaa00aa00aa00aa,0xfff0fff0fff0fff0,0xf3f00000f3f00000,0xf3003300f3003300,0xfafa0000fafa0000,0x3f003f003f003f00,0xfcfc0000fcfc0000,0xfafaaaaafafaaaaa,0xfeeefeee0e0e0e0e],[0xf1a0f0a0f1a0f0a0,0xcc88ffaacc88ffaa,0xc3c3f0f0f3f3f0f0,0x1f1f0000ffff0000,0xfb00f000fb00f000,0xfbfbf0f000000000,0x4747444447474444,0x7744444477444444,0xf3a20000f3a20000,0xf3a2f3a200000000,0x1303000013030000,0xb3f30000b3f30000,0xa2f3a0f0a2f3a0f0,0xe2e2c0c0e2e2c0c0,0xb8a8b8a8b8a8b8a8,0xfbaafbaa00000000],[0x10100000f0f0f0f0,0xf1f1f0f011110000,0xeaeafafa00000000,0xe0a0f0a0e0a0f0a0,0xeeaaffaa00000000,0xb3b3a0a033330000,0x3737000077770000,0x3b3b0000bbbb0000,0x3c3c3c3ccccccccc,0x3222322222222222,0xf333000033330000,0x3f330000ff330000,0xf888f888f888f888,0xefeeefeeefeeefee,0xe0eee0eee0eee0ee,0xf222f222f222f222],[0xfbfbf0f0fbfbf0f0,0x4040f0f04040f0f0,0x4400ff004400ff00,0x4f444f444f444f44,0xdfdfccccdfdfcccc,0x32fa32fa32fa32fa,0xc8fac8fac8fac8fa,0xc8c8fafac8c8fafa,0x3b3b00003b3b0000,0xce0ace0ace0ace0a,0x3b0a3b0a3b0a3b0a,0x3b3b0a0a3b3b0a0a,0x7373000073730000,0x7373505073735050,0x4040505040405050,0xbb33aa00bb33aa00],[0x4c0c4c0c4c0c4c0c,0x2233000022330000,0xbafabafabafabafa,0xeafaeafaeafaeafa,0x3f0f00003f0f0000,0xb0b0a0a0b0b0a0a0,0x7070505070705050,0x30f000f030f000f0,0x3f330f003f330f00,0x4544454445444544,0xeaeeeaeeeaeeeaee,0x3f3300003f330000,0x5f5f0000ffff0000,0xc8c8c8c888888888,0xc0ccc0cc00cc00cc,0x8c8c8c8c8c8c8c8c],[0x8a8a8a8a8a8a8a8a]]
def SP : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79],[80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95],[96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111],[112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127],[128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143],[144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159],[160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175],[176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191],[192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207],[208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223],[224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239],[240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255],[256,257,258,259,260,261,262,263,264,265,266]]

def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 (s0_t.mts.map (Nat.pow 2)) (s0_t.xts.map (Nat.pow 2)) (toC16 s0_t.cuts) [] := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 := DS WT SP 2 [49]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x6e6e6e6e6e6e6e6e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := [(240,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := by
  intro p hp
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 4681 32767 (s1_t.mts.map (Nat.pow 2)) (s1_t.xts.map (Nat.pow 2)) (toC16 s1_t.cuts) [] := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s1_P 1 [46]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x62ee62ee62ee62ee
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := [(61680,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := by
  intro p hp
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 4) s2_B s1_B s1_L (by decide +kernel)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6,7,9,13,14],[0,4,8,10,11,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 127 9 7 128 0x102040810204081 (ofL [0xfffffffffffffff,7]) (s2_t.mts.map (Nat.pow 2)) (s2_t.xts.map (Nat.pow 2)) (toC16 s2_t.cuts) [] := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (DH s2_P 1 [110]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 0x2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 (s3_t.mts.map (Nat.pow 2)) (s3_t.xts.map (Nat.pow 2)) (toC16 s3_t.cuts) [] := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x7272727272727272
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 (s4_t.mts.map (Nat.pow 2)) (s4_t.xts.map (Nat.pow 2)) (toC16 s4_t.cuts) [] := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x72fe72fe72fe72fe
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := [(3855,3,[0,1,3],false),(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
  · exact mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,6,7,9,12,13,14],[0,8,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff (s5_t.mts.map (Nat.pow 2)) (s5_t.xts.map (Nat.pow 2)) (toC16 s5_t.cuts) [] := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,0,3,1]]
def s5_d_3 := DS WT SP 9 [0x230c104cb31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (DH s5_P 4 [12816]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 0x7afa7afa7afa7afa
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := [(52428,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := by
  intro p hp
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 2) s6_B s1_B s1_L (by decide +kernel)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14],[0,2,8,10,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff (s6_t.mts.map (Nat.pow 2)) (s6_t.xts.map (Nat.pow 2)) (toC16 s6_t.cuts) [] := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (DH s6_P 1 [190]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 0x2aea2aea2aea2aea
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := [(52428,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 0x101010101010101 (ofL [0xfffffffffffffff,15]) (s7_t.mts.map (Nat.pow 2)) (s7_t.xts.map (Nat.pow 2)) (toC16 s7_t.cuts) [] := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x6262626262626262
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := [(240,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 3 5 32 1057 32767 (s8_t.mts.map (Nat.pow 2)) (s8_t.xts.map (Nat.pow 2)) (toC16 s8_t.cuts) [] := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s8_P 1 [46]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x7a2a7a2a7a2a7a2a
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := [(52428,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,9,11,12,13,14],[0,2,4,6,7,8,10,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 8 8 256 0x101010101010101 (ofL [0xfffffffffffffff,15]) (s9_t.mts.map (Nat.pow 2)) (s9_t.xts.map (Nat.pow 2)) (toC16 s9_t.cuts) [] := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (DH s9_P 1 [110]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 0x7a2afaea7a2afaea
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := [(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
  · exact mkSlice (w := 4) s10_B s5_B s5_L (by decide +kernel)
  · exact mkSlice (w := 8) s10_B s6_B s6_L (by decide +kernel)
  · exact mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
  · exact mkSlice (w := 16) s10_B s9_B s9_L (by decide +kernel)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(3,0,2)]),(3,[]),(1,[(3,0,2)]),(4,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,19,21,25,27,28,29,30],[0,2,4,8,10,16,18,20,22,23,24,26,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 7 7 8191 19 13 8192 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) (s10_t.mts.map (Nat.pow 2)) (s10_t.xts.map (Nat.pow 2)) (toC16 s10_t.cuts) [] := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,2,5,4,6,3,7]]
def s10_d_5 := DS WT SP 5 [0x72311b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (DH s10_P 14 [0x33663344344622]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
def s10_d_6 := DS WT SP 5 [475697]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LN true s10_T 6 s10_d_6 := levelStep_fast (nl := 1) (nx := s10_x_5) (DH s10_P 17 [0x1e29e07e12e011e572e21e02e]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 0x7a7a7a7a7a7a7a7a
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := [(204,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 2) s11_B s0_B s0_L (by decide +kernel)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 7 5 3 8 4681 32767 (s11_t.mts.map (Nat.pow 2)) (s11_t.xts.map (Nat.pow 2)) (toC16 s11_t.cuts) [] := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s11_P 1 [46]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x1414141414141414
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := by
  intro p hp
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 2 6 64 65 4095 (s12_t.mts.map (Nat.pow 2)) (s12_t.xts.map (Nat.pow 2)) (toC16 s12_t.cuts) [] := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s12_P 1 [46]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0x7676767676767676
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := [(15,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 7 5 3 8 4681 32767 (s13_t.mts.map (Nat.pow 2)) (s13_t.xts.map (Nat.pow 2)) (toC16 s13_t.cuts) [] := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s13_P 1 [46]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0xe8e8e8e8e8e8e8e8
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 (s14_t.mts.map (Nat.pow 2)) (s14_t.xts.map (Nat.pow 2)) (toC16 s14_t.cuts) [] := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x4646464646464646
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := [(15,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 3 5 32 1057 32767 (s15_t.mts.map (Nat.pow 2)) (s15_t.xts.map (Nat.pow 2)) (toC16 s15_t.cuts) [] := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s15_P 1 [46]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0x1746174617461746
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := [(21845,4,[1,2,3],false),(13107,3,[0,2,3],false),(61680,4,[0,1,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],true),(255,4,[0,1,2],false),(15,3,[0,1],false),(20560,3,[1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := by
  intro p hp
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) s16_B s11_B s11_L (by decide +kernel)
  · exact mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
  · exact mkSlice (w := 4) s16_B s12_B s12_L (by decide +kernel)
  · exact mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
  · exact mkSlice (w := 8) s16_B s14_B s14_L (by decide +kernel)
  · exact mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
  · exact mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
  · exact mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(3,0,1)]),(6,[]),(7,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,6,8,9,10,12],[0,3,4,5,7,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 9 9 511 7 9 512 0x40201008040201 (ofL [0xfffffffffffffff,7]) (s16_t.mts.map (Nat.pow 2)) (s16_t.xts.map (Nat.pow 2)) (toC16 s16_t.cuts) [] := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[8,0,7,4,5,3,2,1,18,17,22,9,21,30,12,14],[19,20,23,24,25,28,36,10,11,26,27,34,77,82,13,15],[16,29,31,32,33,35,74,83,84,115,37,41,46,51,67,70],[101,104,105,124,38,39,40,44,45,47,52,53,54,55,56,58],[60,63,69,71,76,78,79,86,89,92,93,97,106,107,108,109],[110,111,112,116,123,127,6,42,43,48,49,50,57,59,61,62],[65,66,72,73,75,80,81,85,88,90,91,94,98,100,103,117],[119,121,125,126,128,130,131,132,133,134,64,68,87,95,96,99],[102,113,114,118,120,122,129,135,136,137,138,139,140,141]]
def s16_d_2 := DS WT SP 7 [0x4cfd3c013c94f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_2 : 2 = s16_d_2.length := rfl
def s16_d_3_0 := DS WT SP 79 [0x421d00f04c1a3c021ba3c020c1dab0231caf0431baf0431aaf0431d7c00b3194f00b319af04c913c043194f00b29ec00b3b3a0435da4f043b35d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_0 : LN true s16_T 3 s16_d_3_0 := levelStep_fast (nl := 2) (nx := s16_x_2) (DH s16_P 5 [0xb20b20]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_1 := DS WT SP 64 [0x236c23f00d231d023eaf10231daf024d31d00b4c3fd04c13cf1f0b4f4c13c0213cf1f00b23fd0213cdd029cc0f107b31d5c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_1 : LN true s16_T 3 s16_d_3_1 := levelStep_fast (nl := 2) (nx := s16_x_2) (DH s16_P 3 [832203]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3 := (s16_d_3_0 ++ s16_d_3_1)
theorem s16_l_3 : LN true s16_T 3 s16_d_3 := (LA s16_l_3_0 s16_l_3_1)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 29 = s16_d_3.length := rfl
def s16_d_4_0 := DS WT SP 94 [0x42913c0429c0f100b2931b0493a7c0493b3a043b31a02931ba00b293a04230bf104231faf0493b3ac01c429ac04235d042935d04c4f312b01c4c4f31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 29) (nx := s16_x_3) (DH s16_P 22 [0x1340233b65db011db1e10b0cb00b7]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 := DS WT SP 94 [0x430c17c042311bf042936d093b311b02323f11b0291ec1b0299c11b04291ec04299c100b4c93100b24d3100b3b3100b93b3100b2913c00b29c0f1044c931]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 29) (nx := s16_x_3) (DH s16_P 43 [0x1103203b24423b0221235c24b00244c4e2db00db04b1131233c50]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 := DS WT SP 95 [0x21f31043131f7c04317c43f033f4317c0421f317c0493b31043b3143f033f43b310492c3b104312b7c042936c04317c7d04d4f9310422bf3101c4317c042931d,13298]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 29) (nx := s16_x_3) (DH s16_P 24 [0x6b5b9265b002168238571659091]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 := DS WT SP 95 [0x4d4f31ab04231dab01c20c1ab042a2bab0425bf310424bf31042946f10429e4f10423151f0441f23104291dd04fc291040d29304952f31023131f43f043bf931]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 29) (nx := s16_x_3) (DH s16_P 28 [0x231b31b40e6535110e6540e54550656b65]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 := DS WT SP 95 [0x42356fa042316bf04fc21a0461f231021ec1ba029c11ba02311d1b0429c1a00b4c31a00b21a3c00b2c0f1a00b236c1044c31a0421a3c00b231ba04236cab]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 29) (nx := s16_x_3) (DH s16_P 24 [0x500e14347b237ba312423a0a434]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 := DS WT SP 94 [0xc310431dd5c04231bbf01c7b315c04231d5c04abf231047b71f310471f39b1049bf231048bf23104cb231d042100f7d01c42100f01c4202f10437bf1042e4f1a,2857]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 29) (nx := s16_x_3) (DH s16_P 25 [0x21eb3268179b39b3138678b568b600]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_6 := DS WT SP 93 [0x4c3100b231f1f00bb4f23104c313c024c313c023c0f13c00b2dbf3100b231cbf00b2bc300b231dd00bfc231027b313c0230c13c02311b3c023c0f11b00b231ec,2829]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_6 : LN true s16_T 4 s16_d_4_6 := levelStep_fast (nl := 29) (nx := s16_x_3) (DH s16_P 61 [0x226c0322ab17c2b7b4b0033226c0031232234102440220e0fb03abfb001a414eb13b1203]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_7 := DS WT SP 93 [0xf0236c17d02323f12b01c0d231027b311d0231fbf0230c11d044d31f4f01c24d3101c5b7b31043162f0ebf31ec1b029c31ec029c317d00b4c31f1f00bb4f4c31,0x423153]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_7 : LN true s16_T 4 s16_d_4_7 := levelStep_fast (nl := 29) (nx := s16_x_3) (DH s16_P 47 [0x12acfcacfc37bb29bbb220cac1b9c40c0250c279c770022442447c03032b28c0]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_8 := DS WT SP 29 [0x422cf31042311cf042310cf042381f104231fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_8 : LN true s16_T 4 s16_d_4_8 := levelStep_fast (nl := 29) (nx := s16_x_3) (DH s16_P 8 [0x3651546ab]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 := (((s16_d_4_0 ++ s16_d_4_1) ++ (s16_d_4_2 ++ s16_d_4_3)) ++ ((s16_d_4_4 ++ s16_d_4_5) ++ (s16_d_4_6 ++ (s16_d_4_7 ++ s16_d_4_8))))
theorem s16_l_4 : LN true s16_T 4 s16_d_4 := (LA (LA (LA s16_l_4_0 s16_l_4_1) (LA s16_l_4_2 s16_l_4_3)) (LA (LA s16_l_4_4 s16_l_4_5) (LA s16_l_4_6 (LA s16_l_4_7 s16_l_4_8))))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 133 = s16_d_4.length := rfl
def s16_d_5_0 := DS WT SP 98 [0x429314b042939b1029311b0429311b00b293100b4293104293a042931a04231ac2b01c4231ac04293ac023172f03cf231043105f04c4f3104231a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 133) (nx := s16_x_4) (DH s16_P 180 [0x4e105b1890e1432cb5c73c4c4320b04b73c0712e73bdb7710e275e14e473e14e370e07be10e277e14e571e11e6cb70b70e67de1b1fb1f1e171433756670e17,0x653e019d650e072e020fc00118180e1bb434ac0c1a433402a34379c8c07c4332b2e06c0abfbeb1e0a0e09191e109b43344334028b7ba11b6b]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 := DS WT SP 105 [0x4293115f0427b93104293131f04293143f033f42931042921f3104293170f04317c049317c043b310493b3104293b310429312b0429317d01c42931042930c1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 133) (nx := s16_x_4) (DH s16_P 145 [0xbe620f10f00ffd1e01b01b2e052d0e0ee26c220e505b02d0202ff1f23e0e1ffcab6b5b6b04b053e0132ed2143111d43dd27cd0d1f433132c1f20d13c43bd2ad,0x436504f53d562f52f43655f3f60f5042f32f150f40f220f222f038c1d40f310f02f4012f4330f00ff1f8b0d230ffd23052d009dedddc1fbd7e]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 := DS WT SP 103 [0x4231a4b02311ba042311ba00b231a00b4231a042310f1a05cf4231a0423bb1a042312bab04231ab7d01c4231ab04230c1ab0423aab0282f3104cf231042931]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 133) (nx := s16_x_4) (DH s16_P 145 [0x19090f92f7bc4334433477340e71b1f77670f182f4343314372f0ad4d80f14334434d743d1f70f71e1713b715e21e4be17e31e0be143341e06502d001e10e71e,0x776e080dccc0bc0e020e18432c4bc17b2f433443370a2fb0fa0f00bc000e1911c3340e020e]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 := DS WT SP 97 [0x4271f3104cb2317d01c4cb2310423100f042302f104cb314b023192f06cf23104218d042318d0422c10422c3104231a15f0427b31a04231a2b01c4231a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 133) (nx := s16_x_4) (DH s16_P 175 [0x5e43e17e31e5be11e51e16e270e571e10e270e573e1433756673e17e2001e5de12543340e05e21e01e5be1437d0f1d2f7514f707c0f435657c2f770f774c5c77,0x613f43343e601f0e601f9e1f0f734f6675663324f34e0ff2f03f1f0fe0f3e043343e615517f2f7667433767ae0715122770055e2f6566111e55e1]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 := DS WT SP 93 [0x42313c0423c0f100b2312b00b230c100b231b00b2311b02311b04231a2f04291f31047b315c042315c7d01c42315c0439b15c063f23107cf231042325f1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 133) (nx := s16_x_4) (DH s16_P 202 [0x5e43311e21e1433756673e19e27e10e25d33f51e060e3656613f5643561754f1655d23f144f33143253e00e601fe2f56565e41e6be17e31e6be16643370e678e,0xf2e3566533144172e370e17756673311f377b714131e2774431e2433141c13331f331e2431e412b17e31e217e4033e221f3311f0e21bc1a10e247d46d41e25e1,0x341f0e331f21f392f8b331]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 := DS WT SP 90 [0x1c2311b04231ec0429c3100b23104239cf10428cf3100b3166f00b4c3100b24c3100b2313c00b23c0f100b2314b00b239b1043166f044c3100b27b31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 133) (nx := s16_x_4) (DH s16_P 264 [0xe311fa0feb412b102000e20e074f330e22e010220e064f330e2022002212171f2011e37e0be64e20e34e22e30e5090f09b06360e343341f320461f51f433e01,0x6533007e12e33e039e0343f2e32a4f63f2e2094f0a2f07c00321e323381f32002253f84f235e013343f381f0e3ec321fb0ffb3ec200233141c133ec2e3ec2002,0x1e2442c3313224773347722747d79c11733715570e61e713311e291f6e291f2e20e46d3131b2f8c7e30e0237e133000e3756677e10e3756]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 := DS WT SP 96 [0x42311d01c230c10424d3104236d101c4231eb04314beb080f2310acf231045b7b31045b2317d01c45b231045b39b1042bc310231ec1b029c311b02311b7d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 133) (nx := s16_x_4) (DH s16_P 233 [0xf4e2783f677e043340e02e50e017172271f20e0551e722dcac0e200273f24413bb1448d47d48d43e2442c131cc0c248d48d1e46d4491f30e23002334313bb143,0x441142b4562b4f1e2493f17170e22b0e21e75543341e51661223e09d5522432e00e21e70e083f576e202fe074e37ee07632e622a1f55775e00e25665653462a1,0x3c3f3a3f2c1e323f03f80f0d1e3112c56651441331e2b3f322733a3f34d7793f]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 := DS WT SP 81 [0x42376f104235f31042346f1042e4f31042356f104231dd04fc231040d23104236c102312b7d04d4f3104bcf31042323f101c27b31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 133) (nx := s16_x_4) (DH s16_P 249 [0x1c4566513310e21c0e282f1d4422722c4f223e7e3fb3f472e20e34e22e31e5772fcd74e37ee07e3f313bb0e3156657117bb1e31e761e33e2a1f77c3f35d24d3f,0xe0d2f055440e750e7461f33f5742f6673377557661e717f4f163361e5441e5451fe4f160f1c0f32f7e03e54d3fd4f760f7504400450e050e050f24c4f0e4114,0x4770e67533767de016653350e67449e070e3757370e675e23762f7125f1ee2315f13d1d0f52f0e230e20e311e5705f3d720e3]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 := (((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ s16_d_5_3)) ++ ((s16_d_5_4 ++ s16_d_5_5) ++ (s16_d_5_6 ++ s16_d_5_7)))
theorem s16_l_5 : LN true s16_T 5 s16_d_5 := (LA (LA (LA s16_l_5_0 s16_l_5_1) (LA s16_l_5_2 s16_l_5_3)) (LA (LA s16_l_5_4 s16_l_5_5) (LA s16_l_5_6 s16_l_5_7)))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 126 = s16_d_5.length := rfl
def s16_d_6_0 := DS WT SP 93 [0x45b23104239b102311b042311b04231ccf00b23100b423104231b2f04231cc042315c04cb231042312d04231a04231ab04293104231ac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 126) (nx := s16_x_5) (DH s16_P 498 [0xe10bd0ad49d3fc3bb4ac50c9c08c0e07c52b6cabfbeb9b8b1e07b0e0a1b06b5b1e0180b989114b111e05c74c70e07be14b113c41e13b31e1db51e1cb61e10b3e,0x32f4e1050f022f40f712f730f1e0720f10f000ffd1e01cd11891142d37302f475f1f1e0570e10d891e0e1fed1ddd1e07e1cd3e1d1f41e1c1f31e150e160e10d2,0xf1c21e690f63e167e192f41e1bc32e61182f0e172f3e16630e642e60e1280f4d270f2e004f03d06fe017e2001e55e10e63e162f41e152f32e511f3f60f1e142f,0x2e3d0f3d2f2e314f3c0f2e3c2f22002443dc3cc1e32e01fd15b19e2110e37e12c41150e160e1b2f0e1a2f3e15e2503fe0140e53552e055000e51e60e2b0f22a0,0x10f11b1e150e460e433f0e454f0e48e30e023be15d31150e160e123f0e144f3e113f03301f34f24f3303ff0f00e0fdc2ccc0e0100f16b10e3f2f362e3e2f3530,0x261f51f2553e041f09fe04e27550e641f6455733e562e2e0f22590f1e5707b7571531f51720020e0120f1a10e2421f411f45ddccc7e27d26d4e2312dc2cc3e21,0x6630e642e671f1e6]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 := DS WT SP 59 [0x423120f0423115f0dcf42310427b31042312b042317d01c423104230c1042314b04231eb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 126) (nx := s16_x_5) (DH s16_P 298 [0x1e270e45467645732e2c2f3e27dd9b7471484f4178e2ec5e2f0f225003d0030f08b040e533e50e610e543f0e52e2781f70ec04fe0774f40e6764f34e654e0617,0x30e2761f77d1e322a0f80f27edfb70e38d5336791f6335743710e3a4f3170e362e352e363f0e42e3253f2281f51f294f2e3136d1e3221c4d212f1deb4c6e253f,0x8fe0660e30e60e52e463f440e571f5544b4f493f3e4d0f445b0f3e515a1f50022f0ad04e273f9e2c0f3e240fe1fab5c0e450e460e40e310e483f0e42e373f0e,0x9e203fe052e0e3f0e0d3f5e00e65e20e34e21e32e050f0bd062e5c3f0e5b3f0e510e5a3f0e5be21e6222e3]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 := (s16_d_6_0 ++ s16_d_6_1)
theorem s16_l_6 : LN true s16_T 6 s16_d_6 := (LA s16_l_6_0 s16_l_6_1)
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 26 = s16_d_6.length := rfl
def s16_d_7 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LN true s16_T 7 s16_d_7 := levelStep_fast (nl := 26) (nx := s16_x_6) (DH s16_P 26 [0xc9c8c7c2b6cabfbeb9b8b7ba1b6b5b895c4c4b3c3bdbcb0b]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 0x1746044417460444
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := [(0xffff0000,8,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 16) s17_B s16_B s16_L (by decide +kernel)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,6,10,17,18,22,24,25,26,28],[0,1,3,4,5,7,8,9,11,12,13,14,15,16,19,20,21,23,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 21 21 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,262144]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) (s17_t.mts.map (Nat.pow 2)) (s17_t.xts.map (Nat.pow 2)) (toC16 s17_t.cuts) [] := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[20,11,19,9,0,1,2,3,4,5,6,7,8,10,12,13],[14,15,16,17,18]]
def s17_d_8 := DS WT SP 5 [475697]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LN true s17_T 8 s17_d_8 := levelStep_fast (nl := 0) (nx := []) (DH s17_P 25 [0xae03e29b8b7b6b5b4b3b3e12b331b0ba987654]) s17_cfg (LevelN_nil true s17_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 0x4e4e4e4e4e4e4e4e
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 4 4 16 4369 65535 (s18_t.mts.map (Nat.pow 2)) (s18_t.xts.map (Nat.pow 2)) (toC16 s18_t.cuts) [] := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_2 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 0x14fe14fe14fe14fe
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := [(21845,4,[1,2,3],false),(13107,3,[0,2,3],false),(3855,3,[0,1,3],false),(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := by
  intro p hp
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
  · exact mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
  · exact mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
  · exact mkSlice (w := 8) s19_B s12_B s12_L (by decide +kernel)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,10,12],[0,8,9,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 127 9 7 128 0x102040810204081 (ofL [0xfffffffffffffff,7]) (s19_t.mts.map (Nat.pow 2)) (s19_t.xts.map (Nat.pow 2)) (toC16 s19_t.cuts) [] := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,3,1,4,2]]
def s19_d_4 := DS WT SP 5 [0x45b231]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (DH s19_P 1 [2]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 1 = s19_d_4.length := rfl
def s19_d_5 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LN true s19_T 5 s19_d_5 := levelStep_fast (nl := 1) (nx := s19_x_4) (DH s19_P 8 [0x4e124232ee]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 0x1404fefe1404fefe
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,20,28),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := [(0xff00ff00,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,18,26,28],[0,8,16,17,19,20,21,22,23,24,25,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 9 9 32767 17 15 32768 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) (s20_t.mts.map (Nat.pow 2)) (s20_t.xts.map (Nat.pow 2)) (toC16 s20_t.cuts) [] := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[8,7,1,3,5,0,2,4,6]]
def s20_d_6 := DS WT SP 5 [475697]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (DH s20_P 14 [0x11fe04e18447336225]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 0x70fc70fc70fc70fc
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,5,6,7,12,13,14],[0,1,8,9,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 127 9 7 128 0x102040810204081 (ofL [0xfffffffffffffff,7]) (s21_t.mts.map (Nat.pow 2)) (s21_t.xts.map (Nat.pow 2)) (toC16 s21_t.cuts) [] := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0x20a820a820a820a8
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,5,7,13],[0,1,2,4,6,8,9,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff (s22_t.mts.map (Nat.pow 2)) (s22_t.xts.map (Nat.pow 2)) (toC16 s22_t.cuts) [] := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 0x40ee40ee40ee40ee
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,5,6,7,14],[0,4,8,9,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 511 7 9 512 0x40201008040201 (ofL [0xfffffffffffffff,7]) (s23_t.mts.map (Nat.pow 2)) (s23_t.xts.map (Nat.pow 2)) (toC16 s23_t.cuts) [] := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 0x7200fac87200fac8
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := [(0xf0f0f0f0,4,[0,1,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xcccccccc,4,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact mkSlice (w := 4) s24_B s21_B s21_L (by decide +kernel)
  · exact mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
  · exact mkSlice (w := 2) s24_B s23_B s23_L (by decide +kernel)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,6,7,9,11,12,13,14,15,25,28,29,30],[0,1,2,4,5,8,10,16,17,18,19,20,21,22,23,24,26,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 524287 13 19 524288 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) (s24_t.mts.map (Nat.pow 2)) (s24_t.xts.map (Nat.pow 2)) (toC16 s24_t.cuts) [] := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[2,0,1]]
def s24_d_5 := DS WT SP 5 [475697]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (DH s24_P 4 [33]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 0x6464646464646464
def s25_R : List Nat := [0,1,2]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := [(240,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 4) s25_B s0_B s0_L (by decide +kernel)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 31 3 5 32 1057 32767 (s25_t.mts.map (Nat.pow 2)) (s25_t.xts.map (Nat.pow 2)) (toC16 s25_t.cuts) [] := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s25_P 1 [46]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0x7644764476447644
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := by
  intro p hp
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,6,9,10,12,13,14],[0,1,3,4,5,7,8,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 511 7 9 512 0x40201008040201 (ofL [0xfffffffffffffff,7]) (s26_t.mts.map (Nat.pow 2)) (s26_t.xts.map (Nat.pow 2)) (toC16 s26_t.cuts) [] := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (DH s26_P 1 [110]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0x10dc10dc10dc10dc
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := [(21845,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ p ∈ s27_Z, SliceProp true s27_R s27_T p := by
  intro p hp
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,6,7,12],[0,1,5,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff (s27_t.mts.map (Nat.pow 2)) (s27_t.xts.map (Nat.pow 2)) (toC16 s27_t.cuts) [] := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 0xe2e2e2e2e2e2e2e2
def s28_R : List Nat := [0,1,2]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 15 4 4 16 4369 65535 (s28_t.mts.map (Nat.pow 2)) (s28_t.xts.map (Nat.pow 2)) (toC16 s28_t.cuts) [] := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_2 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s28_P 0 []) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 3 := lowSearch s28_B s28_l_2 (by decide +kernel)

def s29_T : Nat := 0x7474747474747474
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ p ∈ s29_Z, SliceProp true s29_R s29_T p := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 15 4 4 16 4369 65535 (s29_t.mts.map (Nat.pow 2)) (s29_t.xts.map (Nat.pow 2)) (toC16 s29_t.cuts) [] := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_2 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_2 : LN true s29_T 2 s29_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s29_P 0 []) s29_cfg (LevelN_nil true s29_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 3 := lowSearch s29_B s29_l_2 (by decide +kernel)

def s30_T : Nat := 0x1704170417041704
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := [(21845,3,[1,2,3],false),(3855,3,[0,1,3],false),(65280,4,[0,1,2],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := by
  intro p hp
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
  · exact mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
  · exact mkSlice (w := 8) s30_B s14_B s14_L (by decide +kernel)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,8,9,10,12],[0,1,3,4,5,6,7,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff (s30_t.mts.map (Nat.pow 2)) (s30_t.xts.map (Nat.pow 2)) (toC16 s30_t.cuts) [] := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[2,0,3,4,1,6,8,5,7,10,9]]
def s30_d_2 := DS WT SP 7 [0x29d2b012b7c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s30_P 0 []) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_2 : 2 = s30_d_2.length := rfl
def s30_d_3 := DS WT SP 39 [0x212beb080f23105b212b04239d021a2b02310f104317c02912b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LN true s30_T 3 s30_d_3 := levelStep_fast (nl := 2) (nx := s30_x_2) (DH s30_P 4 [13090]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_3 : 8 = s30_d_3.length := rfl
def s30_d_4 := DS WT SP 34 [0x2312b04231eb045b23104cb23104231a042931]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LN true s30_T 4 s30_d_4 := levelStep_fast (nl := 8) (nx := s30_x_3) (DH s30_P 19 [0x9652009a06811570342]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_4 : 6 = s30_d_4.length := rfl
def s30_d_5 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LN true s30_T 5 s30_d_5 := levelStep_fast (nl := 6) (nx := s30_x_4) (DH s30_P 20 [0x1e062e048540e0141713121]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 0xf7f4f7f4f7f4f7f4
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ p ∈ s31_Z, SliceProp true s31_R s31_T p := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,4,5,6,7,8,9,10,12,13,14,15],[0,1,3,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff (s31_t.mts.map (Nat.pow 2)) (s31_t.xts.map (Nat.pow 2)) (toC16 s31_t.cuts) [] := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 0xe808e808e808e808
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := [(43690,3,[1,2,3],false),(52428,3,[0,2,3],false),(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ p ∈ s32_Z, SliceProp true s32_R s32_T p := by
  intro p hp
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact mkSlice (w := 1) s32_B s28_B s28_L (by decide +kernel)
  · exact mkSlice (w := 2) s32_B s28_B s28_L (by decide +kernel)
  · exact mkSlice (w := 8) s32_B s14_B s14_L (by decide +kernel)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,11,13,14,15],[0,1,2,4,5,6,7,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff (s32_t.mts.map (Nat.pow 2)) (s32_t.xts.map (Nat.pow 2)) (toC16 s32_t.cuts) [] := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[2,0,4,3,1,6,8,5,7,10,9]]
def s32_d_2 := DS WT SP 7 [0x7b312f07b18d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_2 : LN true s32_T 2 s32_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s32_P 0 []) s32_cfg (LevelN_nil true s32_T 1) rfl rfl (by decide +kernel)
def s32_x_2 := toC16 s32_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_2 : 2 = s32_d_2.length := rfl
def s32_d_3 := DS WT SP 39 [0x7b31eb080f23107b39b1042312f07b315c063f23107b312d04218d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LN true s32_T 3 s32_d_3 := levelStep_fast (nl := 2) (nx := s32_x_2) (DH s32_P 4 [8755]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_3 : 8 = s32_d_3.length := rfl
def s32_d_4 := DS WT SP 34 [0x27b3104231eb04239b1042315c042312d04231ac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LN true s32_T 4 s32_d_4 := levelStep_fast (nl := 8) (nx := s32_x_3) (DH s32_P 19 [0x96529a06815702341]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_4 : 6 = s32_d_4.length := rfl
def s32_d_5 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LN true s32_T 5 s32_d_5 := levelStep_fast (nl := 6) (nx := s32_x_4) (DH s32_P 19 [0x1e062e048451e017121413]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 0x1704f7f41704f7f4
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0xcc00cc00,3,[0,2,4],true),(0x22222222,3,[2,3,4],false),(0xffff0000,6,[0,1,2,3],false),(0xf0f0000,3,[0,1,3],false),(65535,4,[0,1,2,3],false),(0xff00ff00,6,[0,1,2,4],true),(0xcc00cc,3,[0,2,4],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ p ∈ s33_Z, SliceProp true s33_R s33_T p := by
  intro p hp
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) s33_B s5_B s5_L (by decide +kernel)
  · exact mkSlice (w := 0) s33_B s21_B s21_L (by decide +kernel)
  · exact mkSlice (w := 1) s33_B s27_B s27_L (by decide +kernel)
  · exact mkSlice (w := 10) s33_B s28_B s28_L (by decide +kernel)
  · exact mkSlice (w := 1) s33_B s18_B s18_L (by decide +kernel)
  · exact mkSlice (w := 16) s33_B s30_B s30_L (by decide +kernel)
  · exact mkSlice (w := 16) s33_B s29_B s29_L (by decide +kernel)
  · exact mkSlice (w := 0) s33_B s31_B s31_L (by decide +kernel)
  · exact mkSlice (w := 8) s33_B s32_B s32_L (by decide +kernel)
  · exact mkSlice (w := 2) s33_B s28_B s28_L (by decide +kernel)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(3,0,2)]),(5,[(3,1,3),(1,0,1),(2,5,2)]),(5,[(3,1,3),(1,0,1)]),(6,[]),(7,[]),(5,[(1,0,1),(2,4,2)]),(5,[(1,0,1)]),(8,[]),(8,[(3,0,1)]),(9,[]),(5,[(3,0,1),(3,4,3)]),(8,[(0,0,1)]),(5,[(3,1,3),(3,0,1)]),(8,[(0,2,3)]),(5,[(3,0,1)]),(5,[(2,0,2)]),(5,[(1,0,2)]),(5,[]),(5,[(3,1,3),(1,1,2),(2,5,0)]),(5,[(1,1,2),(2,4,0)]),(5,[(3,1,3),(2,1,2)]),(5,[(3,1,3),(1,1,2)]),(5,[(1,1,2)]),(0,[(0,1,3)]),(5,[(2,1,2)]),(5,[(2,1,2),(3,4,3)]),(8,[(2,1,2)]),(8,[(0,1,2)]),(5,[(3,1,3)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,4,5,6,7,8,9,10,12,13,14,15,18,24,25,26,28],[0,1,3,11,16,17,19,20,21,22,23,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 34 34 32767 17 15 32768 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) (s33_t.mts.map (Nat.pow 2)) (s33_t.xts.map (Nat.pow 2)) (toC16 s33_t.cuts) [] := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[3,1,0,8,2,4,18,7,12,22,5,11,34,35,36,9],[28,14,39,42,33,40,41,37,38,43,44,27,47,48,29,45],[49,25,26,46,50,51,13,52,53,56,6,23,10,15,16,17],[20,24,30,32,19,21,31,54,55,57,58,59]]
def s33_d_3 := DS WT SP 14 [0x2db86f2b02db9d2b030fdb12b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_3 : 3 = s33_d_3.length := rfl
def s33_d_4_0 := DS WT SP 94 [0x2db12b0db3c2f12b0ecf2312b096fdb312b02db12beb080f2db3105b2db12b042db39d0729d2b02db1a2b02db310f10430fdb310730f212b02db912b07212b7c,0x2db12bb6f0a6f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4_0 : LN true s33_T 4 s33_d_4_0 := levelStep_fast (nl := 3) (nx := s33_x_3) (DH s33_P 11 [0x3b7c6c2b2b0d2b0e1b0fc]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_1 := DS WT SP 11 [0xfcf2db31042db386f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4_1 : LN true s33_T 4 s33_d_4_1 := levelStep_fast (nl := 3) (nx := s33_x_3) (DH s33_P 1 [59]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4 := (s33_d_4_0 ++ s33_d_4_1)
theorem s33_l_4 : LN true s33_T 4 s33_d_4 := (LA s33_l_4_0 s33_l_4_1)
def s33_x_4 := toC16 s33_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_4 : 18 = s33_d_4.length := rfl
def s33_d_5_0 := DS WT SP 102 [0xdf231045b2db31075b212b074239d07231c01df0742bc304b01df23104cb2db31042db31a0721a2b0745b21a072310f107430f231042db9310742317c072912b,19713]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_0 : LN true s33_T 5 s33_d_5_0 := levelStep_fast (nl := 18) (nx := s33_x_4) (DH s33_P 82 [0x33003c8bbb5b007c8b11ab053e06dbbab1e01e31133111e3555d7bdb63cb4d7b5a5a13b1e013d26b2ddb16b1174bcb3b42b1d1b4b772b1b0a5111e0]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_1 := DS WT SP 65 [0x42db31b6f04a6f2db3104e01df2db3102db312b0723c2f12b0796f2312b042db31eb07212beb0490f2310780f231]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_1 : LN true s33_T 5 s33_d_5_1 := levelStep_fast (nl := 18) (nx := s33_x_4) (DH s33_P 51 [0x5cac62c9c5b77fb8b5c2c7b2b1c4c661c010a578c4c100fbeb60c6cfb1100e58d133117deb1e5]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5 := (s33_d_5_0 ++ s33_d_5_1)
theorem s33_l_5 : LN true s33_T 5 s33_d_5 := (LA s33_l_5_0 s33_l_5_1)
def s33_x_5 := toC16 s33_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_5 : 26 = s33_d_5.length := rfl
def s33_d_6 := DS WT SP 67 [0x42db31072312b0742314b074231eb0745b231074239b1074231cc074cb231074231a0742931]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LN true s33_T 6 s33_d_6 := levelStep_fast (nl := 26) (nx := s33_x_5) (DH s33_P 298 [0x4221001e40b744eb4b44046bad8b2255044142420e41e249dbbabbc1e17b424240e2124b771dbbc18801131cb10e210b3b4744b1e042b431b01e500e240e11e,0x132e5ac4b10b0b7119c6b18801100e1244200b7005c4b2e00c2c110c0c1c4e01308c04242027b033110e3137714c6b18801101e1212fb142335521e4237746b0,0xe63dc2c3300ffd31e635b8b335bed5bbb5b3b5b1e9bec9b01010cc11c055a5a5a5aab101b019b770dd0cd0880a5503300310e3772e010e024423cdc3c1ccbd0e,0x4e630b0b3ec2]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_6 : 10 = s33_d_6.length := rfl
def s33_d_7 := DS WT SP 5 [475697]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LN true s33_T 7 s33_d_7 := levelStep_fast (nl := 10) (nx := s33_x_6) (DH s33_P 30 [0x5e9eb91e81e98b2e8bbab7bdb90b0b20e82cb23b22b21b2]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 0xe6e6e6e6e6e6e6e6
def s34_R : List Nat := [0,1,2]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := [(15,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ p ∈ s34_Z, SliceProp true s34_R s34_T p := by
  intro p hp
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 0) s34_B s0_B s0_L (by decide +kernel)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,5,6,7],[0,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 7 5 3 8 4681 32767 (s34_t.mts.map (Nat.pow 2)) (s34_t.xts.map (Nat.pow 2)) (toC16 s34_t.cuts) [] := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_3 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s34_P 1 [46]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 0x46e646e646e646e6
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := [(43690,3,[1,2,3],true),(3840,3,[0,1],false),(255,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_Z_ok : ∀ p ∈ s35_Z, SliceProp true s35_R s35_T p := by
  intro p hp
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact mkSlice (w := 1) s35_B s28_B s28_L (by decide +kernel)
  · exact mkSlice (w := 8) s35_B s0_B s0_L (by decide +kernel)
  · exact mkSlice (w := 0) s35_B s34_B s34_L (by decide +kernel)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,2)]),(2,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,2,5,6,7,9,10,14],[0,3,4,8,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 4 4 255 8 8 256 0x101010101010101 (ofL [0xfffffffffffffff,15]) (s35_t.mts.map (Nat.pow 2)) (s35_t.xts.map (Nat.pow 2)) (toC16 s35_t.cuts) [] := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[1,0,3,2,4,5,6]]
def s35_d_4 := DS WT SP 16 [0x4315c04231ab04231ac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (DH s35_P 5 [0x1330e0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_n_4 : 3 = s35_d_4.length := rfl
def s35_d_5 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LN true s35_T 5 s35_d_5 := levelStep_fast (nl := 3) (nx := s35_x_4) (DH s35_P 13 [0xde00e20061e01514]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 0x4644e6e44644e6e4
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := [(0xff00ff00,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s36_Z_ok : ∀ p ∈ s36_Z, SliceProp true s36_R s36_T p := by
  intro p hp
  simp only [s36_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 8) s36_B s35_B s35_L (by decide +kernel)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,5,6,7,9,10,13,14,15,18,22,25,26,30],[0,1,3,4,8,11,12,16,17,19,20,21,23,24,27,28,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 9 9 262143 14 18 262144 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) (s36_t.mts.map (Nat.pow 2)) (s36_t.xts.map (Nat.pow 2)) (toC16 s36_t.cuts) [] := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[8,4,6,7,0,1,2,3,5]]
def s36_d_6 := DS WT SP 5 [475697]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LN true s36_T 6 s36_d_6 := levelStep_fast (nl := 0) (nx := []) (DH s36_P 13 [0x17fe033228117654]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def s37_T : Nat := 0x1746f7e61746f7e6
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := [(0xffff0000,8,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s37_Z_ok : ∀ p ∈ s37_Z, SliceProp true s37_R s37_T p := by
  intro p hp
  simp only [s37_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 16) s37_B s16_B s16_L (by decide +kernel)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,5,6,7,8,9,10,12,13,14,15,17,18,22,24,25,26,28],[0,3,4,11,16,19,20,21,23,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 25 25 8191 19 13 8192 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) (s37_t.mts.map (Nat.pow 2)) (s37_t.xts.map (Nat.pow 2)) (toC16 s37_t.cuts) [] := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[24,11,19,9,23,0,1,2,3,4,5,6,7,8,10,12],[13,14,15,16,17,18,20,21,22]]
def s37_d_8 := DS WT SP 5 [475697]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_8 : LN true s37_T 8 s37_d_8 := levelStep_fast (nl := 0) (nx := []) (DH s37_P 30 [0x6e044dbcbbb2e2ab9b8b7b6b5b4b3e13b332b1b0ba98765]) s37_cfg (LevelN_nil true s37_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 9 := lowSearch s37_B s37_l_8 (by decide +kernel)

def s38_T : Nat := 0x4fe04fe04fe04fe
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := [(21845,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s38_Z_ok : ∀ p ∈ s38_Z, SliceProp true s38_R s38_T p := by
  intro p hp
  simp only [s38_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 0) s38_B s3_B s3_L (by decide +kernel)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,2,3,4,5,6,7,10],[0,8,9,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 255 8 8 256 0x101010101010101 (ofL [0xfffffffffffffff,15]) (s38_t.mts.map (Nat.pow 2)) (s38_t.xts.map (Nat.pow 2)) (toC16 s38_t.cuts) [] := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_3 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s38_P 1 [0]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 0x444f4e40444f4e4
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_Z_ok : ∀ p ∈ s39_Z, SliceProp true s39_R s39_T p := by
  intro p hp
  simp only [s39_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact mkSlice (w := 0) s39_B s7_B s7_L (by decide +kernel)
  · exact mkSlice (w := 4) s39_B s38_B s38_L (by decide +kernel)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[2,5,6,7,10,12,13,14,15,18,22,26],[0,1,3,4,8,9,11,16,17,19,20,21,23,24,25,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 2 2 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) (s39_t.mts.map (Nat.pow 2)) (s39_t.xts.map (Nat.pow 2)) (toC16 s39_t.cuts) [] := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0,1]]
def s39_d_5 := DS WT SP 5 [475697]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LN true s39_T 5 s39_d_5 := levelStep_fast (nl := 0) (nx := []) (DH s39_P 3 [123182]) s39_cfg (LevelN_nil true s39_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def s40_T : Nat := 0xe4e4e4e4e4e4e4e4
def s40_R : List Nat := [0,1,2]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
def s40_Z : List SliceD := []
theorem s40_Z_ok : ∀ p ∈ s40_Z, SliceProp true s40_R s40_T p := fun _ h => by cases h
def s40_C : List (Nat × List (Nat × Nat × Nat)) := []
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 0 0 15 4 4 16 4369 65535 (s40_t.mts.map (Nat.pow 2)) (s40_t.xts.map (Nat.pow 2)) (toC16 s40_t.cuts) [] := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := []
def s40_d_2 := DS WT SP 3 [561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_2 : LN true s40_T 2 s40_d_2 := levelStep_fast (nl := 0) (nx := []) (DH s40_P 0 []) s40_cfg (LevelN_nil true s40_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 3 := lowSearch s40_B s40_l_2 (by decide +kernel)

def s41_T : Nat := 0xea22ea22ea22ea22
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
def s41_Z : List SliceD := []
theorem s41_Z_ok : ∀ p ∈ s41_Z, SliceProp true s41_R s41_T p := fun _ h => by cases h
def s41_C : List (Nat × List (Nat × Nat × Nat)) := []
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,5,9,11,13,14,15],[0,2,3,4,6,7,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 0 0 511 7 9 512 0x40201008040201 (ofL [0xfffffffffffffff,7]) (s41_t.mts.map (Nat.pow 2)) (s41_t.xts.map (Nat.pow 2)) (toC16 s41_t.cuts) [] := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := []
def s41_d_3 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s41_P 0 []) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 4 := lowSearch s41_B s41_l_3 (by decide +kernel)

def s42_T : Nat := 0x72fa72fa72fa72fa
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
def s42_Z : List SliceD := [(52428,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s42_Z_ok : ∀ p ∈ s42_Z, SliceProp true s42_R s42_T p := by
  intro p hp
  simp only [s42_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 2) s42_B s18_B s18_L (by decide +kernel)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,3,4,5,6,7,9,12,13,14],[0,2,8,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff (s42_t.mts.map (Nat.pow 2)) (s42_t.xts.map (Nat.pow 2)) (toC16 s42_t.cuts) [] := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_3 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_3 : LN true s42_T 3 s42_d_3 := levelStep_fast (nl := 0) (nx := []) (DH s42_P 1 [0]) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 4 := lowSearch s42_B s42_l_3 (by decide +kernel)

def s43_T : Nat := 0x1404140414041404
def s43_R : List Nat := [0,1,2,3]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
def s43_Z : List SliceD := [(21845,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s43_Z_ok : ∀ p ∈ s43_Z, SliceProp true s43_R s43_T p := by
  intro p hp
  simp only [s43_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact mkSlice (w := 0) s43_B s8_B s8_L (by decide +kernel)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[2,10,12],[0,1,3,4,5,6,7,8,9,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff (s43_t.mts.map (Nat.pow 2)) (s43_t.xts.map (Nat.pow 2)) (toC16 s43_t.cuts) [] := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_4 := DS WT SP 4 [16945]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_4 : LN true s43_T 4 s43_d_4 := levelStep_fast (nl := 0) (nx := []) (DH s43_P 1 [142]) s43_cfg (LevelN_nil true s43_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 5 := lowSearch s43_B s43_l_4 (by decide +kernel)

def stop_T : Nat := 0x17460444f7e6f4e4
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,4,12),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4,5],false),(0xffffffff00000000,9,[0,1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false),(0x3333333333333333,6,[0,2,3,4,5],false),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0xff00ff00ff00ff00,8,[0,1,2,4,5],false),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0xffff0000ffff0000,9,[0,1,2,3,5],false),(983055,4,[0,1,4],false),(0x5050505050505050,5,[1,3,4,5],false),(0xffff0000ffff,6,[0,1,2,3,5],false),(0x5555000055550000,5,[1,2,3,5],false),(0x3300330033003300,4,[0,2,4,5],false),(255,3,[0,1,2],false),(0x33003300330033,4,[0,2,4,5],false),(0x5050505000000000,4,[1,3,4],false),(0xcccc0000cccc,4,[0,2,3,5],true),(0x2200220022002200,3,[2,4,5],false),(0x3030303030303030,4,[0,3,4,5],false),(0x555500005555,4,[1,2,3,5],false),(0x3333000033330000,4,[0,2,3,5],false),(0xf0f0f0f000000000,5,[0,1,3,4],false),(0xffff000000000000,8,[0,1,2,3],false),(0xcc000000cc00,3,[0,2,5],true),(0x505000005050,3,[1,3,5],false),(0x5500550055005500,5,[1,2,4,5],false),(0x3030000030300000,3,[0,3,5],false),(0x22002200220022,3,[2,4,5],false),(0xf0f00000f0f00000,6,[0,1,3,5],false),(0xff00ff00,4,[0,1,2,4],false),(0xf0000000f00000,3,[0,1,5],false),(0xff000000ff0000,6,[0,1,2,5],false),(0x5050000050500000,4,[1,3,5],false),(0x550000005500,3,[1,2,5],false),(0xf0000000f0,3,[0,1,5],false),(0xff000000ff000000,6,[0,1,2,5],true),(0xf0f000000000000,4,[0,1,3],false),(0xf000000000000,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
  · exact mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
  · exact mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
  · exact mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
  · exact mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
  · exact mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
  · exact mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
  · exact mkSlice (w := 16) stop_B s37_B s37_L (by decide +kernel)
  · exact mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
  · exact mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
  · exact mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
  · exact mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
  · exact mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
  · exact mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
  · exact mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
  · exact mkSlice (w := 36) stop_B s8_B s8_L (by decide +kernel)
  · exact mkSlice (w := 2) stop_B s41_B s41_L (by decide +kernel)
  · exact mkSlice (w := 9) stop_B s18_B s18_L (by decide +kernel)
  · exact mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
  · exact mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
  · exact mkSlice (w := 16) stop_B s42_B s42_L (by decide +kernel)
  · exact mkSlice (w := 36) stop_B s43_B s43_L (by decide +kernel)
  · exact mkSlice (w := 48) stop_B s16_B s16_L (by decide +kernel)
  · exact mkSlice (w := 10) stop_B s28_B s28_L (by decide +kernel)
  · exact mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
  · exact mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
  · exact mkSlice (w := 20) stop_B s18_B s18_L (by decide +kernel)
  · exact mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
  · exact mkSlice (w := 20) stop_B s19_B s19_L (by decide +kernel)
  · exact mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
  · exact mkSlice (w := 20) stop_B s18_B s18_L (by decide +kernel)
  · exact mkSlice (w := 16) stop_B s35_B s35_L (by decide +kernel)
  · exact mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
  · exact mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
  · exact mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
  · exact mkSlice (w := 24) stop_B s32_B s32_L (by decide +kernel)
  · exact mkSlice (w := 48) stop_B s13_B s13_L (by decide +kernel)
  · exact mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(2,[]),(3,[]),(2,[(0,0,1)]),(4,[]),(5,[]),(6,[]),(7,[]),(7,[(0,0,1),(3,5,2)]),(5,[(0,0,1),(3,5,2)]),(8,[]),(1,[(3,1,4),(0,2,5)]),(7,[(3,0,2),(3,5,1)]),(1,[(3,1,4),(3,2,5)]),(7,[(3,0,1),(0,5,2)]),(9,[(3,0,2)]),(4,[(3,1,3)]),(1,[(3,1,4),(0,0,1),(3,6,2)]),(1,[(0,0,1),(3,5,2)]),(9,[]),(7,[(0,0,1),(3,5,3)]),(6,[(3,1,3)]),(0,[(3,0,3)]),(8,[(3,1,2)]),(1,[(3,1,4),(0,0,1),(3,6,3)]),(7,[(0,2,4),(0,0,1),(3,6,3)]),(1,[(0,0,1),(3,5,3)]),(7,[(0,0,1)]),(10,[]),(11,[]),(6,[(0,0,1),(3,5,3)]),(5,[(0,0,1),(3,5,3)]),(1,[(3,1,2),(0,0,1),(3,6,4)]),(0,[(3,0,2)]),(12,[]),(13,[]),(1,[(3,1,3),(0,0,1),(3,6,4)]),(1,[(0,0,1),(3,5,4)]),(1,[(0,2,3),(1,1,4)]),(14,[]),(7,[(0,2,4),(0,0,1)]),(11,[(0,1,3)]),(15,[]),(5,[(0,2,4),(0,0,1),(3,6,3)]),(1,[(0,0,1)]),(16,[]),(1,[(1,0,1),(0,0,1),(3,6,5)]),(17,[]),(3,[(0,1,4)]),(1,[(0,0,1),(1,0,1),(0,2,6)]),(1,[(0,0,1),(1,0,1)]),(18,[]),(7,[(0,0,1),(3,1,2)]),(5,[(3,1,2)]),(5,[(0,0,1)]),(5,[(3,0,1)]),(2,[(3,1,2)]),(7,[(3,1,3)]),(5,[(0,2,4),(3,0,1)]),(7,[(3,1,3),(0,2,4)]),(1,[(3,1,3),(0,0,1)]),(7,[(3,0,1)]),(19,[]),(20,[]),(2,[(3,1,3)]),(5,[(3,1,3)]),(1,[(3,1,4),(0,0,1)]),(7,[(0,2,4),(3,0,1)]),(20,[(0,1,3)]),(21,[(3,1,3)]),(5,[(3,1,3),(0,2,4)]),(5,[(0,0,1),(1,5,2)]),(7,[(0,2,3)]),(5,[(0,2,4)]),(5,[(0,0,1),(0,2,4)]),(7,[(1,0,1)]),(22,[(3,0,1),(1,0,1),(0,5,2)]),(1,[(1,0,1),(3,0,1),(3,6,4)]),(1,[(1,0,1),(3,0,1)]),(7,[(3,0,1),(1,0,1),(1,0,3)]),(22,[(3,0,1),(1,0,3),(1,0,1),(0,6,2)]),(1,[(3,1,4),(3,0,1),(1,0,3),(1,0,1)]),(23,[]),(1,[(3,0,1),(1,0,3),(1,0,1)]),(7,[(3,0,1),(3,0,3),(1,0,1)]),(1,[(3,1,4),(3,0,1),(3,0,3),(1,0,1)]),(1,[(3,0,1),(3,0,3),(1,0,1)]),(7,[(3,0,1),(1,0,1)]),(1,[(3,1,4),(1,0,1),(3,0,1)]),(7,[(1,0,1),(0,2,4)]),(7,[(1,0,1),(0,0,1)]),(7,[(1,0,1),(0,2,4),(0,0,1)]),(7,[(3,0,1),(1,0,1),(0,2,4)]),(7,[(1,0,1),(1,0,2),(1,0,3)]),(24,[]),(1,[(1,0,3),(0,1,2),(1,6,0)]),(1,[(3,1,4),(1,0,1),(1,0,2)]),(1,[(0,1,2),(1,5,0)]),(5,[(1,0,1)]),(7,[(1,0,1),(1,0,3)]),(7,[(1,0,3),(2,1,2)]),(1,[(3,1,4),(1,0,3),(1,0,1),(0,7,2)]),(1,[(3,1,4),(1,0,3),(1,0,1)]),(5,[(1,0,1),(3,1,3)]),(7,[(1,0,1),(1,0,3),(2,1,2)]),(5,[(1,0,1),(0,2,4),(3,1,3)]),(15,[(3,0,2)]),(1,[(1,0,1),(1,0,3),(0,2,5)]),(7,[(1,0,3),(1,0,1),(0,6,2)]),(5,[(1,0,1),(0,5,2)]),(1,[(1,0,3),(1,0,1)]),(5,[(1,0,1),(0,2,4)]),(7,[(1,0,1),(0,2,4),(1,0,3)]),(25,[]),(7,[(3,0,3),(1,0,1)]),(25,[(3,0,2)]),(6,[(1,0,1),(3,1,3)]),(1,[(3,1,4),(3,0,3),(1,0,1)]),(6,[(1,0,1)]),(25,[(0,1,3)]),(1,[(3,0,3),(1,0,1)]),(7,[(3,0,3),(1,0,1),(2,1,2)]),(1,[(3,1,4),(3,0,3),(1,0,1),(0,2,7)]),(1,[(3,0,3),(1,0,1),(0,2,6)]),(7,[(3,0,3),(1,0,1),(0,2,4)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,1,2),(3,6,4)]),(1,[(1,0,1),(0,1,2)]),(7,[(0,1,2),(1,0,1)]),(7,[(1,0,1),(2,1,2)]),(1,[(3,1,4),(1,0,1),(0,1,2)]),(7,[(1,0,1),(0,2,4),(2,1,2)]),(7,[(1,0,1),(1,1,2)]),(7,[(1,0,1),(1,1,2),(0,2,5)]),(1,[(1,0,1),(3,1,2)]),(1,[(3,1,4),(1,0,1),(3,1,2)]),(1,[(0,1,3),(3,5,4)]),(1,[(1,0,1),(0,1,3),(3,6,4)]),(1,[(3,1,4),(0,1,3),(1,0,1)]),(1,[(0,1,3),(1,0,1)]),(1,[(3,1,4),(1,0,1),(3,1,3),(1,7,0)]),(1,[(1,0,1),(3,1,3),(1,6,0)]),(1,[(3,1,3),(3,1,4),(1,0,1)]),(1,[(3,1,3),(1,0,1)]),(26,[]),(7,[(2,1,2),(1,0,1),(0,6,2)]),(27,[]),(1,[(1,0,1),(3,1,4)]),(1,[(3,1,4),(1,0,1),(0,2,6)]),(1,[(3,1,4),(1,0,1),(3,2,6)]),(7,[(1,0,1),(0,2,4),(2,1,6)]),(1,[(3,1,4),(1,0,1),(1,0,5)]),(22,[(1,0,1),(0,0,1),(3,5,4)]),(1,[(3,1,4),(1,0,1),(2,0,5),(0,2,6)]),(1,[(3,1,4),(1,0,1),(2,0,5)]),(7,[(1,0,2),(1,5,1)]),(1,[(3,1,4),(1,0,1),(0,2,5)]),(7,[(1,0,1),(3,5,2)]),(1,[(3,1,4),(1,0,1),(2,2,5)]),(7,[(1,0,1),(1,5,3)]),(1,[(3,1,4),(1,0,1),(0,3,5)]),(7,[(0,1,3)]),(1,[(3,1,4),(1,0,1),(2,3,5)]),(28,[(1,0,1)]),(1,[(1,0,1),(0,2,5),(3,1,4),(2,7,6)]),(7,[(1,0,1),(0,5,2)]),(5,[(3,1,3),(1,0,1),(2,6,2)]),(1,[(3,1,4),(1,0,1),(2,2,6)]),(1,[(3,1,4),(1,0,1),(0,3,6)]),(1,[(3,1,4),(1,0,1),(2,3,6)]),(1,[(3,1,4),(1,0,1),(0,2,3),(1,7,0)]),(1,[(3,1,4),(1,0,1),(0,2,3)]),(1,[(3,1,4),(1,0,1),(2,2,3)]),(1,[(1,0,1),(0,2,5),(1,1,6)]),(1,[(1,0,1),(0,2,5),(2,4,6)]),(1,[(1,0,1),(0,2,5)]),(29,[]),(30,[]),(5,[(1,0,1),(2,5,2)]),(1,[(1,0,1),(3,2,5)]),(1,[(1,0,1),(2,2,5)]),(1,[(3,1,2),(1,5,0)]),(1,[(1,0,1),(0,3,5)]),(1,[(1,0,1),(2,3,5)]),(7,[(1,0,1),(0,2,3),(1,6,0)]),(1,[(1,0,1),(0,2,3),(1,6,0)]),(1,[(1,0,1),(0,2,3),(1,6,1)]),(1,[(1,0,1),(0,2,3),(3,6,1)]),(7,[(1,0,1),(0,2,3)]),(31,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(1,0,1),(2,2,3)]),(7,[(2,0,1),(3,5,2)]),(7,[(2,0,1),(3,5,3)]),(1,[(3,1,4),(2,0,1),(3,6,3)]),(7,[(0,2,4),(2,0,1),(3,6,3)]),(1,[(2,0,1),(3,5,3)]),(7,[(2,0,1)]),(1,[(2,0,1)]),(1,[(2,0,1),(3,0,1)]),(5,[(0,1,2)]),(5,[(0,1,2),(3,5,3)]),(1,[(2,0,1),(0,1,3)]),(1,[(2,0,1),(3,1,3),(1,6,0)]),(1,[(2,0,1),(3,1,3)]),(1,[(3,1,4),(2,0,1)]),(7,[(0,2,4),(2,0,1)]),(5,[(3,0,1),(1,5,2)]),(5,[(3,1,3),(3,0,1),(1,6,2)]),(5,[(3,1,3),(0,2,4),(3,0,1),(1,7,2)]),(5,[(0,2,4),(3,0,1),(1,6,2)]),(5,[(3,0,1),(3,5,2)]),(7,[(3,0,1),(3,5,2)]),(22,[(3,0,1),(2,2,4)]),(7,[(1,0,3),(3,0,1),(3,6,2)]),(7,[(0,2,4),(1,0,3),(3,0,1),(3,7,2)]),(7,[(3,0,3),(3,0,1),(3,6,2)]),(7,[(3,0,3),(0,2,4),(3,0,1),(3,7,2)]),(5,[(0,2,4),(3,0,1),(3,6,2)]),(22,[(3,0,1),(2,3,4)]),(31,[(0,0,1)]),(5,[(3,0,1),(3,5,3)]),(1,[(3,0,1),(2,4,5)]),(1,[(1,0,3),(3,0,1),(2,4,6)]),(1,[(3,0,1),(3,0,3),(2,4,5)]),(5,[(0,2,4),(3,0,1),(3,6,3)]),(1,[(3,1,3),(3,0,1),(3,6,4)]),(22,[(3,0,1),(0,2,3),(1,5,1)]),(1,[(0,2,3),(3,0,1),(3,6,4)]),(7,[(1,0,3),(3,0,1)]),(1,[(1,0,3),(3,0,1)]),(7,[(3,1,2),(1,0,3)]),(1,[(3,1,4),(1,0,3),(3,0,1)]),(1,[(3,1,4),(3,0,1),(1,0,3),(3,0,5)]),(5,[(3,0,1),(3,1,3)]),(5,[(3,0,1),(0,2,4),(3,1,3)]),(7,[(0,2,4),(1,0,3),(3,0,1)]),(7,[(3,0,1),(3,0,3)]),(1,[(3,1,4),(3,0,1),(3,0,3)]),(1,[(3,0,1),(3,0,3)]),(7,[(3,1,2),(3,0,3)]),(7,[(3,0,3),(0,2,4),(3,0,1)]),(5,[(3,0,1),(1,1,2)]),(7,[(3,0,1),(1,1,2)]),(7,[(3,0,1),(2,1,2)]),(1,[(3,0,1),(3,1,2)]),(1,[(3,1,4),(3,0,1),(3,1,2)]),(7,[(3,1,3),(3,0,1)]),(1,[(3,1,3),(3,1,4),(3,0,1)]),(1,[(3,1,3),(3,0,1)]),(1,[(3,0,1),(3,1,4)]),(1,[(3,1,4),(3,0,1),(0,1,2)]),(1,[(3,0,1),(3,1,4),(1,5,6)]),(5,[(3,1,3),(3,0,1),(1,6,5)]),(32,[]),(1,[(3,1,4),(3,0,1),(3,0,5)]),(1,[(3,1,4),(3,0,1),(2,2,5)]),(1,[(3,1,4),(3,0,1),(0,3,5)]),(1,[(3,1,4),(3,0,1),(2,3,5)]),(1,[(3,1,4),(3,0,1),(0,2,3)]),(1,[(3,1,4),(3,0,1),(0,2,6)]),(1,[(3,1,4),(3,0,1),(2,2,3)]),(31,[(3,0,1)]),(1,[(3,0,1),(0,2,3)]),(1,[(3,0,1),(0,2,5)]),(1,[(3,0,1),(0,1,2)]),(7,[(0,2,4),(3,1,5)]),(1,[(3,0,1),(2,2,3)]),(7,[(0,0,2),(1,5,1)]),(1,[(3,1,4),(0,0,2),(1,6,1)]),(22,[(0,0,2),(1,4,1)]),(22,[(0,0,2),(3,4,1)]),(1,[(3,0,2)]),(7,[(0,0,2),(3,5,3)]),(1,[(3,1,4),(0,0,2),(3,6,3)]),(1,[(0,0,2),(3,5,3)]),(7,[(0,0,2)]),(22,[(3,1,2),(0,4,0)]),(1,[(0,0,2),(3,5,4)]),(1,[(0,0,2)]),(1,[(3,1,4),(3,0,2)]),(1,[(3,1,4),(0,0,2)]),(33,[]),(7,[(0,0,2),(0,2,3)]),(5,[(1,0,2)]),(5,[(1,0,2),(0,5,4)]),(1,[(1,0,2),(0,5,1)]),(7,[(1,0,2),(2,5,1)]),(7,[(1,0,2)]),(1,[(3,1,4),(1,0,2)]),(1,[(1,0,2)]),(7,[(1,0,2),(0,5,4)]),(7,[(2,0,2),(1,5,1)]),(1,[(3,1,4),(2,0,2),(1,6,1)]),(1,[(2,0,2),(1,5,1)]),(7,[(2,0,2),(3,5,1)]),(7,[(2,0,2),(3,5,3)]),(7,[(2,0,2)]),(1,[(2,0,2)]),(7,[(2,0,2),(3,5,4)]),(6,[(2,0,2)]),(34,[]),(1,[(3,1,4),(2,0,2)]),(7,[(2,0,2),(0,2,3)]),(7,[(3,0,2)]),(5,[(3,0,2)]),(7,[(0,0,3),(1,5,1)]),(1,[(3,1,4),(0,0,3),(1,6,1)]),(1,[(0,0,3),(1,5,1)]),(22,[(0,0,3),(3,4,1)]),(1,[(3,0,3)]),(7,[(0,0,3)]),(1,[(0,0,3)]),(1,[(3,1,4),(3,0,3)]),(1,[(3,1,4),(0,0,3)]),(7,[(1,0,3)]),(1,[(1,0,3)]),(7,[(1,0,3),(0,1,2),(1,6,0)]),(1,[(3,1,4),(1,0,3),(0,1,2),(1,7,0)]),(5,[(0,1,2),(1,5,0)]),(5,[(0,2,4),(0,1,2),(1,6,0)]),(7,[(1,0,3),(0,1,2)]),(5,[(0,2,4),(0,1,2),(3,6,3)]),(1,[(1,0,3),(0,1,2),(3,6,4)]),(1,[(1,0,3),(0,1,2)]),(1,[(3,1,4),(1,0,3),(0,1,2)]),(5,[(0,2,4),(0,1,2)]),(5,[(1,1,2),(2,5,0)]),(5,[(1,1,2)]),(5,[(1,1,2),(0,5,4)]),(5,[(2,1,2)]),(5,[(2,1,2),(3,5,3)]),(5,[(2,1,2),(3,5,4)]),(1,[(1,0,3),(3,1,2)]),(1,[(3,1,4),(1,0,3),(3,1,2)]),(5,[(0,2,4),(3,1,2)]),(1,[(3,1,4),(1,0,3),(3,0,5)]),(1,[(3,1,4),(1,0,3),(0,2,5)]),(5,[(3,1,3),(1,2,5)]),(5,[(0,2,4),(3,1,3),(1,2,6)]),(35,[(0,2,3),(2,1,2)]),(35,[(2,1,2)]),(35,[(2,1,2),(3,4,3)]),(5,[(3,1,3),(2,2,5)]),(1,[(3,1,4),(1,0,3),(2,2,5)]),(5,[(0,2,4),(3,1,3),(2,2,6)]),(1,[(1,0,3),(3,1,4)]),(7,[(0,2,4),(1,0,3),(2,1,5)]),(22,[(1,0,3),(0,1,2),(1,5,0)]),(7,[(0,2,4),(1,0,3),(0,1,5)]),(7,[(0,2,4),(1,0,3),(3,1,5)]),(7,[(0,2,4),(1,0,3)]),(7,[(3,0,3),(1,5,1)]),(1,[(3,1,4),(3,0,3),(1,6,1)]),(7,[(0,2,4),(3,0,3),(1,6,1)]),(1,[(3,0,3),(1,5,1)]),(22,[(3,0,3),(3,4,1)]),(36,[]),(7,[(3,0,3)]),(7,[(0,2,4),(3,0,3)]),(7,[(3,0,3),(3,1,2),(2,6,5)]),(7,[(3,0,3),(2,2,5)]),(36,[(3,0,2)]),(37,[]),(1,[]),(7,[(0,1,2),(1,5,0)]),(1,[(3,1,4),(0,1,2),(1,6,0)]),(7,[(0,1,2)]),(1,[(3,1,2)]),(1,[(0,1,2),(3,5,4)]),(1,[(0,1,2)]),(7,[(2,1,2)]),(1,[(3,1,4),(3,1,2)]),(1,[(3,1,4),(0,1,2)]),(7,[(1,1,2)]),(5,[(3,1,3),(1,1,2)]),(1,[(3,1,4),(1,1,2)]),(1,[(1,1,2)]),(7,[(1,1,2),(0,5,4)]),(7,[(2,1,2),(3,5,3)]),(1,[(2,1,2),(3,5,4)]),(1,[(2,1,2)]),(7,[(2,1,2),(3,5,4)]),(1,[(3,1,4),(2,1,2)]),(5,[(2,1,2),(3,1,3)]),(7,[(3,1,2),(1,5,0)]),(7,[(3,1,2)]),(7,[(0,1,3),(1,5,0)]),(1,[(3,1,4),(0,1,3),(1,6,0)]),(1,[(0,1,3),(1,5,0)]),(1,[(0,1,3)]),(7,[(2,1,3)]),(1,[(3,1,4),(0,1,3)]),(7,[(0,2,4),(2,1,3)]),(7,[(3,1,3),(1,5,0)]),(6,[(0,0,3)]),(22,[(3,1,3),(1,4,0)]),(1,[(3,1,3)]),(1,[(3,1,4),(3,1,3)]),(22,[(2,0,1),(3,4,3)]),(1,[(3,1,4),(0,0,5)]),(1,[(3,1,4),(1,0,5)]),(7,[(1,0,1),(3,2,5)]),(22,[(1,0,1),(0,4,2)]),(1,[(3,1,4),(3,0,5)]),(7,[(1,0,1),(0,4,5)]),(22,[(1,0,1),(2,4,2)]),(22,[(0,0,1),(3,4,2)]),(22,[(0,0,1),(3,4,3)]),(1,[(3,1,4),(2,0,5)]),(1,[(3,1,4),(2,2,5)]),(1,[(3,1,4),(1,2,5)]),(7,[(0,2,4),(2,1,2),(1,1,5)]),(7,[(1,1,3)]),(1,[(3,1,4),(0,3,5)]),(7,[(0,2,4),(1,1,3)]),(22,[(0,1,3),(1,4,0)]),(1,[(3,1,4),(2,3,5)]),(1,[(3,1,4)]),(1,[(3,1,4),(0,2,3),(1,6,0)]),(1,[(3,1,4),(0,2,3),(1,6,1)]),(5,[(3,1,3),(1,1,2),(2,6,0)]),(5,[(3,1,3),(0,2,4),(1,1,2),(2,7,0)]),(5,[(2,2,4),(3,1,3),(1,1,2),(2,7,0)]),(5,[(3,1,3),(0,2,4),(1,1,2)]),(5,[(2,1,2),(3,1,3),(0,2,4)]),(1,[(3,1,4),(0,2,3),(3,6,1)]),(1,[(3,1,4),(0,2,3)]),(1,[(3,1,4),(3,2,3)]),(7,[(0,2,4),(1,1,5)]),(7,[(0,2,4),(2,1,5)]),(5,[(3,1,3),(0,2,4),(1,1,6)]),(5,[(3,1,3),(0,2,4),(2,1,6)]),(1,[(3,1,4),(2,2,3)]),(7,[(0,2,3),(1,5,0)]),(5,[(0,2,4),(1,0,2)]),(1,[(0,2,3),(1,5,0)]),(22,[(0,2,3),(1,4,0)]),(2,[(1,1,2)]),(5,[(0,2,4),(1,1,2),(2,6,0)]),(5,[(2,2,4),(1,1,2),(2,6,0)]),(7,[(0,2,3),(1,5,1)]),(5,[(0,2,4),(1,1,2)]),(1,[(0,2,3),(1,5,1)]),(22,[(0,2,3),(3,4,1)]),(5,[(2,1,2),(0,2,4)]),(1,[(0,2,3)]),(7,[(3,2,3),(1,5,1)]),(7,[(3,2,3)]),(1,[(3,2,3)]),(7,[(3,2,3),(3,5,4)]),(22,[(1,0,2),(2,4,1)]),(5,[(0,2,4),(1,0,5)]),(7,[(0,2,4),(1,0,5)]),(7,[(0,2,4)]),(5,[(0,2,4),(1,1,5)]),(22,[(2,1,2)]),(5,[(0,2,4),(2,1,5)]),(1,[(2,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,5,6,7,10,12,13,14,15,17,18,21,22,23,24,25,26,28,29,30,31,34,38,42,49,50,54,56,57,58,60],[0,1,3,4,8,9,11,16,19,20,27,32,33,35,36,37,39,40,41,43,44,45,46,47,48,51,52,53,55,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM := stop_t.mts.map (Nat.pow 2)
def stop_QM := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 460 460 0x1ffffffff 31 33 0x200000000 (ofL [0x200000001,0x8000000040,0x200000001000,0x8000000040000,0x200000001000000,0x40000000,0x1000000008,0x40000000200,0x1000000008000,0x40000000200000,0x8000000,0x200000001,0x8000000040,0x200000001000,0x8000000040000,0x200000001000000,0x40000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 [] := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[11,16,20,48,3,5,43,24,0,23,46,36,2,35,17,95],[40,22,7,29,255,83,30,114,107,65,6,358,64,145,49,63],[52,364,8,12,147,66,1,70,26,116,164,42,15,71,74,77],[69,99,272,34,302,59,89,357,178,120,68,54,285,56,90,76],[115,190,14,271,9,41,148,201,62,104,222,283,329,112,119,118],[121,58,235,117,331,202,445,137,310,332,103,314,251,82,44,86],[13,286,397,223,126,73,412,162,166,214,230,320,311,368,78,4],[328,133,269,291,378,419,455,365,101,106,330,333,411,238,306,129],[53,51,100,359,478,339,430,28,395,375,387,464,479,236,152,111],[402,465,469,475,177,125,281,373,198,435,454,289,471,232,241,79],[347,199,470,472,473,477,481,483,290,316,462,340,466,468,149,220],[267,322,344,61,353,366,377,299,305,463,482,484,485,488,489,491],[226,507,33,60,273,369,45,460,467,476,490,493,497,498,508,31],[37,47,113,239,318,231,105,132,474,480,492,494,496,500,502,503],[505,510,515,518,155,156,176,253,334,325,38,67,240,244,360,372],[371,298,317,382,461,486,487,495,499,501,506,346,511,513,516,517],[18,21,142,88,537,593,600,233,404,10,352]]
def stop_d_3 := DS WT SP 4 [0xa0f8c6f3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (DH stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 := DS WT SP 29 [0xb2883f605a0f2c6f30a0f816f1f0a0f83d6f1043b73f6dc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (DH stop_P 3 [0xc8f9bc8f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 5 = stop_d_4.length := rfl
def stop_d_5_0 := DS WT SP 109 [0x960428973f605423b73f6048b898c0542945f8c0548b93b8c0428993f6042896c605a1f29602891ba600b289a6050b23ba60489bb1607435da4fdc0743b35ddc,0x48b89ad1054e6f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 5) (nx := stop_x_4) (DH stop_P 14 [0xc8f1edb2b2b111e2b10d150df11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := DS WT SP 110 [0x8bb1a60836bbb11b00b836bbb1074f01df23104281617f0407f281604a3f28960421651fdc04281651f0441f216dc0441f2816040d289604952f16dc05f6f296,0xb83bb1608bb11ba600b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 5) (nx := stop_x_4) (DH stop_P 6 [0x33113e3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := DS WT SP 106 [0xb50f23111df10a0f47f231605a0f216f1f05a0f23d6f10a0f831605011df31600b28bc36048b37f2c10427f28160461f216dc0461f281600b222fa6050b40fa6,0xb2857f3600b47f231600b50f4c31600]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 5) (nx := stop_x_4) (DH stop_P 53 [0xdb4b07f751dff6f9bf9be7fdb07ff6f551df4b4b9bf4bdb4b9b4b111e710eab0e4b3b0e4ca1e34b4b30e4b34c334b4b0e34c4c134c]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := DS WT SP 80 [0x70b28383f042877f160428183f604281f16dc042881f160421fd6dc04281fd60483211df1048b8d2f31048b55f310567f4c3100b28b3f36]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 5) (nx := stop_x_4) (DH stop_P 18 [0x5f05f8a1df7a1df1e4b775d0e4b3b1e4b6c6c2b2b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LN true stop_T 5 stop_d_5 := (LA (LA stop_l_5_0 stop_l_5_1) (LA stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 60 = stop_d_5.length := rfl
def stop_d_6_0 := DS WT SP 123 [0x728931ba05291ba6070b2893a0570b23b3a050b29a60428936b105423b36b1074893bb105429bb160742835d0574235da4f07428935d057423b35d0283172f6,0x42891a605423b1a6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 78 [0xc65f042f65f5b2b10e5bbbbb05f20150dfabe7f2282b2b22f05f2b2b22f22f0e3e7f2b2b0e10e2b91ebb14d111cf6ff6f1a663c3c9bfabbc8fabb771e171dcdc,0x65f05ff6f10d4de7f4111]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := DS WT SP 119 [0x6052911b64b0428911b6050b231b1f00b28916050b293b16050b298c600b289316050b23b31604ed2916054291c3f050bcb29604289a6054293ba6054231ab1f,0x5298c1b60289311b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 112 [0xf1e3f4e4b660df3e7f131b9f334b4b1e312e31190e105f660df12be7f1d3f110e3110d131e144aa3e31133112e34b4b14d4d3c3c115d5c3cc50df4d91cab0ebb,0x4b4b1e31190e13365f13e3fab00e12e02eab4c01bbbb1ee3f22f22fe3f2edb05]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := DS WT SP 119 [0xc6042890c160428931e0f04289164b054296d604d0f29160580f2916057a1f29304bd2916054299d6042899b1604289313d0529311bb1f028911b605293b11b6,0x7428936c054296]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 86 [0xea2b2bbb2b2b11e5c3ea1e1411313112b2b12b17f2b14113131e2b222b2b1e0b1e017f4b2e2b5e1a13ea1133ea1c9f1142f42f65f1e3fe3f3e4bb70df1a70df,0xd8fbc0ed80dfd8f2b81faa2b2b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := DS WT SP 123 [0x73f6042898c6054293b8c6054298cf0f0548b298c0428916b0f04289c1f160465f2931604893fb160450f29316048b89316054245f3160548b3b31604289162b,0x5427b9cd6054293bcd605429]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 74 [0xe9bb444d4d3c15d116f15ddbdbd50df0e14d75f91c3e194c4c13edb16fdb1e176f175f1e4c380df127f880df790df5c5d5c5c0ec9f5d15c3b3b711290df1d8f,0x1d9fa90df86f990df96fdbababaa86f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := DS WT SP 118 [0xf04289ad160542997f60489fb1605493bfb1604e2f29160542975f60450f291605d3f2916048b89160542945f160548b93b160548b29ad10542987f604289cd6,0x42893b16054293b160]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 104 [0xa111e91e13e1c111e9c81f81fe8f81f0e13e1c1edb115c4b85f0e4bdb4b0ec9f5d1116f15d5cb9f76f4d9c290df175f85f34b4b40e199dbdb1196f15d11d50df,0x4d1c9f5a0dfb9f85f2c1e4b3342e4b0e30ea4d0e4b5d5ddbdb5d5d115d5da1e1a13e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := DS WT SP 120 [0x89e3f1604d1f291604287b91605421651f05441f2160540d296054c7f2916042891631f0542952f160428921f16042891670f0465f291605b7f291604a7f2916,0x428916e7f04289d7f16042]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 76 [0xb2e4bb6f15f194ff7fb6f1e9c441c1c33e9f15f1e35b5b7c7c1e3ba0df94f16e34b4b1c312e1cd8fa6fab9f5cdb2e15c4e4b111e81f17f81f15b2e4b1e1a11ea,0x37f27f4d8a0df1790dfd90dfdb1e15]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := DS WT SP 125 [0x7423151fdc074283151f07441f231dc07441f28310742891dd05485f291074fc28910740d2893074952f31dc057431f7f05743b31f7f0428931b1f042801f916,0x428931311df074289393f042893195f0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 47 [0x127fbc1f7f1b1bb6f1b1b5e9fabfbc56515f0e4b33aa44550594f1b5a6faa22afc21da0df18f08f1c6f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := DS WT SP 120 [0x50b236bbb104b5f21a60430f81a604b5f236b10430f836b1050b2308f10742836cab02882f316074283117f07407f28310742891a5f074f2f2891074a3f2893,0x50b2bb1a604836bbb105236bbb11b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 76 [0xdb3c3c4d3c3c128fbbf28f1bbf3e13c5d13c4bdbdb112d0df2d0df13c13c5d13c4b10e3c11dbdb3c3c112b0e01e2bbbbb0e0771e1710d0b18f0508f04b505c6f,0x38f331db]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := DS WT SP 119 [0xb11b05236b11b4b00b2836b104ed236b102836b11ba00b2836b1a042810f1a60483bb16070b83bb1050b23bb16048bb1a60783bb11ba052bb11ba6070b83bb1a,0x4511df236b105411df236b102836]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 76 [0xb1e10d0e128f10d1bbf10d4e748f2cf6f2c2c3b5cbd0dfbd0df6048f8d0df00bd0df4e048f1dbdbf8f38fdbdb2c2cf6f2e2cf8f28fad0df1f8f38fbbf8d0df1,0x1e5c1e15b5b2e10b10d10b1e58fdbdb58f4b10d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := DS WT SP 118 [0x2b04bd21a602811ba6028311ba605211ba64b042811ba600b281a6050b2a611f00b2831a6050b21a64b050b2cca604ed21a604d1f236b1054fc26b104bd236b1,0x4281a6b0f04281a6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 111 [0x8f1105f25f1e4b10d0d334b4b1e3110ebb09fae0df1e34bf9f4b0e30ebb0e105f48f10d313311331315b14e313bbbb113e30d0d115b5b114e0df0b0bab11aa11,0xcf0df1e1aa5d13c4b1edb25f25ff8f4b4b65f4b10d0d65f710d2e25f22f22f25f1edb13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := DS WT SP 112 [0x4287b1a605461f2160542d2fa605421711df6048fb1a604e2f21a605421611df60450f21a605d3f21a6048b81a6054218fa604222f1a605440f1a6054f3f1a6,0x4d1f21a6054204fa6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 139 [0x5c5c4c112e4c0e1441e15c110e1c3e10e5b110e1c1edb110e5c115d5d4b0e5d4b10e5d3e13e1c4b4b3309f34c4c3aa4b4b34c4b4b33f9f33aa4c134c5e10e34c,0x1e15b115b5b4b5e12e5b4b3c0afcbf0af9c9c5babbbb2c2c3e35b5b1d1eab1c331c1c0e4b5b3e4c445d0e4b0d4b4b5d4b2e5d1e1aa4c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 := DS WT SP 120 [0x60f04283160f04282c3160f04282c160542cfb160548b2c1604282c316074f2f281a07427f2831074fc281a07461f231dc07461f2831042801f1a6042828f1a6,0x4237f2c160f0542c40f160f0548b2c1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 78 [0xf7a3b0ea3b3b0e4c2ea7e119f7aa0e710ea113b3b1e11e0b0d0b0d0d3b3b1e13b0e10ddc4c4c5e11e710ea0e10d0d0b551b1af0b5cbf1b0af601df3c1af501df,0x3b3b0e4ca7719]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 := DS WT SP 112 [0x1f31604d5f3fb1605471ffb160ed2311b6052311bc3f00bed2316050b231c3f05d3f312d604283c5f10283192f6042814f18d042818d60428314f104282c160f,0x428338f1042891f1604289]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 115 [0xd2b2b110e2b0e12b2bbbbb2e76e19c4b0e11e3b13b0e10d0d3e13b3b1e13b10d0b0e3b0e13b10d0d113b3b113b0e13b10d0d0e3b11dcdc0b1e13b3b5e4b0d0d,0x77dcdc11771e171dcdc1e4c2c0b114c4c4e170d0b1e12b2bbbbb1e3113e30d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 := DS WT SP 113 [0x10503f811df2310503f231605703f314b00bbd2316050b239d600b2839b160570b3162f00b28313d050b233d12f070b28bc3050b2bc36050b2bc33d04281a2f6,0xb283164b00bd0f23160703f911df23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 140 [0xab9b29f9b8e3210db2e0341df4b0110d2b0e01e2bbbbb00141df141df2062e029f9b1e02b2bf31df29f2b2b6b6b11332b2b9b9b2b0e02b2e01e2b771e1710d0b,0x1e2b1170e10e2b4b2b2b662b2b662e2b2e60e2b0e4b2be1fe1f2b4b5e32b2b112e2b2e10e2b4b5e2b111eab117114eab33111e3116b6b111e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 := DS WT SP 115 [0xb28316b0f00b283c1f1600b283e3f1600b83fb16050b248f3600be2f2316050b2375f600b50f231605a0f231600b8b831600b222f316050b40f316050bf3f316,0x4289c31600b283195f070b28b3f300]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 177 [0xb9b4b1107f07f2af07f107f07fdbdb0b0e107f0e4bdb4b9b4b111e34b4b74c4c309f2e30e4b34c4c0e34b4b3374c4c3f9f2e34c4c134c4c0e31133dbf314e34c,0x2e4b0cf4bdbdb9b4b11334b4b7e31134b1eab117113eab4c33116e34cdbfbf15af1170e4b8f1df4b9b4bdb4afdbdb2afdb11a4f3af651dfab5edb4bebf4b0e1a,0x14b0db2e095f4b10d95f95f6062e039fd51df00641dff41df139fc51df251dfdb68fdb1e0cf22f4b7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 := DS WT SP 114 [0xf2311b60523178f60bd2311b6057311b62f052358f11b0523b11df11b052311ba11df068f2311b602831ec1b60283124f1b0289c311b60542358f104283124f,0x540f311b605f3f311b6058b311b64b0d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 93 [0xb3e15b4b2e1771dd0b5b5b2077bbbbecec7ecec7ec0e71e32b0e70e4c2e0b961df0b2e1771dd0bdd774b4b0b0b10d32f73b3b0e1c77c7c1eec771e4b0b0bdcdc,0x770e377130b2e11e30b2e15b5b0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 := DS WT SP 116 [0x1f67f231057a1f4c3105a1f231604bd3fb16057423e11df10542d11df3160428bc316083fb11b60e2f2311b6050f2311b608b8311b605231c11df60222f311b6,0x744d31f4fdc04284d31607a1ff11df23105a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 137 [0xe2b111e2b716b0e12b2b17f2b10e2b4b0b17ab5da77a0b11814129f3c71e4b0e79b0b4e1771dd0b2e17dd0b10b2e10b1e7dd0b11773e1dd4b1eec770e30e730b,0x1051173c0e2b02b0e01e2b0b0b3e02e2b0e4b2b2bdf1df2b4b2b2b0b0b2b2e4b3e2bdf1dfab2b00102b2bfbfb00321e01]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 := DS WT SP 114 [0xf042316021df048b222f310440f55f31604840f31604255f3160548b40f31048b838c1028a8f31604898f316042836c160428334f1042836c34f1074836c188f,0x2831b8f604121df2316048b83111]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 157 [0x3b4d0b1e13b3b6af3b3b13b3b13b2e11edb77113b3b1e5d111e5d16f5d10b1771e1710d0b8c2e13b10d0b113b17d8fdc0b0e4b1e0b551df1e4b6cdc0b2c4b105,0xb0e10b1e17710b6af0e0b3b9b0b10b1e4b0e0c4b1e3b2e4b0e76af77aa74e4b3b3b1e4b3b3b6af3b0b3b3b4d0b8c4e4b1e3b114d0b3b3b1e4b3b3b6af3b0b3b,0x771e171dcdc0b4e4b0b0b791df]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 := DS WT SP 118 [0xfb1e8f04d8f83fb1042221df31601c450f231600b450f231605f6f2316048b83e3f1048b831c8f048b83ad10548b2d2f31048b831e1f054fc21cd6054e6f2316,0x483f8f160444f83fb1604e5f83fb160483]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 138 [0xe3b6edb0ecc3b1e4b73b002dfcc0e3bd91df0e4b0e5d75d5d75d5d3b3b0e5d707f5d85f71cf1cf0e72c1c0e4b71e4b74b4b73b3b551df0e4b6bab5ba14ad9f4b,0x4b3b3bdd0b0e3b13b5d5d0c1e4b0b0b0c0b002df3b0b0b3b1e5d0e3b4edb3b3b1e37730bcc71771c0b33111e3716b1e10e3e8f2e34b0b10e5d3b5d5d73b8c5d1,35886]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 := DS WT SP 116 [0x32f31604283106f04283521df1042857f316042816dd054281f1604fc281605421fd604fc2831604f5f2316040d283160428d2f316042421df316054321df316,0x428154f6042832f160428]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 133 [0x15f9d3b1e0b202df2cf5b6a1df6a1df33a5b1d90f773b3b33772e30b13bcc3b3c15f794f113bcc772c1cf2d773b3b3e37730b0e3b0e33b3b333b1e373b3babab,0x3b3b1e13b10d0b3b3b1e11e0b110ddc10d0d3b3b1e11e0b0d0b0e3b11dcdc0b1e13b68f2cdb0e7aa1df0b0b0e3c7af0b3c3cf7af1e32e1c30e79a1df2cf]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 := DS WT SP 120 [0x5f04f2f281604f2f2831604a3f283160428393f16049f283160428b3f31604201f31664f039f28316042829f16042816f16042816f316042831619f0283109f6,0x74283153f042859f316042816a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 71 [0xb0b0e3c8af0b3c0e70b1df4cf08f1e0b13b3c08f7c6f1727f1e71edb0b0b3c0b139f3c2d771e1710d0bcccc3c2e15d10d0dcccc4e4bccdcdc3b3b1e13b10d0b,0x10e71b1df]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 := DS WT SP 120 [0x1df042831721df042831621df042869f154f0428369f1042832f106f042832f3106f0485f28310742381f1dc07428381f1074231fddc0742831fd07423153fdc,0x74283183f0742831921df01c479f283107423182]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 71 [0x3c3c1e65510b11dcdc5c0b1e4b0b0bdcdc0e3b0e10d0d110e3b11dcdc0b1e13b3b1e11e0b0d0b0d0d0b0b3b3bdcdc1e4b3cf01b7af0202df9b1df2cf8b1df1b1,0x4cf702df51b1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 := DS WT SP 21 [0x42831b21df04a21df283107428377f1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 60) (nx := stop_x_5) (DH stop_P 16 [0x774b4bdcdc0b0b3b3bdcdc1e4b8af0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10)))) ++ (((stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13)) ++ (stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16))) ++ ((stop_d_6_17 ++ (stop_d_6_18 ++ stop_d_6_19)) ++ (stop_d_6_20 ++ (stop_d_6_21 ++ stop_d_6_22)))))
theorem stop_l_6 : LN true stop_T 6 stop_d_6 := (LA (LA (LA (LA stop_l_6_0 stop_l_6_1) (LA stop_l_6_2 (LA stop_l_6_3 stop_l_6_4))) (LA (LA stop_l_6_5 (LA stop_l_6_6 stop_l_6_7)) (LA stop_l_6_8 (LA stop_l_6_9 stop_l_6_10)))) (LA (LA (LA stop_l_6_11 (LA stop_l_6_12 stop_l_6_13)) (LA stop_l_6_14 (LA stop_l_6_15 stop_l_6_16))) (LA (LA stop_l_6_17 (LA stop_l_6_18 stop_l_6_19)) (LA stop_l_6_20 (LA stop_l_6_21 stop_l_6_22)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 355 = stop_d_6.length := rfl
def stop_d_7_0 := DS WT SP 126 [0x742831ac2b05742389f10742893ac0574293b3ac0574235d05742935d04283113f05427b3113f05423113f2b05423113f4b07283172f0523172f605423105f6,0x574293bb10574c21df231042831ac6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 370 [0xe0ce21de01e200910df910df77c8f75e49e9445e6b1e41e96b10e910df771176cf6cf40e911e6b5cf3b0e1443e11e3b13b13b3e40e13b3b190f90f1d70f52f8c,0xdf0e59f0b020df49f4449f41e8d0e2b78f78f49f0e2b1149f449f0e8d88b90f90f8b2244141e2441e78f49f020df020df49f442e288b90f90f8b8e0c8f2edc5,0x229bf445e82212e0b78f78f20b32f32f0b4e60b01fe211e0b0d0e212e0ba0f8c0bdcdc0b0e212249f49f210b78f78f49f0e23e5b47e2020df49fbb8bbb8b3b72,0x663c3c12e3c05ff6f3c3c2230dfabb9bfbb6bba2b5b2b5b2bbbbb5b69f69f6605f62bb2a22b25b00fe41e69fabbbba2e322e7f1e869ff6f1e69f1ea5b2b2b5ba,0xb6e2118582e5b54545e20e5b25cf5cf110e3c1c8f710e2d2e13b3bcccc1fd3c0e15d1dcdcfd1fd0b88f0adad221e4140bcbc08b7c7c8b7bfbfb7b9e20e425858,0x17f2565f4851b88aa840df5b0bcbc08b7c7c8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := DS WT SP 129 [0x1054cb2916057429100f05742902f10570bcb2930742893a0574293b3a05429a605745b29a07428931a057423b31a054291a60572931ba0570b293a0542936b1,0x74ed29310574cb3b3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 361 [0x2284e5b882e5b1e2b450df16f2b2b450df450df050df050df0e376f75f050df2e2b2282e2b222e833f27f0b4da0b0b2b2b0ba11d8f111e91d1e940e90e4144aa,0x2227f30f17f214de8f1dd9f24876f4d8f4d521b1b84bd85f1ebd2e313d9f393986f0e375f1e3939bd4d4d1e3465f114991d993390ebb750df96f86f550df0e5b,0xdf0e3c1e622e3c2e24da1ca6fa4855ebd94fbd5b2b2b5b1ebd5b2b2b5ba5caa6f9e49441ca1ca5b2b2b5b1c5c5c1ea94b50df41ea22441ea44241485f296f16f,0x3e1334b4b11a1bb13221b0ea22a2aa1e81b1b88aa8221b1be9fa0e43e244885e322338800e50dfe50df3322060df33220315fe50df2e30e22b11884d4d94fd50,0x220b0d0d0b0e300e6051b1b5b6f4b0e3114e32210e5004d200552533a2e255882e160dfb6f160df2e31e14e313315f3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := DS WT SP 129 [0x11b057293b311b052911b60529311b605729311b4b074289311b0542911b6070b289310570b23170f0570b23b310570b293b31050b2916050b29316054291cc6,0x54299b1605429313d072893]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 460 [0x4c2ee0f4b4b114c0e9bbbb1e908f9133f1fc6f331ef1f2e31abf7fab22f22f32eab111e3990e375f4e3991ebb9311330e11e311312e30e1a141152f52f13311a,0xe0f7fd60df00e20e1808002e2008060df02276f2c60df0eabbb218f218376f832ee0f2ef1fabff1f3ee0f1ef1f2e31118f0e91e0f2e915f9975f99f1f22f22f,0x1e21f4e60abf79fc6f79f4b21f21f1e61121f2e616f216f2211e3001e32e03321e04cbbbb07bfbfb0e00e201ee60dfc60df2e0222e0bbf4c00ebb00e60dffbfb,0x3991ebb932038f800e1830adad028f21fad032f0eded2e41f28f13181f1e30ee0f3915becec4d4d30eec1133aa4981f81f334c9bb933ececa3e21f664b0d0d4b,0x81e41f09f2e41f311f9f5e986f99ec42f42f3ec112e3e0fe0f941f42f42f4b4b114c0e9bbbb1e948f913ecec341ff8f742f37711741f42f42f338f112e386fce,0x4280df1c3f70dfcbf055002b2b05115111e30e41440ea19aa44660b0d0d0b4e6009fa5ff8fa5f4b1e62296f296f2213d0ad0eded21f21fc70df020afbb2f9f21,0x380df1af11380df4d4d1e34a7e341c3280df]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := DS WT SP 128 [0x36d05490f29105742999f10542916eb074d0f293105490f293105780f29310574299f3105745b93b1074bd293105745b3b310545b291605742939d07428939b1,0x74289314b05429164b057429]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 357 [0x1b529f1ea663e2a2a221551ea2005525aa557e21bd0edb29fdb2eab1144ab0ea119190e1a1119f3e1447ea22aa3a1b0ea19f1ea1e1881b1b881181afcbf30f11,0x2e41442e60b0b1c30b7b2b2b001b1b02af4b2e32e22bdbf2b20e4144220bcbc08b7c7c8b7bfbfb7b58850e48e22e42242ea680df331e20ea0e23eaba00e6051b,0xb2b1e1411313ebfdb4bdbd4d332af34e0fe0f30e1333e4b4220b1c30b02b2b0665051b1b5ebf4b0e4663e20e41442273b3b772b2b70ea8b4e64a4a491ea445e2,0x80df4af10eab38fab443ea880df4d4dabab33a4490ea1e1a33af33ea5c5caa5a3af1ea1e285885aa224e6abab33a00fe61e31eaee22e10e42211aa3e24488112,0x1b54af1b50e15c5c8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := DS WT SP 133 [0x670f054293167c05423b316054293b316054293fb160548b29316054293cd60542938c6074289312b05429162b05742936c07428930c1054290c160542931e0f,0x54298c1604289316054231]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 393 [0xbfa3e2ba8d2e2b87b880e2b8d8d0ad5af8f1df30fedb80df5af2eab4d4d40eab117e341eab1c3a80df8f1df0c1fa07b2b2b005ca04a4a1e344aa440ea8b9aa44,0xb9a2c2ca3a2e3a3a39948b441d433aa99a1c3ea99ad039f2032f2268f0ef80df39f381f3e3442ea33a3a0e311a96e3fbf33ea0e7cf68f2b31f1e0b2b2b7ba00f,0xb1c14d4d37faa1aa1494a6f9280df2cfeb3baa1aa3b4aa41cbd002df39c1cfa116af1df1dfa114a15c1b9fb9f1c2c2ca1ca1ca1ca1ca111c1e9a944e1ca991eb,0xf0bdc130f30f2c2c3b3b110e30ea4e73b3b1e33b17c7c3b690df0ea15c202dfbd9c33b499437fae71e3b11a11493b977f7f334141d9f37f3bdf1df3b93b9d3f3,0xe393948f0e308f1e393931da911991d1d3e9a0e9bdbd72d2d73b113b3bcccc3b39fe3fe3f5af4afdbdb1af3cfdbdb7af11f8fc6f3c3c94f3c85f13c12cf1cfa0,0x4b4b34c34c2e3114c1e97c0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := DS WT SP 125 [0x291631f0542921f16054291670f05429167c05426f2916054293b1605429ad160542916e1f05429fb160542916f0f0548b2916054291642f05429cd6054298c6,0x54291620f05427b916054]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 578 [0x2dfbe9902df991ca1ca1ca1ca1c11a99bb998cf95e35f802df35f4b339c1e35f1e3a4b3702df34c34c2e34c34c43aa991ca1ca1c33a1c8afa4cf1ca8cf0ea2e9,0xe02df0e4b0e1a11b9f1c114cf11c4b4b4c4ca4ca112ead90df4d4dabab334b4ba90eaaafaa991a3d02df3a0e13e9afdbdbc02dfdb1ab1b02df1e9af1eaba11a0,0x4ea118af1a512dfdb1bdbd4d0eab330e19911e90dfa1990e1412df10ea11bd0edb312dfdb11e0f311212df81f0edb112dfdb10ea11012df1f02df5e15cdbdb4b,0xb4b4b11a90ea0a0dfaa991a3812df31eaf90dff90df712dff90df4b4b612df1ef90df4b3381faa10e44f4b4b4c4c1c1c31311a1a1c1c111c1c1e1adbdbababa1,0xf1a02df702df3a0df9cf0eab4d4d81f0eab1181fabaa81f81fab5b5b31312eabe02dfc2fab1c1c1eec0eab1e4b4c4c5b5ba330e4b61fa1e4c0ea1a0df4d4daba,0x1bd0edbc12dfdb2e31e130ea0e1a1119f11a15ea0e37f4db12df9c9ca11a1e37f81f3381faa11f9f18f33a6fd9f4131612dff02dfd2f4d44f9a12df9fcfc280d,0x314eab38a0dff12df14e31ea8a0df4d4d1e3a37f0e33af32ea690dfdb0e19c9c7a0df7a0df1a3e15c4e4be12dfdb1bdbd4d11d12df81f1e0fe0f31e137f5e4b1,0x1f1422df81f315b5b4b81f81fa322dfaa2f9cb02df9c0eaa0df222df381f3e35b5b3eaaa0df4d4d33a122df110e3fbf32ea9a0df022df2e34d381f0e31181f6e,0x11311e9c1e15b2e4b822dfdb1bdbd4d11e0f119c9caa5e4b1ca0df722df1331ca0df4d4d81f1133e9c622df9c9c522df81fa81f81fe0fecec398]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := DS WT SP 132 [0x921f310742893170f05743170f7c07465f2931057b7f2931074a7f2931054231b1f0742893b31057426f3b310542931b1f054293b31b1f0574292c3b10428916,0x5740d2930742893131f05742952f3107428]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 311 [0xe3f022dff12dfdbdbb12dfb22dfdbdba22df09f28fe3fabfe3f5edb194ffd85f9cfe3fe3f4b712df4b4b112df4b4b922dfdbdb4b2e30f4bc02df4b4b802df4b1,0xa3e2fa0dfd22df0550ababa0511510eab0afabae8f0ea14ea19aabb1fa0dfaa1a1abba12dfea0dfaaa12dfaabb141e3fdb722dfdbe3fe3fc22df0ebd222dfe3f,0x1f20e5b221220ea0b33a00e6001b1b0c12df1ea3e2a2a2210ffe0bbf001e5e8faa101fe8bbb2e8b1230df52d22df30f2b12df0e2551ea200afcf22dfae22df1e,0xa0e2a1e2f22dfa260e20b2c2c0b095f95f00e601efce12dffc202dffc4b663e20e5c2212e60b0b2c2c0b0e31f001b1b0d12df4b9c9c4b31f31f1e131f31fdbf3,0x331f1e3ab0df132df20e31e0b7b0e37b5441e353422df9b0df5e341e221f0222dfeded68f032df0eabb1baa5122dfa4a021f32f022df25f12df115caa1e6aa3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := DS WT SP 131 [0x3107428931e7f074289d7f3107428931b0f0742893c1f1074d1f293105742e21df3105742d21df31074287b931057423151f057441f2310574291dd0574fc291,0x72882f3105282f3160542a9f3160742801f9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 315 [0xb1bfbfb1b632df532dfa1b51b5a5522dfa4e35b5bcb0df432df1e0b0e37b553344332dfa2e4113480e4aabb0df232df111e0b7b7b5881ea5a31fab5b85b85b5b,0xb50ea3e20e5b20ad1b55732df532df5722df432df232df2132df832df732df622df60f4e9c0bcbc08b7c7c8b1b2e9c1b51b1b5488484480bcbcabc00a8b7c7c8,0x780df66220b2c2c0b7b32f32f7b0e6051b1b5822df4b9c9c4b3e20e5b221220bcbc08b7c7c8b5fbfb551b1b59c9c5e248485b2e20bcbc08b7c7c8b5fbfb51e21,0xb113bbbbb0c0df0ad655042dff32df5c22dfe32dfd32df2c32df65b22dfbaf66a32df230df56b32df30f5b0df6a22df662653cf080df2e62a32df7af932df30f,0x5fe0142df0e4c0df0d0b9e003fe213c0df3c0df77142df7e75ba771171e6b01fe910e0b771171e6b0ebb0e913e3b13b11e3b13b1147e13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := DS WT SP 128 [0x231b9f0542308f105740d23ab0574f21df2310428316ab054238c6ab07428312bab0574236cab0742830c1ab054231e0fab0574236dab0542313dab074283aab,0x7430f831a05430f21a605430f236b10570b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 357 [0xe02b8d2b8d4b0d021f21f4b4b3344a0e40a307b7baacac2ba00a30ea41ea8b22aa1e2550e321e14110e40550e01a1fa1f2b2e154141ea1662e3c2e23c205f3c2,0xe4b142df710e2d2e13b3bcccc130f30f0e10ba0fa0f14b4b99bb0e1bbbb1e98cf0e398b9911242df0ad0adad00ecc0df242df2b9c4e2b8d880e0b8d7b7b8d8d0,0x60df211fe01e53e44e0342df001e51e48b0e1d4b4b331e214e3440e0b27b7b225b5b255324b4b0bcbc08b7c7c8b6e21185851e3a4a47e2dbdb113c1e4b10d0,0x5b7e11d0df1d0df1410e4141c114c1c144b133f4d11542df0b112b10bdbdb442dfdb15b5b5e41d11d8b1c1445e11e2b001e2b5e0342df4c00ebb007bfbfb0e01,0x66642df4b0e3c1e60e213c4b442df4b3cfcfc2c3c3cdd3d0df3d0df3c523c1e60e23c1bd0edb742dfdb112b15bdbdb642dfdb15b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := DS WT SP 130 [0x4210f1a605745b210f1a054236b10f107483bb105423bb160570b23bb10574cb3bb107483bb1a0542bb1a605723bb11ba0570b23bb1a054236bbb1074b5f231a,0x5236b11ba050b236b1a07428310f1a05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 388 [0x42dfe2f5c5b5b4411c1c5c440b4d5c0b0b2b2b0b3e41e11d1d8b942df842df33a131bcbc742df4b0e3c662e213c1542df0b3cfcfc2c3c0b095f95f00e604e23c,0x7f3ce2fe2ff42dfe2f5c5b5b1ee2f5b2b2b5b33d42dfb42df0e31313e2c65f6e2ce42dfd42df281942df9d0df201c42dfb42df281338842df7d0df201e2fe2fa,0xcbbbb04d0dffbfb0e0880010e03e2855052e344251e25588f42df2c0e3c66bc3c3c2e42dfc42df3c22c2ca42df2c3ce2fe2f2c3c3c0bd0dfbd0df056651e23c1,0x2f2c3c1e008fe5e2f2c2c20e0acf001e53c217f21e577252df0e73b446e73b4e40e7052df33465f3b1311e2c3b5c5c8c1e4d0df00acf0220052df7d0df223e04,0xbdd3c00dd32f0e47f352df2b5b2b5b2b5b0e2b115bae35b5b2bbb2b2b5b4dd0df0e47f0b2b0b40b0b2b441e0b0e2b110b0e43e0b2b0b2b2b11e05e5252df0ee,0xe0df552df110e9bb9911e5b2b2b0bdbdb0b942df115b2ebb91e5b0b2b2b0e0df452df1e2b112b2b0e90e390e392e390e0dfdbdb2e2b842df112b2ebb92b352df,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := DS WT SP 124 [0x2b054236b14b0545b236b1054236b1231df054236b1131df054031df236b105236b11b054236b11b050b236b1054236b1cc054cb236b1042836b1a0545b26b1a,0x42836b1054236b120f05427b36b1054236b1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 486 [0xe1a1141d118b1bb5e133f33f1edb0efd3c3c552df452df3c13c10b58f58f5ca42df5c3c1442df13c3c0bdbdb0b11fdfd3c27f3c1e1444c4c1e1abab140e4b414,0x752dfdb3ef0fab2bab2b2eab112b0e0dfdbdb4c2ef0f4b4b114c0e9bbbb1e91f0fae90e152f52f4e1310b12b10b114a1411d18b0e133f4d11652df0b112b10b1,0xdb0bbcf115b0e0b4b4b110b0e9bbbbde92e0bec111e5b2e0bf0ff0f92e1e0df0b1311e5b2e0b6bbb0ef0f2b92e0b0eec111e5b1e0b8b2b2b2ef0f0e0e0dfdbdb,0xd1d4b4b4c4c0b4d4d0b0b2b2b0b8b8b41d1d4111d331d133f4d11b52df0b11f0f2b11a52df0b2e12e1c8b1c8b11d10e8b5c5c7e11e0df1e0dfdb1952df0b0bdb,0xb2b0b440e11d1d8b1331133f4d11c52df0b112b10b110e4a141446ea5e12c0b5b5b8b8b2b8b8b1c5b5b0bab1c2e0b0eab110b41d1d0e2b1d331d4b4b8b8b18b1,0xb11e0b112b0e5b0b45b5bd52df5b5b3e0b2e9cecec0b1310e3e0df0b2b0b440e0b2b440b2b1e0b0e2b110b2b2b8b1d1d8b10b2b15c5c42eabbcfab0ba5c0b0b2,0x58f5c5c113c0bdbdb1e0b4b4b112e0b2efd0b952df0b58f752df58f5edb13c127f10bfdfd0e12b11e5b1e1e52df0b133f33f1e0b111e5b1e0b2e15e0df0b12b2,0x158f12e0b0e33f0b58f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := DS WT SP 129 [0x11ba6052311ba60572311ba4b07428311ba054211ba6070b2831a050b21a6050b231a60570b231a4b05421cca60570b23cca074ed231a054cb21a6057421a00f,0x5745b21a2b0728311ba052]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 437 [0x62325b87e3111e31e2bcbcf52df4b0e3112e31652df0b3fcfc0d2e300e600530e1b3e31bd0edbf52dfdb112b15b8e16e31c114cbbbb221e31b1baa4c4c2e143f,0x13390e30e9175f2b91ccf22f22f1e2b6b052df112b0e90e2bbbbb390ebb162dfab26f1380e133062df33e131312b15b19e311d113bbbb1e32233062df4b2e31e,0xfdb3e71fccf1e9171f99062df1e91ccf22f22f2e2bb42df112b975f9ccf22f22f4c2e71f4b4b114c9362df0e91ebb2b2bccf262df2b2bccf22f22f2e2b162df1,0xbbbbb3ead66462dfde0df262dfde0df4badad1e6de0df2ad1e622116f1752dfde0df452df1ede0df4bad32f32f0acf6c42df5e600e216f2e71f0eccfdbdb462d,0x742f42f771170e91e5b6b2ebb662df2bcf36f11562dfadeded0ba5f0adad0020adad02e89f562df1315b0e71f1eec4d4d5b0eec115b92e5b93e5b335b5b4c1c5,0xc42f42f5bec115b71f71f989f42f42f5bd42df115b986f91e5b89f42f42f4b4b114c0e915becec5b0ebb89f762df89f42f42f5b662df115b9186f5b92e5b2b2b,0x2b166862df2f0df762df2f0df4b3e62ed96f0eedadad952df2f0df552df1e2f0df0b06e42df5e600e296f03d3d089f89fdbdb862dfdb0e91e1ece]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 := DS WT SP 126 [0x21a6f0f0548b21a605421a642f05421a611f05421c9fa05421c9fa6042831a60742831a2b05421a62b05421a64b05490f21a0574289f1a074bd231a0545b21a6,0x5421a6e1f0542fb1a6054]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 479 [0x44224c4c1e288442e24bcbc962df4b0e3c662e21a1c52df0b3cfcfc2c3c0b0abab00e6051b1b511aa1bd0edb962dfdb112b15b7e1abab140e141d11d4c1c144b,0x2b4a5b5b2b4dd0df2b5b2b5b0e2b115b15b2b10e2b1d1d5b5c5c662df162df11a41c5c454f1e7f0df5b2b2b5b441331e11d1d4c5e65b2b2b5b09fe22e1be42e2,0xfdbdb3c762df262df3c194f3c85f172d2d7252df3b3cebeb13c3b3bcccc3b1130f3c5d5cfdfda0f3ca0fa62df0b88f3c00930dfb40df0e9f0dfa62df2b5b5b1e,0xf442c2cbbbb1ecafbb2bbb5b1e2c11d1d1caf990df990df4dd0dfef0dfef0df2c2c4b4b4b50dfbb41ecaf5b2b2b5b1e2c1ebbbdbda62df25f25f5c5c113cb62d,0x39b9b2c4c114b4b90e3362df0e39aa119931ebbe62df001df3bdbd4d335b2b2b4bd62df4b31c62df11e30ebb112b5b2b5b2e9bcaf5b2b2b5b0cfebb9e4bb4490,0xdf5c4c4c11bd0edb272dfdb1171f2b11172df5b0edb072dfdb2e1f62df1e191e12e5c111c1c4b1c4b1c1c0e14c10e1c4b4b4c4ca5e2c4d4d4c5b2b2b5b1c4c13,0x2df5b5b2b2b101df101df572df101df4b4b4d4d1c5b2b2b5b1e4b4c4c1d133e1c44b1c14e1c1e1aadb4c2c4c14c1e15c4c472dfdb1bdbd4d115b2b2b3e15c372,0xe4b5b4c4ca5b5b2b2b0e4b4c4c5b4c201df4d4d5b5b4b4b115b1335b67]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 := DS WT SP 129 [0x742801f31a0742831ab0f07428328f1a074d1f231a05742304fa0574231331df074287b31a0574fc21a057461f23104281a605421a620f05427b1a60542ad1a6,0x5422c3160f05422c1605422c3160]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 432 [0xd5b112b0e9cecec5b133e5b45b5b872df5b5b4e0f5b4b5b5b4c1c5b5bdd0df2c2c301df4d4d5b5b2c2c110e9c5b95b1772df5b33e5b4ab5b2b1e2c1c1eec1c1c,0xc4b2c4b572df2c2c072df0e2cdbdb0e4bfd9b9ba0f2c112b4e15b115b5b4bb72dfdb1bdbd4d0e5b0e190e1a72df12e5b44c1c1c1401df972df12b2b1401df4d4,0x1b5872df701df6e9c5b8a0e5b125fdb972dfdb25fdbd72df0ebd862df562df25f462df25f5edb1352df25f25f5cf42df5c1642df13cc72dfdbdb3c30f94f85f2,0xe20bcbc08b7c7c8b54458e28972df3c082df0bfc0ad51b53ce72df50e4e0df082df449c9c880b0bd52df0b4e5b55a5b0bcbc08b7c7c8b1b441bf72dfe72df1b5,0xdf66c72df6901df660be2f56656bcbcb72df4b0e5b2e215b1e52df0b5bfcfc2c2e5b7b0e60055b5e25b1e2a72df4b0e5b4e214e5b0e2111b1b5b5b1b0e20e5b1,0xdf13b1e90ebb1e91e01df382df78c8c76b2b2b6b3b44773b3b7ababa73b113b8e91aa1e94ebbc01dfd72df3c282df0bdd0ad565653c182df5b62df0b57f56a01,0x80f782df73b3b7ababa73b11773b3b7ababa73b113b8e911ea3ebb3ee01df77682df3e73b3b7ababa73b113b01fe9173b3b1eab7582df3b1482]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 := DS WT SP 115 [0x5423c5f16042831d9f0542431df3107283192f0523192f60742818d054214f18d07428318d054218d60542314f1074282c105422c160f074282c3105423160f,0x548b312d605423c5f1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 463 [0x3b1982df13b0ebb0e9155882dffc782df1efc0b1e05e5682dffc382df1efc4b1e05e58e213e80f77882df3e73b3b7ababa73b113b01fe91be8b13bbb8b8b0e91,0xb13b13b9e44e8b73b113b2e48b406fe911e000fe5fcc82df0efc0d4b1e05e503fe213e80f77c82df3e73b3b7ababa73b113b01fe91b82df0e80f3b1eab7a82df,0x3c3c1e0551e22e52e21d82df0b3c0edc3c0b1e00e50e22e52e21b3e7d3b3be82df3b13b13b6e92e19e41e94473b3b772b2b73b113b0e90ebb43e7d3b3bd82df3,0x73b113b0ebb0e911e6b1e05522de501fe9bf82df0e9b0d3c1e050e23e50e213e7d77f82df3e73b3b772b2b73b113bee919e4bb441e9445255e82df4b3c9b9b0d,0xd0b0e211e611df7e9b9ebb1e611df1eab1e9b8b905febb7e59b092df0e9b0d0b5e5ce21de01e200311df311df77092df773b3b73b113bae919e6b1e96b773b3b,0xcec73b11773b3b774c1c73b113b1e90ebb06fe914b4b78c8c76b2b2b6b1d113b0e97c0ebb3e911d173b3b774c1c73b113b0ebb2e91ce05e50ffe9b882df9b9b0,0x1e1292df74e10b3e1a482dfa0e11e73b3bfc4c118b18b113e7d77192df3e73b3b77e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 := DS WT SP 124 [0x231c3f07ed2311b05cb2311b60572311b00f0572302f11b070bed231050bcb23160570b23100f0570b2302f10428312d6054312d620f0547b312d60543fb12d6,0x574231531df0574cb24d3054231600f054]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 420 [0x4b4b3e1acac72e19c4b1e13b4e4b0e7ec3b3becec0e3b0eec0e73b3bacac3b6e01f9b9b3b3b73b1e4c0e3b32e3ba582dfa3b3b8b8b3b4c4c3b9b4c113b8b3b3b,0x392df4c2b0ebb3e2b4e62322b0e20e2b0e28060df2b2811e3b4e13b3b11092df712d2d72e3b8c8c1e82df3c11682df382df0e13b3b10d4b4b882df4b4b192df,0x9b492df0e9b0d2e30e604e210ae21331f1f0edb492dfdb2e31133112e3133e10e315f0e34b4b114cbbbb311e3221e31133e603bbbb4c1e36e281e2b221e2b2e6,0xe13115b2e18e34b110bbbbb2233111e30e60b0bbbbb0b08806e37b225b5b2e60b592df0b5b0ebb5b0b5e20801e5b7b2b2b2e62f4b60d0d02e62f010102e62f4e,0xb41142e3117c7c8b1e0b2eeb0b12b10b9e40b130b592df0b2b392df2b2e10e4e9f449e8b1e42e8b1be9b692df0e9b0d0b1e001fe21de0200141f42f11692df72,0x3e31e08b7c7c8b7b1b1b7b488441b1b4855832e030335441e352e3445c5c110e30ea78c8c76b2b2b6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 := DS WT SP 121 [0x1e0f5c057424d35c05742931df3104d5f23160563f2316054225f16054231831df054271f16054271f31604ed231605423731df16057423631df1054cb231e0f,0x543fb165c054231b31df60574231a31df05423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 485 [0xc2c1331ebeb78c8c76b2b2b6b8c113b47c7c43e4b1d131c1c4b10e1c1e3002b2b1e08b7c7c8b41b1b458851bfbfb1b02b0058580c1f037e0307e3001c338b1bb,0xe9bbbb1e915c5c78c8c76b2b2b6b4114a5ca5ca5ca2e5c8e91aa991ebb5e718c718c70e377cccc77113692df33492df377132e1f52df33b6f314e0b77117fcf,0x941c1c4c1c4c5b2b2b5b1c114cbbbb40e911e0b2eeb0b12b10b9e46e92e11e49e8b2e41e911e621df7eeba5ca5ca5ca2e5c01fe92c2ccccc1eaba792df0eeb1a,0x18c77ecec77cccc7711701fe914e0b7892df0eeb170ebb0e911e6b2eeb3e7cccc70e6b7711701fe910e0b70e6b771170ebb0e912b5b2b5b3eeb12b15b9e400fe,0x8fbfb887b7b81e04c4c033005cbbbb0e0c1fc1f05c1e0acac05c7b334aa3e4c8b2e0cb5e5c7b7b5c5c7b3300445e08b7c7c8b000e87e5c84840ab48485e718c7,0x73e4ca792dfa4b4b4c3b3b8b8bebeb1e978c8c76b2b2b6b3b118c0e97c0ebb0e91d0e1bbbb1e13e0d21df000e2b08d8d3e08b7c7c2b7c8b8b2b001e8d451b1b5,0x4b2c1e4c332c4c11892df]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 := DS WT SP 123 [0x21a2f60542338f10742891f31054291f16054291f316042831cc6054231e31df6054231d31df6052311bcc6050b231cc6054231c31df0542e9f3160547b3165c,0x5423f31df16054231f9f60742831a2f054]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 421 [0x6b16e3bbbb1331131e72e23b13b13b5e404fe2444e8b73b113b3e40e21e18c8c712b16b14433a1e3b4e14ea3e9c3eec4b4b2c2cfcfc0eebacac2beb30eeb3b3b,0x73b3b3e33b111d1d152f6e18c8c71ac2b116b6b1e190f47c7c41e11e71152f52f0e11d5e17112e70e171710e716bbbbb71173311337110e3062df31e131312b1,0x10e0b70e6b771170e6bbbbb1e91431df992df78c8c71e6b3b11775ba70e6b771178e916b6b1ebb3b3b1e11e3b0e13b14e3b13b13b13b3b1fc4b3b110e3b3e34e,0x1170e90ebb43ed1f77b92df71e6b9e40e8b70e6b771172e404fe91000bdcdc0b8e05a92df9b992df9b0b3e04e20e13e431df77a92df3e75ba70e6b7711701fe9,0xe13b3e11e3b13b13b1143b140e10ebb3b113b00c92df0b3c3c0b3e02211b92df0b3c0edc3c0b8e052e213ed1f77c92df71e6b5e96b2e19e41e9440e0b70e6b77,0x4b0b78c8c71e6b3b113b0e6b7c0ebb3e911d16b6b11bbbb4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 := DS WT SP 121 [0xb23160570b239d070b2839b1050b239b160570b5b39b1050b2313d050b239b13d0570b39b14b0570b239b12f0570b2bc30570b2bc39b0570b2bc31042831b2f6,0x50b90f23105703f231070bbd231050b5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 482 [0x2b1e0d92df99f099f99f9b2e2b0e02e201e322330e603bbbb4c7bfbfb7b0880336e60323201e202e322e70e102f6e71c92df3c11a92df992df0e17710d1e0b1,0xdf4c00ebb2e2b0e010e0060df0206608e03f99f060df060df00f92df020202e03f006601e99f002b2b7b302200660e92df0e99f9b2e2b01e21e32e2b003e2b0e,0x31e00e100e310dbdb02ea1f4c01102b94cbbab113312b0e02b1e02b0e01e2b003e30a2df33d92df331e2b1e9b6e2b020e00e2b0208001e2b001e2b00e21e00a2,0x2b112b641df22f22f2e2bab4e32b933e92df330e2b9b9bd3f2bd3f1e2b221e2b02e2b2a2df22b1100e22b2b2ea1f0e441df001a2df02ea1f002bab2e2b011001,0xe22e53f2e64a2df0e9bab2e3ce217b6e2741df741df022060e03a2df9b00e2001a2df4b079f79f0d00741df32f32f4e01000e201f92df0202b2b641df3a2df0e,0x212ef3fab0e602ef3f010102ef3f4e9b5a2df0e9b3eab0e604e210ae21abab1f1f0edb5a2dfdb2eab11abab111eab0e1abab14a2df1e190e18eab1e68e53fab7,0x2ee1f2e62ee1f4c3e22ee1f5e62e2b94c2bbbab2b4e21e1fce215e69a2df60e9b2b8a2df4b8e210e91f1e62b7a2df1e9b2e2b6a2df0afe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 := DS WT SP 126 [0x16050b2316f0f050b8b2316050b231642f050b231611f050b238c16070b28314b050b23164b0570b236d10570b236d14b050b2316eb0570b314beb070bd0f231,0x70b2831b0f070b283c1f100b28316050b23fb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 529 [0x2f2b2b7a2df2b1acac2b0e12b2b2e167f4b13e2b002b2b111e2b6a2df2b0e2002a2dfab22e04f4b0e602e04f010102e04f4e9baa2df1e9b2e2b0e604e210ae21,0xb77162df4eabf41df22f22f2eab2b2b0e1331eab4c1e3221e32e603bbbb4c7bfbfb7b3e21800321e0330018002b2b111e2b11e2b0e10e2b4baa2dfdb1f1ff1f2,0xb0e34c34c2e3114c1e9bb1e390e393308f3e311bbbb113399051df051df2060e0ba2df9b222e02204b0d0d0051df32f32f4e02e20ababf41dfba2dfabab12b12,0x4c251df22f22fabab2b2b4b4b4c9bab4c1330e1334b4b330b993362df3e311bbbb9931ea2df151df3f1ff1f22f0e32b2b4bda2df4b31ca2df133bb1e311334b4,0xf1e4c1a4fa4f1f1f0edb1b2dfdb12ea4f0b2dfa4f0edbfa2dfdb1a4fa4f0eab112bab19d7edb4ba4f0e4b0e14cd3f4b11abab4b4babab74c4cabab4c4c11abab,0xe77f4c4c1abab2b72e4b394b4b4b2df4b3177f4b14c14c9b4b11abab11abab0b1edbabab4c11eab4cdbdb3b2dfdb1f1ff1f22f0eab2b2b0e126fab190e4c2b2d,0xdb7b2df2d02f2d4edb1462df262df1abfc6f12e2d4b5b2df4b4bfa2df4b4b6b2dfdbdb4b0e79f0e4b177f77f951df951df5b2df951df4b77f77fabab1e951df1,0x5f32f32f0eaf1e02e6095f95f6060e07b2dfe51df00e6ab2df4b079f79f0d0e95f32f32f0daf1e061e02019b2df0609e2d0ef1f1e2dba2dfdbdb3a2df8b2dfdb,0x95f95f6060e08b2dff51df661e04b0d0d95f9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 := DS WT SP 126 [0xb07289c311b0529c311b60575b29c311b0428311b60542312af605490f2311b05423174f60542311af057420af310742831ec05423124f074289c3105429c316,0x5231ec1b60575b231ec1b0523124f1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 366 [0xd77cb2df71e6b9e400fecb448e8b71e43e8b3e00bdcdc0b0eed8e05bb2df361dfeded1e05eed0e261dfbb2df36b78c8c1e5b1e6b3b113e5ba1e35b42b5b5b6ea,0x3b8bdb2df3b1c3b04fe01e5cecbaa4cbe8b0c0c3e8b3e58baa7c7caa8b7b1b1b7b1e5aa00556ecba003c3c003eedcb2df0b3c0edc3c0b2e03c8e01adad43f3ec,0x13b47c7c490f0b2b0e0b6b1c1c0b336b6b4e0b71e211e5b76bbb0ee1f71e26e0b73b1b1b1e5b4273b3b6b116b6b4eec1e3b6b6b3b3b11e3b4aa6e01fdddd3b8b,0x42f771179d9d6b6b4eec6bec5e30e6b1e60f6bec261df1e07b109dcb7b8e72d2d72e2d7562df28f6e73b3c7bb2df72d4e0ba5f1e0b72c0b6b2eec4e0b1e6b3b1,0xbdd01ecdfb2df1ecd774b4b79ecb35b0e0b1e4b70e6b60f60f4c4c330b9e6b020df3e6b000b0d0d0b5e0eb2df361df003eed1e00eed00eded0261dfeb2df742f,0xcd0c2df9d9d33742f42f77113e31e5b6b2b5b5b6b2e60fcd09d4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 := DS WT SP 120 [0x1b055b2311b605239b11b60575b39b11b052311b3d0572bc311b0523174f1b6052311af1b0572311b041df05720af311b0768f2311b053af2311b6072831ec1b,0x7d0f2311b0590f2311b05723178f07bd231]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 344 [0xe0ab0be9b1c2df0e9bdd0b1e001fe21de0200141f0e71c2df4e71176e16b10e6b17711771dd4bcdcd0c2dfcdededfb2df0beda5fa5f0ded0b7e013d3d103eed0,0x1f4b4b6bbe08ecb4c6e6c2c2df6c6cb61df0beecb5e05b5b00e30e5b02b1e00b3c2df0b5b0ebb5b0b0e03e3800225b5b7b3e02c2dfddddbbbb5e9ddd005ecb3,0xa1f7e05b6b0b9b9b113316e00b0bbbbb0b1e0333e21e00e5b2fb7bfb7b060df20771eec1e70e5b79d713316b6b16b6b4e01fdd01f01f2c2df01f01f4c2df01f,0x6c2df0e9bdd0b1e001fe21de0200141f42f116c2df72e1770e15b3e13e9dabab2e4b1dd4b0e7115b2e75e31e76b2b72e9b205b5b1e05c2df200e205fe00e319e,0xbe9b8c2df0e9bdd0b1e001fe21de0200ee676b0b5ba70dfa70df703fe214e0b72111e5b7e1fe1f2ee607c2df0e9bdd5b011007fecb5b0112e5b2e21be9b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 := DS WT SP 126 [0x523fb11b6052311b6f0f058b2311b6052311b642f052311b611f05238c11b6052311b6141df052312af1b6052311b64b057236d11b052311b6eb057311b4beb,0x7428bc310542bc3160542bc313d028311b6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 484 [0xf50f700332e00b0bbbbb0b3e2181e03300fb7bfb7b200e15b1e15b5b15b5b4b8c2df7141f41f42f1e172e16b0e5b7c2df5b16c6c4b15b5b203e200e25c2df02,0xe0b7711760f60f0b1330e0b6b6b9d0becec0e0b771176b6bbb6b13316becec0b0b6b60f0b331e0b6b6b7715b77662df38fab779c2df36f36f3e70e1331e76b15,0xb0e90b11bbbb12e0bcc2df0b0b41f41f0b0b7bc2df70b1ac2df10b70ebb91e0b6b114b4b74c3771171e9bb2e348f7e311bbbb0e10b99332e4b6b4c6b60f0b334,0x11e0b771141f42f11fc2df70e1ec2df0b0e150f1179c2df6e1dc2df1ec116b16b01f119d1e70e10ba70df4b111e70e4c77110b36f0b3e79b9b71331e76b114b0,0xf70e2d1d2df71ec2df11e0b70ea5f0e4b1e0b0e71d2df0e74b3e7174b71e4b7133e76b4b710b779b4b4e10b7710b11dd0b11770d2df7141f41f0b1e136f36f1e,0xe493447733e92df333b3b0e40e31c1c331fcfc1c37e03e51e45533d92df33552e1c331441c341f41f771177dbdb74edb1862df762df109ff8f15e70c2df7eb2d,0x550bdcdc0b1e05e52d2dffc1e50e21b00f92df021e50e3c2f61df2d2df78c8c76b2b2b6b3b113b110]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 := DS WT SP 123 [0x57a1f231054234af1604bd23160545b3fb1605745b3c2f105745b236c10545b231e0f0542319d6042839b16054239b1684f05743162f0428313d0542313d12f,0x4d0f231605490f2312b0580f2316]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 485 [0x2b2a2df2b01e40550a1c5ca02b2b01b1b0e233208fe01a2df005e53c1cbf11e050eeb3e53c8c0bdc2c1e4b13e00a2df01551e4134e0a1fa1f0101e53e48b131,0x8c8c712b16b14452f43b1142e34ba11d190f1e3b113c2e74e3b1773a2df3c1af3b12d2df3b3b5c0efc2c2c9b72b44f3d2df0552e02b02b0ae400550a2325c2df,0xa1c43b44b4bab4c4c1c4ea11501e2b1e55b51b002b7cf02b7b63fa12b1b1b4d2df4038da0c1f0a7e043e040e0ab3aa4c41ea8b44113310e34a2df31e1a19fa11,0x1449943e144111e44b52f91d1135e718c718c773ca773ca771176c2df7ab5a2dfab77cccc2e1962df3ca29fa14e0b75d2df0eeb17fcfca0e4b1aa5d2df7a1c1e,0x440e0b70e6b77117fcfc413314e62b9d2df09b9b60f2b8d2df4bbe67d2df1e606d2df0e9b60f2e2b011003e9b1e217b8e2dbf20e1331478c8c16b6b1acac2b3e,0xaa2df2b77132e10e4ebf444e0b77117fcfc413313e74470e472b4a1e7448b72b73b1b1b3b47172b11e6b2eeb71e6b1e41e6b2e4771310e6b6d2df6b2e10e42af,0x5e718c718c78e478c2df72b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 := DS WT SP 127 [0x42830c16042831e0f05423165af057423241df1074284d31057424d31f4f05424d31604283164b0543fb164b0548b3164b0742836d1054236d1605743162f4b,0x542334f1054236c34f10574236c188f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 410 [0xca2e13b8b3b555c5c1e50bdcdc0b1e00e25e55e2555c5c555c5c1178c8c76b2b2b6b411445e33b3b333af333b3b2c2c90f11d8b440ab4e51ea1e050e23351b1b,0xb1c33b3b13c2e7ba2df5c3b2c4af1e2c0e74e3b0e13b5c170fa0fa0f8c41e7ab1c0ea3ba3baa0e3b43b44c3b8b0e3b1e5c10eab9c2dfab5ca1e73b1ea1c0b0b5,0xbdcdc0b001e21f6e6cad2df6c021f132f23c0e021f2e01e3cbd2df101b0306c7b30e0581dfad2df78c8c76b6b99336b3b113b0e6b1e493446b0e36b5c32e45ea,0xb06fe00e2d7e03c4b8f1df3c9e03c8c0bdc2c1e4b0b3b3b6b3b1e46bab42eab1e3b6b3b13b3e4133170f3b5c8c551e31e58b7c7c8b7b1b1b7b48843e31e5000,0x2bf0ff0f1e2b4b2b6c2e9c0e2b0e60f0b0bc81df332b0e6c2b2b1e0bcd2df9c2c4b101b0e07cf7b8d007b2e73c6e73c3c772d3c5af71ad2df0e0b3c0ba81df0b,0x3e72f6c4bed2df0bf0ff0f0ec81df0b0b2ba2e2ba2ba2bee8b0a0df8b0b0b4c30bc81df0ef0f0e34c34c2baa2b1e8b0e72fdd2df2b9c0e2b6c2b0b2b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 := DS WT SP 125 [0x38c1f0f0548b238c1042831684f05423ad184f052a8f316054298f31604283162b054231cd62b05423c2f16054231441df05742341df310742836c1054236c16,0x54f3f316042838c1605423541df160542]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 471 [0x2f43f0b0b0e0ad2e0242df68f000e72ffd2df2b6b2b2b6b6b78c8c76b6b992b2b43b113b42e2b4770e6b2b0e733fbf330e6b2b60f60f90f2b90f8b1d8b2b0e0b,0xea1f001e52baa2bce8b651df3e8b3e58b7c7c8b7b1b1b7b1e533a1ba1b003f03f331e53e6cfd2df6cad2e6cdced2df0bdd2df001ead051b0cd2df4e05adad3,0x13bbb8b4e73c0e72da62df39f1e0b88f0b6e73b2d710bfd2df1e0b7a6b2b4a1c90f6b2b90f90f8b3b3b1e2b1e3b43b13b3b9e31dddd3b8b3b8bd3f3b1c3b0dfe,0xecab338bacac2b8b2c2cab0b0b8b1c8b091df091df771e2df7e75ba771171e6b01fe910e8b771171e6bbb8b8b0e913b3b0e2df3e3b13b11e3b13b1148e13b3b1,0xedb2e2dfdb0e10e1c11e7199190e12e1c5e11c1c4cf1c18b110b1e10e0b10d0b0e10b1e2df712d2d0b110e2df11ebeb12e0b130f30f110b0b19d0baa8b8bbb1e,0x1e4b2c2c802df2c4b0b0b5d12e2df15ddbdbfdfd0e10b10b8e70e3b443b3b63fa5e4c3b18b12e2c4c1170f93b98c111e70e1aa4c0e1a8afa18b12e2c4c4c0e13,0x1e0b8eeb0b0b3a0e3a0ba1130b131ac2df33ca2df32e1c62df31391dfa19e8bfc2e8b135f35f72d2d73b113b3bcccc3b0efda0fdcdc]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 := DS WT SP 125 [0x831642f0542387f16042831cd605427b31cd605231b8f6054231641df605423ad1cd054231cde1f042831611f0548b23111f04222f31605440f316054240f316,0x5423118f60548b23ad10548b231e1f042]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 520 [0x2df33da2df373b4c33bd62df3ad2f338e8b3e2df8b3b4d3e8bdcfdcf0e75e2df2e73b3b8c0e74e2df2e71e3b3a3b3b4a49e4b0e8b3e2df18b3b3b93b90e14d8b,0x18b5e78e2df0e74e2df733a773a773a3cc2df33ea2df3774c3774c37e62df3a691df334e8b7e2df2e8b7dcf3e8b3edcf776e2df3e73b3b0e3a73b3a773b3b7bc,0x30f0b19e2df10e0b30f0b13e0b75e2df3b0bebeb10b0b4e2df0e0bae2df0b0b3bfc0dffc0df0bfd0b5e19e2df0b12ea6e17e2df78b8b0e718b3e2df18b0e9b8b,0x52f8c2c2c1c1c8b8b90f0eec0e1cec0e1c31c2b2b0e2c1cc2fc2f1c1c3acac1c1c8b8b1e4b0e4caa4c4cacac2b0e4b4c61f61fa4c8b8b0e9c8b0e38b4b0b0e4b,0xac3b1ce2df5b5ba2f4b991df991df77be2df77dbdb77117ae919e6b1e96b1e0b771170e6cf0e911e6b891df3b6e11e3b13b13b1143b140e13b3b190f90f1d70f,0xd113b433aaaf2e33b3b33d02df333b3b1134e8bdbdb112c2cc02df2c1be2df710e2d2e13b3bcccc1fd3c10ea0f0e12c2c4b5d1dcdc10b0e1fd1cde2dfb02df6b,0x2df7fe2df4b7ac74b1e7ee2df1e71ea76e4b0e74b4b73b3b651df0e4b8c8c1e4b3bebeb10b3b2c2c0b0e73b14f0e3b0e8cfc2c1e4b0e14b4b78c8c76b2b2b6b1,0x2e10e3f62df31e18c8c71ac2b116b6b0e18b8b16e34b131d152f91c771c1e70f2df778b73e1c1e7ac1c773b3b2e1c7a4fecec2c71ce0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 := DS WT SP 122 [0x741df0542d2f3160428316e1f05423f8f160542397f160483fb1604283fb16054248f31605423ad1f0f04e2f23160542375f160450f231605d3f2316048b8316,0x54c7f231604283ad160542316]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 648 [0xb07f07f2e5c0bcccc0bec2df0b07ffa2df07f2e10bcccc1072df5c1112df1cf10f2df0e0bee2df0beb14feb2f2df0e0b1f2df0bc9fc9f5d19e2df0b2e2df5d1,0x117fcfc1c10b1c11e6b2eeb3e7cccc72e6b771177cccc10e6b3f2df6b1ebeb11292df1172df9c9c212df9c10e0b70e6b77117fcfc1c10b1c12eeb2e0beb70feb,0xc16b2b2b2e14411e90df2e32b2df3110e3412df2e33e8b15e718c718c775c5f2df77cccc77117fc2df711b2df4f2df77cccc2e1272df5c1312df002df14e0b77,0xaa1e73b3baa7ab2cab7ab8b8b0e7abab8b78bec8b5e710e70f8c775ca7770f70f771170d2df7ab3b2dfab77cccc2e1472df5ca512dfa19e8b17fc2e8b0e178c8,0xbeb5d5d0b5d0b0e71e3bebeb1e74e3b1a0fa0f3b8e4b12eeb3b3b2c2c4b114b4b78c8c38c6f2df736b2b2b6b3b1318b3b4e34b2df1e33b2e3111c91134b1c377,0x8b33e8b30e8b2e70cf0cf73b5daf2df1e73b3b8c3b8c3b1e5d71d2df70cf5b2df0cf73b4b9f2df3b572df5d4b712df2cf1e4b3b2e0b8f2df0b7f2df0b0e0c5de,0x3b3bbf2df3b3b6b3baa1e3b6b3b10e3b4aa43e4b3b1318b8b3b3bdd2e8b3b13b4b4b36b78c8c76b6b99336b3b113b433a0a0df334776b0e30e73a812dfa4e4b3,0xeb131cf2df3b0e3bb4a46b0e36b2c0e3772df332eabfe2dfac5eab31c331e71e4b1e0b77ee2df70b7788f4b4b0b77bf2df77ebeb3e73b0a1df0a1df1e4b0b0b7,0xef2df0e0b1e70f2df70b73e2c0b3b3b1eab6bab2cabab6b0e3b0eab1e3b6b3b10e3b4aa4133170f3bacac1c3b8c1a1dfef2df78c8c38cdf2df736b6b99336b3b,0x4e0b0e6b2c2c0b70f3b13b1c1c0e6b47c0b7c6b6ba4f0b130e01f1c322df1e0b6b6b1e3b1c0b0b1c0e72d6e73b3ca0fa0f772d2c9cf71]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 := DS WT SP 124 [0x6af604283e3f160428316e8f04d8f283160428316c8f04d1f2316054235f3160542304f16054231841df604287b316054216dd054fc216054fc23160540d2316,0x42831664f04e5f28316042831]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 564 [0xe3b5ba3b6bab5baa5b5baa5b3ea78c8c38c003df731199336b4a1dfff2df13313b1ac33b33a433522df3a4776b5e33b0e3422df0e36b1c338b9b0df9b0df0b0b,0x3b303df3b0e6b5b5baa773b3b76b0e871df6b5b203df5ba522dfa5b3b9d9c773b3b74e6b7ca1e9d3bde2df9c9c0b78c8c71e6b5a1df103df43b4773b3b71e6b0,0xb972df722df4e0b3b720df0b3eba1df77503df3e73b3b76b0e181df6b6b3b5c3773b3b71e6b3b5c5c3b1c330bee4403df4460f442e73b3b71e6b5a1df5a1df3b,0x6b11ebeb2e14aa46b6b1e10e3a72df4e34b1331135e4b78c8c71e6b3b118c47c7c113316b6b11c1c0b11ee72d3b503df3b3c303df7103df772deb3b3b1ff2df0,0xc70e6b77cccc771176b0e2d6b77cccc2e1b72df9c9c822df9c14e0b77117fcfc2c0e4b10e5c6b78c8c71e6b41146b6b110e6bab5baa5b5b4ea1e178c8c13b199,0xb770f8c0b8ceb3ecc0b0b3cdc0b0b8edb773b3b7f2df3b2e0b3b2c2c0bdbdb8c8c1e4b3b3b1f2df3b2e0b57f0b0e73b14f1e3bb4fb4f1e4b170f3b5e6b18c718,0xe3b3ca0fa0f776b2df4b3b2c922df3b1603df0e3b2f2df3b0b3b1e2c0e0b70f70f1e4b778f2df3b3e0b0c0c0e4b0e0b70e70febeb11e0b57f57f1e4b13b3b0e0,0x3c9edb2ccccc0b9f2dfcc9b9b70e3b110e3b0e1c03df712d2d711b5f0e3b1b03df3c11a03df903df0e12e0b0d0b0b803df0b0b703df0b0b13b3b2c2c0e73b8c1,0xcc213dfcccc110e3b5e4bcc0d0d113df710e2d4ecc1013df3c4b4bf03dfe03df4e4b172dcc75eccd03dfcccc]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 := DS WT SP 125 [0x1074fc28310574231fd074f5f2310740df5f2310740d2831057423153f04283168af042801f3160428316b0f042831636f0444f2831604283c1f160428317af6,0x742831dd05485f23105742381f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 461 [0xdba0f70fdc8caf2dfcc2ccc0c0c2e3b3c0e73bc5f0e3b3c3c777b2df3c7af3b1313df0e0b3c0bfa1df0b0b7edb0e73ba11df3b3b113c3bdb3bcc0e0b9b1e0b3b,0x57f0b0e73b671df1e3bcc3b10b513df1e0b8ccccc1b1df1b1df0e3b3c3edb1e2c413df73c0e2d4ecc3c3b1edb10c2c3c72dcc75ecc0b1df0b1df2e3b3c3b3c5e,0x5e73cdba13df1edb1e0b5e73b2b1df2e72d3b913df3b3c813df7713df772d213df3b3b1613df0bd72dfc22df2e0b3b720df0b0e3b3c0e0b8b2dfb62df3cf1e0b,0xcdc0b7e22e52e65e5ff2df9b04b1dfb13df3c532df3c0b20022050e20e522132dfc13dfb13df2e3a0bcbc08b7c7c8b7ba0e8a7b5880ea85580e78edb0b0bdd0b,0x7b51b1b58558a5b08fe055003df0e6b1df0c0b00e62f6e050b630b00e62f6e050e36300b0c30b0062f62f330e05500332e00e55e30b0b00e32e03350e34b00bd,0xe31e40bdcdc0b0e01b7e0c303df0c103df0c0b6e0bb1dfd13df1532df17b1df5082df232dfe13dfd13df203df701df1e5b53f53f335b5b0bcbc08b7c7c8b7b44,0xb3b71e6bb1fb1f3b3b123df3b0e6b3b0e8b3bee4773b3b76b0ee1f6b6b1e8b3b5c33b0e4332df44023dff13df403df60f2e40bcbc08b7c7c8b7b2e37b51b1b53,0x55503df0b3c3c0b03c3c3e0eb1df3c432df123df0b3c0edc3c0b2e03c1b7e513cf13df12e73]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 := DS WT SP 121 [0x9f10742816f31074283119f074283d41df1042831c41df07283109f07428154f074283154f0742832f10742832f31054231b41df05742a41df310574231941df,0x7428b3f31074201f3164f0739f28310742832]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 361 [0x771316b0ea1f6b2e11e40e8b70e6b771171e42e8b1220bcbc08b7c7c8b7bfbfb7b51b1b5444e203f03f2b21e40e20e5b1e25b5b0bcbc08b7c7c8b7b447b6e25b,0xf0b3c0edc3c0b1e05e52e211e000fe59b323df0e9b0d0b1e05e503fe2155803df9b223df1e9b0b1e05e5a03df9b903df1e9b0b1e05e58e211e6b2eeb71e6b8e4,0xe50dfe9b803df9b9b0d0b0e217e59bc03df0e9b0d0b5e5ce21de01e23e000fe501fe9b523df0e9b0d0b1e05e50e2155b03df0b3c9b9b0d3c0b1e05e52e21423d,0xf32f04e65f03df9be03df9b4b1e64e20e14c1df4c1dfd03df4c1df3e60bdcdc0b032f32f07e643f551663c3c66623df0b3c0edc3c0b032f32f0be651543fce05,0xc600e0c213df0c0ed3e60adad060e565504fe09b113df0e9b0d0b9e003fe2166013df4b0e3c1e6723df0b3c0edc3c0b032f32f0553c5e656e25660bdcdc0b032,0x550bdcdc0b1e05e0c313df0c3e6009b2df061e50e3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 := DS WT SP 84 [0x74283e41df10742859f310742831a5f074f2f2831074a3f283107428393f1074231b0f36f0479f28310749f283107444f23c1f104283195f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 355) (nx := stop_x_6) (DH stop_P 214 [0x1dfbe6773c923df78c0b3cdc2c3b0efe605fe6c413df0e6c2c0b1e00cfe650e3c3e5823df60e51e608fe0ab2df005e53c4b932df3c1e05e53c8c0bdc2c1e4b0b,0xc613df0c05c1dfa23df3cf32df3c0b0b0066055e6c32df0c0c513df0c550bdcdc0b1e08e643f0b0b005e6a32df553c3c1e6553e61e5823df560e0b1e70b0b9c,0x3c3c3e0ac1df3ce32dfd23df0b3c0edc3c0b2e03c07e513cc23df10bdcdc0b1e07e0c813df0c713df0c0b6e08c1dfb23df1f32df1282dfd32df0bdcdc0bbe65e,0x3c3c3e0e23df0b3c0edc3c0b0e05ce6104fe6ca13df6c008e6155913df0b3c3c0b00]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ stop_d_7_15)))) ++ ((((stop_d_7_16 ++ stop_d_7_17) ++ (stop_d_7_18 ++ stop_d_7_19)) ++ ((stop_d_7_20 ++ stop_d_7_21) ++ (stop_d_7_22 ++ stop_d_7_23))) ++ (((stop_d_7_24 ++ stop_d_7_25) ++ (stop_d_7_26 ++ stop_d_7_27)) ++ ((stop_d_7_28 ++ stop_d_7_29) ++ (stop_d_7_30 ++ stop_d_7_31)))))
theorem stop_l_7 : LN true stop_T 7 stop_d_7 := (LA (LA (LA (LA (LA stop_l_7_0 stop_l_7_1) (LA stop_l_7_2 stop_l_7_3)) (LA (LA stop_l_7_4 stop_l_7_5) (LA stop_l_7_6 stop_l_7_7))) (LA (LA (LA stop_l_7_8 stop_l_7_9) (LA stop_l_7_10 stop_l_7_11)) (LA (LA stop_l_7_12 stop_l_7_13) (LA stop_l_7_14 stop_l_7_15)))) (LA (LA (LA (LA stop_l_7_16 stop_l_7_17) (LA stop_l_7_18 stop_l_7_19)) (LA (LA stop_l_7_20 stop_l_7_21) (LA stop_l_7_22 stop_l_7_23))) (LA (LA (LA stop_l_7_24 stop_l_7_25) (LA stop_l_7_26 stop_l_7_27)) (LA (LA stop_l_7_28 stop_l_7_29) (LA stop_l_7_30 stop_l_7_31)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 507 = stop_d_7.length := rfl
def stop_d_8_0 := DS WT SP 132 [0x93105742931cc0574cb29310574293a05742931a0742831ac057427b31ac054231ac60574231ac2b0574231ac4b0574293ac05423113f05723172f057423105f,0x5729311b057429311b0570b2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 901 [0xdf910df49bf1e6cf40224de8ce7b43e85e51e90f310df310df00fe54c8f1e90f40ecfecf45443f43f4406fe85e590f0e57c0e57b0e5fb0e51e40e543f43f446e,0x427fd8f0e4885efaf17ffaf2020df265ffaf78f78f405f020df020df4e7f22401fe8bbbb8bbb8bbb8bbb8bbb228b0ec4f90f90f41e83eb10df00f6f020200910,0xf440040e00f4451b1b444e61e54f5becfecf5b442e2816f5c5cbb6bba2b5b2b5b2bbbbb5b64f64f6676f62bb2a22b25b1e64f1ea5b2b2b5ba2275f00fe4804fe,0x9f59f0b05f0b40e61f447b7b40efb400930df930df448d8d2b2b5cf5cf5b2b90f90f5b0e2b43f43f5becfecf0e8d820f2b2b221e443f4220e420554e7fa40e54,0x92e12e4940bf0e48c0e49bf6b1e4acac1e4c8f0e4eb0e4d0f40e9441c5cf5cf4c5b2b2b5b1c114c90f90f40e91d0f4d0f40e87f86f2b5b1e4ecf48d8d0e48d05,0x3fecf0e65cf5cf5b4c90f90f5b43f43fecf5e5b44e21e5b20550b65f0b20ea2f227b7b20efb27b51b1b0e5285b5bd9f5b280e5b0e25e0bf96f0bf12b15b9e46e,0x8fa440f40fbb2e3485f2240e81ea0fde60e310df96f2ea0f86fb40dfb40df3c5e604fe276f2217fa0f21ea0fdc0e21f6f00e213dadee6251bc1e21730df5b224,0xa5b2b2b5b1e46f1ea5b2b2b5ba5ca08f1e4c6f8cfbe4f7f44802fe44e846fb6f1e46f1e8cf2e322e9f15f8cf0e42280e3838a83894f0e3a6f1e3834e846f664e,0xbb2a1e3228805503bbbb4b0e3055a3e2260df331e21bf8f5338f4b0e328f2a22bbf242e6833abf31e2881e30e81ca1ca2b5b2b5b2b5b2b5b1e46f18f46fa1c5c,0x32e6dabab1e238e86d2e8abf88a6f88a6f3e8220550352f52f4b0e301e21b553f9f4b0e3112e83e34e62bb22e31e21b5a0e21b442241a22140e264f0e648f622,0xabbbba0ecb223fb3fb7ba7bfbafb44cbcb33acb2e3bb6bbab8e6dab45f45f6629f62bb2ab3e6d5e45f4e74fab4e6d319f30e2ab1afcbfab6630af74f09f2e74f,0xb663cbbbbb3cb223fb37b3fb37b3cb33cb336d6d836631f1e50f51f2af23231f0660b0bbbbb0b7b33fb33fb337b330220dbf50f4e322880e6d3880e5b1ecb663,0x3e51f665af61e50f5e51f5e50f031e208f1df51f6634af50f3af2e50f3ebf1e23ce894f8894f1e80ec]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := DS WT SP 136 [0x9317c057426f2931057423b310574293b31054291605429316057429312b05742930c1057429314b0574291eb05742931eb05745b29105745b293105742939b1,0x57423170f0574293170f05742]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 896 [0xf5a1e66afaa63f63f4eabaa2e241e2df1df1e282844f7f42141080df39f05501e44f02b2b051b1b568f44f1e422424080df664fbfa440f40fbb2e34a41e2ae38,0xfbb337af346d6d30e23202df3441e285e60eaba3e22e63f08fe65eab228118284e22cf09fe2f7f0e264f0e6002df66eab224405503eaba05aa3e28281e21b1c,0x3b9f34b1e301fe22e144e24802df280dfde2702df2280e18422055031c34b02b2b04e648af4b4280df280dfb9f2e34245e21e41e64cf6464f64f6443cfa440f4,0xf40f3eab224cbce38780dfb02df05501ea000fa051b1ba1b55aa02df1ea22eabebfab0e4242780df663eab33a44881b5a56e288a3902df3a85e63b9f34b00fe6,0xdfa0012dfa5e3a8e3662ea0e322a88fb7ba7bfbafb81ea80e3f02df32b8c80dfe02df0c1f30b0b1c30b7b7ba0efba005c30d02dfab3e3441eab664c02dfa440,0x9f0e39390e4c6f415f499494b0fbdbdabab33a512dfa412dfa7ca8ba7ca9940f40fa312df93212df390e090df112df331f059f59f00ea0b7bfbfbafb7b7ba093,0xfc12dfb12df95eb0fa12dfb0f9c339c5eb0f6baac3aca6b39cfaeb812dfeba712df612df4eb0f4012dfa0ee0fad02df4a02dfa8af46afa68f499339393af330,0xdfe0fe0f822df722df622df522df422dfb0fbdbd94afdbfe0f0afe0f9f9f938f9c6fd0f15f1eb0f322dfe0fe0f222df122df022dff12dfe12df2e40f9d12df94,0xfe22df1ed2fa31f3331faa0e2422dfd2f612dfd2fd2fa22cf2a2e248d22df838f1dfcbf3308fe9f483208f275f25eb0fc22dfb0fb22dfe0fe0fa22df1eb0f922,0x1e02e51cf2e51b58584e5d2f4d4d20e01af000e5f8f1e585260df522e9f2d2f20ebaf4d132df4d4d9c9c05501ed2f0e60dfe60df055a2032df2a1ebaff22dfd2,0x64f0e6332df62ea1e35e61ea1e35aa1e2032df2a522df1ea28faa3e2df1df22a2a2219e0bafbaf5e50e4d0e0ae5232df8b1e57c7c1e57b0e5fb7e5712df2ed2f,0x1efc29c9c1e64b2c2c4bdd3b0df3b0dfdd632df2a1efc622dffc812dffc4ba7e20e5c0e6532df6264f64f622abbbb2432df31f26d6d31e2d2fd2f2488183e282,0x1e53aa25e58b0e57c0e57b0e5fb3e52556b0df555b0df732df05501ea33a0632df2a255a722df1ea223e30ea25b0df66aabbbb1e3ad2fa1e233902df3a4b0df6,0x9e000fe59cf0ee90dfaa1e07e5a2320e019f00]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := DS WT SP 135 [0x316ab05742312bab0574230c1ab05742314bab0574239b1ab057423aab057282f3105742a9f31074289310574293120f057427b9310574293131f05742921f31,0x574231b9f0742831ab057427b31ab0542]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 886 [0xb8d5b8d8b0df66aabbbb33a932df22a1ecb33f02df3a7b0df832df09a0df30abab30b7b7ba6d6d3a0dd3036631fabbbba0e32231ffbabab822dfab3e3ab00fe3,0xe9c31f6d2231fd32df31f4c32df31fa42231f6dcbcb3831f8b32df31f380e5b25b20e8b0dfa32df331f0aa0dfa00ea0b6d3aa7b7ba0dda0922dfa3e3a1e30e5,0xe21b4aa1e286d31ffb0df042df2332fb0df6631fabbbba22330550b0ba2fa2f0b0e31f1e6d7b51b1b9c1b559c59c9cf32df9c9ce32df31fa0e31fa22dfdb0df,0xe6218fbcb6f18fb6f2276f1e230e20550b0b2c2c0b7bfbfb7b1e21b059cb22df4b9c9c4b5e20e5b0e6342df6264f64f622abbbb26d229c242df9c0e21b142dfa,0x32df1e21f0832df5732df1e25132df5742df1e65642dfc22df30fa12df3e30f112df21f21fe02dfb02df1e639f542df1e6442df0e20e30f25af2af21f29f21f5,0x2e2c0df02201e7b04fe89e003fe5220e57c0e57b0e5fb7e5942df0e1c0dfbb31e050e20e51e20e50efe85e30f221f2042df1e30f621f6842df64f64f65e30f0a,0xc0f2b2051b1b542202df4244bb6bba2b5b2b5b2bbbbb5b8c0df8c0df66c42df62bb2a22b25b12fe403fe848427f4883e5c0df00b42df020204e7b3e0660a42df,0x22aa14142243e63eab33a443e2e42df2a80551ea20020e00f205220e1b0ea2445521b1b81b1b2558220e43e64d42dfa40ebb2e34241e243e2805503232002c0f,0x59f1ea8d7b7b8d0efb8d008d3aa8d447b7b8dfbfb8fbfb8d7b7b8bc0df052df4eab664f42dfa4bbbb3eab119e380ab30b0b1c30b7b33fbfb33005c30336d3344,0xebb0e9352df91ec0df98c18c991a42df6b0e91acac1e9942df991eb99140f40f990e48b97c17c9910edc0df252df39cae3662ea0e3110ea1e8dacf8d2b8059f,0xe20550b0ba2fa2f27b7b20efb27b51b1b0e5289c9c552df9c25586d0e23eec0dfdbdb452dfdb1319ca4a4a4a4a1146e92e141e944ec0dfdbdbabab334b4b11a,0xc0df0d4b252dfeded052df5e600fe2c42df2e21fc0df221dc221b42df00e213dadee625130f1e214b4b22133e6abbbba0e21e9ccba4a42e289c9c652df9c285b,0x9e0be5be47e51e1d0e0bcf001e51e450e4bc0e4752df1d1e47c7c1e47b0e4fb1e52e4260df444b0d0d4b00fe62452df0ef]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := DS WT SP 135 [0xaeb05745b21a05745b231a0572311ba05742311ba0570b231a0574231cca0574cb231a054236b1054236b1a05742310f1a057423bb1057423bb1a057430f231a,0x574231a2b0574231a4b057421]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 990 [0xdf4d0df1e420e41e2485f42bc0e6c52df62e2c22b25b66b52df625b5b44a52df4b1e41e212e4145e24141e64952df4b4fcfc2c44dd0d0df0d0df452423e40e24,0xf554285f455856b0df0e5e2fe2f162dfe2f5c5b5b062df2c3e4241ee2f1e2c5b2b2b5b3e40e23f52dfe52df33424438380552cd52df2c45d0df5d0df2c4404d0,0xfdd0e40e2b0e40dddd0e4fb0e34ee0562df5e05e54462df0e5d0df2c40e04554ae58b0e57c0e57b0e5fb0e50e4881e51b5e55d0df2c2c20e0362df000e5262d,0xdf40ef0f0e4d52df0e4952df3e41d1d44e8f440e47f962df2b5b862df47f3e2b762df2bbcbc5b2b1d1d5b0e2b223e5b2b48d0e5b2b2b80e47f0b662df0b460f6,0xf9e62df949e8f48bd0fd0f95e82fd62df82f5b2b2b5b8e4c62df441e82f5b2b2b5b1e2c1ed0f1e433939b62df33a62df0e3939491e4331d3982f40e33f0e4662,0xff0f972df82f33f33f4872dff0ff0f4772df4672df482f33f33f8b572dff0ff0f8b472df8b372df8b47c8b1d1d482f33f33f9272df172dff0f072dff0f9f62d,0x42bc0e6e72df62e2c22b25b2288d72df4b0e3c72df33224244e2881e380550e62df4b3aafaafbb2e306b0df333e2554262df530e1b3e35e82fb72df82fa72dff,0xfb2b7b2b362dfe52df1e2bcf2b1e8a6f822082df4b0e3113833f72df3883e32e621d1d322b25b8840e32214220550f62df4b30e52f2e305530e1b3e35333e255,0x6482df61ef2f3e20fa9f662b382dff2f282df2ef2f2b2e20f2b182df1e22ba9f2e8f2f2e820f88f72df5e8a6f0e84ea9f2b072dff2fa62df5ef2f2b20f2bfb2b,0xb1d1d5b0ecb225b40e5bcb5b5b0e2b0660b172df0b5b50f50fbb5b0b7b5b5bfb5b5bfb5b5b7b5b5b02200e85b7b5b5bfbfb4fb5b5b7b7b41ef2f9e20fa9fa9f6,0xbf1bf1e605b272df24fb62df5e24f5b0f52df1e205b1e894f87b5bfb5bfb5b7b5b3665b3bbbb5b1bf682df2325b582df24f4e5b220e20f2b1e85bcbcbbcbc5bc,0xa40e63f440abab416f244e243e1bf66a82df61e24f1bf665b982df24f882df2e24f5b782df1e25bce894f80ecb665bcbbbbb5bcb225bcb5b5bcb5b5b20f20f81,0x62df0e2bf2c4762df3f0df3f0df42e82df5e2f7f22bc0e6d82df62e2c22b25b4e64c82df4b42bf2bf2c44b82df3f0df3f0df42422e42e2841f7f4240554672df,0x451b1b0e4a41e6f0df1e2c5b2b2b5b440e28331e21e62b5b2b5b2b5b2b5b09fe22e1be4544e25e4f82df5f0dfbe24488e481e45e64b2c2c4b3e22e2bf1ffe64c,0xf447b0e4fb0e40930df930df0e4a2b2bbcbc5b2b1d1d5b0e2b225b2b2b85b2b8730df2b2b2c2c092df2c2e424782df182df42440554772dfa40e54f44000f00f,0xeaf0df292df2b5b192df8f0df5e5bb82df5b2b48d44059f59f0b872df0b40e61]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 := DS WT SP 116 [0x2d0574312d20f05747b312d0542312d6054231d9f05723192f0574218d05742318d057422c1057422c310742831a0574231a20f057427b31a05421a6054231a6,0x742831]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 854 [0xf0e4092df0e4c82df4433939882df33282df0e3939494c6f415f0e412f0e48c0e46b0e4ac0e4462df0e4eb3e440f441e12f5b2b2b5b1e2c1d1d49339c4f4c4f4,0x4062df4a52df440fc6f15f1e12fc92df71f71fb92dfa92df992df892df792df9692dfd0f9592dfc4f492df5e12f392df12f5b2b2b5b12f40ebd0e4192df40e71,0x55b0e1b5b555b5b45b5b0a2df5b5b554226d5b5e12ff92df12fe92df71f71fd92df12fbdbd9982df582df71f382df71f9082df9d72df912fbdbd4862df71f71f,0x2b2801dfbcbc701df701df1d1d5b222b701dfd92df701df2e5b225b45b5b1a2df1e5b20fcbcb5b835b5b25b20550b972df0b5b0ea2f5b0b7b5b5bfbfb5b5b7b5,0x4e215b10550ba72df0b5bfcfc2c5b0b7bfbfb0055b5e25b5a2df620ebc0e2c1d1d5b5b221e5b480e24a2df2284421b5b5b3a2df5b2441b20f5b801df2a2df22b,0xad482dfad5e62c42df2218fb6f22b72dffdd62df5efd3c0962df1ead03c562df5162df5c221b2b52df253c56a2df1e653c0e230f18fb6f222b0e2e92df4b0e5b,0xdf73f9a2df5e73fa000ecba00551e25513fe85efd2ad22a2df1efd6ad68a2df0ebcf92dffd392df2efd3c292dfadad5c5c1e23c7a2df1e63c0efd2a82df682df,0xb0e48e8be80f55fa2df52523e0550ea2df2e73f0cbcb0522504fe8be80f55da2df52524e01e500ca2df73fba2df3e73fbb8ba00fbabfba00551e21e01e500aa2,0x3b2df0e7dbb40cbcb452241e8be7d552b2df52521e055e7d1b2df7d41e7dbb1e4040ecb0e4540e20e408fe800e4bc0e40b2df8b1e47c7c1e47b0e4fb0e450e41,0x5500cbcb0522500fe8055008bbb05225bbca2df8b7b2dfbb8b1e83e411df556b2df5252005505b2df2e211df5225de8de7b3e8be7d554b2df52521e05ee82e7d,0x8c9915b2df6b0e91acac996b1b5f911b2df41e9aa2df9a2df3e9173b3b77ecec7cb2df3b1bb2df13b0ebb3e9ca2df98b9ab2df99b2df9913e711df008b2df3e0,0xe5db2df0ec11df9b9c00ecb001e59ecb002e53ecb2be5fb4e5fb7e50e1b3ea11df77fb2df7eb2df0e7db2df773b3b77ecec73b113b8e910eeb4e91a11df3b8c1,0xb2df9b1e5a0fdc1e06b2df01e53d0ce54b2df2b2df1e5fa2dfda2df1e50e1bde0eb2df0e9bfc4b1e0ee219e0fb5fb6e05ae1b57e20e01b1b1e52ecb2e05e51b3,0x1e0552e1bce59bfb2df0e9b0d4b1e050e1b3e55e20052e1b2e53e9b8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 := DS WT SP 121 [0x74d5f23105763f23105742325f10574271f31074ed231054cb23160574cb2312b0574cb230c1057423100f05742302f1057cb2311b0574cb2311b0570bcb231,0x5742312b5c0574230c15c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 805 [0xfb1b1b7b1b1bfb55cbcb000e1b2e30801e68e10f4b2145f2e63c2df66e9b24e10f8e22e10f5e62c2df0e9bbb2e31c2df2e60c2df3e63e9b2e810f3e26e8abf0e,0xf201105e81e07e81e04bbbbb0fb200fb100cb0e201e3010f10f81e03bbbb0051f020e022bb20b0e0fbfb2fbfb16e0884e3225b0e10f081e083e04bbbbb088fb2,0xf8b1e47c7c1e47b0e4fb0e45e1b3e6232324c2df5b2b0c2df2b21e1b0e4bbf1e484260df0e466bb0e051f60e217c2df06e9bee606c2df0e9bbb35c2df2e24c2d,0x2325c2df331c2df321e1bc72df3a28fa2031e60a8ba7ca7ca8ba7b3fbafb37ba5e1b2e25a6b0df3221ef11df2b5b2b5b2b5b2b5bbe1bbe43e1b00e4bc0e48c2d,0xb1c30b3e0306e341e0cc2df4b0aafaafbb1e3bc2df301b1b41b1b0e0451b1b6e30e0833ac2df3382c66a3669cabab3abe1ba6639c2df0e021dfa2e33e1b0e62a,0x4b2c334bec2df1eeb18b2eebaafaaf2c13310e087f031e00b61f30b7bfb335e08d09e30e08d3e03bbbb033dc2df301b1b7b1b1b0e07b51b1b52e380c1f031e00,0x1e62e2e72df248f29ed6ffc2dfd6febeb6b1acebeb16b8eeb991d6fcccc2e39c2df1eeb145c5c11331316c2df332c2df31ebb5f3eeb91d72df3338f32c2ccccc,0xfb5cfba7b5c5e1ba665c1d2df521df0d2df2e521dfaa5ca5c3e1b11fe862ffcfc06062e0be1bfc2df2e421df062f62f006601e1b9bfcfc27c2df062f3c2df62f,0x821df2b5b2b5b2bbbbb5bbe1b1e43d2df821df8e43e1b00e4bc0e42d2df8b1e47c7c1e47b0e4fb0e45e1b11fe85e721dfabbbbabe1b0a1e605c8ba1ebb8ba7ba,0xe00efb4e5c40e085c5c6d2df5c5c2e0cbbbbb06bbbb2e0be1b5d2df2ec21df0cbcb006601e1b04fe806bb05e7b6e1b3e06604d2df2e921df1e7b1e1b04fe81e,0x8d0b0b61f61f8d0e00efb8d008d4aa42e08089d2df08d7b7b81e05c5c0e05c1e08d2df4c00ebb1e051b1b51ecb033008087d2df0cb1e0c1fc1f05c0b0b1c1c0b,0x3e0d21df0e9ddd05c008d8d08d8d2e04cbbbb0e051b1b5cb00e8d1e087f87f0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 := DS WT SP 103 [0x742831b2f054231b2f60574231f9f0574231a2f0574291f310742831cc054231cc60572311bcc0570b231cc0574231f41df05742e9f3105747b315c05423165c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 746 [0xc6e91eb8e92c2ccccc4c2cecec4cbd2df0eeb14c0ebb0e915d2dff21df998c18c8c0e914d2df6b0e91acac2eeb913d2df41e91d2df0d2df3e918b0e9ad2df991,0xed21df00e5ddddfcfc51b1b00550cd2df0e031dffc9cd21df0ecb2e9c505fecb2be1bfbfb0e1b10f3e1b51b1beccccc9d7eebcd2dfebf21dfcccc5c9decec2e5,0xb7b1e4fbfb1e480e41b3e480e41b0e40552e0a0302e251514e01e502217c27c18b200fb2fb100551b11b10e0550dd2df0e9ba0e3a055111e50efe2105502ecb1,0xe9bbb2e301105e806e6f72df9e65e9b221fb0fb17b3e219f0e2bcf0e280552e00e52f02e2543f543f543f543f5be40afe24400e4bc0e4ed2df52f1e47c7c1e47,0xb113b0e52f13312e2df3b8b11e2df18b3b00fe00e2df0e9bbb31e07e8004e800fe086e0220022002e200220e087e066bb08e34f4b2e2010102e34f1e60fd2df0,0x1b3eb5f773e2df3e73b3b1e373b11773b3b10e2df33fd2df31eb9ebeb191082df33f9f314eb5f3b6b1ac3bac16b3b991419cf3bdd2df143bebeb173b3b773373,0xebb8b5b3e7b1e01e20e06605e2df331df4e2df2e331df5b1e7b0e01e2011fe81e000fe59b3e2df0e9bfc4b1e05e55e2001b1b6e54e255225e0ae52255220e50e,0x201e7b1ed1f8e2dfd1f4e47b3e40e24406fe800e4bc0e47e2df8b1e47c7c1e47b0e4fb0e450e41b0e48e806bb05e7b531df531df006e2df02024e01e6008ba1,0xe0b70e6b771170ebb0e916b18b6bbe2df6b6b11e55e7b7e57b6e5ae2df0e9bbb31e7b1e506fe84e5220e57c0e57b0e51b0e50e8455220e55e8bed1f009e2df02,0x9e2df0e26e2df1e2003eb31df77ce2df3e7dbdb70e6b771170e912e6b8e91b31df6b8c18c6b6b102f0e6bae2df6b6b1eb6b6b18e2df41e95e2df4e2df2e96b10,0x4fe09bce2df0e9b0d0b9e00e212e0ce9b0e0dc0e013fde00e2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 := DS WT SP 103 [0x7428311b0542311b605742311beb05745b2311b057423174f0574231ec057429c31070b2831050b23160570b2314b0570b231eb0570b5b2310570b239b1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 801 [0xc0f006605f2df0e67f9b2e2b1f2df00e24f2df24eeaf03f2df67f2f2df5e67f04ec0f000f1f2df03e6032320e00e200e32bcf080f2df83fe2dfee2dfde2df380,0x4e21811e68e11fab2145f2e69f2df66e9b24e11f8e22e11f5e68f2df0e9b3eab200f3e24f2df5e2111f227f2df3e2189e2106609ec0feafeaf006f2df020202e,0x3dfff2df801e68e91f4b7e22e91f1e62bef2df1ed3f2e2b2df2df9e2191f9e6cf2df60e2145f60e21bf2dfd3f0e2174fbb0e21af2df91f22fb1fbfb3e21c0f,0x9e00fdafdaf00203df020202e00f00660103df0e26fabab1e00f2df2df0e21f2df00e600e26f20e00e20182dfabab24edaf04e26f04e00f0c0f1f2df02e219f0,0xac1e56f1eac103dfef2df8f2df5f2df56ff1ff1f9ac02facfd2df92c2df9382df282df90af09f91e56f3eac803df703df603df503df0e74f9403df303df90660,0x7b7b0dfecba5b3e3d1e9b3e3d1efcf3e3d45f45f6903df2efcf1e3d203df666f2dfb03df66a03df9b79f79f23d13f3d4e62482df229f22eac2e56f903df56f3e,0x4fb0e40a60f0cb6e7b461df461df00d03df0a60f60f0cbcb0e7b0e0bc5bbca008ba7c5b7ca8b2ecb3e7b0e01b5b1ba0e05ba0c03df0e97fa5b0ecb1e7b005ba0,0xb1e57c7c1e5881e51b4e540e5013df0e580e5fb0e5becd00f03df05c05c01e7b7e47b8e404fecb4400e4bc0e4e03df8b1e47c7c1e4881e4fb1e450e41b3e480e,0x1f11f0e022000e11f05e21e0a63f63f0e0cb201b1b7b1b1b0e07b51b1b54aa4201e52ecb2e7b7e57b8e0c213df0e0cdd01f7b0ecb7b7b1e505fecb25e5113df8,0x51b1b1e5b421e051f51f020b313df0b250f50fbb220e0fbfb1fbfb3e201e280e01b01bcb027b7b1b0e01edd0051f020e022bb20b0e0fbfb2fbfb17b8e9ddd01,0xe6b8c3e6b213df0e6beb0e6b40e6bc03df0e6bac6b6b0e0b76b1eac6b6b1e9d70e50f93396b6b8b6b413df0e6b1e03033e03e5b0e0200e91f01e21e04b1c1c0e,0xe02682df22af23bf0e0dc04fe0f03df0e0d03df0e0ad007e02f77513df76b1eac6b6b7741f41f76b1eac6b6b779d9d779393eac6b6b77939582df33dbf3902f0,0x3d003d3d0cfe0513df0e3bfa5f0b01e3d7e00b0ba5fa5f23e3d7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 := DS WT SP 119 [0x74239b112f05742bc3105742bc39b10728311b052311b60572311b4b0572311beb0575b2311b057239b11b05723174f1b0573af2311b057231ec1b05729c311b,0x54239b13d057439b14b05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 714 [0x7b7b3e461df00813df001f60f60f0e060ecb004e97f5b0020ecb0e0261df261df0713df0e97f60f5b05b613df07b7b0afecb1e7b3ecb1e7b2ecb1e7b0ecb7b7b,0x2000cfe219e07e7b27b7b5ecdc13df6ecdb13df0ecd60f5b05ba13df0decb35b5ecd913dfcdcbcbbb5b50fbb0ecb5b0025b2cb000e7b83fb5bfb385bae7b7ecb,0xea61dfdd01f1e0eecb25e0123dfa61df1e050fbb1e07bcbcb023df0ecbf13dfdecb6e02e7b2ecb0e07b7b3e051f2e0e13df00e2002202fe0d13df0e9bdd4b01e,0xf08fe210e01edd0cb1e213e0a13df0613df011f11f200fe6c623df7e6c523df6e6c423df6c1e050fbb4e023e032321e00e320080323df09fe0c0f02fe0223df0,0xe01e5b091f91f2b23df00e2151f61e9ba23df9b0e2150fbb3e2104e21817b7b0e21923dfcb22000e60e051f60e21823df06e9bee60723df0e9bdd4b003e2523d,0xf6b00fe0f23df2e36f0c23df6e00e36f2e2782df2ebf2de000f7e036f0e0bb3e020080e0e23df8e0ee60d23df0e9ba70df5b2c23df04fe211e04ba70dfa70df1,0xf90e2df96c2df9982df882df94af3af902f41f41f6b223df6bd13df6bb13df6b713df6b0eac1e02f733df633df533df433df0e50f9333df233df96b133df033d,0xe42020606051f51f0833df2e3bf022006609ba5fa5f5e62a82df25af23bfa5fa5f6e0c13df0813df00e3d1e02f833df2e02ff23dfd23df723df623df02f41f41,0x224483440055003232323df003f03ffe2df03fde2df3050e2551e40e3447e0c1e01e5440e51e41b1e0c933df0c4a7fa7ffc2e05541e240e533ee2df33554e420,0x51e4224e532320e0c0fc0f0201e50e41b260df42440552e03030260df260df55b33df52524e01e5005ea7f00fb3fb300551e20e0554a33df0ea7ffc1e3451e24,0xe46e02f2df001e51e400c33df0933df8e01e53e47c4e0c9e00afe41b3e5a1c3a0e01f2df001e4de50e1b86e5440e540e54c33df4c40ebb2e055442e00f2df025,0xbe55e42e54be01e50]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 := DS WT SP 125 [0x4314beb074d0f23105490f23105780f2310574234af1074bd2310545b231605745b2312b05745b230c105742319d0742839b1054239b1605745b39b10542313d,0x542316eb05742312beb057]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 906 [0x2b4f2df2b01e1b5e43e271df00d33df3e05500a1fa1f45ebeb00550423df0a1f3f2dfa1f05ebeb54d42dffbf405500a1fa1f05ebeb547c8b44f44f40c8b0c8b,0x5f2df2b73b5c33b0e468f1e494a33df44773b3b772b2b73b5c5c3b44f44f44bf44bf1c1c33f33df0552e02b02b0be1bbe41bde4e33df1b41e1b0550a232523df,0xc1e5a0fdc6e0be51e9b2c2c20e06f2df005e53c239f25525b33df0e53e671df77043df1e73b7e40eeb44671df0e48c0e46b0e4ac0e4c5f2e473b3b7623df72b,0x3df0e9bfc2e36e9b4e253f53f7f2df53f9e2df1df2101bc2bc102217c27c18b27b1fb2fb17b25e1b815221820e1b07fe0c043df0e0c2c3c1e052e1b4e0cd33df,0x443df000e1b0ea010343df00c1f05c1e00b1c5c0b3e01e40e040e040e0554243dfa463f63fab0e0400f5c451b1b4400ab35c3cb4ab4abab45e639c34b00fe614,0xc2ccccc1eaba7ca70f17c18ceb543df0eeb1a63f63fa0e4b10e087f0a0e01ea0b7bfbfba5e044aa042e040e0ab3aa8db82dfa0551ea044fbafb1b1b7b1b1b1e0,0xe62e2d82df2002df29eb7f643dfb7febeb6b1acebeb16b8eeb0e4a4a4a0e871dfa4ebc5f3eeb44dbcccc1723df9dab8f2dfab1143df1eeb192e1c82df4a6afa2,0x18b27c17c2217b7b22fb1fbfb227b15e1b44818de213e1b40e2440e1bf3ffcfc06062e0be1b643df2eb71df0f3ff3f006601e1b9bfcfc2823df0f3f9f2dff3f1,0x2802df3cf406605e7b6e1b3e0664943df0ec71dffc40e7b41e1b0e69b9bfcfc20e7b843df7b7b1e1b427af45e639c34bee64743df0e9bfc1e341e1b02bc1bc20,0x4fcf2df04f1e601e1b424cf41ed71dffc668bfc8bfc8bbe1bd71df664a43dfe1fe1f47c8b4d3fd3f41e1b0e62a23df313dfe1fbf2dfe1f28bfcfc21e1bf82df4,0x550a232c23df02bdf2df2b01e40e51ea1e051e233501fe43e1be33dfc43df1b1b04ffcfc06062e0be1bb43df0ef71dffc4004f04f006641e1b9bfcfc2b23df00,0xeeb2e490e4743df0e423f23f443e01e40e04e31e02b02b04451b1b540102b0e0487f87f040ba43df0b40e61f447b7b40efb4003e34c0f040552e02b02b0ae400,0x5b3eeb12b15b2e40e181df44eb2e433131d23df5b2bef2df2b2e10e48af41c1ccc1c4b5b2b2b5b1eebd3fd3f41331b43df081df1e48c8c1e4943df6b1e4acac2,0x2b5b2b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 := DS WT SP 112 [0x2b05423162b057423c2f10574236c10742830c1054230c16054231e0f05742315af057424d3107428314b05423164b0574231051df4b0574236d10574236d14b,0x742831]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 927 [0xfb3fb300551e255831b31e205503232e23df33003df3050e2553e42df3902df320e51e5c533e5a54f5ca1e01e541b1b40ff2df55aa3e55c55c1e00e54e23e5,0x2051b1b441b1b43e55cbbbb1e00e543f1e520e56b0df250552e030306b0df6b0df55e43df52523e0550d43df0e281df2c1e3051e20e01e5008b37c2c7c38b2c,0x53df3b5cf43df5c3b54f54f2c2ca2ca4ec5f3b6b7ac3bac76b3b0e4ebeba95c9cf3bd43df5c93b70fa7c3b7ca8c3b1e5c22552255aa1e5a54f54f20e000f00f,0xb5e55c2b02df20c0e5dc5e0be51e20e5e43df0e53ec5f77153df3e73b3b774a4eb4ebeba4773b3b7f23df7ab103dfab73b5c5c3b092df4aa02dfa473b3b1eab7,0xf0e481dfab47b0e6d7b004ab4834483440cb303cb3ab0e7b0e6d7b0e07d2dfcbac2df301e40e34405fe0c153df0e0c2c5c1e01b1b8e59b2c2c20e0203df001b1,0xe51b0e51e40e51b54480e5553df0e50ab60f05e7b681df681df00453df0ab60f60f4e06c6cbc3008b37cab7c38bab7b7b3e6d7b1e01b353df1b30e04ab4253d,0xdfc02df40ec1f00e7b008b60f02ec2f460f8b60f8b1e55e7b7e57b6e0c653df0e0cab47b0e00f7b4545e5ab2c2cab7b0e00f7b7b1e54abab45e58b0e57c0e57b,0xe4d02df1e494253df441e0b70e6b775c5c7c2fc2f4881df4881df1c1c330b3ec1f00753df01e7b0ec1f40e7b004243df40ec1f07b0eac7b008d2dfcc2df04f42,0xad000b2c2c0b00e3d7e03c052dfe02df3c0020453df0e03e981df77853df71e6b1e42e6b3e4981df0e48c1e6b44653df0e4eb3e47b80df376b0eac6b775c370,0x1e01b953df1b2b0082bfb2bfb2b8d8d008d3002ed4f8d0e7b0e20f7b1e08d3003acf3f02df38d0e7b05fe6c853df0e6c2c0b02e3d6e6c753df6c1e0a0fdc05fe,0xe5de72f6c6cd53df6c6c60f60f020f20f0e7b007cf7cf0c53df0ed4f60f2b20f20f0e7b002b343df0e07cf7cfbc2b005ed4fb53dfd4fa53dfd4f7b7b3e20f7b,0xb8b0e6b7c0e6b1e55e7b7e57b6e0c063df0e0cdd2b1e7b0e5443df7e5f53df8b1e57c7c1e57b0e51b3e51b0e5fb4e53dd39d7b0ec0f7b7b1e50e32b5585e53df,0x40e6b4774a77f80df376b0eac6b779d37192df4a012dfa40e0b76b0eac2e9d761f61fa163df330bf81df0e6b8c3e6b063df0e6beb0e6bac6b6b90e6bc53df0e6,0x9fe0263df1e88f0b3d3dae00e88f0b00e3d7e0292df252df112df86f88f0e0dc04fe0ad0020e0d53df0e05ef81df77263df7acac0e6b774a46b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 := DS WT SP 102 [0x428316054231620f05427b31605423ad160542316e1f05423fb160542316f0f0548b2316054231642f054231cd6054231611f054238c16054231684f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 1093 [0xb1663df0b1ab10b0bdba0bababa0ba11f33df01fe911e8b563df6e8bbb8b8b2e98b9191df98c18c991463df6b0e91acac1e9363df991eb99140f40f0e90e8b99,0x3df4c0ed0f37c31e1d433939233df33303df0e3939d0f3352df3c12df212dfb12df390e8b1c8b1c8b1c338b1c863df8b763df1c8b0e1d2e98b8b98b93e191dfd,0xe8bac0e8bd63dfc63df1e8bb63dfeb1e8bd5fd5f8b8bd0f8b8b0e95e55fa63df55f4b339c55f35f35f1e32c2c4b4b34e55f4c6b3ac3ac36b32e2df3eb4ceb396,0x3e591df001df4b073df0b0b330b0b3a0e3a0ba3a30b939333df33403df0e3939692df3940fa98e8bf63df8b8b40f8b8b91e8b99e63df591df1e8b8c8c1e8b6b0,0xfe9d12df312df991a91df98c18c991473df6b0e91acac1e9373df991eb991d0f49990f90f7c7c3e911c8b1c8b273df1c8b1c173df8b1c118b0e90f98b3e9d0f9,0x6e8b3b0eeb8b8b54f3e8b5e8c6b8b8b3bac76b3b23f8b3be4fe4f8b8b90e8b773df3e8b3ea91dfdbdb673dfdb1ec1573dfa91dfdbdb1c163dfecec2c2c111c00,0x1c8b1c973df8beb23f3eeb8b8bd3fd3f1c1f63df8b763df1c13e8c77873df1e73b1e8cababa73beba3b0e8c7433df7ab503dfab73bebeb3b792df2cae12dfa4c,0x70f1b2fcccc5c9da4fa4f5c7c5c417c14ebf43df0eeb5c5cdbcccc1533df9da4f603dfa4f1b73df1eeb190eeb11bb2df1892df5c1f12df412df12eb2f8ba73df,0x3f2e8b863df8b1083df70f8b6e70f6b8b8b1ac1eeb8b1f4ff4f8b8b90e8bf73df3e8b9eb2fe73dfb2febeb6b1acac0eeb1d73df6bebeb2eb2fc73dfb2f3eeb8b,0xeb8bebeb1c8b3b44f44f1cebeb1c1c8b1c8b1e70f5eeb10b0e70f0b0b5ca2e5c0e70f0b633df0bab703dfab2e1992df5ca022dfa170f2e8b183df2e8beb3e8b6,0xb6b7ac3bac76b3b8b8b3b41c7c3b7c1c4773b3b7733df777f803df77f73bbd2dfebebcb2df3ba92df1c4b122df512df1c2e2df3b94b283df4b9773b3b778b1c7,0x73df2e8bf91df0e6b8c3e6b683df0e6beb0e6be91dfe91df6b6b90e8b583df1e8b6b6b6e14f483df14f383df3e73b3b7777f77f7053df3beb543dfeb3b4e14f3,0xcacac1c273df1c8b1c563df8b3ef91df77783df7acac0e6b775ba70e6b775ba774c9c76b0eac6b1e4b7b92df5ba222dfa5b0e8b72e6b2e8b973df8b761f8b8b1,0xb8c3e6b983df0e6beb0e6b40e6b7c6b4773a0df9c76b0eac6b772c2c7c92df5bab322dfab5b6b6b96b883df6b6b1e0b76b8b1e6b77183df8ba73df1c7c2fc2f1,0xdf6b6b9cd92df9c9ca22df9c5b73b3b7acac1e6b3bebeb3b6b3b8b6bb83df6b6b3b0ea2f573df9c9c0b3e2a1df77a83df3e75bab76b0eac6b775bab72a1df0e6,0x6beb6bca1df3b8c3b8c2e6bacac6b773b3b76b0eac6b6b3bebeb3b6b6bf83df6b46be83df6bd83df6b4773b3b76b0eac6b6b3bcd2dfebebdb2df3b6b3b96bc83,0x2df9c10e0b70e6b77117fcfc2c0e4b1493dfda1df6b6b8c18c8c2e6b0eeb6b140e6b393df6b4190e6b293df6b6b18b0e6b193df6b6b13eca1df3b3b093df3b2e,0xc73dfeb873df893df793df693df593df0ea0f673df073dfa63df663df1e6b2eeb76beb1e6b77cccc70e6b771177cccc16b0eac6b1ebeb11eb2df1e92df9c9cb2,0xff93dfe93dfd93df833df513df2d903df2dce2df3e2dfebebfb2dfc93dfb93dfa93df993dff92df392df452dfc22dfa12df96fa83df2d2d783df483df383dfeb,0xeb2d2d093df2a3df2d2d1a3df0e8c263df2d2d853df153dfebeb043df0a3d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 := DS WT SP 102 [0x74283c1f107428317af074283164f074e5f283107428316af074d1f23105742376f10574235f3105742304f1074287b310574231dd0574fc23105740d231]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 767 [0xa3df525257b7b527b5cb223e10f0e0550c83df0ee5f9b0df37b0e10f333a3df343e32df3435220e055002ee5f20e7b0e10f0e7b2e5cb225cb53652df3b32df32,0xa60f9ca7b0e11f7b5b7a3df5b8ae32dfa85b57b1df9c51a2df5bac32dfa5b05502e10f2e7b2e5b1df0e56a3df05a3df05ee5f7b7b3e10f0e7b5b1df5b1df554,0x9a3df0e405504e7b0e01e5008ba7c5b7ca8b5b5e7bcb1dfcb1df558a3df5a60f60f50e7b51b5b551ba1e05500e83dfab1dfd83df2eab1df5b3e7b2e55ba0e055,0xb1f55ba3df55c55c50e7b4eb1ff83dfb1f4e47b4e452e45eb1f7b0e91f7b7b55c350e4d32df4400e4bc0e4aa3df8b1e47c7c1e41b1b1e4fb1e450e41b3e480e4,0xe24a2df1e210e1b3d2e04e51b1bde0c0e5dc0e51bae0c093df0e0cfc0b00e3d007e5ba3df58a3df550b0bfcfc200e3d001b1b7e5254a3df5222a2df2042df2be,0xf7b7b1e1bca3df5b8a142dfa85b5baa20e605e7b01fe60293df0e9bfc31e7b0e1b0e0bc1bc2008b27c17c2212e7b8820e7b0e1b4e21b40e2142df7e217b7bc,0xe45e1b3e6032327b0ec0f7b7b1e1b3e484da3df0e406605e7bce1b0e01e6008ba7c5b7ca8b5b5e7b3e1b0e0660393df0e0c1dfa5b3e7b3e1b3e60a2c2c27b0e,0x60601e7bbe1b493df2e3c1df0e7b006601e1b9bfcfc27b0e3d7b1e62e25a2df2342df206605e7bbe1b7e47b2e42e1b000e4bc0e4ea3df8b1e47c7c1e47b0e4fb,0xdf2e65b3df14fe62ee04e59b993df0e9b0d0b1e05e55e2006e53e9b4b3df9b1e5a0fdc1e03b3df01e53d01e598f1e5222b3df1b3df1e20b3dffa3df2e2551e7b,0x93df0e9b0d4b0eded04e656e2050e10e58e9b221dc2219b3df00e213dadae6228b3df0e27b3df2210e58ef5f600ad0e600cfe65a93df2ef5f05c1df5c1df06b3,0xa8f3e56550b2c2c0b0e0a03df005e53c6442df65525bb3df0e505fe0cc93df0e0c9b0b1e010fe60e5dc5e00e5811df4e655665566554b0d0d0de6ab3df0e69bb,0x5fe0cd93df0e0c2c0b1e06e0cdb3df0ccb3df0c1e5a0fdc6e00e5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 := DS WT SP 39 [0x7428318af0742801f310742831b0f074283136f07444f2831]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 507) (nx := stop_x_7) (DH stop_P 196 [0xf2c3c0ac1dfac1df04e60c3df0bfe6fb3dffa1df1e6a0fdc1e6eb3df01e63dadce657e68eb4f600ad0e600cfe65e93df2eb4f08c1df8c1df0559e6db3df0ffe6,0x2df61e001fe50a3df1e57f0b1e02e50c3df2e50e57f0b0e0b03df06e67a2df6542df657f0e5dc5e00e55bf3e565520e51c3df0e56c2c2c000fe65f93df0efa1d,0xe66c3df0e65c3df5e606fe03e0c0e5dc1e055bc1df3e0c1a3df0e0cdd0b00e3d007e54c3df53c3df550b0bdddd0b00e3d002e5ab3df3e5252c3df5668a2df684,0xafe6c2a3df0e6cdd0b1e00efe66c0e0dc0e05a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 := (((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6))) ++ ((stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)) ++ ((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ stop_d_8_13))))
theorem stop_l_8 : LN true stop_T 8 stop_d_8 := (LA (LA (LA stop_l_8_0 (LA stop_l_8_1 stop_l_8_2)) (LA (LA stop_l_8_3 stop_l_8_4) (LA stop_l_8_5 stop_l_8_6))) (LA (LA stop_l_8_7 (LA stop_l_8_8 stop_l_8_9)) (LA (LA stop_l_8_10 stop_l_8_11) (LA stop_l_8_12 stop_l_8_13))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 196 = stop_d_8.length := rfl
def stop_d_9_0 := DS WT SP 109 [0x5745b2310574239b10572311b05742311b0570b2310574231b2f0574231cc05742315c0574cb23105742312d0574231a0574231ab057429310574231ac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 196) (nx := stop_x_8) (DH stop_P 971 [0x1ec4f2730df2d8fb8f310df310df417f0ec4f90f465f730df730df405f22404fe8e7f88b8f0e8bc0e8f6fc4f1e87c7c1e89bf7b1e8fbfb1e8c8f0e81b0e8bc3e,0x2f18f40f08f3e40fc6f6d6df7fb6fe9f15f94fa6fe8f0e892f64f64f80e40f885fd9f6d96f6d886f816f876fbc75f76f75f88e7f885eb8f1ec4fb8fb8f6627f6,0xd5f0e87c0e829f7b1e8fbfb1e819f0e81b0e840f2e85e92f1e40f1e92f1af92f1e40fcbf6d6d0af5e92f5e40f7b09f1e6d7bf9f48ff8f1b38f1b28fbbfabf1e9,0xe20f7b46afdf1df1b41b39f68f40e840f76f75f5e66f1ed5f66f66f66fbf61ed5f2cb25af1e66f8f1df2ed5f4afcbcb3afebf222af00fe8dbf3e866f0e8bc0e8,0xfd0fc02df2ed0f4b02df20f20f4a02df902df4802df702df40ebc8d0f1d1d88af4cf20f3cf20f87af8202df8dbf8876f75f885ebc2cfd0f002df5ed0f47b1cf1,0x1df0e8bc0e8612df511df1e87c7c1e8512df7b1e8fbfb1e898f88412df312df1e8212df112df4e85ebc1ed0f1ebc012dfbc1ed0ff02df20f20fe02df1ebcd02d,0xfc12df10fb12df10f81b98f3e1b88202df816f80552e0cbbbbb0811df811df55a12df51b51b09cf0e0812df00550712df2e511df0cbcb051b1b5de80e1b3e881,0xe8422df3e85e83f1e06f5e83f322df83f1b1b4e06f0e1bfb0e1b7bce1b0e81e83f222df2e06f122df10f10f022dff12df2e1be12df2e1b0e69b9baafaaf8d12d,0xdf268f50e1b5ec7f1e6bfbe1bb22df1b1ec7fa22df2e6bf922dfcbcb822df1e1bbe81b7e8722dfc7f1e8bcbc1e86bf0e87c0e8622df7b1e8fbfb2e1b88522df0,0x2df51b51b3e0550032df2ed7f034f34f051b1b00559b9b52f52f8f22df034fe22df34f81b80e1b887af886f84e98f54ed7f57b0fb5fb07b5882d22df248f5c22,0x2023e0660532df2e831df0efb002206e81efb7e8931df0e8bc0e8831df0e87c0e813ffb88432df0e81b0e8332df0e8232df3e80552e0d7f52f52f098f98f5513,0x2df7bf1ee6f3efb1e7bfb32df2ee6f1efba32df932df832df732df7bf45f45f8e6f74f74f8fb13ffbe22df8b12df83cf896f806bb05efb931df931df00632df0,0x2df042df0051f51f884f50f50f84efb8008c12df84cf8d9f813f0e7bbc0e7b84f0e7b7c3e7bf32df0e7b1b0e7be32df0e7bd32df0e7b0efb1ee6f9efb1e7bfc3,0xf7b542df7b442df7b0efb051f50f0fb7b7bfbfb7b7bfbfb7b7bfbfb7b7bfb13f13f00342df084f50f50f07b1efb7b7b0051f51f0242df2e84f7b1efb7b7b0014,0x845e13fd42df13f1e84f1e13fc42df2e84fb42dfa42df942df842df13f51f51f884f50f50f8f22df8d12df88af885f813f51f51f7b84f50f50f7b742df7b642d,0xc0f4acf50e1b452df1b4e5bf4352df23f252df5e23f47b0fb4fb07b4a8facf50e1b05501e23f842df0c0f732dfc0f051b1b542afe8f468f48052dff42dfe42df,0x1b0e69b9b63f63f2942df042df11f832df11f2752df2e1b82e2802df702df294fa6f20552e0c0f44f44f05bf5bf55652df51b51b3e0554552df0e23f44f40c0f,0x5e93f1ee4f5e93fb52df93f1b1b4ee4f0e1bfb0e1b7b00fe1b1e93fa52df2ee4f952df11f11fbcf1ba8f3e1b452df]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 := DS WT SP 61 [0x742831057423120f057427b31054231605742312b0574230c105742314b0574231eb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 196) (nx := stop_x_8) (DH stop_P 593 [0xbd3fd3f2a42df142df91f932df91f21e1b902df42e9f15f4f52df8bf1e1bbcbc1e1be52df4bf1e1b7c7c1e1bd52df7b1e1bfbfb4e1b23f1b1b80e1bc52df0e1b,0xbfb6f05f4ea8f54ef4f57b0fb5fb07b523facf50e1b8562df48f5462df362df855e8bf1e4bfbe1b8bf664262df0e4bfd3f4162df91f91f41b062df2e1b0e69b9,0x7b487b862df7b840552e000f54f54f0a8fa8f55762df51b51b3e0550662df2ef4f000f00f01b062df0e1bacf005501ef4fb42df000fa32df00f051b1b5a02dfe,0xfc1f4b62df1ec2f47b3efb04bcf4781df7bbc4bc7b7b4a62dfc2f0e7b47c7c4e7b962df7b1b41b7b7b4fbfb40c1fc1f01ec2f7b1efb00822df022df043aff7f4,0x922df122df0b02df4afc6f65fe81df0e7bbc0e7b61f0e7b7c3e7be62df0e7b1b0e7b0efb80e7bd62df0e7b0c1fc1f05efb781df781df00c62df00ec2f3e0c1,0xc472df372df272df172df0e61f0fb1e7b2efbe81dfe81df00072df00e61f0fbfb0e7b0087f87f0f62df2e61ffbfb1e7b00162df952df0087f87f01e61f7b1efb,0x2dfa52df552df1ea3fc42df242dfacb32dfac532df032dfa22df222df712dfd02dfc02df8f1df18f08f17f1ea3fa72dfacac972df872df772df672df572df0e7,0x2df7bf72df7b7b005501ea2f7b2efb5b22df1b1b812df57b587be72df7b85e02df5af0afd8f5ea3fd72dfa3fc72dfacacb72df1ea3ff62dfacacb62df662df26,0x82df0e1b05502efb1e7bfbfb1dffb1df55182df51b51b51b1efb1b1bfb1df5bc5bc7b7b5a2f7b7b57c7b7b51b1b0efb00550b72df2ea2f7b2efb51b1b57b7b08,0x660c72df2e1c1df1efb1e1b0e69b9bfcfc27b2efb1b1b229cf2f02df2cbf2582df2c1df1e1bbcbc1e1b1c1df0e1b7c0e1bfb2e1b482df0e1b382df0e1b80e1b2,0xdf1b1b652dfd82dfc82dfb82dfa82df1eb3fd42df342df3dc32df3d632df132df1b1ba12df982df882df782df682df012dffbf1af27f06605efb7e1bfb2e1b00,0x5eb3f1b3d1b182df1eb3ff82df3d3de82df0ebcd72df2eb3f072df3d3dc62df762]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 := (stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9 : LN true stop_T 9 stop_d_9 := (LA stop_l_9_0 stop_l_9_1)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 22 = stop_d_9.length := rfl
def stop_d_10 := DS WT SP 6 [0x574231]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (DH stop_P 45 [0x5ec3f1e7c1ec3fb6fc3f1e7ce9ffbfb15f1ec3f94f2e7ca6ffbfbe8f85fd9f96f86f1ec3f1e7c16f76ffb75ffb27fd8f17f65f05fe7ff6f9bfc8f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 16769711468204067611
def wit : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.or, [0,3]⟩, ⟨.and, [7,4]⟩, ⟨.and, [2,7]⟩, ⟨.or, [6,9]⟩, ⟨.or, [0,1]⟩, ⟨.or, [8,1]⟩, ⟨.not, [9]⟩, ⟨.or, [5,13]⟩, ⟨.not, [12]⟩, ⟨.and, [10,11]⟩, ⟨.or, [16,15]⟩, ⟨.and, [14,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128899__k13

theorem PEqualNP.Outside.V_meta_128899__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16769711468204067611 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16769711468204067611 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128899__k13.upper, PEqualNP.Outside.V_meta_128899__k13.lower⟩
