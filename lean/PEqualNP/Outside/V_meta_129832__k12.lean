import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129832__k12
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
def w1 : Nat := 18374966859414961920
def w2 : Nat := 18446462603027742720
def w3 : Nat := 17361641481138401520
def w4 : Nat := 14757395258967641292
def w5 : Nat := 280375465148160
def w6 : Nat := 18446727516610621680
def w7 : Nat := 3674993371882992384
def w8 : Nat := 723401728380766730
def w9 : Nat := 2459565876494606882
def w10 : Nat := 12297818344407081120
def w11 : Nat := 9847833801217706154
def w12 : Nat := 18374686483949813760
def w13 : Nat := 18446742978492890880
def w14 : Nat := 187647121205930
def w15 : Nat := 12249977906276641280
def w16 : Nat := 15924971278159633664
def w17 : Nat := 18446473641093696010
def w18 : Nat := 2449995581255328256
def w19 : Nat := 11038065953290
def w20 : Nat := 47851476196393130
def w21 : Nat := 12297641735351828480
def w22 : Nat := 264913582878960
def w23 : Nat := 14699973487531969536
def w24 : Nat := 71776119077928960
def w25 : Nat := 9838263505978427528
def w26 : Nat := 11574427654092267680
def w27 : Nat := 18085032171453214960
def w28 : Nat := 14766965554206919918
def w29 : Nat := 8574984534393648896
def w30 : Nat := 18446639212082995360
def w31 : Nat := 6124988953138320640
def w32 : Nat := 12297642465496268970
def w33 : Nat := 18446650250148948650
def w34 : Nat := 18432388630850633676
def w35 : Nat := 1085086035472220160
def w36 : Nat := 2497847057451721386
def w37 : Nat := 12297652773417781770
def w38 : Nat := 18442505391958978800
def w39 : Nat := 3689348595698578176
def w40 : Nat := 3689292520605548544
def w41 : Nat := 18442521884633399280
def w42 : Nat := 17365863605790044400
def w43 : Nat := 14771750482783227084
def w44 : Nat := 71777149870080240
def w45 : Nat := 14771525306237779968
def w46 : Nat := 18374950366740541440
def w47 : Nat := 18446518678120772352
def w48 : Nat := 18446649520004508160
def w49 : Nat := 18374779942438196480
def w50 : Nat := 18446687779573189836
def w51 : Nat := 1080880403494997760
def w52 : Nat := 12250071364765024000
def w53 : Nat := 281105609588650
def w54 : Nat := 12297828652328593920
def w55 : Nat := 48038393173158570
def w56 : Nat := 18446463333172183210
def w57 : Nat := 6125175870115086080
def w58 : Nat := 186916976765440
def w59 : Nat := 12249978636421081770
def w60 : Nat := 18422818335611355050
def w61 : Nat := 6148820867675914240
def w62 : Nat := 15996747397237562624
def w63 : Nat := 18374697522015767050
def w64 : Nat := 17216961135462248174
def w65 : Nat := 15982393049595305420
def w66 : Nat := 17721934948970067440
def w67 : Nat := 1085097073538173450
def w68 : Nat := 3689330050029789730
def w69 : Nat := 18085043209519168250
def w70 : Nat := 6148909172203540560
def w71 : Nat := 13522827173100698538
def w72 : Nat := 18230554734446506224
def w73 : Nat := 14771750688941657340
def w74 : Nat := 18398611856975790080
def w75 : Nat := 18422817605466914560
def w76 : Nat := 17578658688232845552
def w77 : Nat := 3688504376926679856
def w78 : Nat := 6196671613727866880
def w79 : Nat := 18374967589559402410
def w80 : Nat := 12288259087233755784
def w81 : Nat := 11574438692158220970
def w82 : Nat := 9838301035402668714
def w83 : Nat := 12295014589755599520
def w84 : Nat := 72041032660807920
def w85 : Nat := 14771749606609898496
def w86 : Nat := 18374929476019608832
def w87 : Nat := 18446473598144023040
def w88 : Nat := 12297922840961417130
def w89 : Nat := 72056494543077120
def w90 : Nat := 18446500132451983906
def w91 : Nat := 281251638476748
def w92 : Nat := 9570295239278626
def w93 : Nat := 281406257299440
def w94 : Nat := 17654379923751630080
def w95 : Nat := 17294102948594384640
def w96 : Nat := 723390690314813440
def w97 : Nat := 14700029562624999168
def w98 : Nat := 9847871184613059242
def w99 : Nat := 12297829339523361440
def w100 : Nat := 18422537230001766400
def w101 : Nat := 18398892232440938240
def w102 : Nat := 144680345676153346
def w103 : Nat := 16492674420480
def w104 : Nat := 56075093029632
def w105 : Nat := 18298404497500732912
def w106 : Nat := 3689294728218739202
def w107 : Nat := 9799982325021313024
def w108 : Nat := 176609055252640
def w109 : Nat := 37529424241186
def w110 : Nat := 720586935663331840
def w111 : Nat := 18432107379212156928
def w112 : Nat := 18384537154654240546
def w113 : Nat := 2450238573325123328
def w114 : Nat := 18379188984066604800
def w115 : Nat := 280418414821130
def w116 : Nat := 17723071912712929280
def w117 : Nat := 18446556061516125440
def w118 : Nat := 18374873400926579200
def w119 : Nat := 17149969068787297792
def w120 : Nat := 6124999948254600960
def w121 : Nat := 18442240478376099840
def w122 : Nat := 275951648832250
def w123 : Nat := 18446612866753595562
def w124 : Nat := 18389322083230547712
def w125 : Nat := 12295003594639319200
def w126 : Nat := 14771737443262513392
def w127 : Nat := 18446740762289765628
def w128 : Nat := 216176080698999552
def w129 : Nat := 9838263652007315626
def w130 : Nat := 18446744009285042160
def w131 : Nat := 3674937296789962752
def w132 : Nat := 3684563667122271010
def w133 : Nat := 17723336826295808240
def w134 : Nat := 2459528347070365696
def w135 : Nat := 18374967005443850018
def w136 : Nat := 17725886662480691200
def w137 : Nat := 2814792717434890
def w138 : Nat := 2450014272953004800
def w139 : Nat := 16535624093450
def w140 : Nat := 3617008641903833650
def w141 : Nat := 18422818292661682080
def w142 : Nat := 2449995727284216354
def w143 : Nat := 8598779065535889408
def w144 : Nat := 720586978613004810
def w145 : Nat := 48131851661541290
def w146 : Nat := 12297922110816976640
def w147 : Nat := 730144440490
def w148 : Nat := 18374910784321932288
def w149 : Nat := 3689345503322124336
def w150 : Nat := 12249790989299875840
def w151 : Nat := 15986934255957377024
def w152 : Nat := 18446479095702163200
def w153 : Nat := 17577817561837401072
def w154 : Nat := 18377781652132396810
def w155 : Nat := 1083695196212432650
def w156 : Nat := 15987159432502824140
def w157 : Nat := 17207390840222969548
def w158 : Nat := 18422801799987261600
def w159 : Nat := 14719114078010526788
def w160 : Nat := 12321744061030441200
def w161 : Nat := 5787390436101386480
def w162 : Nat := 14771675569963632810
def w163 : Nat := 17361652519204354810
def w164 : Nat := 8598835140628919040
def w165 : Nat := 93458488382720
def w166 : Nat := 1012762419733073422
def w167 : Nat := 18446733014168761840
def w168 : Nat := 270411141019120
def w169 : Nat := 3674974680185315840
def w170 : Nat := 14699992179229646080
def w171 : Nat := 18446499986423095808
def w172 : Nat := 12249966911160360960
def w173 : Nat := 150263725852842
def w174 : Nat := 18374955864298681600
def w175 : Nat := 1224997790627664128
def w176 : Nat := 18446738554676574970
def w177 : Nat := 262705969688302
def w178 : Nat := 18014673391583296000
def w179 : Nat := 47862471312673450
def w180 : Nat := 47851433246720160
def w181 : Nat := 17294087486712115440
def w182 : Nat := 18437172829282500352
def w183 : Nat := 2459002917951119904
def w184 : Nat := 2459565730465718784
def w185 : Nat := 15987177248027172096
def w186 : Nat := 2521771846362145314
def w187 : Nat := 12297679118747181568
def w188 : Nat := 18377501233717575680
def w189 : Nat := 9847683537491853312
def w190 : Nat := 14699974363705298124
def w191 : Nat := 578723590317804042
def w192 : Nat := 18377512271783528970
def w193 : Nat := 2825787833715210
def w194 : Nat := 792363097690933770
def w195 : Nat := 3689329904000901632
def w196 : Nat := 18445320141726740720
def w197 : Nat := 18442510889517118960
def w198 : Nat := 3679778446488187648
def w199 : Nat := 67818908009165040
def w200 : Nat := 17726151576063570160
def w201 : Nat := 14757394382794312704
def w202 : Nat := 3674993517911880482
def w203 : Nat := 6172840429334713770
def w204 : Nat := 6149008514797120170
def w205 : Nat := 14757451334060670924
def w206 : Nat := 17361657973812822000
def w207 : Nat := 12153703156297670816
def w208 : Nat := 9847833792627771560
def w209 : Nat := 15453292334606
def w210 : Nat := 17216945682169913568
def w211 : Nat := 3602934678316659200
def w212 : Nat := 14482108531202509050
def w213 : Nat := 8608480056630015744
def w214 : Nat := 18446705595097537792
def w215 : Nat := 12297791853048793224
def w216 : Nat := 15996504405167767552
def w217 : Nat := 18419899089289257120
def w218 : Nat := 11577242446809702570
def w219 : Nat := 18374697479066094080
def w220 : Nat := 18374966902364634890
def w221 : Nat := 6196765072216249600
def w222 : Nat := 18082228416801733360
def w223 : Nat := 18374874131071019690
def w224 : Nat := 14757432788391882478
def w225 : Nat := 6148914326164296960
def w226 : Nat := 18422724877122972330
def w227 : Nat := 281062659915680
def w228 : Nat := 12297906305337323680
def w229 : Nat := 279207234043376
def w230 : Nat := 9850670704426786
def w231 : Nat := 723671065779961600
def w232 : Nat := 14700027363601743104
def w233 : Nat := 9800113166905048832
def w234 : Nat := 9847908568008412330
def w235 : Nat := 18302612328501211376
def w236 : Nat := 280521494036258
def w237 : Nat := 18446462749056630818
def w238 : Nat := 18374951397532692720
def w239 : Nat := 17654390918867910400
def w240 : Nat := 3746769490960921344
def w241 : Nat := 3674993380472926978
def w242 : Nat := 720856316012199680
def w243 : Nat := 14747824963728362666
def w244 : Nat := 12297906648934707440
def w245 : Nat := 2450145844981181098
def w246 : Nat := 13522808481403021994
def w247 : Nat := 6148914669761680720
def w248 : Nat := 12249977949226314250
def w249 : Nat := 71776995251257548
def w250 : Nat := 18302049378547658992
def w251 : Nat := 47850746051952640
def w252 : Nat := 18082217421685453040
def w253 : Nat := 18443912766842859760
def w254 : Nat := 3675556330426479362
def w255 : Nat := 17365598692207165440
def w256 : Nat := 14757395404996529390
def w257 : Nat := 3684563521093382912
def w258 : Nat := 146932179850101258
def w259 : Nat := 2459530554683556354
def w260 : Nat := 795460421947099914
def w261 : Nat := 17577814263302516976
def w262 : Nat := 3675217672255110912
def w263 : Nat := 18446463633819894000
def w264 : Nat := 3689348801857008432
def w265 : Nat := 15987177093408349404
def w266 : Nat := 17506321826814554866
def w267 : Nat := 2449995589845262850
def w268 : Nat := 144126226175363594
def w269 : Nat := 18374388447579140336
def w270 : Nat := 18446464810640933378
def w271 : Nat := 2373433219341099248
def w272 : Nat := 2521770532102152432
def w273 : Nat := 15983518966682279376
def w274 : Nat := 2459565867904672288
def w275 : Nat := 14771469222554815742
def w276 : Nat := 18230849472282295552
def w277 : Nat := 14771534145280477194
def w278 : Nat := 14757178912874956808
def w279 : Nat := 4268016110923352586
def w280 : Nat := 579286540271356426
def w281 : Nat := 14766965545616985324
def w282 : Nat := 18086439546337095920
def w283 : Nat := 17940916983343804656
def w284 : Nat := 14771750628812115182
def w285 : Nat := 9847836000240962218
def w286 : Nat := 17723342323853948400
def w287 : Nat := 17361646978696541680
def w288 : Nat := 12297820543430337184
def w289 : Nat := 3298534884096
def w290 : Nat := 3684544975424594466
def w291 : Nat := 14757413950665317836
def w292 : Nat := 17216698429492559872
def w293 : Nat := 66992066674950382
def w294 : Nat := 18445883091680293104
def w295 : Nat := 2459563668881416224
def w296 : Nat := 2521734316937904128
def w297 : Nat := 12297818387356754090
def w298 : Nat := 18084767257870336000
def w299 : Nat := 70369817935872250
def w300 : Nat := 579284341248100362
def w301 : Nat := 3675837796813320960
def w302 : Nat := 71776162027601930
def w303 : Nat := 12297791999077681322
def w304 : Nat := 12321567108377804800
def w305 : Nat := 71776849222369450
def w306 : Nat := 3674990073348108288
def w307 : Nat := 18446730815145505776
def w308 : Nat := 48131808711868320
def w309 : Nat := 9847963912957001472
def w310 : Nat := 18384256633160204288
def w311 : Nat := 18436892453817352192
def w312 : Nat := 18446741810261786096
def w313 : Nat := 17509978793899454704
def w314 : Nat := 18377781609182723840
def w315 : Nat := 3674939495813218816
def w316 : Nat := 14771750491373161678
def w317 : Nat := 18443928228725128960
def w318 : Nat := 6125165905790957040
def w319 : Nat := 3746751529407685290
def w320 : Nat := 18230567928586042608
def w321 : Nat := 14771803465499802876
def w322 : Nat := 8574853692509913088
def w323 : Nat := 130841883735808
def w324 : Nat := 11577242403860029600
def w325 : Nat := 18442519685610143216
def w326 : Nat := 18442518586098515184
def w327 : Nat := 17216958927849057516
def w328 : Nat := 17506319619201364208
def w329 : Nat := 15925007493323881968
def w330 : Nat := 1080880446444670730
def w331 : Nat := 15987163847729205456
def w332 : Nat := 18446743665687658400
def w333 : Nat := 104453604663040
def w334 : Nat := 9847833655188818056
def w335 : Nat := 3689294719628804608
def w336 : Nat := 17940925822386501882
def w337 : Nat := 3689295819140432640
def w338 : Nat := 14902075604643794638
def w339 : Nat := 14757958217511128270
def w340 : Nat := 3746715657840820746
def w341 : Nat := 15996729581713214668
def w342 : Nat := 4254277713131092746
def w343 : Nat := 6196760605450260720
def w344 : Nat := 3722844848079385514
def w345 : Nat := 225322574335214
def w346 : Nat := 18398876083363901520
def w347 : Nat := 18014662396467015680
def w348 : Nat := 13522676909374845696
def w349 : Nat := 6149085781258793200
def w350 : Nat := 3675143635608845226
def w351 : Nat := 18374963560880077824
def w352 : Nat := 17433700174704734704
def w353 : Nat := 18446465901562626816
def w354 : Nat := 14771805681702928128
def w355 : Nat := 3689347710935314994
def w356 : Nat := 72057525335228400
def w357 : Nat := 2497846473336168994
def w358 : Nat := 768437724664957450
def w359 : Nat := 1080863910820577280
def w360 : Nat := 18446743854666219468
def w361 : Nat := 12321754755499010730
def w362 : Nat := 8598904753458868816
def w363 : Nat := 9847927259706088874
def w364 : Nat := 12297827140500105376
def w365 : Nat := 12297677606918693024
def w366 : Nat := 15963252424757009792
def w367 : Nat := 9847868985589803178
def w368 : Nat := 9847693063729318058
def w369 : Nat := 13522816135034745248
def w370 : Nat := 12297911802895463840
def w371 : Nat := 9178065605807245834
def w372 : Nat := 17942324358227685616
def w373 : Nat := 9871759509251131640
def w374 : Nat := 12297255394453528736
def w375 : Nat := 18446498818191991024
def w376 : Nat := 18374966868004896514
def w377 : Nat := 18374964660391705856
def w378 : Nat := 15987178141380369872
def w379 : Nat := 2521772739715343090
def w380 : Nat := 14771750620222180588
def w381 : Nat := 17077544925043597472
def w382 : Nat := 9847270851264153770
def w383 : Nat := 3675208876162086656
def w384 : Nat := 18446464802050998784
def w385 : Nat := 18302347414918332416
def w386 : Nat := 4254223837061319178
def w387 : Nat := 14915651532413143562
def w388 : Nat := 15996747380057693436
def w389 : Nat := 18230273259469730032
def w390 : Nat := 15925006462531730688
def w391 : Nat := 14771469213964881148
def w392 : Nat := 18446464845000671754
def w393 : Nat := 216184919741696778
def w394 : Nat := 14771750637402049776
def w395 : Nat := 12137577581322
def w396 : Nat := 18157089765507920112
def w397 : Nat := 13522815035523117216
def w398 : Nat := 18446728616122249712
def w399 : Nat := 18374669922555916528
def w400 : Nat := 17221730825494585584
def w401 : Nat := 14771790219820658928
def w402 : Nat := 13522826073589070506
def w403 : Nat := 6148910271715168592
def w404 : Nat := 3674992272371364352
def w405 : Nat := 14771746282305210618
def w406 : Nat := 8598905852970496848
def w407 : Nat := 2449996680766956288
def w408 : Nat := 14771750697531591934
def w409 : Nat := 3679778515207664400
def w410 : Nat := 18446593444911478528
def w411 : Nat := 9871608910517829632
def w412 : Nat := 9871759028214794376
def w413 : Nat := 18446724286795214336
def w414 : Nat := 261683767471616
def w415 : Nat := 1225259474395135744
def w416 : Nat := 17216960113260031488
def w417 : Nat := 18446463625229959406
def w418 : Nat := 12297827174859843752
def w419 : Nat := 11601167776886005920
def w420 : Nat := 17364456230906163440
def w421 : Nat := 18446729724223812338
def w422 : Nat := 2207613190658
def w423 : Nat := 18374862405810298880
def w424 : Nat := 71776806272696480
def w425 : Nat := 360568345738673920
def w426 : Nat := 274877907008000
def w427 : Nat := 18446463676769566970
def w428 : Nat := 18374691981507953920
def w429 : Nat := 70644695842880250
def w430 : Nat := 12153711995340368042
def w431 : Nat := 14766965408178031820
def w432 : Nat := 144117387132666368
def w433 : Nat := 3530875984750326016
def w434 : Nat := 15972822754356026794
def w435 : Nat := 18422537960146206890
def w436 : Nat := 14766740231632584704
def w437 : Nat := 70369774986199280
def w438 : Nat := 6149101243141062400
def w439 : Nat := 6148831905741867530
def w440 : Nat := 2497808943911927808
def w441 : Nat := 2449996311399768746
def w442 : Nat := 18432372086636605632
def w443 : Nat := 14355429974016048
def w444 : Nat := 13522620834281816064
def w445 : Nat := 206338818882474
def w446 : Nat := 18446481294725419264
def w447 : Nat := 17221483504097755136
def w448 : Nat := 17867452014405218544
def w449 : Nat := 868913253308104704
def w450 : Nat := 18230289820863627264
def w451 : Nat := 1085089334007104256
def w452 : Nat := 3459029428208726256
def w453 : Nat := 4543906625191097088
def w454 : Nat := 723407225938906890
def w455 : Nat := 3684563658532336416
def w456 : Nat := 18374961361856821760
def w457 : Nat := 71777192819753210
def w458 : Nat := 18398892576038322000
def w459 : Nat := 12249983403834781440
def w460 : Nat := 71777201409687804
def w461 : Nat := 12249802027365829130
def w462 : Nat := 2459584568192283426
def w463 : Nat := 18432385332315749580
def w464 : Nat := 14699973539071577100
def w465 : Nat := 47850789001625610
def w466 : Nat := 12252616777133591050
def w467 : Nat := 2459566460610159274
def w468 : Nat := 724809103264647690
def w469 : Nat := 2464350951099802146
def w470 : Nat := 15925008661554986752
def w471 : Nat := 18374723867345166848
def w472 : Nat := 18375529817958448898
def w473 : Nat := 18301784464964780032
def w474 : Nat := 17364456273855836410
def w475 : Nat := 4222124651642880
def w476 : Nat := 1085102528146640640
def w477 : Nat := 18446462645977415690
def w478 : Nat := 18446731983376610560
def w479 : Nat := 17216923606038006988
def w480 : Nat := 14355223815585792
def w481 : Nat := 18432332555757604044
def w482 : Nat := 3616445683360346672
def w483 : Nat := 264569985495200
def w484 : Nat := 868084281670110734
def w485 : Nat := 9800057091812019200
def w486 : Nat := 13527593556008217258
def w487 : Nat := 6147507294877799760
def w488 : Nat := 12731870419501494448
def w489 : Nat := 17072280789786094828
def w490 : Nat := 3038287259199220266
def w491 : Nat := 12153149036796881064
def w492 : Nat := 5787213827046133840
def w493 : Nat := 3472328296227680304
def w494 : Nat := 18229723555195321596
def w495 : Nat := 15972822711406353824
def w496 : Nat := 12153711952390695072
def w497 : Nat := 72055326311972336
def w498 : Nat := 8598790103601842698
def w499 : Nat := 14771803482679672064
def w500 : Nat := 9847868976999868584
def w501 : Nat := 9871889285982977792
def w502 : Nat := 14754071589934923248
def w503 : Nat := 15972822024211586304
def w504 : Nat := 18302626622152375792
def w505 : Nat := 2305879224914813168
def w506 : Nat := 2521736558910833162
def w507 : Nat := 2450201189929770240
def w508 : Nat := 15987213463191420400
def w509 : Nat := 72057181737844640
def w510 : Nat := 269423298540810
def w511 : Nat := 18398622895041743370
def w512 : Nat := 14699758017612613640
def w513 : Nat := 3674939504403153410
def w514 : Nat := 3677754288530653706
def w515 : Nat := 14700028394393894384
def w516 : Nat := 72046530218948080
def w517 : Nat := 14771768298307575040
def w518 : Nat := 17866044639521337584
def w519 : Nat := 8608386598141633024
def w520 : Nat := 8584554683604039424
def w521 : Nat := 8574984680422536994
def w522 : Nat := 17213005032495046880
def w523 : Nat := 15934541573398912290
def w524 : Nat := 2521771700333257216
def w525 : Nat := 18443068341912531184
def w526 : Nat := 18446164566657069296
def w527 : Nat := 15986971785381618210
def w528 : Nat := 15987199169540255984
def w529 : Nat := 9847684267636293802
def w530 : Nat := 12297820552020271778
def w531 : Nat := 3689348733137531680
def w532 : Nat := 17726063271535943840
def w533 : Nat := 18443824462315233440
def w534 : Nat := 18419992547777639840
def w535 : Nat := 14468034782363699450
def w536 : Nat := 17657194716469064970
def w537 : Nat := 3677808164600427274
def w538 : Nat := 12297642422546596000
def w539 : Nat := 3675556321836544768
def w540 : Nat := 17723082950778882570
def w541 : Nat := 71787157143882250
def w542 : Nat := 3688785645745025792
def w543 : Nat := 9991951188350372522
def w544 : Nat := 8646667194983195136
def w545 : Nat := 8622836010590042026
def w546 : Nat := 8646760653471577856
def w547 : Nat := 6196858530704632320
def w548 : Nat := 3746750799263244800
def w549 : Nat := 3675068138673698560
def w550 : Nat := 15991963344834584046
def w551 : Nat := 9819122915499870276
def w552 : Nat := 15996748273410891212
def w553 : Nat := 868085381181738766
def w554 : Nat := 218990873416434442
def w555 : Nat := 18422807297545401760
def w556 : Nat := 12317521936378798320
def w557 : Nat := 5787302131573760160
def w558 : Nat := 361706383223360010
def w559 : Nat := 15987212415219399932
def w560 : Nat := 8598816448931242496
def w561 : Nat := 14757320346148047018
def w562 : Nat := 18374956551493449120
def w563 : Nat := 6148997476731166880
def w564 : Nat := 18374863093005066400
def w565 : Nat := 18374780672582636970
def w566 : Nat := 18446639555680379120
def w567 : Nat := 18374956895090832880
def w568 : Nat := 1080874948886530570
def w569 : Nat := 3616446782871974704
def w570 : Nat := 2241972929034
def w571 : Nat := 17508571419015573744
def w572 : Nat := 2497844815478792352
def w573 : Nat := 2497846327307280896
def w574 : Nat := 15948895895271365712
def w575 : Nat := 9799983055165753514
def w576 : Nat := 18446474740605324042
def w577 : Nat := 13522632971859397386
def w578 : Nat := 17221745187865226752
def w579 : Nat := 8598909907419625216
def w580 : Nat := 14771581381330809600
def w581 : Nat := 2449960396883231232
def w582 : Nat := 9847692376534550538
def w583 : Nat := 12295012390732343456
def w584 : Nat := 9838298836379412650
def w585 : Nat := 18422713839057019040
def w586 : Nat := 12249967598355128480
def w587 : Nat := 72052070726761210
def w588 : Nat := 15924970178648005632
def w589 : Nat := 47861784117905930
def w590 : Nat := 71793642544500720
def w591 : Nat := 14766965416767966414
def w592 : Nat := 15986895618431573212
def w593 : Nat := 795741896923876106
def w594 : Nat := 12297735923984651690
def w595 : Nat := 18446478056320077326
def w596 : Nat := 18374705175647490304
def w597 : Nat := 67253750442421998
def w598 : Nat := 17216699451694776558
def w599 : Nat := 17149970090989514478
def w600 : Nat := 1081443362038484738
def w601 : Nat := 18384537008625352448
def w602 : Nat := 1085088243085410818
def w603 : Nat := 71776265106817058
def w604 : Nat := 14772032181098302720
def w605 : Nat := 18446737480934750720
def w606 : Nat := 18085042135777344000
def w607 : Nat := 18084768331612160250
def w608 : Nat := 18014674465325120250
def w609 : Nat := 18443647853259980800
def w610 : Nat := 18288271243717967308
def w611 : Nat := 792352059624980480
def w612 : Nat := 18302009641510227148
def w613 : Nat := 262559940800204
def w614 : Nat := 275908699159280
def w615 : Nat := 14757319616003606528
def w616 : Nat := 13489312229022214656
def w617 : Nat := 9800019708416666112
def w618 : Nat := 12614488001201809920
def w619 : Nat := 11529401965729589760
def w620 : Nat := 12321754025354570240
def w621 : Nat := 14738310889611001770
def w622 : Nat := 18446479138651836170
def w623 : Nat := 18422553765625859850
def w624 : Nat := 17339139675023015850
def w625 : Nat := 22782911724974320
def w626 : Nat := 14757451480089559022
def w627 : Nat := 56221121917730
def w628 : Nat := 17361658016762494970
def w629 : Nat := 3727573847591551146
def w630 : Nat := 1130122761900851370
def w631 : Nat := 176952652636400
def w632 : Nat := 8589302374813881600
def w633 : Nat := 6849787018337015040
def w634 : Nat := 6144317044709195724
def w635 : Nat := 6147694899049332720
def w636 : Nat := 18432294880304474760
def w637 : Nat := 18442428082547632800
def w638 : Nat := 71963766199134890
def w639 : Nat := 14699898720741263360
def w640 : Nat := 14700010870927322624
def w641 : Nat := 17294097451036244480
def w642 : Nat := 67730947078922480
def w643 : Nat := 187501092317832
def w644 : Nat := 18432201129758315844
def w645 : Nat := 187604171532960
def w646 : Nat := 18442334280461866320
def w647 : Nat := 15924952586461957120
def w648 : Nat := 14719113785952750592
def w649 : Nat := 17207409531920646092
def w650 : Nat := 18082233914359873520
def w651 : Nat := 720592433221472000
def w652 : Nat := 15948877959487933440
def w653 : Nat := 12288352837779914700
def w654 : Nat := 12295108391841366000
def w655 : Nat := 38113539793578
def w656 : Nat := 18446650104120060552
def w657 : Nat := 17723060866057041396
def w658 : Nat := 9757796331596458
def w659 : Nat := 12297829236444146312
def w660 : Nat := 12297641881380716578
def w661 : Nat := 12288259233262643882
def w662 : Nat := 17362485906068730096
def w663 : Nat := 6125026336533673728
def w664 : Nat := 47888859591746218
def w665 : Nat := 12249978052305529378
def w666 : Nat := 795740797412248074
def w667 : Nat := 8574947150998295808
def w668 : Nat := 11719105792155230368
def w669 : Nat := 12259548055487031808
def w670 : Nat := 2497809674056368298
def w671 : Nat := 18446650207199275680
def w672 : Nat := 15986896717943201244
def w673 : Nat := 9838826464521914506
def w674 : Nat := 3002396888967850
def w675 : Nat := 12297641778301501450
def w676 : Nat := 12295014632705272490
def w677 : Nat := 14758239683897969868
def w678 : Nat := 18446639255032668330
def w679 : Nat := 11577253441925982890
def w680 : Nat := 12297652730468108800
def w681 : Nat := 720763587668257450
def w682 : Nat := 12249801984416156160
def w683 : Nat := 2531904945526088226
def w684 : Nat := 6845564893685372160
def w685 : Nat := 12252792656044403200
def w686 : Nat := 768427416743444650
def w687 : Nat := 1083689698654292490
def w688 : Nat := 45212605339443360
def w689 : Nat := 6147501797319659600
def w690 : Nat := 9838262921862875136
def w691 : Nat := 15987178124200500684
def w692 : Nat := 13527612247705893802
def w693 : Nat := 9838300889373780616
def w694 : Nat := 11574438649208548000
def w695 : Nat := 9799982909136865416
def w696 : Nat := 11529391657808076960
def w697 : Nat := 6144129543616877892
def w698 : Nat := 12659524727630441130
def w699 : Nat := 18446744069414584320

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
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w25,w64,w3],[w0,w4,w266],[w0,w488,w4],[w0,w489,w3],[w490,w4,w3],[w491,w4,w3],[w140,w0,w3],[w8,w492,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w25,w0,w4,w3],[w0,w4,w64,w3],[w9,w0,w4,w3],[w26,w0,w4,w3],[w0,w4,w3,w69],[w8,w0,w4,w3],[w493,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 781386458359925464
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16,64,128,512,2048]
def s2_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := [[w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [45024]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 12609145457021333244
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s4_QM : List Nat := [1,2,256,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1]]
def s4_d_3 : List (List Nat) := [[w31,w4,w3,w1],[w0,w3,w494,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 4 [12816]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 10002647400676625104
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[4,6,7,9,11,15],[0,1,2,3,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,64,128,512,2048,32768]
def s5_QM : List Nat := [1,2,4,8,32,256,1024,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [45024]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 12316407014408104684
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s6_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 772942080207620794
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,128,512,2048]
def s7_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 10014469530089851642
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s8_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 16918593107414149834
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s9_QM : List Nat := [1,4,16,32,256,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 9847962401128512928
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (217020518514230019,5,[0,4,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (56294136361779,3,[2,3,0],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (12297829382473034410,5,[1,2,4,3],false) := mkSlice (w := 1) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (1080880403494997760,3,[4,0,1],true) := mkSlice (w := 8) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_11 : SliceProp true s10_R s10_T (18374966859414961920,4,[4,2,0,1],true) := mkSlice (w := 8) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_12 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_13 : SliceProp true s10_R s10_T (281470681808895,4,[3,2,0,1],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(217020518514230019,5,[0,4,3],false),(56294136361779,3,[2,3,0],false),(3689348814741910323,6,[0,2,3,4],false),(2459565876494606882,3,[2,4,3],false),(12297829382473034410,5,[1,2,4,3],false),(868082074056920076,3,[0,3,4],false),(723401728380766730,3,[1,4,3],false),(1085102592571150095,6,[0,1,3,4],false),(1080880403494997760,3,[4,0,1],true),(3472328296227680304,3,[0,3,4],false),(14757395258967641292,4,[0,3,2,4],false),(18374966859414961920,4,[4,2,0,1],true),(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[3,2,0,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_13
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[]),(2,[]),(3,[]),(0,[(0,0,2),(1,3,1)]),(2,[(2,0,3),(1,4,2)]),(0,[(1,1,2),(0,3,0)]),(4,[(1,1,2)]),(0,[]),(0,[(0,0,1)]),(5,[]),(0,[(2,0,2)]),(0,[(3,0,2)]),(6,[]),(7,[(0,0,2),(3,4,3)]),(0,[(2,0,1),(3,3,2)]),(8,[]),(0,[(0,1,2),(3,3,0)]),(7,[]),(4,[(3,0,3)]),(0,[(1,0,1)]),(9,[]),(10,[]),(2,[(2,0,2)]),(4,[]),(2,[(2,2,3)]),(2,[(1,2,3)]),(0,[(0,0,2)]),(2,[(0,0,2)]),(0,[(1,1,2)]),(2,[(2,0,3),(3,4,2)]),(0,[(2,1,2)]),(11,[]),(12,[]),(7,[(0,0,3)]),(13,[]),(2,[(2,0,3)]),(0,[(3,0,1),(3,3,2)]),(0,[(3,0,1)]),(7,[(2,0,3)]),(0,[(2,0,1)]),(0,[(0,1,2)]),(7,[(2,2,3)]),(7,[(0,2,3)]),(7,[(0,0,2),(1,4,3)]),(0,[(1,0,2),(2,3,1)]),(7,[(0,0,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,3,1)]),(0,[(3,0,1),(1,3,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,7,8,10,11,12,13,14,15,17,19,21,23,27,31],[0,1,2,3,4,6,9,16,18,20,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,128,256,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,134217728,2147483648]
def s10_QM : List Nat := [1,2,4,8,16,64,512,65536,262144,1048576,16777216,33554432,67108864,268435456,536870912,1073741824]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 50 50 65535 15 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[8,24,22,33,32,2,18,35,3,13,1,16,10,21,7,19],[0,25,42,9,11,50,51,26,43,28,39,23,34,52,53,36],[46,12,20,58,546,55,54,221,59,545,56,57,61,533,547,60],[30,44,62,27,40,1003,220,66,77,85,219,238,69,92,226,65],[70,222,544,67,68,128,29,41,94,148,420,449,71,73,84,86],[89,149,214,287,570,79,81,87,88,452,549,75,90,111,113,116],[124,130,272,273,291,298,507,31,959,1408,82,93,95,115,233,280],[288,289,295,374,378,464,505,543,565,571,595,1016,1204,1373,1407,74],[78,91,107,108,117,129,178,179,185,200,217,225,246,251,266,271],[285,286,292,321,344,347,385,395,402,416,429,430,431,433,441,442],[444,535,542,569,578,645,968,1035,1347,1689,64,80,83,4,98,110],[114,118,120,126,146,150,186,188,190,199,207,209,216,224,15,230],[234,235,267,268,276,277,278,281,293,294,301,303,304,317,322,334],[337,415,419,423,436,439,440,451,457,458,492,514,515,550,551,552],[553,556,1036,1406,63,72,76,5,97,101,104,106,112,119,121,134],[137,154,162,177,194,215,14,229,243,252,254,262,274,275,279,284],[290,296,316,320,325,330,331,338,342,357,367]]
def s10_d_2 : List (List Nat) := [[w5,w18,w10],[w10,w16,w12],[w11,w17,w13],[w19,w5,w11],[w5,w18,w207],[w0,w62,w17],[w10,w495,w2],[w227,w18,w10],[w10,w62,w2],[w5,w362,w6],[w5,w363,w6],[w5,w18,w228],[w496,w62,w2],[w229,w0,w62],[w230,w9,w10],[w0,w16,w63],[w10,w16,w74],[w364,w16,w12],[w497,w0,w16],[w365,w16,w12],[w84,w70,w16],[w5,w267,w10],[w10,w366,w12],[w308,w9,w10],[w8,w231,w11],[w11,w75,w17],[w71,w85,w17],[w498,w11,w1],[w11,w63,w1],[w367,w17,w13],[w0,w499,w17],[w368,w17,w13],[w0,w232,w63],[w500,w63,w1],[w19,w5,w208],[w5,w7,w369],[w19,w233,w11],[w5,w7,w370],[w19,w5,w234],[w5,w268,w11],[w8,w11,w309],[w371,w11,w13],[w5,w11,w167],[w168,w11,w13],[w5,w169,w10],[w10,w170,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 46 = s10_d_2.length := rfl
def s10_d_3_0 : List (List Nat) := [[w18,w10,w1,w2],[w5,w18,w0,w6],[w0,w62,w3,w2],[w10,w16,w1,w2],[w0,w16,w12,w6],[w9,w10,w12,w1],[w5,w9,w10,w1],[w11,w1,w2,w17],[w19,w11,w1,w2],[w8,w11,w2,w13],[w5,w8,w11,w2],[w14,w5,w11,w3],[w5,w11,w0,w6],[w29,w501,w0,w3],[w5,w29,w0,w372],[w29,w0,w17,w13],[w19,w5,w29,w0],[w29,w15,w10,w2],[w29,w0,w56,w6],[w5,w29,w0,w27],[w5,w29,w10,w0],[w20,w25,w17,w13],[w25,w0,w63,w1],[w19,w5,w20,w25],[w5,w25,w15,w10],[w5,w179,w25,w6],[w5,w373,w0,w6],[w5,w0,w28,w6],[w209,w5,w7,w0],[w7,w10,w119,w2],[w5,w7,w0,w269],[w5,w7,w10,w64],[w5,w7,w0,w210],[w5,w10,w4,w119],[w5,w18,w10,w4],[w230,w0,w4,w6],[w11,w105,w1,w2],[w7,w10,w16,w2],[w0,w502,w1,w2],[w10,w4,w16,w12],[w40,w10,w1,w90],[w10,w4,w86,w2],[w5,w9,w80,w6],[w5,w9,w10,w34],[w9,w10,w1,w111],[w91,w9,w10,w1],[w9,w374,w1,w2],[w5,w9,w11,w6],[w9,w207,w1,w2],[w5,w9,w7,w10],[w9,w10,w1,w270],[w18,w10,w16,w2],[w5,w18,w9,w10],[w5,w11,w3,w171],[w5,w18,w11,w6],[w18,w207,w1,w2],[w5,w18,w0,w235],[w5,w18,w0,w30],[w5,w18,w26,w21],[w26,w0,w62,w2],[w18,w0,w17,w13],[w19,w5,w18,w0],[w8,w0,w62,w2],[w5,w18,w0,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_0 : LevelN true s10_T 3 s10_d_3_0 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 27 [3187471749469678507,12338786193048866364,12370311392312212526,11250748]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_1 : List (List Nat) := [[w0,w503,w3,w2],[w5,w18,w10,w3],[w5,w18,w10,w0],[w5,w18,w10,w6],[w18,w10,w141,w2],[w18,w120,w10,w2],[w18,w10,w12,w1],[w18,w10,w2,w13],[w5,w18,w10,w1],[w5,w18,w10,w2],[w5,w18,w10],[w362,w1,w2,w6],[w5,w18,w70,w6],[w0,w62,w2,w6],[w5,w18,w88,w6],[w5,w18,w32,w6],[w22,w0,w62,w2],[w0,w62,w504,w2],[w505,w0,w62,w2],[w5,w363,w3,w2],[w9,w10,w12,w112],[w9,w10,w1,w310],[w236,w9,w10,w1],[w230,w9,w0,w6],[w9,w10,w1,w237],[w9,w10,w1,w311],[w5,w92,w9,w10],[w9,w10,w16,w12],[w0,w16,w12,w30],[w26,w21,w16,w12],[w506,w0,w1,w2],[w24,w0,w16,w17],[w19,w0,w16,w12],[w22,w78,w0,w16],[w15,w10,w16,w2],[w0,w16,w74,w6],[w20,w10,w16,w2],[w0,w16,w27,w12],[w364,w16,w1,w2],[w0,w16,w12,w312],[w229,w24,w0,w16],[w0,w62,w105,w2],[w365,w16,w1,w2],[w0,w16,w12,w375],[w271,w0,w62,w2],[w0,w16,w313,w12],[w10,w16,w3,w12],[w10,w0,w16,w12],[w10,w16,w12,w6],[w10,w16,w46,w2],[w44,w10,w16,w2],[w172,w10,w16,w2],[w180,w10,w16,w2],[w10,w16,w12,w1],[w10,w16,w12,w2],[w10,w16,w12],[w5,w10,w16,w1],[w24,w10,w16,w2],[w70,w16,w12,w6],[w272,w0,w16,w12],[w84,w0,w16,w2],[w84,w0,w16,w12],[w84,w0,w16,w6],[w0,w16,w238,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_1 : LevelN true s10_T 3 s10_d_3_1 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 47 [15914783803885424124,13031639948670635179,1129484021266315003,17874711938643065780,1124485589429194624,12374710886495621361,89013461171084]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_2 : List (List Nat) := [[w0,w16,w42,w12],[w0,w62,w42,w2],[w0,w62,w181,w2],[w507,w0,w3,w2],[w134,w10,w1,w90],[w9,w10,w135,w2],[w9,w10,w86,w2],[w9,w10,w182,w2],[w113,w9,w10,w2],[w9,w0,w63,w1],[w5,w9,w15,w10],[w9,w10,w1,w56],[w9,w10,w1,w74],[w5,w20,w9,w10],[w183,w10,w1,w2],[w10,w273,w1,w2],[w9,w10,w1,w121],[w93,w9,w10,w1],[w9,w10,w376,w2],[w9,w10,w377,w2],[w5,w9,w10,w46],[w5,w44,w9,w10],[w274,w10,w1,w2],[w10,w378,w1,w2],[w379,w10,w1,w2],[w267,w10,w1,w2],[w5,w9,w172,w10],[w10,w366,w1,w2],[w9,w10,w12,w141],[w227,w9,w10,w1],[w5,w180,w9,w10],[w9,w120,w10,w12],[w5,w9,w10,w12],[w184,w10,w1,w2],[w10,w185,w1,w2],[w186,w10,w1,w2],[w142,w10,w1,w2],[w84,w9,w70,w1],[w5,w9,w228,w1],[w5,w267,w0,w6],[w0,w508,w1,w2],[w7,w0,w17,w13],[w0,w4,w63,w1],[w19,w5,w7,w0],[w5,w15,w10,w4],[w5,w0,w28,w30],[w7,w57,w0,w30],[w14,w11,w1,w30],[w5,w7,w10,w0],[w5,w11,w0,w30],[w509,w0,w4,w30],[w5,w0,w380,w30],[w14,w5,w11,w26],[w5,w7,w26,w187],[w5,w7,w0,w381],[w5,w211,w0,w6],[w122,w11,w1,w6],[w5,w11,w69,w6],[w122,w5,w11,w3],[w5,w0,w212,w6],[w5,w7,w0,w27],[w5,w0,w275,w6],[w11,w3,w1,w87],[w11,w94,w41,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_2 : LevelN true s10_T 3 s10_d_3_2 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 21 [17374625656026608655,1293130184273866666,12370046961480488207,7740]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_3 : List (List Nat) := [[w231,w7,w0,w3],[w11,w1,w17,w6],[w11,w3,w17,w13],[w106,w10,w1,w2],[w19,w5,w11,w3],[w5,w8,w11,w6],[w8,w11,w114,w2],[w8,w11,w95,w2],[w5,w8,w35,w11],[w5,w8,w7,w10],[w5,w8,w7,w81],[w8,w208,w1,w2],[w8,w382,w1,w2],[w8,w11,w276,w2],[w510,w0,w4,w1],[w8,w11,w1,w87],[w8,w11,w136,w1],[w8,w11,w1,w188],[w115,w8,w11,w1],[w137,w11,w94,w2],[w8,w11,w314,w2],[w8,w11,w239,w2],[w5,w96,w8,w11],[w8,w231,w7,w0],[w19,w11,w1,w17],[w8,w11,w17,w13],[w0,w28,w17,w13],[w0,w4,w1,w511],[w7,w0,w75,w17],[w11,w21,w1,w17],[w0,w23,w79,w17],[w14,w11,w1,w17],[w240,w0,w1,w17],[w0,w85,w1,w17],[w0,w23,w63,w1],[w11,w4,w17,w13],[w7,w71,w17,w13],[w11,w1,w17,w47],[w11,w45,w1,w17],[w7,w11,w17,w13],[w11,w0,w17,w13],[w189,w11,w1,w17],[w173,w11,w1,w17],[w11,w1,w17,w13],[w11,w2,w17,w13],[w11,w17,w13],[w5,w11,w2,w17],[w24,w11,w1,w17],[w367,w1,w2,w17],[w315,w0,w17,w13],[w0,w277,w17,w13],[w7,w0,w85,w17],[w0,w85,w17,w13],[w7,w0,w63,w1],[w368,w1,w2,w17],[w383,w0,w17,w13],[w0,w278,w63,w1],[w24,w0,w232,w17],[w106,w0,w63,w1],[w0,w43,w17,w13],[w0,w316,w17,w13],[w0,w43,w63,w1],[w0,w190,w63,w1],[w0,w512,w63,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_3 : LevelN true s10_T 3 s10_d_3_3 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 28 [3399167632519150652,212446312512881392,2279372606819544285,12824878813727885306,65228959871]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_4 : List (List Nat) := [[w513,w0,w63,w1],[w19,w5,w8,w11],[w5,w10,w4,w174],[w19,w5,w7,w10],[w19,w208,w1,w2],[w19,w5,w241,w0],[w19,w5,w0,w28],[w19,w5,w11,w4],[w7,w369,w1,w2],[w19,w5,w7,w71],[w19,w5,w7,w11],[w19,w5,w11,w0],[w19,w11,w1,w123],[w19,w143,w11,w1],[w19,w11,w12,w1],[w19,w11,w2,w13],[w19,w5,w11,w1],[w19,w5,w11,w2],[w19,w5,w11],[w19,w5,w7,w88],[w19,w5,w7,w32],[w5,w370,w4,w1],[w8,w11,w317,w2],[w242,w8,w11,w2],[w8,w11,w116,w13],[w8,w11,w75,w2],[w8,w57,w11,w2],[w5,w8,w11,w21],[w14,w5,w8,w11],[w514,w0,w1,w2],[w279,w11,w1,w2],[w191,w11,w1,w2],[w8,w11,w124,w2],[w8,w11,w97,w2],[w8,w11,w1,w384],[w8,w11,w385,w1],[w8,w71,w85,w2],[w386,w11,w1,w2],[w280,w11,w1,w2],[w5,w8,w11,w47],[w11,w387,w1,w2],[w268,w11,w1,w2],[w5,w8,w11,w45],[w5,w8,w189,w11],[w8,w11,w123,w13],[w173,w5,w8,w11],[w371,w11,w1,w2],[w8,w233,w11,w2],[w8,w143,w11,w13],[w11,w1,w192,w2],[w193,w11,w1,w2],[w5,w8,w11,w13],[w194,w11,w1,w2],[w144,w11,w1,w2],[w5,w268,w7,w0],[w5,w8,w234,w2],[w5,w36,w15,w6],[w5,w107,w15,w10],[w5,w10,w4,w157],[w22,w11,w1,w48],[w5,w11,w3,w48],[w5,w11,w15,w6],[w5,w18,w15,w10],[w195,w10,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_4 : LevelN true s10_T 3 s10_d_3_4 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 35 [17094593205874389375,3187516043754814701,4968257775982092092,5905661374180343855,17748477182638944559,188754450259730]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_5 : List (List Nat) := [[w5,w15,w10,w23],[w5,w7,w15,w10],[w5,w0,w388,w6],[w227,w15,w10,w4],[w5,w138,w0,w6],[w5,w15,w228,w4],[w145,w0,w23,w6],[w5,w0,w243,w6],[w139,w5,w7,w0],[w5,w7,w0,w158],[w5,w7,w0,w196],[w5,w0,w28,w27],[w5,w0,w28,w389],[w5,w10,w0,w28],[w145,w0,w159,w6],[w5,w0,w281,w6],[w308,w0,w4,w6],[w20,w37,w390,w2],[w10,w65,w12,w1],[w5,w10,w65,w1],[w0,w515,w1,w2],[w11,w1,w2,w167],[w168,w11,w1,w2],[w11,w66,w2,w13],[w5,w11,w66,w2],[w5,w7,w0,w167],[w168,w7,w0,w13],[w516,w0,w4,w1],[w5,w11,w3,w117],[w5,w7,w0,w282],[w36,w160,w1,w2],[w31,w10,w23,w12],[w5,w31,w11,w6],[w318,w11,w1,w2],[w5,w7,w0,w160],[w5,w7,w31,w10],[w5,w11,w0,w27],[w5,w0,w391,w27],[w7,w161,w0,w146],[w36,w21,w1,w392],[w5,w7,w0,w283],[w7,w309,w0,w3],[w5,w7,w0,w244],[w22,w7,w0,w146],[w319,w10,w1,w2],[w5,w11,w33,w6],[w22,w11,w33,w13],[w67,w11,w2,w13],[w5,w67,w11,w2],[w169,w10,w1,w2],[w5,w169,w0,w6],[w0,w517,w3,w2],[w5,w0,w162,w6],[w37,w162,w1,w2],[w5,w7,w10,w33],[w10,w170,w1,w2],[w0,w170,w12,w6],[w68,w10,w12,w1],[w5,w68,w10,w1],[w5,w10,w4,w118],[w5,w0,w284,w6],[w14,w5,w7,w37],[w108,w14,w5,w11],[w5,w11,w3,w163]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_5 : LevelN true s10_T 3 s10_d_3_5 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 30 [1129202475187678123,284306360621794290,3187489341961908751,1084826485733145644,1010618621]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_6 : List (List Nat) := [[w10,w23,w49,w2],[w5,w10,w4,w49],[w14,w5,w7,w10],[w19,w14,w5,w11],[w11,w1,w197,w2],[w5,w393,w7,w0],[w14,w233,w11,w3],[w14,w5,w11,w6],[w14,w22,w5,w11],[w14,w5,w234,w3],[w5,w198,w0,w6],[w5,w164,w0,w6],[w36,w10,w12,w1],[w5,w36,w10,w1],[w36,w125,w1,w2],[w5,w7,w0,w72],[w5,w0,w394,w6],[w5,w80,w10,w4],[w5,w0,w73,w6],[w5,w285,w4,w6],[w5,w0,w126,w127],[w5,w7,w0,w235],[w5,w18,w0,w72],[w5,w18,w7,w10],[w395,w5,w7,w0],[w5,w7,w0,w396],[w5,w7,w0,w397],[w5,w7,w0,w398],[w5,w7,w0,w399],[w5,w7,w0,w400],[w5,w175,w7,w10],[w5,w11,w187,w3],[w5,w245,w11,w3],[w5,w11,w0,w72],[w5,w11,w0,w283],[w11,w309,w0,w3],[w233,w11,w0,w6],[w5,w11,w10,w0],[w5,w11,w6,w176],[w19,w5,w11,w6],[w58,w5,w11,w6],[w165,w5,w11,w6],[w11,w37,w2,w13],[w5,w11,w37,w2],[w5,w11,w81,w3],[w5,w11,w54,w3],[w11,w286,w2,w13],[w5,w11,w287,w2],[w5,w7,w288,w3],[w5,w128,w0,w126],[w5,w7,w246,w6],[w5,w98,w3,w47],[w5,w7,w98,w6],[w5,w7,w0,w401],[w5,w7,w207,w0],[w5,w7,w402,w6],[w5,w7,w285,w6],[w5,w7,w288,w6],[w5,w7,w403,w6],[w289,w5,w0,w126],[w227,w7,w10,w0],[w58,w5,w7,w10],[w165,w5,w7,w10],[w5,w404,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_6 : LevelN true s10_T 3 s10_d_3_6 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 29 [12370187311915451423,2239116831630404540,3179810527451007668,1084729934921808956,49661]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_7 : List (List Nat) := [[w5,w0,w405,w6],[w5,w406,w0,w6],[w5,w407,w0,w6],[w5,w7,w99,w6],[w5,w7,w247,w6],[w5,w234,w0,w6],[w5,w7,w0,w228],[w5,w7,w0,w320],[w5,w179,w10,w4],[w5,w248,w10,w4],[w5,w10,w0,w73],[w308,w10,w0,w4],[w5,w10,w0,w281],[w5,w55,w10,w4],[w290,w10,w12,w1],[w5,w10,w291,w1],[w5,w0,w408,w6],[w5,w241,w0,w6],[w19,w5,w0,w73],[w5,w409,w0,w6],[w5,w0,w321,w6],[w5,w99,w4,w46],[w5,w208,w0,w6],[w129,w37,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_7 : LevelN true s10_T 3 s10_d_3_7 := levelStep_fast (nl := 46) (nx := s10_x_2) (decHints s10_P 10 [2243339205154561311,878724489614321]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3 : List (List Nat) := (((s10_d_3_0 ++ s10_d_3_1) ++ (s10_d_3_2 ++ s10_d_3_3)) ++ ((s10_d_3_4 ++ s10_d_3_5) ++ (s10_d_3_6 ++ s10_d_3_7)))
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := (LevelN_append (LevelN_append (LevelN_append s10_l_3_0 s10_l_3_1) (LevelN_append s10_l_3_2 s10_l_3_3)) (LevelN_append (LevelN_append s10_l_3_4 s10_l_3_5) (LevelN_append s10_l_3_6 s10_l_3_7)))
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 472 = s10_d_3.length := by decide +kernel
def s10_d_4_0 : List (List Nat) := [[w18,w0,w1,w2,w6],[w18,w0,w3,w2,w13],[w5,w18,w0,w3,w2],[w0,w16,w1,w2,w6],[w0,w16,w3,w12,w2],[w24,w0,w16,w3,w2],[w9,w10,w1,w2,w6],[w9,w10,w1,w2],[w9,w0,w12,w1,w6],[w5,w9,w0,w1,w6],[w9,w0,w1,w38,w2],[w9,w32,w3,w1,w2],[w9,w0,w42,w1,w2],[w8,w29,w11,w1,w2],[w29,w11,w15,w3,w2],[w8,w11,w1,w2],[w11,w15,w3,w1,w2],[w14,w11,w3,w1,w2],[w11,w0,w1,w2,w6],[w11,w0,w3,w2,w13],[w5,w11,w0,w3,w2],[w29,w98,w3,w1,w2],[w29,w0,w518,w1,w2],[w322,w29,w0,w1,w6],[w322,w29,w0,w3,w13],[w5,w29,w0,w3,w410],[w323,w29,w0,w1,w6],[w323,w29,w0,w3,w13],[w29,w0,w372,w1,w2],[w5,w29,w411,w0,w3],[w29,w0,w1,w2,w17],[w19,w29,w0,w1,w2],[w20,w8,w29,w1,w2],[w8,w29,w0,w2,w13],[w5,w8,w29,w0,w2],[w20,w29,w15,w3,w2],[w29,w0,w3,w2,w48],[w58,w29,w0,w3,w2],[w29,w15,w0,w2,w6],[w29,w0,w3,w2,w56],[w147,w29,w0,w3,w2],[w20,w29,w0,w2,w6],[w29,w0,w27,w1,w2],[w29,w0,w3,w75,w2],[w57,w29,w0,w3,w2],[w5,w29,w21,w0,w3],[w14,w5,w29,w0,w3],[w29,w10,w0,w1,w2],[w29,w0,w12,w1,w6],[w29,w0,w2,w6,w13],[w5,w29,w0,w1,w6],[w5,w29,w0,w2,w6],[w5,w29,w0,w6],[w55,w29,w3,w1,w2],[w29,w0,w1,w38,w2],[w29,w0,w3,w12,w13],[w5,w29,w0,w3,w13],[w29,w54,w0,w3,w2],[w29,w32,w0,w3,w2],[w29,w0,w42,w1,w2],[w20,w25,w1,w2,w17],[w25,w0,w1,w17,w13],[w24,w25,w0,w1,w17],[w19,w20,w25,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 70 [3223658402314763179,18211339445895707819,9046638239919410189,17701872617832402396,15619625960280272886,1092110664111230860,1220774089383186680,6582944306677095885,963785699814768059,2273379864503447839,2]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w19,w25,w0,w12,w1],[w19,w5,w25,w0,w1],[w20,w8,w11,w1,w2],[w20,w8,w25,w2,w13],[w5,w20,w8,w25,w2],[w55,w8,w25,w1,w2],[w8,w213,w0,w1,w2],[w8,w25,w32,w1,w2],[w8,w412,w0,w1,w2],[w519,w0,w3,w1,w2],[w25,w15,w10,w1,w2],[w5,w25,w15,w0,w6],[w213,w15,w0,w3,w2],[w25,w0,w1,w56,w6],[w129,w0,w3,w1,w2],[w14,w5,w20,w25,w3],[w5,w20,w25,w0,w6],[w20,w213,w0,w3,w2],[w5,w25,w0,w27,w1],[w520,w0,w3,w1,w2],[w14,w25,w10,w1,w2],[w521,w0,w3,w1,w2],[w25,w10,w0,w12,w1],[w5,w25,w10,w0,w1],[w213,w0,w1,w2,w6],[w5,w25,w0,w46,w6],[w5,w44,w25,w0,w6],[w179,w25,w1,w2,w6],[w373,w0,w1,w2,w6],[w193,w55,w25,w1,w2],[w25,w125,w0,w1,w2],[w89,w25,w0,w3,w1],[w5,w25,w0,w42,w1],[w25,w324,w0,w1,w2],[w0,w28,w1,w2,w6],[w5,w0,w28,w3,w2],[w209,w7,w0,w1,w2],[w166,w7,w0,w2,w13],[w5,w166,w7,w0,w2],[w7,w0,w3,w2,w413],[w414,w7,w0,w3,w2],[w7,w0,w119,w2,w6],[w7,w0,w269,w1,w2],[w415,w7,w0,w3,w2],[w5,w7,w0,w292,w3],[w177,w5,w7,w0,w3],[w7,w10,w64,w1,w2],[w7,w0,w210,w1,w2],[w5,w7,w0,w64,w6],[w7,w0,w416,w3,w2],[w209,w0,w4,w12,w1],[w209,w5,w0,w4,w1],[w166,w32,w4,w1,w2],[w10,w4,w119,w1,w2],[w5,w0,w4,w119,w6],[w0,w4,w1,w417,w6],[w5,w293,w0,w4,w6],[w5,w0,w4,w269,w1],[w177,w10,w4,w1,w2],[w10,w4,w64,w12,w1],[w5,w10,w4,w64,w1],[w0,w4,w210,w12,w1],[w5,w0,w4,w210,w1],[w0,w4,w522,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 56 [17640916245710428847,17604495373308504865,13911375122231598992,18135717472770260938,17676440511778107138,11671840735324307361,17508623013534432031,9158063381206594895,18095459643596594097,995095]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := [[w18,w10,w4,w1,w2],[w5,w18,w0,w4,w6],[w0,w4,w62,w3,w2],[w0,w4,w12,w112,w6],[w236,w0,w4,w1,w6],[w230,w0,w4,w3,w2],[w0,w4,w1,w237,w6],[w5,w92,w0,w4,w6],[w11,w16,w3,w1,w2],[w7,w0,w105,w1,w2],[w0,w45,w16,w3,w2],[w7,w0,w3,w2,w214],[w7,w0,w16,w2,w6],[w0,w16,w3,w148,w2],[w249,w0,w16,w3,w2],[w0,w16,w76,w1,w2],[w40,w0,w105,w1,w2],[w229,w0,w4,w1,w2],[w10,w4,w16,w1,w2],[w272,w0,w4,w1,w2],[w0,w4,w16,w12,w6],[w11,w3,w1,w2,w90],[w40,w0,w1,w90,w6],[w10,w4,w1,w2,w90],[w8,w0,w4,w135,w2],[w0,w4,w135,w2,w6],[w8,w0,w4,w86,w2],[w0,w4,w86,w325,w2],[w0,w4,w86,w2,w6],[w109,w10,w4,w1,w2],[w7,w0,w250,w1,w2],[w113,w7,w0,w3,w2],[w138,w113,w0,w3,w2],[w8,w9,w80,w1,w2],[w8,w9,w11,w1,w2],[w8,w9,w215,w1,w2],[w191,w9,w0,w1,w2],[w8,w9,w82,w1,w2],[w9,w80,w1,w2,w6],[w9,w80,w3,w2,w13],[w5,w9,w80,w3,w2],[w9,w10,w1,w34,w2],[w5,w9,w0,w34,w6],[w9,w0,w1,w111,w6],[w91,w9,w0,w1,w6],[w9,w0,w1,w294,w2],[w9,w11,w1,w2,w6],[w9,w11,w3,w2,w13],[w5,w9,w11,w3,w2],[w9,w0,w72,w1,w2],[w9,w7,w10,w1,w2],[w5,w9,w7,w0,w6],[w9,w10,w1,w2,w50],[w9,w0,w1,w326,w2],[w191,w9,w82,w1,w2],[w9,w82,w1,w2,w6],[w9,w40,w10,w1,w2],[w9,w10,w1,w2,w127],[w9,w149,w10,w1,w2],[w9,w10,w327,w1,w2],[w295,w9,w10,w1,w2],[w9,w10,w4,w12,w1],[w5,w9,w10,w4,w1],[w9,w418,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_2 : LevelN true s10_T 4 s10_d_4_2 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 50 [17591021725711201055,18167305194899975233,7274352638873116497,284776475375236687,1081974484876131599,18280070138472371197,12662774210974690103,5904239949325405693,2449028453495583]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_3 : List (List Nat) := [[w9,w10,w266,w1,w2],[w9,w0,w1,w270,w6],[w102,w113,w0,w3,w2],[w102,w9,w10,w1,w2],[w0,w16,w216,w3,w2],[w9,w0,w235,w1,w2],[w0,w523,w3,w1,w2],[w18,w0,w105,w1,w2],[w18,w0,w3,w2,w214],[w18,w0,w16,w2,w6],[w18,w0,w250,w1,w2],[w18,w0,w3,w182,w2],[w18,w113,w0,w3,w2],[w18,w9,w10,w1,w2],[w5,w18,w9,w0,w6],[w9,w0,w62,w3,w2],[w8,w18,w11,w1,w2],[w11,w3,w1,w2,w171],[w18,w11,w1,w2,w6],[w18,w11,w3,w2,w13],[w5,w18,w11,w3,w2],[w5,w18,w0,w3,w171],[w18,w0,w235,w1,w2],[w5,w18,w0,w216,w3],[w18,w0,w1,w2,w30],[w18,w26,w21,w1,w2],[w18,w26,w0,w2,w13],[w5,w18,w26,w0,w2],[w18,w0,w1,w2,w17],[w19,w18,w0,w1,w2],[w8,w18,w0,w2,w13],[w5,w8,w18,w0,w2],[w18,w0,w27,w1,w2],[w18,w0,w3,w75,w2],[w18,w57,w0,w3,w2],[w5,w18,w21,w0,w3],[w14,w5,w18,w0,w3],[w18,w10,w3,w1,w2],[w5,w18,w0,w3,w6],[w18,w10,w0,w1,w2],[w18,w10,w1,w2,w6],[w18,w10,w1,w2],[w18,w70,w1,w2,w6],[w18,w0,w12,w1,w6],[w18,w0,w2,w6,w13],[w5,w18,w0,w1,w6],[w5,w18,w0,w2,w6],[w5,w18,w0,w6],[w18,w37,w0,w1,w2],[w22,w18,w0,w2,w13],[w22,w5,w18,w0,w2],[w18,w0,w3,w114,w2],[w18,w0,w95,w3,w2],[w5,w35,w18,w0,w3],[w18,w0,w1,w38,w2],[w0,w62,w3,w1,w2],[w5,w18,w0,w3,w13],[w18,w0,w62,w3,w2],[w0,w62,w3,w2,w13],[w0,w62,w3,w2],[w18,w32,w3,w1,w2],[w5,w18,w88,w3,w2],[w5,w18,w32,w3,w2],[w524,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_3 : LevelN true s10_T 4 s10_d_4_3 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 92 [17416198629332639967,1008436790207717175,6980328072582901606,6980573887836715767,5740695278648167927,5725479618803464887,5184258402272407768,17523413022908989404,2590082362250571607,9168461297917030975,18046169155521948662,9199683118782461709,4323298273524186056,18018821904796803003,5978897129356111780,18139292239753900591,9286202589202863629,1105649059537292788,42234]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_4 : List (List Nat) := [[w18,w0,w42,w1,w2],[w9,w10,w1,w112,w2],[w9,w0,w12,w112,w6],[w9,w0,w1,w310,w6],[w236,w9,w0,w1,w6],[w230,w9,w0,w3,w2],[w9,w0,w1,w525,w2],[w9,w0,w1,w237,w6],[w9,w0,w1,w526,w2],[w9,w0,w1,w311,w6],[w92,w9,w10,w1,w2],[w5,w92,w9,w0,w6],[w0,w16,w328,w1,w2],[w134,w0,w105,w1,w2],[w0,w16,w3,w135,w2],[w0,w16,w3,w86,w2],[w9,w0,w1,w2,w312],[w229,w9,w0,w1,w2],[w9,w0,w313,w1,w2],[w9,w10,w16,w1,w2],[w9,w272,w0,w1,w2],[w9,w0,w16,w12,w6],[w9,w0,w329,w1,w2],[w0,w16,w1,w2,w30],[w26,w21,w16,w1,w2],[w26,w0,w16,w12,w2],[w24,w26,w0,w16,w2],[w0,w16,w1,w2,w17],[w19,w0,w16,w1,w2],[w8,w0,w16,w12,w2],[w24,w8,w0,w16,w2],[w20,w15,w16,w3,w2],[w150,w0,w16,w3,w2],[w78,w0,w16,w3,w2],[w15,w0,w16,w2,w6],[w22,w15,w0,w16,w2],[w251,w0,w16,w3,w2],[w0,w16,w3,w74,w2],[w20,w0,w16,w2,w6],[w22,w20,w0,w16,w2],[w0,w16,w27,w1,w2],[w21,w0,w16,w3,w12],[w0,w16,w3,w79,w2],[w0,w16,w3,w49,w2],[w14,w0,w16,w3,w12],[w296,w0,w105,w1,w2],[w0,w16,w1,w2,w312],[w229,w0,w16,w1,w2],[w0,w16,w105,w12,w2],[w24,w0,w16,w105,w2],[w0,w16,w1,w2,w375],[w271,w0,w16,w12,w2],[w24,w271,w0,w16,w2],[w0,w16,w3,w12,w214],[w0,w16,w313,w1,w2],[w296,w0,w16,w3,w12],[w10,w16,w3,w1,w2],[w0,w16,w3,w12,w6],[w0,w16,w3,w46,w2],[w44,w0,w16,w3,w2],[w10,w0,w16,w1,w2],[w10,w16,w1,w2,w6],[w10,w16,w1,w2],[w70,w16,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_4 : LevelN true s10_T 4 s10_d_4_4 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 88 [14447793311327764284,9286272958014114811,16070547689873300472,18122730813420911488,9286177222119376909,1008103590809089740,17874210564354292952,18257839145839657183,9194085176984930573,4111208948032281593,2261358414683569679,8722900254879164406,17911061375552028895,16111924495319341325,15640434780081486736,17983119504145486047,16071673611523455245,1877432046825549984,1005605497422608319,11592172991523381082,12253724630485437943,222161273594079]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_5 : List (List Nat) := [[w272,w0,w16,w1,w2],[w0,w16,w12,w1,w6],[w0,w16,w12,w2,w6],[w0,w16,w12,w6],[w5,w0,w16,w1,w6],[w24,w0,w16,w2,w6],[w0,w16,w46,w2,w6],[w44,w0,w16,w2,w6],[w37,w0,w16,w1,w2],[w0,w16,w329,w1,w2],[w0,w329,w1,w2],[w22,w0,w16,w12,w2],[w22,w24,w0,w16,w2],[w35,w0,w16,w3,w12],[w0,w16,w1,w38,w2],[w24,w0,w16,w3,w12],[w55,w0,w16,w3,w2],[w0,w16,w12,w38,w2],[w199,w0,w16,w12,w2],[w32,w16,w3,w1,w2],[w0,w16,w42,w1,w2],[w59,w0,w16,w3,w2],[w24,w0,w62,w3,w2],[w0,w16,w62,w3,w2],[w24,w0,w16,w42,w2],[w24,w0,w16,w181,w2],[w0,w527,w3,w1,w2],[w134,w0,w1,w90,w6],[w9,w0,w528,w1,w2],[w134,w9,w10,w1,w2],[w9,w10,w1,w2,w90],[w8,w9,w0,w135,w2],[w9,w0,w135,w2,w6],[w9,w0,w1,w325,w2],[w0,w151,w3,w86,w2],[w8,w9,w0,w86,w2],[w9,w0,w86,w325,w2],[w9,w0,w86,w2,w6],[w109,w113,w0,w3,w2],[w109,w9,w10,w1,w2],[w9,w0,w182,w2,w6],[w22,w9,w0,w182,w2],[w113,w9,w529,w3,w2],[w113,w9,w0,w2,w6],[w22,w113,w9,w0,w2],[w9,w10,w151,w1,w2],[w9,w21,w1,w2,w30],[w9,w10,w1,w2,w30],[w9,w0,w12,w1,w30],[w5,w9,w0,w1,w30],[w9,w21,w10,w1,w2],[w9,w26,w21,w12,w1],[w5,w9,w26,w21,w1],[w9,w0,w1,w217,w2],[w9,w26,w54,w1,w2],[w9,w26,w32,w1,w2],[w9,w419,w0,w1,w2],[w9,w0,w3,w1,w87],[w9,w0,w3,w136,w1],[w8,w183,w0,w1,w2],[w8,w9,w83,w1,w2],[w8,w9,w218,w1,w2],[w8,w9,w10,w1,w2],[w8,w9,w81,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_5 : LevelN true s10_T 4 s10_d_4_5 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 68 [17915565032993562847,11592120243591309837,16111924520576587769,18140693775067774368,10086883874123262477,16121967723608252639,16865413019190822048,18108900145356326447,10439265930859044804,12744987993904760062,1006186038595096053,12745005586030059371,10019937085002812920,16112612644577316175,14952197038257393280,16549114]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_6 : List (List Nat) := [[w8,w9,w0,w1,w87],[w8,w9,w0,w136,w1],[w9,w0,w1,w17,w13],[w24,w9,w0,w1,w17],[w19,w9,w10,w1,w2],[w19,w9,w0,w12,w1],[w19,w5,w9,w0,w1],[w193,w9,w0,w1,w2],[w8,w184,w0,w1,w2],[w8,w9,w32,w1,w2],[w144,w9,w0,w1,w2],[w8,w142,w0,w1,w2],[w9,w0,w252,w1,w2],[w22,w9,w0,w1,w48],[w9,w0,w200,w1,w2],[w22,w9,w78,w0,w1],[w9,w15,w10,w1,w2],[w5,w9,w15,w0,w6],[w9,w0,w420,w1,w2],[w9,w0,w1,w56,w6],[w9,w0,w1,w253,w2],[w9,w0,w1,w74,w6],[w5,w20,w9,w21,w3],[w20,w9,w10,w1,w2],[w5,w20,w9,w0,w6],[w20,w9,w37,w1,w2],[w9,w10,w27,w1,w2],[w9,w0,w27,w12,w1],[w5,w9,w0,w27,w1],[w14,w9,w37,w1,w2],[w14,w9,w10,w1,w2],[w330,w9,w0,w1,w2],[w9,w0,w1,w197,w2],[w183,w0,w1,w2,w6],[w0,w273,w1,w2,w6],[w9,w10,w1,w41,w2],[w9,w0,w1,w121,w6],[w93,w9,w0,w1,w6],[w9,w99,w3,w1,w2],[w9,w0,w1,w152,w6],[w9,w297,w3,w1,w2],[w51,w9,w10,w1,w2],[w35,w9,w10,w1,w2],[w96,w9,w10,w1,w2],[w9,w10,w3,w12,w1],[w5,w9,w10,w3,w1],[w9,w10,w1,w2,w421],[w9,w0,w376,w2,w6],[w9,w0,w377,w2,w6],[w422,w9,w10,w1,w2],[w9,w10,w331,w1,w2],[w9,w10,w0,w12,w1],[w5,w9,w10,w0,w1],[w9,w10,w12,w1,w6],[w5,w9,w10,w1,w6],[w9,w10,w46,w1,w2],[w9,w10,w1,w2,w130],[w103,w9,w10,w1,w2],[w44,w9,w10,w1,w2],[w9,w10,w530,w1,w2],[w9,w172,w10,w1,w2],[w9,w10,w1,w141,w2],[w180,w9,w10,w1,w2],[w9,w120,w10,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_6 : LevelN true s10_T 4 s10_d_4_6 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 82 [18068882470577501311,10439100943260695309,16125133777841224371,1007320590696185264,18140412298714251227,14064649797226265357,868616113830497791,11237537561846071519,1004934979273343199,13897910597929983820,9170157464522722805,16110775235094711804,1007332562389432000,17564284408087596908,1007338175391050765,18212802470961119050,13745232198955323239,15562394949437356019,644787759457149151]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_7 : List (List Nat) := [[w9,w10,w12,w1,w2],[w9,w10,w12,w1],[w9,w10,w1,w2,w13],[w5,w9,w10,w1,w2],[w5,w9,w10,w1],[w24,w9,w10,w1,w2],[w9,w70,w12,w1,w6],[w5,w9,w70,w1,w6],[w84,w9,w0,w1,w2],[w5,w9,w0,w12,w6],[w84,w9,w0,w12,w1],[w84,w9,w0,w1,w6],[w184,w0,w1,w2,w6],[w0,w185,w1,w2,w6],[w9,w32,w1,w2,w6],[w5,w9,w88,w1,w6],[w5,w9,w32,w1,w6],[w5,w9,w0,w46,w6],[w5,w44,w9,w0,w6],[w186,w0,w1,w2,w6],[w142,w0,w1,w2,w6],[w9,w0,w238,w1,w2],[w274,w0,w1,w2,w6],[w0,w378,w1,w2,w6],[w9,w99,w1,w2,w6],[w9,w297,w1,w2,w6],[w379,w0,w1,w2,w6],[w267,w0,w1,w2,w6],[w22,w0,w185,w1,w2],[w22,w9,w32,w1,w2],[w22,w186,w0,w1,w2],[w9,w125,w0,w1,w2],[w9,w0,w42,w12,w1],[w89,w9,w0,w3,w1],[w0,w185,w3,w12,w2],[w89,w9,w0,w3,w2],[w24,w0,w185,w3,w2],[w142,w0,w3,w2,w13],[w5,w9,w0,w42,w1],[w5,w142,w0,w3,w2],[w186,w0,w42,w1,w2],[w186,w0,w181,w1,w2],[w142,w0,w42,w1,w2],[w9,w324,w0,w1,w2],[w7,w0,w1,w2,w17],[w0,w4,w1,w17,w13],[w24,w0,w4,w1,w17],[w19,w7,w0,w1,w2],[w19,w0,w4,w12,w1],[w19,w5,w0,w4,w1],[w8,w7,w11,w1,w2],[w8,w7,w0,w2,w13],[w5,w8,w7,w0,w2],[w8,w39,w0,w1,w2],[w8,w32,w4,w1,w2],[w8,w0,w43,w1,w2],[w150,w0,w4,w1,w30],[w58,w0,w4,w1,w30],[w15,w10,w4,w1,w2],[w5,w15,w0,w4,w30],[w0,w28,w1,w2,w30],[w0,w4,w1,w56,w30],[w0,w4,w1,w74,w30],[w5,w20,w0,w4,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_7 : LevelN true s10_T 4 s10_d_4_7 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 81 [5473983703576781023,17987622627031482591,13833981693269109773,1008741242931842547,16117306704383762359,14415447567297803872,17352615431759372511,16121213186859818253,1008745292226022560,12745180408297086954,1102552824608173040,18397041810121627898,16499147731048128487,16117272528354394335,3221475408494263232,13676460916055280940,18067244670997298636,1008754499377385312,253]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_8 : List (List Nat) := [[w14,w21,w4,w1,w30],[w57,w0,w4,w1,w30],[w7,w21,w0,w1,w30],[w14,w10,w4,w1,w2],[w0,w4,w49,w1,w30],[w14,w10,w4,w1,w30],[w14,w7,w0,w1,w30],[w7,w10,w0,w1,w2],[w10,w0,w4,w12,w1],[w5,w10,w0,w4,w1],[w11,w0,w1,w2,w30],[w7,w0,w12,w1,w30],[w7,w0,w2,w30,w13],[w5,w7,w0,w1,w30],[w5,w7,w0,w2,w30],[w5,w7,w0,w30],[w7,w0,w2,w30,w332],[w333,w7,w0,w2,w30],[w0,w4,w12,w30,w13],[w5,w0,w4,w12,w30],[w55,w0,w4,w1,w30],[w0,w4,w12,w30,w332],[w333,w0,w4,w12,w30],[w54,w4,w1,w2,w30],[w39,w0,w1,w2,w30],[w32,w0,w4,w1,w30],[w5,w0,w4,w423,w30],[w5,w424,w0,w4,w30],[w0,w43,w1,w2,w30],[w99,w4,w1,w2,w30],[w531,w0,w1,w2,w30],[w0,w380,w1,w2,w30],[w11,w26,w15,w1,w2],[w125,w0,w4,w1,w2],[w0,w4,w532,w1,w2],[w5,w26,w15,w21,w4],[w5,w26,w0,w28,w2],[w0,w4,w1,w533,w2],[w7,w57,w26,w0,w2],[w5,w7,w26,w21,w0],[w21,w0,w4,w1,w217],[w0,w4,w1,w534,w2],[w14,w11,w26,w1,w2],[w14,w5,w7,w26,w0],[w14,w0,w4,w1,w217],[w11,w26,w0,w2,w13],[w5,w11,w26,w0,w2],[w7,w26,w187,w1,w2],[w5,w7,w26,w0,w47],[w7,w0,w381,w1,w2],[w5,w7,w26,w0,w45],[w7,w0,w1,w217,w2],[w89,w26,w0,w4,w2],[w184,w26,w54,w1,w2],[w129,w26,w0,w1,w2],[w5,w26,w0,w43,w2],[w334,w26,w0,w1,w2],[w211,w0,w1,w2,w6],[w211,w0,w3,w2,w13],[w5,w211,w0,w3,w2],[w140,w0,w12,w1,w6],[w5,w140,w0,w1,w6],[w140,w32,w3,w1,w2],[w11,w69,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_8 : LevelN true s10_T 4 s10_d_4_8 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 51 [1129002675223458447,10089737787570899651,16203798582966608095,17370629002645745907,14698833625793056269,5704090200633046543,10361737039905042680,1005586113495358916,16203826174946762622,29546924970226680]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_9 : List (List Nat) := [[w11,w3,w178,w1,w2],[w122,w11,w3,w1,w2],[w11,w3,w69,w2,w13],[w5,w11,w3,w69,w2],[w0,w212,w1,w2,w6],[w0,w212,w3,w2,w13],[w5,w0,w212,w3,w2],[w122,w7,w0,w1,w6],[w7,w0,w27,w1,w2],[w5,w7,w0,w69,w6],[w425,w7,w0,w3,w2],[w5,w7,w0,w3,w298],[w122,w5,w7,w0,w3],[w426,w0,w4,w1,w6],[w5,w0,w4,w178,w6],[w0,w275,w1,w2,w6],[w0,w4,w1,w427,w6],[w5,w299,w0,w4,w6],[w0,w4,w428,w1,w6],[w5,w0,w4,w27,w1],[w429,w0,w4,w1,w6],[w5,w0,w275,w3,w2],[w0,w535,w3,w1,w2],[w7,w0,w3,w1,w87],[w335,w0,w3,w1,w87],[w7,w0,w3,w136,w1],[w110,w11,w3,w1,w2],[w254,w0,w1,w2,w6],[w115,w0,w4,w1,w6],[w139,w115,w0,w4,w1],[w11,w3,w94,w1,w2],[w7,w0,w94,w41,w2],[w10,w4,w94,w1,w2],[w7,w0,w3,w239,w2],[w5,w96,w7,w0,w3],[w231,w0,w4,w3,w1],[w11,w3,w1,w2,w17],[w0,w277,w3,w1,w2],[w7,w0,w1,w17,w6],[w7,w0,w3,w17,w13],[w0,w232,w3,w1,w2],[w106,w0,w1,w41,w2],[w106,w0,w1,w2,w6],[w77,w0,w1,w2,w17],[w0,w4,w1,w17,w152],[w0,w4,w255,w1,w17],[w10,w4,w1,w2,w17],[w0,w4,w219,w1,w6],[w44,w0,w4,w1,w17],[w0,w4,w3,w63,w1],[w19,w11,w3,w1,w2],[w19,w5,w7,w0,w3],[w242,w7,w0,w3,w2],[w7,w0,w3,w116,w13],[w8,w11,w153,w1,w2],[w128,w8,w11,w1,w2],[w8,w11,w336,w1,w2],[w300,w8,w11,w1,w2],[w8,w11,w1,w41,w2],[w8,w51,w11,w1,w2],[w8,w11,w1,w2,w6],[w8,w35,w11,w1,w2],[w8,w11,w3,w2,w13],[w5,w8,w11,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_9 : LevelN true s10_T 4 s10_d_4_9 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 59 [10326152298185985932,16000724193386565110,16203727118356510095,14847801448339341565,72023371705873215,12749935800838250719,3390632111317650932,1005637245636309007,1007996315998469967,17392644457298452319,14825573660623843085,17938083109471718904,6867723328197467917,12029658074609]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_10 : List (List Nat) := [[w8,w7,w430,w1,w2],[w8,w7,w83,w1,w2],[w8,w7,w10,w1,w2],[w5,w8,w7,w0,w6],[w8,w7,w81,w1,w2],[w8,w7,w0,w114,w2],[w8,w7,w0,w95,w2],[w5,w8,w35,w7,w0],[w8,w183,w83,w1,w2],[w8,w337,w0,w1,w2],[w8,w10,w4,w12,w1],[w5,w8,w10,w4,w1],[w8,w0,w73,w1,w2],[w8,w81,w4,w12,w1],[w5,w8,w81,w4,w1],[w8,w301,w0,w1,w2],[w8,w11,w338,w1,w2],[w8,w7,w0,w276,w2],[w115,w102,w0,w4,w1],[w102,w8,w11,w1,w2],[w0,w4,w1,w87,w17],[w8,w335,w0,w1,w2],[w0,w4,w1,w154,w87],[w8,w7,w0,w1,w87],[w8,w335,w0,w1,w87],[w0,w4,w136,w1,w17],[w8,w7,w0,w136,w1],[w0,w4,w536,w1,w2],[w115,w110,w0,w4,w1],[w110,w8,w11,w1,w2],[w19,w254,w0,w1,w2],[w19,w0,w4,w1,w188],[w19,w115,w0,w4,w1],[w8,w537,w0,w1,w2],[w8,w0,w23,w1,w188],[w115,w8,w0,w23,w1],[w8,w11,w1,w154,w2],[w8,w7,w0,w1,w188],[w115,w8,w7,w0,w1],[w115,w8,w538,w4,w1],[w0,w339,w1,w2,w17],[w137,w7,w0,w94,w2],[w137,w106,w0,w1,w2],[w137,w8,w11,w1,w2],[w8,w11,w94,w1,w2],[w8,w7,w0,w314,w2],[w8,w539,w0,w1,w2],[w8,w7,w0,w239,w2],[w0,w4,w540,w1,w2],[w96,w8,w11,w1,w2],[w5,w96,w8,w7,w0],[w8,w231,w0,w4,w1],[w19,w106,w0,w1,w2],[w0,w4,w1,w220,w17],[w19,w7,w0,w1,w17],[w19,w0,w4,w219,w1],[w8,w340,w0,w1,w2],[w8,w11,w1,w2,w17],[w8,w315,w0,w1,w2],[w8,w0,w277,w1,w2],[w8,w7,w0,w17,w13],[w8,w0,w232,w1,w2],[w8,w0,w4,w63,w1],[w8,w0,w316,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_10 : LevelN true s10_T 4 s10_d_4_10 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 58 [2735920142644277403,18215355010845114047,18298370640223199211,18378610632611053547,17438464492470010335,16073379986746048541,16086890798513062401,8957692615199683329,13766647549355105776,8078878080777592319,18356615525535580639,3125232029547855901,17994008298203078589,120]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_11 : List (List Nat) := [[w0,w4,w1,w17,w48],[w78,w0,w4,w1,w17],[w15,w0,w4,w17,w13],[w0,w28,w1,w2,w17],[w251,w0,w4,w1,w17],[w147,w0,w4,w1,w17],[w20,w0,w4,w17,w13],[w14,w21,w4,w1,w17],[w0,w4,w1,w75,w17],[w21,w0,w23,w1,w17],[w7,w21,w0,w1,w17],[w0,w4,w1,w79,w17],[w14,w0,w23,w1,w17],[w14,w7,w0,w1,w17],[w36,w0,w1,w2,w17],[w340,w0,w1,w2,w17],[w340,w0,w1,w2],[w0,w23,w1,w17,w13],[w24,w0,w23,w1,w17],[w0,w4,w34,w17,w13],[w11,w4,w1,w2,w17],[w0,w4,w1,w17,w47],[w0,w4,w45,w1,w17],[w7,w0,w4,w17,w13],[w7,w71,w1,w2,w17],[w7,w11,w1,w2,w17],[w11,w0,w1,w2,w17],[w11,w1,w2,w17],[w7,w0,w1,w17,w47],[w7,w0,w45,w1,w17],[w315,w0,w1,w2,w17],[w0,w277,w1,w2,w17],[w7,w0,w1,w17,w13],[w7,w0,w2,w17,w13],[w7,w0,w17,w13],[w5,w7,w0,w2,w17],[w24,w7,w0,w1,w17],[w383,w0,w1,w2,w17],[w0,w278,w1,w17,w13],[w24,w0,w278,w1,w17],[w0,w232,w1,w2,w17],[w106,w0,w1,w17,w13],[w24,w106,w0,w1,w17],[w302,w106,w0,w1,w2],[w541,w0,w4,w1,w2],[w39,w0,w1,w2,w17],[w24,w0,w4,w17,w13],[w54,w0,w4,w1,w17],[w0,w201,w1,w17,w13],[w39,w0,w1,w17,w13],[w0,w4,w219,w17,w13],[w302,w0,w4,w17,w13],[w32,w4,w1,w2,w17],[w0,w43,w1,w2,w17],[w0,w4,w63,w1,w2],[w59,w0,w4,w1,w17],[w24,w0,w43,w1,w17],[w24,w0,w190,w1,w17],[w24,w0,w4,w63,w1],[w0,w4,w63,w1,w17],[w0,w4,w63,w1],[w0,w316,w1,w2,w17],[w8,w241,w0,w1,w2],[w19,w8,w11,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_11 : LevelN true s10_T 4 s10_d_4_11 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 99 [9871048017852814463,16149332531439595807,18239024540782679855,10351805053386158543,18198839333668581594,1287925168566972229,6050620622141082875,4899867806519576127,14940119328731025405,2160759945769739762,10365306532252884897,8358630123839422430,10528845427739784767,2159809938354326063,18302058203852169154,11527244239693805871,2160090759735220720,17379918431485865922,18312163249066287901,56203730214669]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_12 : List (List Nat) := [[w19,w5,w8,w7,w0],[w10,w4,w174,w1,w2],[w19,w7,w10,w1,w2],[w19,w10,w4,w12,w1],[w19,w5,w10,w4,w1],[w19,w241,w0,w1,w2],[w19,w5,w0,w4,w220],[w19,w5,w0,w4,w174],[w19,w5,w15,w0,w4],[w19,w0,w28,w1,w2],[w19,w0,w4,w1,w56],[w19,w0,w4,w1,w74],[w19,w5,w20,w0,w4],[w19,w36,w0,w1,w2],[w19,w0,w23,w12,w1],[w19,w5,w0,w23,w1],[w19,w5,w0,w4,w34],[w19,w0,w4,w1,w111],[w19,w91,w0,w4,w1],[w19,w11,w4,w1,w2],[w19,w5,w7,w0,w4],[w19,w7,w71,w1,w2],[w19,w7,w11,w1,w2],[w19,w11,w0,w1,w2],[w19,w11,w1,w2],[w19,w7,w0,w12,w1],[w19,w7,w0,w2,w13],[w19,w5,w7,w0,w1],[w19,w5,w7,w0,w2],[w19,w5,w7,w0],[w19,w5,w0,w4,w12],[w19,w0,w4,w63,w1],[w0,w4,w12,w63,w1],[w19,w39,w0,w1,w2],[w19,w32,w4,w1,w2],[w19,w5,w88,w4,w1],[w19,w5,w32,w4,w1],[w19,w0,w43,w1,w2],[w8,w11,w116,w1,w2],[w8,w7,w0,w317,w2],[w242,w8,w7,w0,w2],[w8,w7,w0,w116,w13],[w8,w542,w0,w1,w2],[w8,w36,w15,w1,w2],[w8,w11,w15,w1,w2],[w8,w195,w0,w1,w2],[w8,w0,w341,w1,w2],[w8,w11,w28,w1,w2],[w8,w0,w28,w2,w13],[w5,w8,w0,w28,w2],[w8,w0,w431,w1,w2],[w8,w0,w256,w1,w2],[w5,w20,w8,w21,w4],[w8,w7,w0,w75,w2],[w8,w257,w0,w1,w2],[w8,w7,w57,w0,w2],[w8,w36,w21,w1,w2],[w8,w11,w21,w1,w2],[w5,w8,w7,w21,w0],[w8,w0,w23,w79,w2],[w8,w202,w0,w1,w2],[w8,w0,w23,w49,w2],[w14,w8,w11,w1,w2],[w14,w5,w8,w7,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_12 : LevelN true s10_T 4 s10_d_4_12 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 89 [17596090595747426911,16092238828170859293,2159249382126253617,17884321388239916867,10343398319058833437,17956379012259171529,11492336540765168413,17518437615690135026,16083513101437499599,9655678881137685569,17668148228084965324,2157839278510034736,2158422548154929075,4746527255922593652,16106031130445356536,9869922118550935873,14979005298070642652,14935617284381875707,2160827604041735675,18213858177861496788,73]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_13 : List (List Nat) := [[w0,w23,w1,w192,w2],[w8,w240,w0,w1,w2],[w8,w32,w23,w1,w2],[w194,w0,w23,w1,w2],[w8,w0,w85,w1,w2],[w8,w11,w1,w34,w2],[w92,w8,w11,w1,w2],[w8,w11,w1,w2,w50],[w8,w40,w11,w1,w2],[w8,w11,w4,w2,w13],[w5,w8,w11,w4,w2],[w8,w98,w4,w1,w2],[w8,w303,w4,w1,w2],[w8,w7,w0,w148,w2],[w7,w279,w0,w1,w2],[w191,w7,w0,w1,w2],[w8,w7,w0,w124,w2],[w8,w7,w0,w97,w2],[w8,w7,w0,w1,w384],[w8,w7,w0,w385,w1],[w432,w8,w11,w1,w2],[w8,w342,w11,w1,w2],[w8,w433,w11,w1,w2],[w8,w7,w71,w2,w13],[w5,w8,w7,w71,w2],[w8,w131,w11,w1,w2],[w8,w11,w1,w2,w47],[w104,w8,w11,w1,w2],[w8,w11,w45,w1,w2],[w8,w7,w11,w2,w13],[w5,w8,w7,w11,w2],[w8,w11,w0,w2,w13],[w5,w8,w11,w0,w2],[w8,w11,w543,w1,w2],[w8,w189,w11,w1,w2],[w8,w11,w1,w2,w123],[w173,w8,w11,w1,w2],[w8,w143,w11,w1,w2],[w8,w11,w12,w1,w2],[w8,w11,w1,w2,w13],[w8,w11,w2,w13],[w5,w8,w11,w1,w2],[w5,w8,w11,w2],[w24,w8,w11,w1,w2],[w7,w386,w0,w1,w2],[w280,w7,w0,w1,w2],[w8,w7,w98,w1,w2],[w5,w8,w7,w0,w47],[w8,w7,w303,w1,w2],[w7,w0,w387,w1,w2],[w268,w7,w0,w1,w2],[w5,w8,w7,w0,w45],[w7,w0,w1,w192,w2],[w193,w7,w0,w1,w2],[w5,w8,w7,w0,w13],[w8,w7,w0,w85,w2],[w8,w0,w85,w2,w13],[w8,w7,w32,w1,w2],[w5,w8,w7,w88,w2],[w5,w8,w7,w32,w2],[w194,w7,w0,w1,w2],[w144,w7,w0,w1,w2],[w24,w0,w4,w1,w192],[w0,w4,w1,w192,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_13 : LevelN true s10_T 4 s10_d_4_13 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 112 [368717715872891359,16116398799517971871,16126534429041359153,1005800111166321489,14668036098510413823,8439170499033947389,10745012357250808159,13674124350705491932,16104020955831279097,3024749752515164497,2160144091843477983,3593825352385548209,16137837777049165310,2158560342342758497,7052415043733937942,17838737187647884532,16509627578222911333,17074166452360208863,2158701415885557455,5899508932304559923,8511229771029749245,17994518742754017244,16115562071165998365,2160691941700663393,15924042105327050550,7214196376876154511,208315006476767]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_14 : List (List Nat) := [[w144,w0,w4,w12,w1],[w89,w8,w0,w4,w1],[w89,w8,w0,w4,w2],[w8,w129,w0,w1,w2],[w8,w0,w43,w2,w13],[w5,w144,w0,w4,w1],[w5,w8,w0,w43,w2],[w194,w0,w43,w1,w2],[w194,w0,w190,w1,w2],[w144,w0,w43,w1,w2],[w8,w334,w0,w1,w2],[w5,w20,w15,w4,w6],[w0,w4,w1,w56,w6],[w5,w20,w0,w4,w6],[w258,w36,w15,w1,w2],[w36,w15,w1,w2,w6],[w36,w15,w3,w2,w13],[w5,w36,w15,w3,w2],[w544,w0,w3,w1,w2],[w545,w15,w3,w1,w2],[w203,w107,w3,w1,w2],[w107,w15,w10,w1,w2],[w5,w107,w15,w0,w6],[w546,w15,w0,w3,w2],[w221,w107,w0,w3,w2],[w10,w4,w157,w1,w2],[w5,w0,w4,w157,w6],[w11,w15,w16,w3,w2],[w11,w3,w222,w1,w2],[w11,w3,w1,w2,w48],[w58,w11,w3,w1,w2],[w11,w15,w1,w2,w6],[w22,w11,w15,w1,w2],[w11,w15,w3,w2,w13],[w5,w11,w15,w3,w2],[w18,w0,w3,w1,w87],[w18,w0,w3,w136,w1],[w18,w0,w252,w1,w2],[w22,w18,w0,w1,w48],[w5,w18,w0,w3,w48],[w18,w0,w200,w1,w2],[w22,w18,w78,w0,w1],[w15,w434,w3,w1,w2],[w18,w203,w3,w1,w2],[w18,w15,w10,w1,w2],[w5,w18,w15,w0,w6],[w15,w0,w62,w3,w2],[w547,w0,w4,w3,w1],[w7,w0,w252,w1,w2],[w7,w57,w0,w3,w2],[w548,w0,w3,w1,w2],[w22,w7,w0,w1,w48],[w5,w7,w0,w3,w48],[w549,w0,w3,w2,w48],[w22,w195,w0,w1,w48],[w195,w0,w1,w2,w6],[w10,w4,w1,w2,w48],[w37,w0,w4,w1,w48],[w58,w10,w4,w1,w2],[w5,w15,w0,w4,w200],[w7,w0,w200,w1,w2],[w5,w0,w4,w200,w1],[w22,w7,w78,w0,w1],[w78,w37,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_14 : LevelN true s10_T 4 s10_d_4_14 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 40 [2159658669067702205,13502318902888267686,18064724676560952827,15428764684955665949,2160991010857837023,12493512097054838758,16209458771959636447,2157349428345729503,17397932198373482454,726813]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_15 : List (List Nat) := [[w203,w550,w3,w1,w2],[w203,w551,w3,w1,w2],[w203,w4,w1,w2,w6],[w15,w4,w1,w158,w2],[w5,w15,w0,w4,w27],[w15,w10,w23,w1,w2],[w5,w15,w0,w23,w6],[w221,w0,w23,w3,w2],[w7,w15,w10,w1,w2],[w5,w7,w15,w0,w6],[w5,w15,w10,w4,w3],[w5,w172,w0,w4,w6],[w0,w388,w1,w2,w6],[w5,w343,w0,w4,w6],[w5,w15,w10,w0,w4],[w5,w15,w10,w4,w6],[w10,w99,w4,w1,w2],[w15,w10,w4,w141,w2],[w120,w15,w10,w4,w2],[w15,w10,w4,w12,w1],[w15,w10,w4,w2,w13],[w5,w15,w10,w4,w1],[w5,w15,w10,w4,w2],[w5,w15,w10,w4],[w5,w70,w15,w4,w6],[w5,w15,w0,w4,w6],[w5,w52,w0,w4,w6],[w5,w15,w88,w4,w6],[w5,w15,w32,w4,w6],[w0,w552,w3,w2,w13],[w221,w0,w201,w3,w2],[w5,w15,w0,w4,w42],[w5,w138,w0,w3,w2],[w344,w0,w1,w2,w6],[w0,w23,w12,w60,w6],[w53,w0,w23,w1,w6],[w0,w23,w1,w158,w2],[w145,w0,w23,w3,w2],[w53,w0,w23,w3,w12],[w139,w53,w0,w23,w1],[w0,w243,w1,w2,w6],[w5,w0,w243,w3,w2],[w139,w7,w0,w1,w2],[w5,w155,w7,w0,w2],[w5,w7,w0,w60,w6],[w7,w0,w1,w100,w6],[w53,w7,w0,w1,w6],[w7,w0,w1,w158,w2],[w5,w7,w0,w3,w100],[w5,w53,w7,w0,w3],[w7,w0,w1,w196,w2],[w7,w0,w1,w100,w196],[w139,w53,w7,w0,w1],[w132,w0,w12,w1,w6],[w5,w132,w0,w1,w6],[w132,w0,w1,w38,w2],[w53,w0,w4,w3,w148],[w53,w0,w4,w76,w1],[w139,w0,w4,w12,w1],[w139,w5,w0,w4,w1],[w145,w0,w4,w1,w6],[w0,w4,w12,w1,w158],[w0,w4,w1,w435,w6],[w5,w0,w4,w1,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_15 : LevelN true s10_T 4 s10_d_4_15 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 70 [18136683854841312047,2160235519481456157,17455731282696715063,17604363086064469789,6277444484787163079,17730456185988444863,16084357521306789645,2160709534692014960,13513039752625069831,5726078411064210959,17902335751546389194,4582164103067305757,4591171302322050041,18190566347500795321,13348606752152739731,51542873637622773]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_16 : List (List Nat) := [[w53,w37,w4,w1,w2],[w53,w37,w4,w1],[w53,w0,w4,w1,w38],[w5,w0,w4,w1,w196],[w53,w553,w0,w4,w1],[w0,w28,w1,w56,w6],[w0,w28,w1,w253,w2],[w0,w28,w1,w74,w6],[w5,w20,w0,w28,w6],[w5,w0,w4,w28,w6],[w0,w28,w27,w1,w2],[w57,w0,w28,w3,w2],[w5,w21,w0,w28,w3],[w14,w5,w0,w28,w3],[w0,w28,w389,w1,w2],[w5,w0,w436,w28,w3],[w345,w5,w0,w28,w3],[w5,w0,w28,w3,w6],[w10,w0,w28,w1,w2],[w0,w28,w12,w1,w6],[w0,w28,w2,w6,w13],[w5,w0,w28,w1,w6],[w5,w0,w28,w2,w6],[w5,w0,w28,w6],[w37,w0,w28,w1,w2],[w22,w5,w0,w28,w2],[w0,w28,w95,w3,w2],[w5,w35,w0,w28,w3],[w0,w28,w1,w38,w2],[w0,w159,w1,w56,w6],[w5,w20,w0,w159,w6],[w145,w0,w159,w3,w2],[w0,w4,w27,w1,w56],[w0,w23,w1,w56,w6],[w7,w0,w1,w56,w6],[w10,w0,w4,w1,w56],[w37,w4,w1,w2,w56],[w0,w256,w1,w2,w6],[w7,w0,w1,w253,w2],[w7,w0,w1,w74,w6],[w10,w0,w4,w1,w74],[w5,w20,w0,w4,w27],[w5,w20,w0,w23,w6],[w554,w7,w0,w1,w2],[w5,w20,w7,w0,w6],[w0,w281,w1,w2,w6],[w5,w180,w0,w4,w6],[w5,w0,w4,w346,w6],[w5,w20,w10,w0,w4],[w5,w145,w0,w4,w6],[w20,w145,w0,w4,w6],[w20,w259,w37,w1,w2],[w5,w20,w37,w4,w2],[w10,w4,w65,w1,w2],[w10,w65,w3,w1,w2],[w10,w65,w1,w2,w6],[w10,w65,w1,w2],[w0,w65,w12,w1,w6],[w5,w0,w65,w1,w6],[w0,w65,w1,w38,w2],[w32,w65,w3,w1,w2],[w0,w65,w42,w1,w2],[w11,w3,w66,w1,w2],[w168,w0,w23,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_16 : LevelN true s10_T 4 s10_d_4_16 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 53 [15987153183641219561,15578478701065368031,2160248367574621681,8205483193178906103,9358442494565752319,13668670451140656592,16106875566688294901,1132077520971495793,584904661764873718,17618609143792803312,6349507871073327133,109174715]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_17 : List (List Nat) := [[w11,w4,w66,w1,w2],[w7,w11,w66,w1,w2],[w11,w66,w1,w2],[w7,w0,w1,w2,w167],[w168,w7,w0,w1,w2],[w7,w0,w66,w2,w13],[w5,w7,w0,w66,w2],[w0,w4,w12,w1,w167],[w5,w0,w4,w1,w167],[w168,w0,w4,w1,w13],[w168,w24,w0,w4,w1],[w39,w0,w66,w1,w2],[w32,w4,w66,w1,w2],[w0,w43,w66,w1,w2],[w11,w3,w1,w2,w117],[w5,w7,w0,w3,w117],[w10,w4,w1,w2,w117],[w7,w0,w282,w1,w2],[w5,w0,w4,w282,w1],[w5,w7,w0,w304,w3],[w36,w31,w1,w2,w6],[w0,w160,w23,w1,w2],[w31,w10,w23,w1,w2],[w31,w0,w23,w12,w6],[w55,w31,w23,w3,w2],[w31,w0,w85,w3,w2],[w11,w434,w3,w1,w2],[w31,w11,w1,w2,w6],[w22,w31,w11,w1,w2],[w31,w11,w3,w2,w13],[w5,w31,w11,w3,w2],[w7,w0,w160,w1,w2],[w7,w31,w10,w1,w2],[w5,w7,w31,w0,w6],[w7,w318,w0,w1,w2],[w0,w160,w4,w12,w1],[w5,w0,w160,w4,w1],[w10,w4,w1,w555,w2],[w31,w10,w4,w12,w1],[w5,w31,w10,w4,w1],[w0,w556,w4,w1,w2],[w14,w5,w7,w21,w3],[w14,w5,w7,w0,w3],[w7,w0,w27,w75,w2],[w257,w0,w27,w1,w2],[w7,w57,w0,w27,w2],[w5,w7,w21,w0,w27],[w5,w7,w0,w3,w27],[w36,w0,w27,w1,w2],[w5,w0,w23,w27,w1],[w5,w0,w4,w27,w34],[w91,w0,w4,w27,w1],[w5,w7,w0,w4,w27],[w11,w0,w27,w1,w2],[w7,w0,w27,w12,w1],[w7,w0,w27,w2,w13],[w5,w7,w0,w27,w1],[w5,w7,w0,w27,w2],[w5,w7,w0,w27],[w5,w0,w4,w347,w27],[w0,w391,w27,w1,w2],[w5,w437,w0,w4,w27],[w39,w0,w27,w1,w2],[w7,w161,w57,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_17 : LevelN true s10_T 4 s10_d_4_17 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 70 [17978896963151036895,9358416217525692445,14419955918110727672,14266701992678818271,17834782118672892383,9358416247590479901,17564198933861626095,2158000003731953949,17978896623849004920,10511355344383354909,18257517415394835124,10511218040498151365,1809871463906876915,15908281647346581983,13839281248038486257,3412322173713980920,8727409567621258739,496095]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_18 : List (List Nat) := [[w5,w7,w161,w21,w0],[w161,w0,w146,w4,w1],[w5,w7,w21,w0,w3],[w11,w0,w3,w75,w2],[w7,w0,w75,w2,w6],[w257,w0,w1,w2,w6],[w36,w57,w3,w1,w2],[w57,w11,w0,w3,w2],[w7,w57,w0,w2,w6],[w22,w7,w57,w0,w2],[w557,w204,w4,w1,w2],[w558,w204,w4,w1,w2],[w7,w204,w3,w1,w2],[w258,w36,w21,w1,w2],[w5,w36,w21,w3,w1],[w5,w7,w0,w348,w3],[w7,w0,w283,w1,w2],[w5,w7,w189,w0,w3],[w5,w11,w21,w0,w3],[w7,w349,w0,w1,w2],[w5,w7,w21,w0,w6],[w7,w0,w244,w1,w2],[w22,w5,w7,w21,w0],[w7,w438,w0,w3,w2],[w7,w0,w146,w3,w2],[w5,w7,w0,w146,w3],[w7,w21,w0,w146,w3],[w0,w559,w1,w2,w6],[w5,w0,w244,w4,w1],[w22,w0,w146,w4,w1],[w319,w0,w1,w2,w6],[w10,w23,w1,w2,w33],[w67,w11,w4,w1,w2],[w67,w7,w11,w1,w2],[w560,w11,w3,w1,w2],[w11,w1,w2,w33,w6],[w22,w11,w1,w2,w33],[w67,w11,w3,w1,w2],[w67,w11,w1,w2],[w11,w3,w2,w33,w13],[w5,w11,w3,w2,w33],[w11,w3,w118,w1,w2],[w169,w0,w1,w2,w6],[w169,w0,w3,w2,w13],[w5,w169,w0,w3,w2],[w0,w162,w1,w2,w6],[w22,w0,w162,w1,w2],[w0,w162,w3,w2,w13],[w5,w0,w162,w3,w2],[w7,w10,w1,w2,w33],[w5,w7,w0,w33,w6],[w7,w37,w1,w2,w33],[w22,w7,w0,w33,w13],[w67,w7,w0,w2,w13],[w5,w67,w7,w0,w2],[w68,w10,w4,w1,w2],[w0,w170,w1,w2,w6],[w22,w0,w170,w1,w2],[w0,w170,w3,w12,w2],[w24,w0,w170,w3,w2],[w68,w10,w3,w1,w2],[w68,w10,w1,w2,w6],[w68,w10,w1,w2],[w68,w0,w12,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_18 : LevelN true s10_T 4 s10_d_4_18 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 71 [69966181204267487,2157325119384828879,10511323593715081113,2160955824004788698,10511358778120724425,15644938384005733885,15620348181160563167,2157683677986678256,2159088005891907370,17699674236582305066,17771731388222005232,2161463293978468217,18269411289541500778,11664265972457397855,7502428127417212402,2159369755746279903,11664263790037426074,12197370]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_19 : List (List Nat) := [[w5,w68,w0,w1,w6],[w68,w0,w1,w38,w2],[w68,w32,w3,w1,w2],[w68,w0,w42,w1,w2],[w439,w10,w4,w1,w2],[w10,w4,w12,w1,w33],[w5,w10,w4,w1,w33],[w10,w4,w118,w1,w2],[w84,w0,w4,w1,w33],[w5,w0,w4,w118,w6],[w5,w305,w0,w4,w6],[w0,w284,w1,w2,w6],[w22,w54,w4,w1,w33],[w22,w0,w4,w223,w1],[w67,w39,w0,w1,w2],[w67,w32,w4,w1,w2],[w67,w0,w43,w1,w2],[w0,w561,w3,w1,w2],[w5,w0,w284,w3,w2],[w10,w4,w224,w1,w2],[w19,w0,w4,w135,w2],[w19,w0,w4,w86,w2],[w14,w259,w37,w1,w2],[w14,w7,w37,w1,w2],[w14,w37,w4,w12,w1],[w14,w5,w37,w4,w1],[w0,w4,w562,w1,w2],[w14,w563,w4,w1,w2],[w108,w204,w4,w1,w2],[w108,w14,w11,w1,w2],[w108,w14,w5,w7,w0],[w14,w0,w4,w564,w1],[w108,w0,w4,w223,w1],[w11,w3,w163,w1,w2],[w5,w7,w0,w3,w163],[w14,w10,w4,w1,w17],[w10,w4,w49,w1,w2],[w14,w10,w23,w1,w2],[w14,w7,w10,w1,w2],[w14,w10,w4,w12,w1],[w14,w5,w10,w4,w1],[w19,w0,w23,w79,w2],[w19,w202,w0,w1,w2],[w19,w0,w256,w1,w2],[w19,w0,w23,w49,w2],[w19,w5,w0,w4,w49],[w14,w439,w4,w1,w2],[w19,w204,w4,w1,w2],[w19,w14,w11,w1,w2],[w19,w14,w5,w7,w0],[w14,w0,w4,w63,w1],[w0,w4,w3,w565,w2],[w14,w5,w202,w0,w3],[w36,w0,w3,w79,w2],[w0,w23,w79,w2,w6],[w202,w0,w1,w2,w6],[w5,w202,w0,w3,w2],[w36,w0,w3,w49,w2],[w0,w23,w49,w197,w2],[w0,w23,w49,w2,w6],[w11,w3,w49,w1,w2],[w7,w0,w1,w197,w2],[w0,w4,w49,w1,w566],[w5,w0,w4,w49,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_19 : LevelN true s10_T 4 s10_d_4_19 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 52 [2160498428795027215,17723810737394147210,13620838486603947965,4103183405941059695,17397348233674514316,14710711793768794909,17488004273054855647,8283122031045762969,17883577645089862111,2160139155577723677,17550364049323188011,15133]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_20 : List (List Nat) := [[w0,w4,w567,w1,w2],[w14,w164,w3,w1,w2],[w14,w5,w11,w4,w3],[w393,w7,w0,w1,w2],[w5,w7,w350,w0,w3],[w173,w5,w7,w0,w3],[w14,w5,w7,w71,w3],[w14,w5,w7,w11,w3],[w14,w5,w11,w0,w3],[w11,w98,w3,w1,w2],[w14,w11,w3,w1,w123],[w14,w143,w11,w3,w1],[w14,w11,w1,w2,w6],[w14,w22,w11,w1,w2],[w14,w11,w3,w12,w1],[w14,w11,w3,w2,w13],[w14,w5,w11,w3,w1],[w14,w5,w11,w3,w2],[w14,w5,w11,w3],[w14,w5,w7,w0,w6],[w14,w22,w5,w7,w0],[w14,w5,w7,w88,w3],[w14,w5,w7,w32,w3],[w199,w0,w4,w223,w1],[w568,w0,w4,w12,w1],[w14,w5,w0,w43,w3],[w138,w0,w1,w2,w6],[w138,w0,w3,w2,w13],[w5,w0,w156,w1,w6],[w7,w0,w133,w2,w13],[w5,w7,w0,w133,w2],[w39,w0,w133,w1,w2],[w7,w0,w101,w2,w6],[w198,w0,w1,w2,w6],[w5,w198,w0,w3,w2],[w5,w0,w4,w101,w6],[w198,w0,w101,w2,w6],[w36,w52,w3,w1,w2],[w36,w52,w3,w2],[w7,w52,w0,w2,w6],[w22,w7,w52,w0,w2],[w77,w52,w0,w3,w2],[w52,w0,w4,w3,w152],[w22,w52,w0,w4,w13],[w39,w52,w0,w3,w2],[w138,w52,w0,w2,w6],[w22,w138,w52,w0,w2],[w569,w52,w0,w3,w2],[w164,w0,w1,w2,w6],[w22,w164,w0,w1,w2],[w164,w0,w3,w2,w13],[w5,w164,w0,w3,w2],[w5,w7,w61,w0,w6],[w22,w7,w61,w0,w13],[w36,w0,w1,w2,w392],[w570,w36,w0,w1,w2],[w258,w18,w0,w1,w2],[w258,w440,w0,w1,w2],[w36,w0,w571,w1,w2],[w36,w0,w3,w86,w2],[w572,w36,w0,w1,w2],[w36,w10,w0,w1,w2],[w36,w10,w1,w2,w6],[w36,w10,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_20 : LevelN true s10_T 4 s10_d_4_20 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 70 [12906747670772134367,6866288002624638749,10140416625676066297,9651733861192221551,5112552271627132701,1582366416079729119,18215265226394452447,2160516020223373078,13094285752659721572,9508711392809473781,18199573326956704223,700503913734920477,18094898917752482603]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_21 : List (List Nat) := [[w36,w70,w1,w2,w6],[w36,w0,w12,w1,w6],[w5,w36,w0,w1,w6],[w36,w0,w1,w38,w2],[w573,w0,w3,w1,w2],[w36,w54,w3,w1,w2],[w36,w32,w3,w1,w2],[w441,w0,w3,w1,w2],[w36,w59,w3,w1,w2],[w36,w0,w42,w1,w2],[w5,w7,w0,w3,w47],[w7,w0,w72,w1,w2],[w5,w7,w0,w45,w3],[w7,w0,w12,w1,w6],[w7,w0,w2,w6,w13],[w5,w7,w0,w1,w6],[w5,w7,w0,w2,w6],[w5,w7,w0,w6],[w7,w0,w1,w38,w2],[w10,w0,w23,w12,w1],[w5,w10,w0,w23,w1],[w0,w574,w1,w2,w6],[w240,w0,w1,w2,w6],[w5,w0,w23,w46,w6],[w5,w44,w0,w23,w6],[w0,w394,w1,w2,w6],[w125,w0,w23,w1,w2],[w575,w0,w3,w1,w2],[w11,w80,w3,w1,w2],[w80,w10,w4,w1,w2],[w5,w80,w0,w4,w6],[w5,w7,w0,w34,w6],[w7,w0,w1,w111,w6],[w91,w7,w0,w1,w6],[w7,w0,w1,w294,w2],[w5,w10,w0,w4,w34],[w10,w0,w4,w1,w111],[w91,w10,w0,w4,w1],[w5,w0,w4,w442,w6],[w5,w443,w0,w4,w6],[w39,w0,w1,w2,w6],[w0,w73,w1,w2,w6],[w374,w0,w4,w1,w2],[w0,w4,w1,w123,w6],[w82,w11,w3,w1,w2],[w11,w0,w76,w1,w2],[w11,w0,w3,w124,w2],[w11,w0,w97,w3,w2],[w5,w11,w0,w4,w6],[w280,w98,w4,w1,w2],[w5,w7,w0,w4,w72],[w207,w0,w4,w1,w2],[w5,w0,w4,w72,w1],[w5,w7,w0,w50,w6],[w7,w0,w1,w326,w2],[w7,w0,w76,w2,w13],[w5,w7,w0,w76,w2],[w7,w0,w124,w2,w6],[w7,w0,w97,w2,w6],[w5,w7,w40,w0,w6],[w285,w4,w1,w2,w6],[w5,w306,w0,w4,w6],[w0,w126,w1,w2,w127],[w5,w0,w4,w126,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_21 : LevelN true s10_T 4 s10_d_4_21 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 54 [11970000181067234443,139645725351850463,2160816392532351835,8205553152117825515,16081261297905119474,14551710645209444545,15056395339223227227,11458861686998561087,12672343329402214901,1034422684740689405,17780738390568059359,113369057]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_22 : List (List Nat) := [[w5,w7,w10,w0,w4],[w5,w7,w0,w6,w127],[w7,w0,w351,w2,w6],[w5,w7,w149,w0,w6],[w5,w7,w0,w205,w6],[w104,w5,w7,w0,w6],[w5,w7,w0,w3,w171],[w7,w0,w235,w1,w2],[w5,w7,w0,w216,w3],[w5,w18,w0,w3,w47],[w18,w0,w72,w1,w2],[w5,w18,w0,w45,w3],[w18,w7,w10,w1,w2],[w5,w18,w7,w0,w6],[w7,w0,w62,w3,w2],[w7,w0,w1,w2,w576],[w395,w7,w0,w1,w2],[w260,w7,w0,w2,w13],[w5,w260,w7,w0,w2],[w7,w0,w396,w1,w2],[w5,w7,w0,w444,w3],[w445,w5,w7,w0,w3],[w7,w0,w397,w1,w2],[w5,w7,w0,w71,w6],[w7,w37,w71,w1,w2],[w7,w0,w577,w1,w2],[w0,w71,w85,w3,w2],[w7,w0,w1,w2,w398],[w7,w0,w352,w2,w13],[w5,w7,w0,w352,w2],[w5,w7,w0,w3,w446],[w7,w0,w399,w1,w2],[w5,w7,w0,w447,w3],[w7,w0,w400,w1,w2],[w175,w7,w10,w1,w2],[w5,w175,w7,w0,w6],[w7,w0,w578,w3,w2],[w175,w0,w85,w3,w2],[w11,w0,w261,w1,w2],[w11,w187,w3,w1,w2],[w5,w11,w0,w3,w47],[w245,w11,w3,w1,w2],[w11,w0,w72,w1,w2],[w5,w11,w0,w45,w3],[w7,w0,w1,w123,w6],[w7,w0,w3,w123,w13],[w7,w0,w448,w1,w2],[w7,w143,w0,w1,w6],[w7,w143,w0,w3,w13],[w5,w7,w11,w0,w6],[w7,w11,w37,w1,w2],[w11,w0,w283,w1,w2],[w5,w189,w11,w0,w3],[w11,w0,w1,w123,w6],[w11,w0,w3,w123,w13],[w173,w5,w11,w0,w3],[w11,w0,w448,w1,w2],[w233,w11,w0,w3,w2],[w143,w11,w0,w1,w6],[w143,w11,w0,w3,w13],[w11,w83,w3,w1,w2],[w5,w11,w0,w3,w6],[w11,w10,w0,w1,w2],[w11,w1,w2,w6,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_22 : LevelN true s10_T 4 s10_d_4_22 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 86 [13969888283731292959,17852796096006382070,16108282924106742813,18275601780106721473,18141026773075140585,16119260441686958057,15861112530784615617,13970144182698893070,13520925520083942079,17494866054541591007,15122970029577068437,15122988536055178737,4403953439205039603,11959256012375056219,17497011618338623967,16132771264008768797,10808447649420541521,2159143830198247903,7052457924902379373,10136219540969711858,17929357706283962847,35928]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_23 : List (List Nat) := [[w19,w11,w1,w2,w6],[w11,w0,w12,w1,w6],[w11,w0,w2,w6,w13],[w5,w11,w0,w1,w6],[w5,w11,w0,w2,w6],[w5,w11,w0,w6],[w11,w37,w0,w1,w2],[w11,w37,w1,w2],[w22,w11,w0,w2,w13],[w22,w5,w11,w0,w2],[w11,w81,w3,w1,w2],[w11,w0,w3,w114,w2],[w11,w0,w95,w3,w2],[w5,w35,w11,w0,w3],[w55,w11,w3,w1,w2],[w11,w0,w1,w38,w2],[w11,w54,w3,w1,w2],[w5,w11,w0,w3,w13],[w579,w0,w3,w2,w13],[w11,w54,w3,w2,w13],[w225,w11,w3,w2,w13],[w58,w5,w11,w3,w2],[w165,w5,w11,w3,w2],[w11,w59,w3,w1,w2],[w11,w0,w42,w1,w2],[w5,w7,w0,w153,w6],[w7,w288,w3,w1,w2],[w5,w7,w0,w3,w307],[w5,w449,w7,w0,w3],[w7,w0,w1,w353,w6],[w5,w7,w0,w3,w353],[w5,w7,w0,w3,w450],[w128,w0,w126,w1,w2],[w5,w128,w7,w0,w6],[w7,w246,w1,w2,w6],[w7,w246,w3,w2,w13],[w5,w7,w246,w3,w2],[w98,w3,w1,w2,w47],[w280,w7,w98,w1,w2],[w7,w98,w1,w2,w6],[w7,w98,w3,w2,w13],[w5,w7,w98,w3,w2],[w7,w0,w261,w2,w13],[w5,w7,w0,w261,w2],[w0,w580,w3,w1,w2],[w5,w131,w0,w3,w47],[w7,w0,w401,w1,w2],[w5,w131,w7,w0,w6],[w7,w0,w354,w3,w2],[w5,w0,w45,w3,w47],[w5,w7,w187,w0,w3],[w5,w7,w0,w47,w6],[w22,w5,w7,w0,w47],[w5,w451,w7,w0,w3],[w5,w262,w0,w3,w47],[w5,w245,w7,w0,w3],[w7,w0,w72,w2,w13],[w7,w262,w0,w72,w2],[w5,w7,w0,w45,w72],[w5,w7,w0,w3,w72],[w7,w207,w0,w1,w2],[w7,w0,w72,w12,w1],[w5,w7,w0,w72,w1],[w5,w7,w0,w72,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_23 : LevelN true s10_T 4 s10_d_4_23 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 85 [9653422712497765823,7634621534791752573,2160269727859864431,15122943641464582077,955921979714513400,15123049194598817676,10108038945760601596,18010140715362734559,5052470269428231453,2161393557220647391,7052371063494270973,2170160529319730686,17825774803454165471,2246766193113265693,16069389095015554816,2158598470621852641,17717688073094520670,9087689973567286813,17861803261170082271,16106594067804003613,16111080041928061649,1526855905]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_24 : List (List Nat) := [[w5,w7,w0,w72],[w5,w452,w7,w0,w45],[w5,w7,w0,w45,w6],[w22,w5,w7,w0,w45],[w5,w7,w0,w354,w3],[w7,w0,w45,w354,w3],[w5,w7,w0,w41,w6],[w7,w0,w1,w121,w6],[w93,w7,w0,w1,w6],[w5,w51,w7,w0,w6],[w5,w7,w0,w126,w3],[w7,w120,w0,w3,w2],[w5,w7,w10,w0,w3],[w7,w0,w114,w2,w6],[w7,w0,w95,w2,w6],[w5,w35,w7,w0,w6],[w5,w7,w0,w206,w6],[w103,w5,w7,w0,w6],[w7,w402,w1,w2,w6],[w7,w285,w1,w2,w6],[w5,w306,w7,w0,w6],[w7,w288,w1,w2,w6],[w7,w403,w1,w2,w6],[w5,w7,w0,w6,w307],[w289,w0,w126,w1,w2],[w289,w5,w7,w0,w6],[w5,w7,w0,w126,w6],[w7,w0,w141,w2,w6],[w7,w120,w0,w2,w6],[w5,w7,w10,w0,w6],[w7,w10,w0,w141,w2],[w7,w120,w10,w0,w2],[w7,w10,w0,w12,w1],[w7,w10,w0,w2,w13],[w5,w7,w10,w0,w1],[w5,w7,w10,w0,w2],[w5,w7,w10,w0],[w404,w0,w1,w2,w6],[w0,w405,w1,w2,w6],[w5,w7,w0,w6,w176],[w19,w5,w7,w0,w6],[w406,w0,w1,w2,w6],[w407,w0,w1,w2,w6],[w5,w7,w70,w0,w6],[w5,w7,w0,w12,w6],[w5,w7,w0,w6,w13],[w5,w24,w7,w0,w6],[w5,w7,w0,w46,w6],[w5,w7,w0,w6,w130],[w5,w44,w7,w0,w6],[w5,w7,w262,w0,w6],[w58,w5,w7,w0,w6],[w5,w7,w0,w88,w6],[w165,w5,w7,w0,w6],[w5,w7,w32,w0,w6],[w5,w7,w0,w263,w6],[w7,w0,w238,w1,w2],[w7,w99,w1,w2,w6],[w7,w247,w1,w2,w6],[w581,w37,w0,w1,w2],[w582,w37,w0,w1,w2],[w7,w37,w0,w2,w13],[w5,w7,w37,w0,w2],[w5,w7,w453,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_24 : LevelN true s10_T 4 s10_d_4_24 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 95 [17933860644754866655,6582993947379861021,6845737786032775647,18077976249442350514,11510670660974124573,17356342997666373119,16110771962898275869,9163698112884634929,18046169108214395127,6608766326554965789,2161694696638292447,16114993474997952271,17433961701188696017,16077602149246119709,17668148679057130225,16086609331857866525,16081261299208025329,2160269728849720817,11310774931458494462,14267139030532026847,18036651654095429467,11200203740455855133,14761988138348961563,367]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_25 : List (List Nat) := [[w5,w7,w81,w0,w3],[w5,w7,w0,w38,w2],[w7,w125,w0,w1,w2],[w7,w0,w38,w2,w13],[w89,w7,w0,w3,w2],[w7,w0,w320,w1,w2],[w5,w7,w0,w85,w3],[w5,w7,w54,w0,w3],[w7,w0,w320,w2,w13],[w441,w0,w3,w2,w13],[w225,w0,w85,w3,w2],[w7,w0,w286,w2,w13],[w5,w7,w0,w42,w2],[w5,w234,w0,w3,w2],[w5,w454,w7,w0,w2],[w5,w7,w0,w287,w2],[w583,w0,w4,w1,w2],[w82,w0,w3,w86,w2],[w82,w10,w4,w1,w2],[w83,w0,w4,w1,w87],[w83,w10,w4,w1,w2],[w77,w10,w0,w1,w2],[w77,w0,w12,w1,w6],[w5,w77,w0,w1,w6],[w10,w0,w4,w1,w121],[w93,w10,w0,w4,w1],[w274,w99,w3,w1,w2],[w584,w0,w3,w1,w2],[w337,w0,w1,w2,w6],[w81,w10,w4,w1,w2],[w301,w0,w1,w2,w6],[w5,w0,w4,w46,w6],[w5,w0,w73,w3,w2],[w5,w44,w0,w4,w6],[w5,w0,w73,w3,w6],[w208,w0,w3,w1,w2],[w455,w0,w1,w2,w6],[w0,w4,w12,w141,w6],[w120,w0,w4,w12,w6],[w5,w10,w0,w4,w46],[w5,w44,w10,w0,w4],[w179,w10,w4,w1,w2],[w264,w10,w0,w1,w2],[w248,w10,w4,w1,w2],[w10,w0,w73,w1,w2],[w5,w172,w10,w0,w4],[w455,w10,w0,w1,w2],[w10,w0,w4,w12,w141],[w227,w10,w0,w4,w1],[w10,w0,w281,w1,w2],[w5,w180,w10,w0,w4],[w120,w10,w0,w4,w12],[w55,w10,w4,w1,w2],[w5,w10,w0,w4,w12],[w0,w4,w12,w1,w585],[w10,w4,w12,w1,w226],[w55,w10,w4,w12,w1],[w10,w54,w4,w1,w2],[w39,w10,w0,w1,w2],[w58,w5,w10,w4,w1],[w165,w5,w10,w4,w1],[w586,w0,w4,w1,w2],[w59,w10,w4,w1,w2],[w10,w0,w43,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_25 : LevelN true s10_T 4 s10_d_4_25 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 71 [18104290096169538015,3183116883235823539,16094677724259540747,10662256586042243425,1004514784234824159,18311420640634034956,13897871084368224225,9209612727669956086,3439639601313947134,12618519846732959227,2161376939036426463,18366206320652025823,3449508820405959693,16071360050172468731,3314633791603867633,15050815610033397504,8367125028302167539,8210328064902628063,1823]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_26 : List (List Nat) := [[w355,w0,w12,w1,w6],[w5,w355,w0,w1,w6],[w84,w0,w4,w1,w176],[w587,w0,w4,w1,w6],[w5,w0,w4,w456,w6],[w5,w457,w0,w4,w6],[w0,w408,w1,w2,w6],[w241,w0,w1,w2,w6],[w5,w0,w4,w220,w6],[w5,w0,w4,w174,w6],[w0,w4,w63,w1,w6],[w19,w5,w0,w4,w46],[w19,w5,w44,w0,w4],[w19,w0,w73,w1,w2],[w0,w588,w1,w2,w6],[w0,w265,w12,w1,w6],[w5,w0,w265,w1,w6],[w409,w0,w1,w2,w6],[w5,w0,w4,w458,w6],[w5,w459,w0,w4,w6],[w84,w70,w0,w4,w1],[w5,w0,w4,w351,w6],[w5,w460,w0,w4,w6],[w5,w55,w0,w4,w6],[w0,w321,w1,w2,w6],[w5,w84,w0,w4,w6],[w461,w0,w4,w1,w2],[w39,w0,w12,w1,w6],[w89,w0,w4,w1,w6],[w290,w0,w12,w1,w6],[w84,w0,w4,w1,w226],[w0,w321,w12,w1,w6],[w461,w0,w4,w12,w1],[w99,w4,w12,w1,w6],[w247,w4,w12,w1,w6],[w264,w0,w12,w1,w6],[w356,w0,w4,w1,w6],[w0,w73,w12,w1,w6],[w5,w39,w0,w1,w6],[w129,w0,w1,w2,w6],[w0,w73,w2,w6,w13],[w5,w0,w43,w1,w6],[w5,w0,w73,w2,w6],[w5,w462,w0,w1,w6],[w5,w0,w228,w4,w1],[w5,w0,w291,w1,w6],[w5,w99,w4,w1,w6],[w5,w247,w4,w1,w6],[w5,w264,w0,w1,w6],[w5,w0,w4,w46,w130],[w5,w0,w4,w46,w263],[w5,w44,w0,w4,w46],[w5,w179,w0,w4,w6],[w5,w0,w4,w463,w6],[w5,w0,w73,w1,w6],[w5,w356,w0,w4,w6],[w44,w356,w0,w4,w6],[w5,w248,w0,w4,w6],[w5,w44,w0,w73,w6],[w5,w0,w4,w73,w6],[w5,w0,w73,w6],[w5,w44,w0,w464,w6],[w589,w0,w4,w1,w2],[w99,w4,w46,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_26 : LevelN true s10_T 4 s10_d_4_26 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 53 [17343114903666422239,3311326460323671818,17428719649095278400,5700982096006229492,207164612110580415,12941947096280566,17707625683090275005,17830277698073615329,17428914000873099037,3311754250952912373,18397023810511449968,18226595410171060146,123342839300141]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_27 : List (List Nat) := [[w590,w0,w4,w1,w2],[w274,w99,w1,w2,w6],[w0,w73,w1,w263,w6],[w208,w0,w1,w2,w6],[w37,w0,w390,w1,w2],[w465,w259,w0,w1,w2],[w19,w259,w0,w1,w2],[w37,w0,w4,w1,w87],[w37,w0,w591,w1,w2],[w55,w37,w4,w1,w2],[w39,w37,w0,w1,w2],[w32,w37,w4,w1,w2],[w59,w37,w4,w1,w2],[w37,w0,w43,w1,w2],[w22,w129,w0,w1,w2],[w382,w0,w3,w1,w2],[w290,w0,w1,w38,w2],[w125,w4,w1,w226,w2],[w55,w125,w4,w1,w2],[w55,w466,w4,w1,w2],[w89,w0,w4,w1,w38],[w0,w592,w1,w38,w2],[w39,w0,w1,w38,w2],[w89,w39,w0,w3,w2],[w467,w54,w3,w1,w2],[w129,w54,w3,w1,w2],[w39,w0,w286,w1,w2],[w225,w129,w3,w1,w2],[w593,w39,w0,w1,w2],[w594,w4,w3,w1,w2],[w32,w291,w3,w1,w2],[w32,w4,w287,w1,w2],[w468,w0,w43,w1,w2],[w469,w0,w42,w1,w2],[w357,w59,w3,w1,w2],[w358,w59,w4,w1,w2],[w144,w142,w0,w1,w2],[w358,w0,w43,w1,w2],[w357,w0,w42,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_27 : LevelN true s10_T 4 s10_d_4_27 := levelStep_fast (nl := 472) (nx := s10_x_3) (decHints s10_P 12 [9236309104876715599,17943149653549768448,264212525]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := ((((s10_d_4_0 ++ (s10_d_4_1 ++ s10_d_4_2)) ++ ((s10_d_4_3 ++ s10_d_4_4) ++ (s10_d_4_5 ++ s10_d_4_6))) ++ ((s10_d_4_7 ++ (s10_d_4_8 ++ s10_d_4_9)) ++ ((s10_d_4_10 ++ s10_d_4_11) ++ (s10_d_4_12 ++ s10_d_4_13)))) ++ (((s10_d_4_14 ++ (s10_d_4_15 ++ s10_d_4_16)) ++ ((s10_d_4_17 ++ s10_d_4_18) ++ (s10_d_4_19 ++ s10_d_4_20))) ++ ((s10_d_4_21 ++ (s10_d_4_22 ++ s10_d_4_23)) ++ ((s10_d_4_24 ++ s10_d_4_25) ++ (s10_d_4_26 ++ s10_d_4_27)))))
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_4_0 (LevelN_append s10_l_4_1 s10_l_4_2)) (LevelN_append (LevelN_append s10_l_4_3 s10_l_4_4) (LevelN_append s10_l_4_5 s10_l_4_6))) (LevelN_append (LevelN_append s10_l_4_7 (LevelN_append s10_l_4_8 s10_l_4_9)) (LevelN_append (LevelN_append s10_l_4_10 s10_l_4_11) (LevelN_append s10_l_4_12 s10_l_4_13)))) (LevelN_append (LevelN_append (LevelN_append s10_l_4_14 (LevelN_append s10_l_4_15 s10_l_4_16)) (LevelN_append (LevelN_append s10_l_4_17 s10_l_4_18) (LevelN_append s10_l_4_19 s10_l_4_20))) (LevelN_append (LevelN_append s10_l_4_21 (LevelN_append s10_l_4_22 s10_l_4_23)) (LevelN_append (LevelN_append s10_l_4_24 s10_l_4_25) (LevelN_append s10_l_4_26 s10_l_4_27)))))
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 1767 = s10_d_4.length := by decide +kernel
def s10_d_5_0 : List (List Nat) := [[w18,w0,w3,w1,w2],[w0,w16,w3,w1,w2],[w9,w0,w1,w2,w6],[w9,w0,w3,w12,w1,w2],[w9,w0,w3,w1,w2,w13],[w5,w9,w0,w3,w1,w2],[w24,w9,w0,w3,w1,w2],[w18,w29,w0,w3,w1,w2],[w29,w11,w0,w3,w1,w2],[w11,w0,w3,w1,w2],[w322,w29,w0,w3,w1,w2],[w29,w0,w3,w1,w2,w410],[w323,w29,w0,w3,w1,w2],[w29,w411,w0,w3,w1,w2],[w8,w29,w0,w1,w2],[w29,w15,w0,w3,w1,w2],[w29,w15,w0,w3,w2],[w20,w29,w0,w3,w1,w2],[w20,w29,w0,w3,w2],[w29,w21,w0,w3,w1,w2],[w14,w29,w0,w3,w1,w2],[w29,w0,w1,w2,w6],[w29,w0,w3,w12,w1,w2],[w29,w0,w3,w1,w2,w13],[w29,w0,w3,w2,w13],[w5,w29,w0,w3,w1,w2],[w5,w29,w0,w3,w2],[w24,w29,w0,w3,w1,w2],[w25,w0,w1,w2,w17],[w19,w25,w0,w1,w2],[w20,w8,w25,w1,w2],[w8,w25,w0,w12,w1,w2],[w8,w25,w0,w1,w2,w13],[w5,w8,w25,w0,w1,w2],[w24,w8,w25,w0,w1,w2],[w18,w15,w0,w3,w1,w2],[w20,w25,w15,w3,w1,w2],[w25,w0,w3,w1,w2,w48],[w58,w25,w0,w3,w1,w2],[w25,w15,w0,w1,w2,w6],[w25,w15,w0,w3,w2,w13],[w5,w25,w15,w0,w3,w2],[w20,w11,w0,w3,w1,w2],[w25,w0,w3,w1,w2,w56],[w147,w25,w0,w3,w1,w2],[w14,w20,w25,w3,w1,w2],[w20,w25,w0,w1,w2,w6],[w20,w25,w0,w3,w2,w13],[w5,w20,w25,w0,w3,w2],[w25,w0,w27,w1,w2],[w25,w0,w3,w1,w75,w2],[w57,w25,w0,w3,w1,w2],[w5,w25,w21,w0,w3,w1],[w19,w14,w25,w0,w1,w2],[w25,w0,w3,w1,w79,w2],[w25,w0,w3,w49,w1,w2],[w14,w25,w0,w1,w2,w6],[w14,w25,w0,w3,w12,w1],[w14,w5,w25,w0,w3,w1],[w25,w10,w0,w1,w2,w6],[w25,w10,w0,w1,w2],[w25,w0,w12,w1,w6],[w25,w0,w1,w2,w6,w13],[w5,w25,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 424 [14677717945815670978,12446942475673568594,4268020448840428288,3150479379444849804,9998128787208543512,5922074746270599970,5462093364293384629,5832460153248026443,5702109841870364491,6124292615741047540,572716571783290032,292535629704903455,5922780516807926960,14906755660974476237,17634086367777698480,17000394723958492625,5713831057973783339,1440323965416438198,1006571090931069424,18135751539272166150,16084600708413149137,7353813795313939296,18084029340881791787,6980484180977858544,12312072758442527737,6980318800840751887,1004513183910310131,12878130828928925510,2234617810654006258,6558945237110224314,16126083338842537647,11027054657394117984,3106342651689519097,12822508669276566201,161944813589703467,10455592192924402416,5760931759884552185,3399075703817857017,17563784900873558002,12037544257158061859,4755473335357610992,18064151352652008949,1765336111279058897,17595296345335324460,18019735130891935569,8133229414851284786,17370654445346901935,11886828252247832589,3110616194398467631,5782419671433096075,9286162934261973215,540677544460205828,17635861945538433323,14577877175790145879,10077640554544935615,17560578585518615435,12297301278895169355,6603824650935509887,13438986493676733178,715509]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := [[w5,w25,w0,w1,w6],[w25,w0,w46,w1,w2,w6],[w44,w25,w0,w1,w2,w6],[w55,w25,w0,w3,w1,w2],[w55,w25,w3,w1,w2],[w25,w0,w1,w38,w2],[w25,w0,w3,w12,w1,w13],[w213,w0,w3,w1,w2,w13],[w213,w0,w3,w1,w2],[w25,w54,w0,w3,w1,w2],[w5,w25,w0,w3,w1,w13],[w25,w32,w0,w3,w1,w2],[w5,w24,w25,w0,w3,w1],[w412,w0,w3,w1,w2],[w25,w59,w0,w3,w1,w2],[w25,w0,w42,w1,w2],[w0,w28,w3,w1,w2],[w166,w7,w0,w1,w2],[w7,w0,w119,w3,w1,w2],[w7,w0,w119,w3,w2],[w7,w0,w292,w3,w1,w2],[w177,w7,w0,w3,w1,w2],[w7,w0,w64,w1,w2,w6],[w7,w0,w64,w3,w2,w13],[w5,w7,w0,w64,w3,w2],[w0,w4,w1,w2,w595],[w209,w0,w4,w1,w2],[w166,w0,w4,w12,w1,w2],[w166,w0,w4,w1,w2,w13],[w5,w166,w0,w4,w1,w2],[w24,w166,w0,w4,w1,w2],[w18,w0,w119,w3,w1,w2],[w0,w4,w3,w1,w2,w413],[w414,w0,w4,w3,w1,w2],[w0,w4,w119,w1,w2,w6],[w0,w4,w119,w3,w2,w13],[w5,w0,w4,w119,w3,w2],[w0,w4,w3,w1,w2,w417],[w293,w0,w4,w1,w2,w6],[w5,w293,w0,w4,w3,w2],[w0,w4,w269,w1,w2],[w415,w0,w4,w3,w1,w2],[w5,w0,w4,w292,w3,w1],[w209,w177,w0,w4,w1,w2],[w0,w4,w3,w596,w1,w2],[w177,w0,w4,w1,w2,w6],[w177,w0,w4,w3,w12,w1],[w177,w5,w0,w4,w3,w1],[w10,w4,w64,w1,w2,w6],[w10,w4,w64,w1,w2],[w0,w4,w210,w1,w2,w6],[w0,w4,w210,w1,w2],[w0,w4,w64,w12,w1,w6],[w5,w0,w4,w64,w1,w6],[w597,w0,w4,w3,w1,w2],[w0,w4,w64,w1,w38,w2],[w0,w4,w416,w3,w1,w2],[w32,w4,w64,w3,w1,w2],[w0,w4,w598,w3,w1,w2],[w0,w4,w599,w3,w1,w2],[w0,w4,w64,w42,w1,w2],[w0,w4,w3,w1,w2,w171],[w8,w18,w0,w4,w1,w2],[w18,w0,w4,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 302 [1034662822822959963,18262342118401138911,1007540637516808034,13262521105658100680,3101995941302796511,17370629134986842335,15182173611604244493,17294579655335670452,11597433908141987341,4039157667178680149,1006360065042186463,16085723512757286240,1007732459457474960,3133708379442244263,3114535953335410911,17677949815609620992,3062195960092564448,9875821759482055458,17983118825764495954,4668277820631342955,13810271666107683039,724514458339708406,8933592560723267807,17555277058508108987,16107420891240934507,14297125342837341840,4263663221480198583,10781863017080061739,16073918338841578995,2564959276750468768,16099230834796394576,9947883751577683872,11100802026360804027,18059680219238698511,3112483989892423521,1007575823272415455,1006196136032133081,16125716754796501450,18228616315375916192,1006748940100612787,14559561123564150538,2034373494061244639,18419968105562110131,18018331246230178573,17852230345734529247,16071955065293736461,1004957527430096288,13246039053232446778,3465338422407728]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := [[w18,w0,w4,w3,w2,w13],[w5,w18,w0,w4,w3,w2],[w0,w4,w1,w112,w2,w6],[w0,w4,w3,w12,w112,w2],[w236,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w2,w237],[w92,w8,w0,w4,w1,w2],[w92,w0,w4,w1,w2,w6],[w5,w92,w0,w4,w3,w2],[w0,w16,w3,w1,w34,w2],[w7,w0,w16,w3,w1,w2],[w7,w0,w16,w3,w2],[w0,w16,w3,w1,w2,w50],[w40,w0,w16,w3,w1,w2],[w0,w4,w105,w1,w2],[w0,w4,w3,w1,w2,w214],[w0,w4,w16,w1,w2,w6],[w0,w4,w16,w3,w12,w2],[w24,w0,w4,w16,w3,w2],[w0,w4,w328,w1,w2],[w0,w4,w470,w3,w1,w2],[w8,w134,w0,w4,w1,w2],[w7,w0,w3,w1,w2,w90],[w40,w0,w3,w1,w2,w90],[w0,w4,w1,w2,w90,w6],[w0,w4,w3,w471,w1,w2],[w0,w4,w3,w135,w2],[w0,w4,w3,w86,w1,w2],[w0,w4,w3,w86,w2],[w109,w8,w0,w4,w1,w2],[w109,w0,w4,w1,w2,w6],[w7,w0,w151,w3,w1,w2],[w0,w4,w250,w1,w2],[w0,w4,w3,w182,w2],[w113,w0,w4,w3,w1,w2],[w113,w0,w4,w3,w2],[w102,w8,w9,w0,w1,w2],[w9,w0,w4,w1,w2,w17],[w19,w9,w0,w4,w1,w2],[w8,w9,w0,w1,w34,w2],[w8,w9,w7,w0,w1,w2],[w8,w9,w0,w1,w2,w50],[w8,w9,w40,w0,w1,w2],[w9,w0,w4,w27,w1,w2],[w9,w80,w0,w3,w1,w2],[w9,w80,w3,w1,w2],[w9,w0,w1,w34,w2,w6],[w9,w0,w3,w34,w2,w13],[w5,w9,w0,w3,w34,w2],[w9,w0,w3,w1,w111,w2],[w91,w9,w0,w3,w1,w2],[w9,w11,w0,w3,w1,w2],[w9,w11,w3,w1,w2],[w9,w0,w3,w1,w2,w47],[w9,w0,w45,w3,w1,w2],[w9,w7,w0,w1,w2,w6],[w9,w7,w0,w3,w2,w13],[w5,w9,w7,w0,w3,w2],[w9,w215,w0,w3,w1,w2],[w9,w215,w3,w1,w2],[w9,w0,w1,w2,w50,w6],[w9,w0,w3,w148,w1,w2],[w249,w9,w0,w3,w1,w2],[w9,w82,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 277 [12744970394540486879,12745005586013282165,11190190591221751591,12745139630136753679,16092126723273875959,14407668891279035312,17878120609604301288,13961404588933249805,12745049712806706982,15784540278707830667,4431325449957615157,13897864822574661855,2500372053995085606,16498031436993275238,12883376023105290463,5889513002342551025,15906959191564497501,13897857607029382437,1007892483520983486,940675044135198652,6976321563788349248,16105030057986367110,16682776539080590032,4399437716166245377,10795373587303727435,17416871882027636511,17650083642956135693,13690125877365100767,16081333164684218316,1106971801520167632,5912193666903672102,12866553786502603291,16203889827086534129,1005023824526882051,17493529475445210958,2690286009079086896,18424471836011469730,2235206044101934605,11268535]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_3 : List (List Nat) := [[w9,w82,w3,w1,w2],[w9,w0,w76,w1,w2],[w9,w0,w3,w1,w124,w2],[w9,w0,w97,w3,w1,w2],[w9,w40,w0,w1,w2,w6],[w295,w0,w4,w1,w2,w6],[w0,w4,w331,w1,w2,w6],[w9,w10,w0,w4,w1,w2],[w9,w10,w4,w1,w2,w6],[w9,w10,w4,w1,w2],[w9,w70,w4,w1,w2,w6],[w9,w0,w1,w2,w6,w127],[w9,w149,w0,w1,w2,w6],[w9,w0,w4,w12,w1,w6],[w5,w9,w0,w4,w1,w6],[w9,w0,w4,w1,w38,w2],[w9,w32,w4,w3,w1,w2],[w9,w0,w4,w42,w1,w2],[w9,w0,w266,w1,w2,w6],[w9,w0,w3,w1,w472,w2],[w9,w0,w3,w276,w1,w2],[w9,w0,w3,w1,w2,w270],[w9,w0,w3,w473,w1,w2],[w102,w0,w16,w3,w1,w2],[w102,w0,w151,w3,w1,w2],[w102,w9,w0,w1,w41,w2],[w102,w9,w0,w1,w2,w6],[w9,w0,w3,w1,w2,w171],[w9,w0,w216,w3,w1,w2],[w18,w0,w3,w1,w112,w2],[w18,w0,w16,w3,w1,w2],[w18,w0,w16,w3,w2],[w18,w0,w3,w1,w2,w90],[w18,w0,w151,w3,w1,w2],[w8,w18,w9,w0,w1,w2],[w18,w9,w0,w1,w2,w6],[w18,w9,w0,w3,w2,w13],[w5,w18,w9,w0,w3,w2],[w18,w11,w0,w3,w1,w2],[w18,w11,w3,w1,w2],[w18,w0,w3,w1,w2,w171],[w18,w0,w216,w3,w1,w2],[w18,w26,w0,w1,w2],[w8,w18,w0,w3,w1,w2],[w8,w18,w0,w1,w2],[w20,w18,w0,w3,w1,w2],[w18,w21,w0,w3,w1,w2],[w14,w18,w0,w3,w1,w2],[w18,w0,w3,w1,w41,w2],[w51,w18,w0,w3,w1,w2],[w18,w0,w3,w1,w2,w6],[w18,w0,w1,w2,w6],[w22,w18,w0,w1,w2],[w35,w18,w0,w3,w1,w2],[w18,w0,w3,w12,w1,w2],[w18,w0,w3,w1,w2,w13],[w18,w0,w3,w2,w13],[w5,w18,w0,w3,w1,w2],[w5,w18,w0,w3,w2],[w24,w18,w0,w3,w1,w2],[w600,w9,w0,w3,w1,w2],[w9,w0,w1,w112,w2,w6],[w22,w9,w0,w1,w112,w2],[w9,w0,w3,w12,w112,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_3 : LevelN true s10_T 5 s10_d_5_3 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 304 [1960183907535757909,2307847535345922560,6408679437092202626,7563989296709602107,5731740065632149387,10085804497294855675,10087372169513132255,17694514606488477919,10320995807207095821,16203717470452649462,16203853331613552124,13623122746913309951,1958799699004800191,17293964251223984130,6849404231816859405,1981723533903864242,2430238317598011615,10011747293757122600,16076702749104910943,17478334711494082032,17320562820738244389,9223898913252577309,9160914330949115675,16076513792190586363,2157702517105685761,12805987598085962608,9921914871763172347,10311895083979682232,16265239344968168631,5413359687517085168,2087515388101821455,1993115031229878043,5421479405593621599,2736235016659156763,18091487061209812796,4576209585709567813,13452733463368786933,6886832525780564401,14968966798644935351,11743454745750532534,2160357688200200671,3415407675964362690,9366961517907604169,11741340568712378927,2159196604994736059,13329123839909683088,17816088351385842751,14612968794832704285,5989211574507871731,16087735261106418143,1841]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_4 : List (List Nat) := [[w24,w9,w0,w3,w112,w2],[w9,w0,w3,w1,w310,w2],[w236,w9,w0,w3,w1,w2],[w9,w0,w3,w1,w2,w237],[w9,w0,w3,w1,w311,w2],[w92,w0,w16,w3,w1,w2],[w92,w8,w9,w0,w1,w2],[w92,w9,w0,w1,w2,w6],[w92,w9,w0,w3,w2,w13],[w5,w92,w9,w0,w3,w2],[w134,w0,w16,w3,w1,w2],[w109,w0,w16,w3,w1,w2],[w9,w0,w3,w105,w1,w2],[w9,w0,w105,w1,w2],[w9,w0,w3,w1,w2,w214],[w9,w296,w0,w3,w1,w2],[w9,w0,w16,w1,w2,w6],[w22,w9,w0,w16,w1,w2],[w9,w0,w16,w3,w12,w2],[w24,w9,w0,w16,w3,w2],[w26,w0,w16,w1,w2],[w8,w0,w16,w3,w1,w2],[w8,w0,w16,w1,w2],[w15,w0,w16,w3,w1,w2],[w15,w0,w16,w3,w2],[w20,w0,w16,w3,w1,w2],[w20,w0,w16,w3,w2],[w21,w0,w16,w3,w1,w2],[w14,w0,w16,w3,w1,w2],[w0,w16,w3,w105,w1,w2],[w0,w16,w105,w1,w2],[w271,w0,w16,w1,w2],[w0,w16,w3,w1,w2,w214],[w296,w0,w16,w3,w1,w2],[w0,w16,w3,w1,w41,w2],[w51,w0,w16,w3,w1,w2],[w0,w16,w3,w1,w2,w6],[w0,w16,w1,w2,w6],[w22,w0,w16,w1,w2],[w35,w0,w16,w3,w1,w2],[w0,w16,w3,w12,w1,w2],[w0,w16,w3,w12,w2],[w0,w16,w3,w1,w2,w13],[w5,w0,w16,w3,w1,w2],[w24,w0,w16,w3,w1,w2],[w24,w0,w16,w3,w2],[w9,w0,w328,w1,w2],[w9,w0,w3,w1,w601,w2],[w9,w0,w470,w3,w1,w2],[w134,w0,w3,w1,w2,w90],[w8,w134,w9,w0,w1,w2],[w134,w9,w0,w1,w2,w6],[w9,w0,w1,w2,w90,w6],[w22,w9,w0,w1,w2,w90],[w602,w9,w0,w3,w1,w2],[w9,w0,w3,w471,w1,w2],[w603,w9,w0,w3,w1,w2],[w9,w0,w3,w1,w135,w2],[w9,w0,w3,w135,w2],[w9,w0,w3,w86,w1,w2],[w9,w0,w3,w86,w2],[w109,w0,w151,w3,w1,w2],[w109,w8,w9,w0,w1,w2],[w109,w9,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_4 : LevelN true s10_T 5 s10_d_5_4 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 347 [1527246974944783394,3593752784558743338,17634109183872851722,10600894697261710605,17652899562475172319,11505867959376666504,14984353312237886962,17356739684749575672,2158243471191826313,16105439201196039988,2158244142870627393,2427585463389904740,9830249807450742258,10002362832816184824,9711674229769695672,13296878217592954760,10282369211820154356,5899659378920387999,5428277861047811715,2161111565143242143,2159847517036079221,6894160956638588069,15356707732971976394,1006673601242223071,2157331836028450975,7820560255177318166,17417821094253305336,7052548015988531180,2160259283606697664,7052625050595388550,13122916230868365753,5899434956504719839,8205555215586268660,16117017410403256816,2158193849688518753,17830278157588094791,10660274070859253533,3345267554815958892,1987527750031704124,16085986085052735259,17542047678670438257,2160830568613007285,17465487005062946600,10817073879741652972,18114004677093982687,16129393530465371933,13921153920328400753,16105983649412931466,15923425826706422049,17978896963151036895,18143700827708186616,16084076037203280925,3111549597149689441,9376502254378622450,8210299743998435112,15572882920266005183,2346903000145953247,14928499451844592264,17474456245315170744,2909085468237881221,10511218040450093535,18195069278642631094,16095036004542400797,10511355326519701905,10034679]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_5 : List (List Nat) := [[w9,w0,w3,w250,w1,w2],[w9,w0,w250,w1,w2],[w9,w0,w3,w1,w182,w2],[w9,w0,w3,w182,w2],[w113,w9,w0,w3,w1,w2],[w113,w9,w0,w3,w2],[w9,w0,w151,w1,w2,w6],[w22,w9,w0,w151,w1,w2],[w9,w0,w1,w2,w30],[w9,w26,w21,w1,w2],[w9,w26,w0,w12,w1,w2],[w9,w26,w0,w1,w2,w13],[w5,w9,w26,w0,w1,w2],[w24,w9,w26,w0,w1,w2],[w110,w9,w0,w3,w1,w2],[w137,w9,w0,w3,w1,w2],[w96,w9,w0,w3,w1,w2],[w19,w9,w0,w3,w1,w2],[w8,w9,w0,w1,w41,w2],[w8,w51,w9,w0,w1,w2],[w8,w9,w0,w1,w2,w6],[w8,w35,w9,w0,w1,w2],[w110,w8,w9,w0,w1,w2],[w137,w8,w9,w0,w1,w2],[w96,w8,w9,w0,w1,w2],[w9,w0,w1,w2,w17],[w19,w8,w9,w0,w1,w2],[w19,w9,w0,w1,w2],[w8,w9,w0,w12,w1,w2],[w8,w9,w0,w1,w2,w13],[w5,w8,w9,w0,w1,w2],[w24,w8,w9,w0,w1,w2],[w20,w9,w15,w3,w1,w2],[w9,w0,w3,w222,w1,w2],[w9,w150,w0,w3,w1,w2],[w9,w0,w3,w1,w2,w48],[w58,w9,w0,w3,w1,w2],[w9,w78,w0,w3,w1,w2],[w9,w15,w0,w1,w2,w6],[w22,w9,w15,w0,w1,w2],[w9,w15,w0,w3,w2,w13],[w5,w9,w15,w0,w3,w2],[w20,w36,w0,w3,w1,w2],[w9,w0,w3,w474,w1,w2],[w251,w9,w0,w3,w1,w2],[w9,w0,w3,w1,w2,w56],[w147,w9,w0,w3,w1,w2],[w9,w0,w3,w1,w74,w2],[w20,w9,w21,w3,w1,w2],[w20,w9,w0,w1,w2,w6],[w22,w20,w9,w0,w1,w2],[w20,w9,w0,w3,w2,w13],[w5,w20,w9,w0,w3,w2],[w14,w9,w21,w3,w1,w2],[w9,w21,w0,w27,w1,w2],[w9,w0,w3,w27,w1,w2],[w9,w0,w27,w1,w2],[w9,w161,w21,w0,w1,w2],[w9,w0,w3,w1,w75,w2],[w9,w57,w0,w3,w1,w2],[w9,w21,w0,w1,w2,w6],[w22,w9,w21,w0,w1,w2],[w9,w21,w0,w3,w12,w1],[w5,w9,w21,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_5 : LevelN true s10_T 5 s10_d_5_5 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 288 [27599874555873296,17356741584578539528,1349142525400549517,14492012472226004748,16755956840924051592,16098678245491809777,18339184468329101969,16084025589591161117,1025666174977947969,3034849677008806367,10054476347362641823,10055383415893581583,18144838100606639889,9868972138308694153,17987903653119129627,17417788235796434973,18132019608179223069,17722099438788659741,12816984750194493176,17488004117705997072,2806780987695971101,11331584291109436555,17959048123370111006,11028536393750612765,13401198781175638827,17987363846337017593,18131416362097340274,12817203986286705026,14916583828549344757,2160353397795659260,2238302337578950440,11469575286188608176,2304468573807903164,2706297006527187888,2692059601906372127,8943568782177554911,13970072623227280801,18347623072002743797,9348229407379078173,17333051630209069761,2157733480808287216,627039235326557093,17920877082131045872,4319225948163637804,6493612165436170123,16098712798000818417,2241]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_6 : List (List Nat) := [[w108,w14,w9,w0,w1,w2],[w9,w0,w3,w163,w1,w2],[w19,w14,w9,w0,w1,w2],[w9,w0,w3,w1,w79,w2],[w9,w0,w3,w49,w1,w2],[w14,w9,w0,w1,w2,w6],[w14,w22,w9,w0,w1,w2],[w14,w9,w0,w3,w12,w1],[w14,w5,w9,w0,w3,w1],[w183,w0,w3,w1,w41,w2],[w183,w0,w3,w1,w2],[w0,w273,w3,w1,w41,w2],[w0,w273,w3,w1,w2],[w9,w83,w0,w3,w1,w2],[w51,w9,w0,w1,w41,w2],[w9,w0,w1,w41,w2,w6],[w9,w0,w3,w1,w121,w2],[w9,w0,w3,w1,w2,w130],[w93,w9,w0,w3,w1,w2],[w475,w9,w0,w3,w1,w2],[w9,w218,w0,w3,w1,w2],[w359,w9,w0,w3,w1,w2],[w9,w0,w3,w1,w2,w152],[w103,w9,w0,w3,w1,w2],[w9,w0,w3,w255,w1,w2],[w51,w9,w0,w1,w2,w6],[w9,w10,w0,w3,w1,w2],[w9,w10,w3,w1,w2,w6],[w9,w10,w3,w1,w2],[w9,w70,w3,w1,w2,w6],[w35,w9,w0,w1,w2,w6],[w9,w0,w3,w12,w1,w6],[w5,w9,w0,w3,w1,w6],[w9,w0,w3,w46,w1,w2],[w44,w9,w0,w3,w1,w2],[w295,w9,w0,w1,w2,w6],[w9,w0,w1,w2,w6,w421],[w422,w9,w0,w1,w2,w6],[w9,w0,w331,w1,w2,w6],[w9,w10,w0,w1,w2,w6],[w9,w10,w0,w1,w2],[w9,w10,w1,w2,w6],[w9,w10,w1,w2],[w19,w9,w0,w1,w2,w6],[w9,w70,w1,w2,w6],[w9,w0,w12,w1,w2,w6],[w9,w0,w12,w1,w6],[w9,w0,w1,w2,w6,w13],[w5,w9,w0,w1,w2,w6],[w5,w9,w0,w1,w6],[w24,w9,w0,w1,w2,w6],[w9,w0,w46,w1,w2,w6],[w9,w0,w1,w2,w6,w130],[w103,w9,w0,w1,w2,w6],[w44,w9,w0,w1,w2,w6],[w9,w37,w0,w1,w2],[w22,w9,w0,w12,w1,w2],[w22,w9,w0,w1,w2,w13],[w22,w5,w9,w0,w1,w2],[w22,w24,w9,w0,w1,w2],[w9,w81,w0,w3,w1,w2],[w9,w0,w3,w1,w114,w2],[w9,w0,w95,w3,w1,w2],[w35,w9,w0,w3,w12,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_6 : LevelN true s10_T 5 s10_d_5_6 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 344 [4540675931475402555,1284052594973597594,4556235641792057823,5899620952813026058,13268363764658052894,16741324246023665137,5795856909518102306,17713184331732865503,16070203393768910109,15122807779338233553,2159516503253701255,15122814710138736797,17561984318599722969,6182630817417333533,14955151501128949643,2160815087095782899,2159675934327409629,2160832679287491517,14780239588501872621,4895413813361992159,9018543767111586271,1017233038806228464,17429457357371454384,17559603245649702429,13309182198880620061,4281548849146743032,1097710574894178048,2158879945288577983,17298322844725215342,4273386029724929565,16275883837704232763,10086369788011879929,12961887347627003787,3683376124449983992,17878710467604314063,2159088551351849439,17428665704468570094,2158271719505129713,17428736073012469551,16113817833404571125,12786246338663855793,17986039420749406147,3435997969984210717,8367112177761778347,17717687974309884383,17428835948147211805,16077284360555639544,2161712290252846687,16092469788650757199,3389786664194995697,2233818356328171723,16860526494028358648,17794249404198609375,3311274783277793209,16100419214346739536,2159601226048468849,3312400683183934622,16085626613426937744,18001415133354768337,13893655410841206301,16158966038922731000,2159822986117340401,17926300002802334140,15915771599344621341,16118134539685998073,2806781499468263442,8205286729348296079,15]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_7 : List (List Nat) := [[w5,w35,w9,w0,w3,w1],[w55,w9,w0,w3,w1,w2],[w9,w0,w3,w1,w38,w2],[w9,w0,w12,w1,w38,w2],[w9,w0,w1,w38,w2],[w199,w9,w0,w12,w1,w2],[w5,w9,w0,w3,w12,w2],[w24,w9,w0,w3,w12,w1],[w9,w0,w3,w12,w1,w13],[w9,w0,w3,w12,w2,w13],[w184,w0,w3,w1,w2,w13],[w184,w0,w3,w1,w2],[w0,w185,w3,w1,w2,w13],[w0,w185,w3,w1,w2],[w9,w54,w0,w3,w1,w2],[w476,w9,w0,w3,w1,w2],[w5,w9,w0,w3,w1,w13],[w24,w9,w0,w3,w2,w13],[w5,w9,w88,w3,w1,w2],[w5,w9,w32,w3,w1,w2],[w9,w32,w0,w3,w1,w2],[w9,w32,w3,w1,w2],[w9,w0,w3,w206,w1,w2],[w5,w24,w9,w0,w3,w1],[w5,w24,w9,w0,w3,w2],[w24,w186,w0,w3,w1,w2],[w186,w0,w3,w1,w2],[w24,w142,w0,w3,w1,w2],[w142,w0,w3,w1,w2],[w9,w59,w0,w3,w1,w2],[w24,w9,w0,w42,w1,w2],[w9,w0,w3,w42,w1,w2],[w9,w0,w42,w1,w2],[w24,w9,w0,w181,w1,w2],[w0,w4,w1,w2,w17],[w19,w0,w4,w1,w2],[w8,w7,w0,w1,w2],[w8,w0,w4,w12,w1,w2],[w8,w0,w4,w1,w2,w13],[w5,w8,w0,w4,w1,w2],[w24,w8,w0,w4,w1,w2],[w15,w0,w4,w1,w2,w30],[w20,w0,w4,w1,w2,w30],[w21,w0,w4,w1,w2,w30],[w21,w0,w4,w1,w30],[w14,w0,w4,w1,w2,w30],[w14,w0,w4,w1,w30],[w10,w0,w4,w1,w2,w30],[w10,w0,w4,w1,w2],[w19,w0,w4,w1,w2,w30],[w7,w0,w1,w2,w30],[w0,w4,w12,w1,w2,w30],[w0,w4,w12,w1,w30],[w0,w4,w1,w2,w30,w13],[w5,w0,w4,w1,w2,w30],[w5,w0,w4,w1,w30],[w24,w0,w4,w1,w2,w30],[w0,w4,w423,w1,w2,w30],[w0,w4,w1,w2,w30,w332],[w333,w0,w4,w1,w2,w30],[w424,w0,w4,w1,w2,w30],[w18,w26,w15,w0,w1,w2],[w26,w150,w0,w4,w1,w2],[w26,w0,w4,w1,w2,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_7 : LevelN true s10_T 5 s10_d_5_7 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 348 [17474493922209644508,16099509617360386077,14181839002154168449,5914035220403199480,12885945183625935711,2158472285363696267,16741394039793458159,1360052100661370662,3411654698265030132,17338609393619789562,11105296891010682925,9358447168997536223,3543768869606796789,3310868302604538591,17908604990123073441,13552139969876676653,16076586380098823921,3311956739346005425,3311675179035218577,2157807920653459361,7502418850280582056,17443249499311772383,14265100946125062445,18176415357332775401,14029753772662797168,5425690171674974670,18383412482933007071,4247160514311633194,17319423128337468145,12839193140383838320,16072822464831157935,6886341238638640930,12808151796826713598,13310832020379807217,12840570911735019699,17415896681653720051,17562303956336489005,7045937553018155821,7148122399445197279,4281499209287907510,16427195780369825595,1953155701684789049,18359046490178204383,16137292459597091629,3759935519399473218,1104558335729797888,7218700805424684540,3665860766004267295,4818582270251380221,3311193847916408311,17848964751475732707,16118996547724575789,7411610168073501506,17380200005783494491,3314423784367930851,4818803420280577812,4818785827990461198,4818575821177811903,17889106085071075255,16072576174380815661,13175882002865291858,6912]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_8 : List (List Nat) := [[w58,w26,w0,w4,w1,w2],[w78,w26,w0,w4,w1,w2],[w26,w15,w21,w4,w1,w2],[w7,w26,w15,w0,w1,w2],[w26,w15,w0,w4,w2,w13],[w5,w26,w15,w0,w4,w2],[w26,w0,w28,w1,w2],[w26,w0,w4,w1,w2,w56],[w26,w0,w4,w1,w74,w2],[w5,w20,w26,w0,w4,w2],[w21,w10,w0,w4,w1,w2],[w14,w26,w21,w4,w1,w2],[w57,w26,w0,w4,w1,w2],[w7,w26,w21,w0,w1,w2],[w26,w21,w0,w4,w12,w1],[w5,w26,w21,w0,w4,w1],[w19,w14,w0,w4,w1,w2],[w26,w0,w4,w49,w1,w2],[w14,w7,w26,w0,w1,w2],[w14,w26,w0,w4,w12,w1],[w14,w5,w26,w0,w4,w1],[w7,w11,w26,w0,w1,w2],[w11,w26,w0,w1,w2],[w7,w26,w0,w1,w2,w47],[w7,w26,w0,w45,w1,w2],[w7,w26,w0,w12,w1,w2],[w7,w26,w0,w2,w13],[w5,w7,w26,w0,w1,w2],[w5,w7,w26,w0,w2],[w0,w4,w12,w1,w217,w2],[w0,w4,w1,w217,w2],[w55,w26,w0,w4,w1,w2],[w5,w26,w0,w4,w12,w2],[w26,w0,w4,w12,w2,w13],[w26,w54,w0,w4,w1,w2],[w26,w54,w4,w1,w2],[w39,w26,w0,w1,w2],[w26,w32,w0,w4,w1,w2],[w5,w24,w26,w0,w4,w2],[w419,w0,w4,w1,w2],[w26,w59,w0,w4,w1,w2],[w26,w0,w43,w1,w2],[w211,w0,w3,w1,w2],[w0,w604,w3,w1,w2],[w140,w0,w1,w2,w6],[w140,w0,w3,w12,w1,w2],[w140,w0,w3,w1,w2,w13],[w5,w140,w0,w3,w1,w2],[w24,w140,w0,w3,w1,w2],[w7,w11,w3,w69,w1,w2],[w11,w3,w69,w1,w2],[w7,w0,w212,w3,w1,w2],[w0,w212,w3,w1,w2],[w7,w0,w69,w1,w2,w6],[w7,w0,w3,w178,w1,w2],[w7,w0,w3,w298,w1,w2],[w122,w7,w0,w3,w1,w2],[w7,w0,w3,w69,w2,w13],[w5,w7,w0,w3,w69,w2],[w0,w4,w178,w1,w2,w6],[w299,w0,w4,w1,w2,w6],[w122,w0,w4,w1,w2,w6],[w122,w0,w4,w1,w6],[w0,w4,w27,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_8 : LevelN true s10_T 5 s10_d_5_8 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 347 [17366362046357775071,13065751179482804155,2512746396974767873,13020387365251718653,7770368432271793,5971757910136643339,3311925693980532583,18248426325827384851,10341722641879999277,5971504014078019319,17412374082297867768,5971608307968727581,13055365583587323381,5971751130951265782,3312904756728638972,2512757719508963813,11187210552747340212,5414784677610446747,7124682713379037003,50211257031470576,16088597227827847903,16107394260241679714,3314401983070404434,13777319449947147235,14996406975967113216,12998196829617152735,1454082424716339957,13174486833802730331,11902437619383910653,7378412277671547615,4818676851404975603,16076450316551466485,10677457522452723200,2164953985654513419,16085434757464383259,2160393973056780866,7136963158650052506,243722947039052534,16442063560159206171,3310339247585812251,3311467030405849750,6185181700253752246,13127412400681787880,7124666220551551787,3198364865092661263,7124648628319346456,12804213277456347791,3312874107837674681,5129023225342937895,16092851973120160479,17902617171716585074,16097885950777956141,18118790458375010674,3311283114513409837,17542329703492411335,16088878764676585261,6281957565860281442,3310901671197762271,3310399910829023159,9430265138389376950,17538005270121340673,3725240384597522221,12906255690543002291,183581509365234]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_9 : List (List Nat) := [[w0,w4,w69,w12,w1,w6],[w5,w0,w4,w69,w1,w6],[w211,w0,w3,w178,w1,w2],[w0,w4,w3,w1,w2,w605],[w426,w0,w4,w3,w1,w2],[w0,w4,w3,w178,w2,w13],[w5,w0,w4,w3,w178,w2],[w0,w275,w3,w1,w2],[w0,w4,w3,w1,w2,w427],[w5,w299,w0,w4,w3,w2],[w425,w0,w4,w3,w1,w2],[w5,w0,w4,w3,w298,w1],[w19,w122,w0,w4,w1,w2],[w0,w4,w3,w428,w1,w2],[w122,w0,w4,w3,w12,w1],[w122,w5,w0,w4,w3,w1],[w429,w0,w4,w3,w1,w2],[w39,w0,w3,w69,w1,w2],[w0,w4,w3,w606,w1,w2],[w32,w4,w3,w69,w1,w2],[w0,w4,w3,w607,w1,w2],[w0,w43,w3,w69,w1,w2],[w0,w4,w3,w608,w1,w2],[w0,w4,w3,w1,w2,w87],[w0,w4,w3,w1,w87],[w0,w4,w3,w136,w1],[w110,w7,w0,w3,w1,w2],[w254,w0,w3,w1,w2],[w0,w4,w1,w154,w2,w6],[w0,w4,w3,w1,w188],[w115,w0,w4,w3,w1,w2],[w115,w0,w4,w3,w1],[w0,w339,w3,w1,w2],[w0,w4,w3,w1,w2,w477],[w7,w0,w3,w94,w1,w2],[w0,w4,w94,w1,w41,w2],[w0,w4,w94,w1,w2,w6],[w0,w4,w3,w1,w2,w478],[w0,w4,w3,w239,w1,w2],[w96,w7,w0,w3,w1,w2],[w5,w96,w0,w4,w3,w1],[w7,w0,w3,w1,w2,w17],[w106,w0,w3,w1,w2],[w0,w4,w1,w41,w2,w17],[w51,w0,w4,w1,w2,w17],[w0,w4,w1,w2,w17,w6],[w0,w4,w1,w17,w6],[w35,w0,w4,w1,w2,w17],[w0,w4,w3,w1,w17,w13],[w24,w0,w4,w3,w1,w17],[w0,w4,w3,w219,w1,w2],[w0,w4,w3,w174,w1,w2],[w19,w7,w0,w3,w1,w2],[w19,w0,w4,w3,w12,w1],[w19,w5,w0,w4,w3,w1],[w7,w0,w3,w116,w1,w2],[w242,w0,w4,w3,w1,w2],[w0,w4,w3,w116,w1,w13],[w8,w0,w28,w3,w1,w2],[w7,w342,w0,w3,w1,w2],[w300,w7,w0,w3,w1,w2],[w8,w7,w71,w3,w1,w2],[w8,w7,w11,w3,w1,w2],[w8,w11,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_9 : LevelN true s10_T 5 s10_d_5_9 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 246 [16112883871299022330,18118790499290955634,16086197008840198189,18407020259725300338,13871895913241364013,4733708579063405344,17835062838003466975,8058960620485031981,4401033094693796202,3310823222637654751,11866711437065039752,3127419148031056626,13367492020686004703,16081066976703163890,8338465230497250465,901528857565823711,9430266968826025296,3995891239416422269,4821657752421958367,5988418276959264991,3311465770883685173,4118873867744894745,10583259506575748595,16115838327752044019,16102952461809874066,2458975922960402578,3312882608020034271,4292739518709615049,11736274607121444345,12912833427141746432,17550988304076844530,4148624477559269933,3576666667488567091,3311732180906799915,11736169846330487866,11736215899541745142,2349554212546358775,700770298012498352,10177435]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_10 : List (List Nat) := [[w8,w11,w3,w1,w2],[w8,w7,w0,w153,w1,w2],[w128,w8,w7,w0,w1,w2],[w8,w7,w0,w1,w41,w2],[w8,w51,w7,w0,w1,w2],[w8,w7,w0,w1,w2,w6],[w8,w35,w7,w0,w1,w2],[w8,w7,w0,w3,w2,w13],[w5,w8,w7,w0,w3,w2],[w8,w83,w0,w4,w1,w2],[w8,w83,w4,w1,w2],[w8,w77,w0,w1,w2],[w8,w0,w4,w1,w121,w2],[w93,w8,w0,w4,w1,w2],[w8,w218,w0,w4,w1,w2],[w8,w218,w4,w1,w2],[w8,w0,w4,w1,w2,w152],[w8,w0,w4,w255,w1,w2],[w8,w10,w0,w4,w1,w2],[w8,w10,w4,w1,w2],[w8,w0,w4,w12,w1,w6],[w5,w8,w0,w4,w1,w6],[w8,w0,w4,w46,w1,w2],[w44,w8,w0,w4,w1,w2],[w8,w81,w0,w4,w1,w2],[w8,w81,w4,w1,w2],[w8,w0,w4,w1,w114,w2],[w8,w0,w4,w95,w1,w2],[w8,w35,w0,w4,w12,w1],[w5,w8,w35,w0,w4,w1],[w8,w39,w0,w3,w1,w2],[w8,w32,w4,w3,w1,w2],[w8,w0,w43,w3,w1,w2],[w8,w7,w0,w338,w1,w2],[w8,w0,w4,w1,w472,w2],[w8,w0,w4,w276,w1,w2],[w8,w0,w4,w1,w2,w270],[w8,w0,w4,w473,w1,w2],[w102,w0,w4,w1,w154,w2],[w102,w0,w4,w1,w2,w17],[w102,w8,w7,w0,w1,w2],[w102,w8,w40,w0,w1,w2],[w8,w0,w4,w1,w2,w87],[w8,w0,w4,w1,w87],[w8,w0,w4,w136,w1,w2],[w8,w0,w4,w136,w1],[w110,w0,w4,w1,w154,w2],[w110,w0,w4,w1,w2,w17],[w110,w8,w7,w0,w1,w2],[w19,w0,w4,w1,w154,w2],[w8,w0,w23,w1,w154,w2],[w8,w7,w0,w1,w154,w2],[w8,w254,w0,w4,w1,w2],[w8,w254,w0,w1,w2],[w8,w0,w4,w1,w188,w2],[w8,w0,w4,w1,w188],[w115,w8,w0,w4,w1,w2],[w115,w8,w0,w4,w1],[w8,w0,w339,w1,w2],[w8,w0,w4,w1,w2,w477],[w8,w0,w4,w1,w609,w2],[w137,w0,w4,w94,w1,w2],[w137,w0,w4,w1,w2,w17],[w137,w8,w7,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_10 : LevelN true s10_T 5 s10_d_5_10 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 299 [10583397749132407451,3312877612533624304,14568574945725702058,11234842771080798107,2428248388215481055,3111411974495838943,3311466870398922224,15721486531097915594,16134759144204309215,12889280466954089650,18027338330571222518,17844070522589655775,6498118749009939245,12889120911511368415,12913615012126650473,17294863665612926450,10608510586057906477,17344122161101482851,3311161343595899181,3586566376501371897,733509672521380534,16126033419726433075,17570403288302263730,16946468384824875821,7360837505331158880,16139544227198479155,17734099943560179906,17570507171112454957,17417216059099778093,4336385937718324269,16071381980259850643,3945961454824190914,4090077071785778953,17488235875093889759,3311160312805956653,16081012602619818940,18285423505114837937,16099293340157053997,18213365704918350786,2102601389529889837,17641408144220541663,9020132495728794925,59355595749774047,2102604408921656825,17641408539076196761,16081560392351055149,3312847901267956434,17713465675726643020,17488512190849977645,16130818488000512245,14784740868534172626,18145811293896168159,56621]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_11 : List (List Nat) := [[w19,w0,w4,w94,w1,w2],[w8,w0,w4,w610,w1,w2],[w8,w0,w23,w94,w1,w2],[w8,w7,w0,w94,w1,w2],[w8,w0,w4,w1,w2,w478],[w8,w611,w0,w4,w1,w2],[w8,w0,w4,w1,w314,w2],[w8,w0,w4,w239,w1,w2],[w96,w0,w4,w1,w2,w17],[w96,w8,w7,w0,w1,w2],[w96,w8,w0,w4,w12,w1],[w5,w96,w8,w0,w4,w1],[w19,w0,w4,w1,w2,w17],[w19,w0,w4,w1,w17],[w8,w0,w23,w1,w2,w17],[w8,w7,w0,w1,w2,w17],[w8,w106,w0,w4,w1,w2],[w8,w106,w0,w1,w2],[w8,w0,w4,w1,w17,w13],[w24,w8,w0,w4,w1,w17],[w8,w0,w4,w219,w1,w2],[w302,w8,w0,w4,w1,w2],[w15,w0,w4,w1,w2,w17],[w20,w0,w4,w1,w2,w17],[w21,w0,w4,w1,w2,w17],[w21,w0,w4,w1,w17],[w14,w0,w4,w1,w2,w17],[w14,w0,w4,w1,w17],[w0,w23,w1,w2,w17],[w0,w4,w1,w34,w2,w17],[w7,w0,w4,w1,w2,w17],[w7,w0,w1,w2,w17],[w0,w4,w1,w2,w17,w50],[w40,w0,w4,w1,w2,w17],[w0,w278,w1,w2,w17],[w106,w0,w4,w1,w2,w17],[w106,w0,w1,w2,w17],[w0,w4,w12,w1,w2,w17],[w0,w4,w1,w2,w17,w13],[w0,w4,w1,w17,w13],[w5,w0,w4,w1,w2,w17],[w24,w0,w4,w1,w2,w17],[w24,w0,w4,w1,w17],[w0,w4,w219,w1,w2,w17],[w302,w0,w4,w1,w2,w17],[w8,w0,w4,w1,w220,w2],[w8,w0,w4,w174,w1,w2],[w19,w0,w4,w116,w1,w2],[w19,w8,w7,w0,w1,w2],[w19,w8,w0,w4,w12,w1],[w19,w5,w8,w0,w4,w1],[w19,w10,w0,w4,w1,w2],[w19,w10,w4,w1,w2],[w19,w0,w4,w1,w220,w2],[w19,w0,w4,w174,w1,w2],[w19,w15,w0,w4,w1,w2],[w19,w20,w0,w4,w1,w2],[w19,w21,w0,w4,w1,w2],[w19,w0,w23,w1,w2],[w19,w0,w4,w1,w34,w2],[w19,w7,w0,w4,w1,w2],[w19,w7,w0,w1,w2],[w19,w0,w4,w1,w2,w50],[w19,w40,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_11 : LevelN true s10_T 5 s10_d_5_11 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 355 [17090593044053529311,1021737660671670585,3314300655452958201,16347818355292561259,17987292110210870771,5633423428670021165,16110341435658642143,11016613016854804450,18078257057015672313,16126877875526667821,11059881678455307746,16068964614201486841,3741978866356190434,16347796042396267231,16149336243349354812,17650415352065225439,9164252339760815917,17500772163122148479,17500899288981384697,14928865360355103670,17500983315608331161,3356165982831959961,16103915688837444319,13839265747755200515,4463352962793371383,3110650602443759392,16095933209224542063,17943431066194671363,16118451210375127069,279078577431772163,1242413040376233470,1431864302515319519,5854103456837615090,16801679163034833887,4465737331327352833,16112046111506816897,4463886902167990291,3313826751931735985,4465827090262980974,3387338035495402545,16109144922197563890,4463915914100601123,1431899756581609296,2467404233641639412,17664207639077397471,16110339236592607088,4464145936989550115,16069474556374383730,4465921423629481714,18168611354383212466,12816993842857235005,10465791674289241589,14041943528826475487,16113367043375329526,16127739856372092707,3737709204549350691,17632400880541283216,16078763200809504301,11363390658286845106,2033007853871182815,12727980907909034795,7151141386472078834,16101281205369430751,12912909941739210803,6857692476151404994,4463836012147326452,7940935978073710531,4463832228332876473,1458586028648180723,4890685161009831916,17745272333959820212,17829625777875796797,4890773122023939909,18105560303468297721,16133087923122717757,511811]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_12 : List (List Nat) := [[w19,w0,w4,w12,w1,w2],[w19,w0,w4,w12,w1],[w19,w0,w4,w1,w2,w13],[w19,w5,w0,w4,w1,w2],[w19,w5,w0,w4,w1],[w19,w24,w0,w4,w1,w2],[w8,w0,w4,w612,w1,w2],[w8,w0,w23,w116,w1,w2],[w8,w7,w0,w116,w1,w2],[w8,w0,w4,w1,w317,w2],[w242,w8,w0,w4,w1,w2],[w8,w0,w4,w116,w1,w13],[w24,w8,w0,w4,w116,w1],[w20,w8,w15,w4,w1,w2],[w8,w107,w15,w0,w1,w2],[w8,w0,w4,w157,w1,w2],[w8,w18,w15,w0,w1,w2],[w8,w150,w0,w4,w1,w2],[w8,w0,w4,w1,w2,w48],[w58,w8,w0,w4,w1,w2],[w8,w78,w0,w4,w1,w2],[w8,w15,w0,w23,w1,w2],[w8,w7,w15,w0,w1,w2],[w8,w15,w0,w4,w2,w13],[w5,w8,w15,w0,w4,w2],[w20,w8,w0,w28,w1,w2],[w8,w0,w4,w28,w1,w2],[w8,w0,w28,w1,w2],[w20,w8,w0,w159,w1,w2],[w251,w8,w0,w4,w1,w2],[w8,w0,w4,w1,w2,w56],[w147,w8,w0,w4,w1,w2],[w8,w0,w4,w1,w74,w2],[w20,w8,w21,w4,w1,w2],[w20,w8,w0,w23,w1,w2],[w20,w8,w7,w0,w1,w2],[w20,w8,w0,w4,w2,w13],[w5,w20,w8,w0,w4,w2],[w21,w37,w0,w4,w1,w2],[w14,w8,w21,w4,w1,w2],[w8,w0,w4,w479,w1,w2],[w8,w0,w4,w1,w75,w2],[w8,w57,w0,w4,w1,w2],[w8,w21,w0,w23,w1,w2],[w8,w7,w21,w0,w1,w2],[w8,w21,w0,w4,w12,w1],[w5,w8,w21,w0,w4,w1],[w8,w0,w4,w224,w1,w2],[w8,w0,w4,w1,w79,w2],[w8,w0,w4,w49,w1,w2],[w14,w8,w0,w23,w1,w2],[w14,w8,w7,w0,w1,w2],[w14,w8,w0,w4,w12,w1],[w14,w5,w8,w0,w4,w1],[w8,w36,w0,w1,w2],[w8,w0,w23,w12,w1,w2],[w8,w0,w23,w1,w2,w13],[w5,w8,w0,w23,w1,w2],[w24,w8,w0,w23,w1,w2],[w8,w80,w0,w4,w1,w2],[w8,w7,w0,w1,w34,w2],[w8,w0,w4,w34,w2,w13],[w5,w8,w0,w4,w34,w2],[w8,w0,w4,w1,w111,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_12 : LevelN true s10_T 5 s10_d_5_12 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 246 [17668710976712090591,2584825659105992593,4890632384591910910,14140735753550118395,4989411915866562347,10579763688254620639,4465376067233133535,6043660541737820051,16114792042577787328,4463704806073957939,1432131753606373220,17855016290328998142,6043713318346284918,6043559480794627578,4466514909386181404,13382007532661432245,4463150361088441844,17671544598296750309,28111485141226671,6043554436156967681,11762822883641863678,17415905441261488175,1602706127280103213,16079607620737217551,17313593933132247907,7196553176623836973,17425339499662204677,3425467687044582218,1823833801590455796,4464896694558090207,16113648568058753894,17403665913005079282,18154818423818018634,7196698526015858237,14284847800435228155,7196583145830947228,964860894829424700,197986719014740959,14912227564872098783,8349400197036695310,17428956112774863297,16106191746724986941,12858867146546974035,16136946137797246450,12615776576296944499,4464883482926464498,7454547261548441664,12620280160859784159,876475282]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_13 : List (List Nat) := [[w8,w0,w4,w1,w2,w360],[w91,w8,w0,w4,w1,w2],[w480,w8,w0,w4,w1,w2],[w8,w7,w71,w4,w1,w2],[w8,w7,w11,w4,w1,w2],[w8,w11,w0,w4,w1,w2],[w8,w11,w4,w1,w2],[w8,w131,w0,w4,w1,w2],[w8,w0,w4,w1,w2,w47],[w104,w8,w0,w4,w1,w2],[w8,w0,w4,w45,w1,w2],[w8,w7,w0,w1,w2,w50],[w8,w7,w40,w0,w1,w2],[w8,w7,w0,w4,w2,w13],[w5,w8,w7,w0,w4,w2],[w432,w8,w7,w0,w1,w2],[w8,w7,w342,w0,w1,w2],[w300,w8,w7,w0,w1,w2],[w8,w433,w7,w0,w1,w2],[w8,w18,w7,w0,w1,w2],[w8,w7,w71,w1,w2],[w8,w7,w11,w0,w1,w2],[w8,w7,w11,w1,w2],[w8,w11,w0,w1,w2],[w8,w11,w1,w2],[w8,w131,w7,w0,w1,w2],[w8,w7,w0,w1,w2,w47],[w104,w8,w7,w0,w1,w2],[w8,w7,w0,w45,w1,w2],[w8,w7,w0,w12,w1,w2],[w8,w7,w0,w1,w2,w13],[w8,w7,w0,w2,w13],[w5,w8,w7,w0,w1,w2],[w5,w8,w7,w0,w2],[w24,w8,w7,w0,w1,w2],[w8,w215,w0,w4,w1,w2],[w8,w40,w0,w1,w2,w50],[w8,w0,w4,w148,w1,w2],[w249,w8,w0,w4,w1,w2],[w40,w279,w0,w4,w1,w2],[w279,w0,w4,w1,w2],[w191,w40,w0,w4,w1,w2],[w191,w0,w4,w1,w2],[w8,w82,w0,w4,w1,w2],[w8,w0,w4,w1,w124,w2],[w8,w0,w97,w4,w1,w2],[w0,w4,w12,w1,w192,w2],[w0,w4,w1,w192,w2],[w193,w0,w4,w12,w1,w2],[w193,w0,w4,w1,w2],[w55,w8,w0,w4,w1,w2],[w8,w0,w4,w1,w481,w2],[w5,w8,w0,w4,w12,w2],[w24,w8,w0,w4,w12,w1],[w8,w0,w4,w12,w1,w13],[w8,w0,w4,w12,w2,w13],[w8,w54,w0,w4,w1,w2],[w8,w0,w201,w1,w2,w13],[w8,w39,w0,w4,w1,w2],[w8,w39,w0,w1,w2,w13],[w8,w39,w0,w1,w2],[w5,w8,w0,w4,w1,w13],[w24,w8,w0,w4,w2,w13],[w5,w8,w88,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_13 : LevelN true s10_T 5 s10_d_5_13 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 346 [9923030014473663407,17634324486561414641,17492789761194806541,6070278369262132269,11212704397381590939,16112544857078592479,18119071635233945971,279178362960332605,279005367259708151,4464667669721799416,17559280126448099319,16084674180957579069,7223193263237101827,17564846873246462943,16098184992724568125,341045275911305091,2159548786534506283,8376125776513932064,9502463551339766495,17632914162179390969,16121248357218740285,13277702074464733315,9502516315097248948,17887733137335139836,16122954808757883871,6043549547615877443,17634798576590845118,2971796946543118141,13151600773798011615,15937666041895464441,18150314906409161439,16115073472805195837,4465793207623071827,10655350958215913289,12195177779494993399,18272194168593552351,738015017615485245,18303719292970173407,17631858561294256189,16129710232797391421,4467293612932985763,7655545025770495976,17911906108209341407,8349560725501632298,18366487468901547510,16124080684407927101,17887727639770364755,17988467254629602271,16090106092380465725,4466326045015800739,16130273170671206538,17645911873468627107,16133087875609612605,665963764218265411,17412006639765197791,16075385549138909757,17434405988294590115,6705280236062643167,7363485443957916566,12938986725326797209,3567940707495883665,17310412173381123846,7393111835403302973,16112025956187889561,4163922659962122675,11808204262988816191,12961084016276796983,12961108205440851810,7998713854060871155,2584849578547363316,16136747048122774003,16095871338325406547,12610710035161282723,13897966108148]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_14 : List (List Nat) := [[w5,w8,w32,w4,w1,w2],[w8,w32,w0,w4,w1,w2],[w8,w32,w4,w1,w2],[w8,w0,w4,w205,w1,w2],[w5,w24,w8,w0,w4,w1],[w5,w24,w8,w0,w4,w2],[w24,w194,w0,w4,w1,w2],[w194,w0,w4,w1,w2],[w24,w144,w0,w4,w1,w2],[w144,w0,w4,w1,w2],[w8,w59,w0,w4,w1,w2],[w24,w8,w0,w43,w1,w2],[w8,w0,w4,w43,w1,w2],[w8,w0,w43,w1,w2],[w24,w8,w0,w190,w1,w2],[w15,w0,w28,w3,w1,w2],[w20,w107,w15,w3,w1,w2],[w20,w18,w15,w3,w1,w2],[w20,w15,w4,w1,w2,w6],[w5,w20,w15,w4,w3,w2],[w0,w4,w3,w1,w2,w56],[w20,w0,w4,w1,w2,w6],[w5,w20,w0,w4,w3,w2],[w36,w15,w0,w3,w1,w2],[w36,w15,w3,w1,w2],[w107,w0,w3,w1,w2,w48],[w58,w107,w0,w3,w1,w2],[w107,w15,w3,w1,w60,w2],[w107,w15,w0,w1,w2,w6],[w107,w15,w0,w3,w2,w13],[w5,w107,w15,w0,w3,w2],[w613,w0,w4,w3,w1,w2],[w0,w4,w157,w1,w2,w6],[w0,w4,w157,w3,w2,w13],[w5,w0,w4,w157,w3,w2],[w11,w15,w4,w3,w1,w2],[w18,w11,w15,w3,w1,w2],[w11,w15,w0,w3,w1,w2],[w11,w15,w3,w1,w2],[w18,w15,w0,w16,w3,w2],[w18,w0,w3,w222,w1,w2],[w110,w18,w0,w3,w1,w2],[w18,w150,w0,w3,w1,w2],[w18,w0,w3,w1,w2,w48],[w58,w18,w0,w3,w1,w2],[w18,w78,w0,w3,w1,w2],[w18,w15,w3,w1,w60,w2],[w18,w15,w0,w1,w2,w6],[w22,w18,w15,w0,w1,w2],[w18,w15,w0,w3,w2,w13],[w5,w18,w15,w0,w3,w2],[w482,w15,w0,w3,w1,w2],[w482,w0,w3,w1,w2],[w7,w0,w3,w222,w1,w2],[w614,w0,w4,w3,w1,w2],[w15,w0,w4,w3,w1,w87],[w15,w0,w4,w3,w136,w1],[w58,w0,w4,w3,w1,w2],[w55,w15,w4,w3,w1,w2],[w15,w0,w4,w252,w1,w2],[w57,w15,w0,w4,w3,w2],[w150,w0,w4,w3,w1,w48],[w55,w0,w4,w3,w1,w2],[w0,w4,w252,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_14 : LevelN true s10_T 5 s10_d_5_14 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 243 [16085729374353309169,17605660981360749489,16085518645079263037,16084803840775157683,10634800887077140915,12961252679259471353,10595623086608741051,16139280327270935347,658615588888638131,843263413101375967,16076473678467347423,2160799693557069603,16108036622009696475,15157748413056072371,4464854980459584732,1013287092663607259,3255928795663610847,17930334855466290565,10168070205363194941,4464227474228823007,14114083053627408204,15128087988735327733,17493071374958707679,14114048731705744445,14717194841668695795,15870107142160592059,13714550641051742802,17023043019997234356,16139843285802582751,4463863135899349203,4463872339336224573,3312067532273086700,17982622061838520264,13390291914825858109,5493811913246776827,5456985804372136415,15942176242880205791,17095088393041034736,6133325259342861279,17569632575183967199,11330481428355550781,3682680242124608479,4463827406360403739,3145040027620660061,2179169208990421983,3116279746215983670,107144159]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_15 : List (List Nat) := [[w57,w0,w4,w3,w1,w2],[w7,w150,w0,w3,w1,w2],[w58,w0,w4,w3,w1,w48],[w195,w15,w0,w3,w1,w2],[w22,w15,w0,w4,w1,w48],[w5,w15,w0,w4,w3,w48],[w15,w0,w4,w3,w2,w13],[w21,w0,w4,w3,w1,w48],[w14,w0,w4,w3,w1,w48],[w54,w0,w4,w3,w1,w2],[w0,w23,w3,w1,w2,w48],[w7,w0,w3,w1,w2,w48],[w0,w4,w3,w1,w48,w50],[w40,w0,w4,w3,w1,w48],[w0,w615,w3,w1,w2,w48],[w195,w0,w3,w1,w2,w48],[w195,w0,w3,w1,w2],[w0,w4,w1,w2,w48,w6],[w22,w0,w4,w1,w2,w48],[w22,w0,w4,w1,w48],[w0,w4,w3,w12,w1,w48],[w5,w0,w4,w3,w1,w48],[w15,w32,w4,w3,w1,w2],[w15,w0,w4,w3,w49,w2],[w58,w78,w0,w4,w3,w1],[w58,w32,w4,w3,w1,w2],[w32,w0,w4,w3,w1,w2],[w58,w0,w4,w3,w49,w2],[w0,w4,w3,w49,w1,w2],[w0,w4,w3,w1,w2,w48],[w58,w0,w23,w3,w1,w2],[w58,w7,w0,w3,w1,w2],[w58,w0,w4,w1,w2,w6],[w58,w22,w0,w4,w1,w2],[w15,w0,w341,w3,w1,w2],[w15,w0,w4,w200,w1,w2],[w22,w78,w15,w0,w4,w1],[w5,w78,w15,w0,w4,w3],[w59,w0,w4,w3,w1,w2],[w0,w341,w3,w1,w2],[w0,w4,w200,w1,w2],[w14,w78,w0,w4,w3,w1],[w7,w78,w0,w3,w1,w2],[w22,w78,w0,w4,w1],[w5,w78,w0,w4,w3,w1],[w203,w15,w4,w3,w1,w2],[w203,w4,w3,w1,w2],[w15,w4,w1,w60,w2,w6],[w15,w0,w4,w27,w1,w2],[w15,w0,w4,w3,w75,w2],[w5,w15,w21,w0,w4,w3],[w15,w0,w4,w3,w79,w2],[w14,w5,w15,w0,w4,w3],[w7,w15,w0,w3,w1,w2],[w15,w0,w23,w1,w2,w6],[w15,w0,w23,w3,w2,w13],[w5,w15,w0,w23,w3,w2],[w7,w15,w71,w3,w1,w2],[w7,w11,w15,w3,w1,w2],[w7,w15,w0,w1,w2,w6],[w22,w7,w15,w0,w1,w2],[w7,w15,w0,w3,w2,w13],[w5,w7,w15,w0,w3,w2],[w0,w616,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_15 : LevelN true s10_T 5 s10_d_5_15 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 203 [4485004885329437663,4465192852762101029,16091557548572654493,4465934498800334051,16419938240433479518,3030686033413046055,17418203584863793592,15109697276239457853,2157927278512102102,4463770223420538875,16293448880731024782,15369362575992943965,16072570771235558965,841396817971567843,4466396412998706143,9251483367314433502,3112181689232334450,18438826998194168799,17632734812926947771,2251232188588560189,17572940328743709631,15942169577098460656,17572839309435925471,17489152868395905204,10309530573692383004,1282106780225060346,12739929875173487583,13476168611791650298,4463850273021490143,15266933035066478396,16069331601538891249,18136263840105362131,4464426086105300285,10132643694]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_16 : List (List Nat) := [[w617,w0,w4,w3,w1,w2],[w15,w0,w4,w76,w1,w2],[w15,w0,w4,w3,w124,w2],[w15,w0,w97,w4,w3,w2],[w77,w15,w0,w3,w1,w2],[w172,w0,w4,w3,w1,w2],[w343,w0,w4,w3,w1,w2],[w15,w10,w4,w3,w1,w2],[w5,w15,w0,w4,w3,w6],[w172,w0,w4,w1,w2,w6],[w343,w0,w4,w1,w2,w6],[w15,w10,w0,w4,w1,w2],[w15,w10,w4,w1,w2,w6],[w15,w10,w4,w1,w2],[w70,w15,w4,w1,w2,w6],[w15,w0,w4,w12,w1,w6],[w15,w0,w4,w2,w6,w13],[w5,w15,w0,w4,w1,w6],[w5,w15,w0,w4,w2,w6],[w5,w15,w0,w4,w6],[w15,w37,w0,w4,w1,w2],[w15,w0,w4,w1,w2,w6],[w22,w15,w0,w4,w2,w13],[w22,w5,w15,w0,w4,w2],[w0,w618,w4,w3,w1,w2],[w619,w0,w4,w3,w1,w2],[w15,w0,w4,w3,w114,w2],[w15,w0,w4,w95,w3,w2],[w5,w35,w15,w0,w4,w3],[w15,w0,w4,w1,w38,w2],[w5,w15,w0,w4,w3,w2],[w221,w0,w4,w3,w1,w2],[w39,w15,w0,w3,w1,w2],[w5,w15,w0,w4,w3,w13],[w221,w15,w0,w4,w3,w2],[w221,w0,w4,w3,w2,w13],[w15,w0,w201,w3,w2,w13],[w39,w15,w0,w3,w2,w13],[w5,w24,w15,w0,w4,w3],[w5,w52,w0,w4,w3,w2],[w5,w15,w88,w4,w3,w2],[w5,w15,w32,w4,w3,w2],[w0,w620,w4,w3,w1,w2],[w15,w0,w43,w3,w1,w2],[w15,w0,w4,w42,w1,w2],[w344,w0,w3,w1,w2],[w155,w0,w23,w1,w2],[w0,w23,w1,w60,w2,w6],[w0,w23,w3,w12,w60,w2],[w0,w23,w3,w1,w100],[w53,w0,w23,w3,w1,w2],[w53,w0,w23,w3,w1],[w155,w7,w0,w4,w1,w2],[w7,w0,w4,w3,w1,w100],[w53,w7,w0,w4,w3,w1],[w7,w0,w243,w3,w1,w2],[w0,w243,w3,w1,w2],[w155,w7,w0,w1,w2],[w7,w0,w1,w60,w2,w6],[w5,w7,w0,w3,w60,w2],[w7,w0,w3,w1,w100,w2],[w7,w0,w3,w1,w100],[w53,w7,w0,w3,w1,w2],[w53,w7,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_16 : LevelN true s10_T 5 s10_d_5_16 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 281 [13543258892591571029,4464263289961135347,4463330280256823247,2158684136607039487,4184370926137064236,8952578954354558175,2160408326620038111,14861310202002226097,17866869613987562719,16095950782966247229,7708197595198125828,351093830877836495,13578177289507555061,5724160878427734517,9245317550072348144,16131979614344935343,16126332515829087667,16131680518105530323,21951336644739059,18028999544170153183,17572954885698854989,17839598629434339473,17431461148988143558,14335733237546434502,16114711977219023698,18136018651462892227,2399839248413557069,16076158542239365039,802518086813113860,17602465758817883359,9811948891900948813,5618875288144633672,16087225048776367953,12730063062108600084,13006762895048236866,4821245572915744240,4949651756574853256,12776136048708023636,4937269811401919232,18308504269059069151,16073995713844867405,18236446376039676948,16083002921689538893,16099032482399061028,5617308924604887588,13929053252654205778,12908687900876791659,5425504001743539696,12387948890952]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_17 : List (List Nat) := [[w132,w0,w4,w1,w2,w6],[w132,w0,w3,w1,w2,w6],[w132,w0,w1,w2,w6],[w22,w132,w0,w1,w2],[w35,w132,w0,w3,w1,w2],[w132,w0,w3,w12,w1,w2],[w5,w132,w0,w3,w1,w2],[w155,w0,w4,w1,w2,w50],[w0,w4,w3,w148,w60,w2],[w53,w0,w4,w3,w1,w50],[w82,w4,w3,w1,w60,w2],[w0,w4,w76,w1,w60,w2],[w0,w621,w4,w3,w1,w2],[w155,w40,w0,w4,w1,w2],[w53,w40,w0,w4,w3,w1],[w0,w4,w1,w2,w622],[w139,w0,w4,w1,w2],[w155,w0,w4,w12,w1,w2],[w5,w155,w0,w4,w1,w2],[w0,w4,w3,w1,w100,w6],[w53,w0,w4,w3,w1,w6],[w0,w4,w3,w1,w158,w2],[w0,w4,w12,w1,w60,w6],[w5,w0,w4,w1,w60,w6],[w0,w4,w1,w100,w6],[w53,w0,w4,w1,w2,w6],[w53,w0,w4,w1,w6],[w0,w4,w1,w158,w2,w6],[w0,w4,w1,w158,w2],[w37,w4,w1,w60,w2],[w0,w4,w1,w623,w2],[w22,w0,w4,w1,w100],[w22,w53,w0,w4,w1,w2],[w22,w53,w0,w4,w1],[w0,w4,w624,w3,w1,w2],[w53,w35,w0,w4,w3,w1],[w0,w4,w1,w60,w38,w2],[w145,w0,w4,w3,w1,w2],[w53,w0,w4,w3,w12,w1],[w0,w4,w3,w1,w435,w2],[w5,w0,w4,w3,w1,w100],[w5,w53,w0,w4,w3,w1],[w0,w4,w1,w196,w2],[w0,w4,w3,w1,w100,w196],[w0,w4,w1,w100,w196],[w625,w0,w4,w1,w100],[w483,w53,w0,w4,w1,w2],[w139,w53,w0,w4,w1,w2],[w53,w0,w4,w626,w3,w1],[w627,w53,w0,w4,w3,w1],[w483,w53,w0,w4,w1],[w53,w0,w4,w3,w628,w1],[w139,w53,w0,w4,w3,w1],[w139,w53,w0,w4,w1],[w0,w28,w3,w1,w2,w56],[w0,w28,w3,w1,w74,w2],[w20,w0,w28,w1,w2,w6],[w5,w20,w0,w28,w3,w2],[w345,w0,w4,w3,w1,w2],[w0,w4,w28,w1,w2,w6],[w0,w4,w28,w3,w2,w13],[w5,w0,w4,w28,w3,w2],[w11,w0,w28,w3,w1,w2],[w21,w0,w28,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_17 : LevelN true s10_T 5 s10_d_5_17 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 271 [5617999601358020105,2656907305269127554,17474615226180886425,12828262343099392589,16084908871634515761,3718015110964943652,13929056076138361283,2656905880586167519,10601030509298601468,2656967984408514033,238123590626725374,18243943886848136415,18018404773989913421,10915480203051921741,5617419059268903862,4278206287926880002,5616310752136524572,12964008879258394610,17452819778337607856,3668475515063841613,2543956961307226857,10607348344784394555,5616749258981706590,16074301673265421202,5619406979044603668,16073405204954144641,5619688451622171172,4777741630796671794,1025599584490180087,4510165146161794554,10825284947012200855,10644717649963208185,4254506773806112542,2657073537414838681,17736547047662805948,17417729692881154893,17813107636073435981,3041301158189568845,1602703894335141087,5619706043513451743,227]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_18 : List (List Nat) := [[w14,w0,w28,w3,w1,w2],[w0,w436,w28,w3,w1,w2],[w345,w0,w28,w3,w1,w2],[w0,w28,w3,w1,w2,w6],[w0,w28,w1,w2,w6],[w22,w0,w28,w1,w2],[w35,w0,w28,w3,w1,w2],[w0,w28,w3,w12,w1,w2],[w0,w28,w3,w2,w13],[w5,w0,w28,w3,w1,w2],[w5,w0,w28,w3,w2],[w0,w159,w3,w1,w2,w56],[w20,w0,w159,w1,w2,w6],[w5,w20,w0,w159,w3,w2],[w0,w431,w3,w1,w2],[w0,w4,w420,w1,w2],[w20,w0,w4,w1,w56,w6],[w21,w0,w4,w3,w1,w56],[w14,w0,w4,w3,w1,w56],[w0,w23,w3,w1,w2,w56],[w7,w0,w3,w1,w2,w56],[w0,w4,w3,w1,w56,w6],[w0,w4,w1,w2,w56,w6],[w0,w4,w1,w56,w6],[w22,w0,w4,w1,w2,w56],[w35,w0,w4,w3,w1,w56],[w0,w256,w3,w1,w2],[w147,w0,w4,w1,w2,w6],[w20,w0,w4,w1,w253,w2],[w20,w0,w4,w1,w74,w6],[w14,w0,w4,w3,w1,w74],[w7,w0,w3,w1,w74,w2],[w0,w4,w1,w253,w2],[w0,w4,w3,w1,w74,w6],[w0,w4,w1,w74,w6],[w20,w31,w4,w1,w2,w6],[w20,w0,w4,w27,w1,w2],[w20,w57,w0,w4,w3,w2],[w5,w20,w21,w0,w4,w3],[w20,w0,w4,w3,w49,w2],[w14,w5,w20,w0,w4,w3],[w20,w0,w23,w1,w2,w6],[w5,w20,w0,w23,w3,w2],[w7,w344,w0,w3,w1,w2],[w20,w7,w0,w1,w2,w6],[w5,w20,w7,w0,w3,w2],[w629,w0,w4,w3,w1,w2],[w20,w82,w4,w3,w1,w2],[w20,w0,w4,w76,w1,w2],[w20,w0,w97,w4,w3,w2],[w0,w4,w3,w1,w346,w2],[w5,w20,w0,w4,w3,w6],[w180,w0,w4,w1,w2,w6],[w0,w4,w1,w346,w2,w6],[w20,w10,w0,w4,w1,w2],[w20,w0,w4,w12,w1,w6],[w20,w0,w4,w2,w6,w13],[w5,w20,w0,w4,w1,w6],[w5,w20,w0,w4,w2,w6],[w5,w20,w0,w4,w6],[w20,w37,w0,w4,w1,w2],[w20,w37,w4,w1,w2],[w22,w5,w20,w0,w4,w2],[w630,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_18 : LevelN true s10_T 5 s10_d_5_18 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 278 [18389568923523866395,16074558666469737549,18066488097493856836,6074775403298243661,17889669310439638239,16265388729007051853,4962697409476681968,18249957624226570491,1108436659459581005,4962760245424208817,4932653213861146806,3908550887419433204,17385266697635509471,16106083874611602509,5619723637621651780,382237470583820276,12871381053422523615,2246016895054921201,17813107911023669438,4463723500971488333,7729396178123355587,6115708102901817190,4993915107680665077,18353258532657588151,6153006823681026877,16070907112510017013,12192615469178289843,5619704946438878175,16081024635869458565,7387396468567701185,3737887970028543910,17345464119739080621,2688071442764877629,16379025823349689847,15448436939702359263,18036902548944969493,18182403488198140237,17349358880297021773,17605942246152459597,6797303265133303117,1104753224351686690,12639095403240021878,5617489429305511414,11908888670284652453,17831515502727410911,16094585571663732690,5620022705069620659,4464304040482568068,18101338694789918683,7268534156119741517,7268785567160487408,16112483382778346994,6115775091707386817,1012071137229254838,5619700026469410015,180]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_19 : List (List Nat) := [[w20,w0,w4,w95,w3,w2],[w5,w20,w35,w0,w4,w3],[w20,w0,w4,w1,w38,w2],[w5,w145,w0,w4,w3,w2],[w20,w145,w0,w4,w3,w2],[w0,w4,w65,w1,w2,w6],[w0,w65,w3,w1,w41,w2],[w51,w0,w65,w3,w1,w2],[w0,w65,w3,w1,w2,w6],[w0,w65,w1,w2,w6],[w22,w0,w65,w1,w2],[w35,w0,w65,w3,w1,w2],[w0,w65,w3,w12,w1,w2],[w0,w65,w3,w1,w2,w13],[w5,w0,w65,w3,w1,w2],[w24,w0,w65,w3,w1,w2],[w7,w0,w3,w66,w1,w2],[w0,w23,w66,w1,w2],[w0,w4,w66,w1,w34,w2],[w7,w0,w4,w66,w1,w2],[w7,w0,w66,w1,w2],[w0,w4,w66,w1,w2,w50],[w40,w0,w4,w66,w1,w2],[w0,w4,w1,w2,w167],[w168,w0,w4,w1,w2],[w0,w4,w66,w12,w1,w2],[w0,w4,w66,w1,w2,w13],[w5,w0,w4,w66,w1,w2],[w24,w0,w4,w66,w1,w2],[w0,w23,w3,w1,w2,w117],[w7,w0,w3,w1,w2,w117],[w0,w4,w1,w2,w117,w6],[w22,w0,w4,w1,w2,w117],[w0,w4,w1,w2,w117,w167],[w631,w0,w4,w1,w2,w117],[w0,w4,w3,w12,w1,w117],[w5,w0,w4,w3,w1,w117],[w0,w4,w282,w1,w2],[w7,w0,w304,w3,w1,w2],[w5,w0,w304,w4,w3,w1],[w36,w31,w3,w1,w2],[w31,w0,w23,w1,w2,w6],[w31,w0,w23,w3,w12,w2],[w24,w31,w0,w23,w3,w2],[w31,w11,w4,w3,w1,w2],[w7,w31,w11,w3,w1,w2],[w31,w11,w3,w1,w2],[w7,w31,w0,w3,w41,w2],[w51,w7,w31,w0,w3,w2],[w7,w31,w0,w1,w2,w6],[w22,w7,w31,w0,w1,w2],[w7,w31,w0,w3,w2,w13],[w5,w7,w31,w0,w3,w2],[w31,w0,w4,w3,w148,w2],[w249,w31,w0,w4,w3,w2],[w632,w0,w4,w3,w1,w2],[w31,w0,w4,w76,w1,w2],[w77,w31,w0,w3,w1,w2],[w0,w160,w4,w3,w1,w2],[w31,w10,w4,w3,w1,w2],[w0,w160,w4,w1,w2,w6],[w0,w160,w4,w1,w2],[w31,w10,w4,w1,w2,w6],[w31,w10,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_19 : LevelN true s10_T 5 s10_d_5_19 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 269 [5619700498916197599,17371876845416295396,9677657837615924813,11983508395139989649,5619195871888161595,14101252844085897670,2935140028182318587,17882779130075172337,38288628334065229,17387016409945782408,5419886389963007821,16093417486762144991,13346545998840591988,17687007013226267570,4149613621705414477,16097921092502363795,17975237838539455348,1978452252141582157,18047295379002520799,15000302121595238221,9574377332329172469,2904248047360073537,1751325860313643881,16081001611043435743,4057167690852623236,9574468424640487232,5618960392741473780,16102706172397382760,15837335660224444036,11474601774693240309,16078542121510601951,8421533151879541620,9574596794089164272,5620075481946518704,9574559546879565816,2976300550466260477,16076443609669539039,9574644346632584836,14318038187450519035,5617598922312207858,3828685640212733720,7268587710650724390,8668855765835127864,17768072004536210655,16085583869791934029,17775441903610623844,2976308178326333517,658438132959]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_20 : List (List Nat) := [[w31,w0,w4,w12,w1,w6],[w5,w31,w0,w4,w1,w6],[w318,w0,w4,w1,w2],[w633,w0,w4,w3,w1,w2],[w55,w31,w4,w3,w1,w2],[w31,w0,w4,w1,w38,w2],[w39,w31,w0,w3,w1,w2],[w31,w32,w4,w3,w1,w2],[w31,w0,w43,w3,w1,w2],[w31,w0,w4,w42,w1,w2],[w14,w0,w4,w27,w1,w2],[w108,w14,w21,w4,w1,w2],[w19,w14,w21,w4,w1,w2],[w14,w7,w21,w3,w1,w2],[w14,w5,w21,w4,w3,w1],[w14,w7,w0,w3,w1,w2],[w14,w0,w4,w1,w2,w6],[w14,w0,w4,w3,w12,w1],[w14,w5,w0,w4,w3,w1],[w0,w4,w27,w1,w75,w2],[w57,w0,w4,w27,w1,w2],[w7,w21,w0,w27,w1,w2],[w5,w21,w0,w4,w27,w1],[w7,w0,w3,w27,w1,w2],[w0,w4,w3,w347,w1,w2],[w0,w4,w3,w27,w12,w1],[w5,w0,w4,w3,w27,w1],[w10,w0,w4,w27,w1,w2],[w0,w23,w27,w1,w2],[w0,w4,w27,w1,w34,w2],[w7,w0,w4,w27,w1,w2],[w7,w0,w27,w1,w2],[w0,w4,w347,w27,w1,w2],[w437,w0,w4,w27,w1,w2],[w0,w4,w27,w12,w1],[w0,w4,w27,w1,w2,w13],[w5,w0,w4,w27,w1,w2],[w5,w0,w4,w27,w1],[w161,w57,w0,w4,w1,w2],[w7,w161,w21,w0,w1,w2],[w5,w161,w21,w0,w4,w1],[w7,w21,w0,w3,w75,w2],[w257,w21,w0,w3,w1,w2],[w5,w21,w0,w4,w3,w1],[w7,w0,w4,w3,w75,w2],[w7,w0,w3,w75,w2],[w257,w0,w3,w1,w2],[w0,w4,w1,w75,w2,w6],[w7,w57,w21,w0,w3,w2],[w57,w0,w23,w3,w1,w2],[w57,w0,w4,w3,w34,w2],[w7,w57,w0,w4,w3,w2],[w7,w57,w0,w3,w1,w2],[w7,w57,w0,w3,w2],[w57,w0,w4,w1,w2,w6],[w22,w57,w0,w4,w1,w2],[w204,w4,w3,w1,w2],[w7,w21,w3,w1,w2,w33],[w36,w21,w0,w3,w1,w2],[w36,w21,w3,w1,w2],[w7,w21,w0,w3,w1,w2],[w5,w21,w0,w23,w3,w1],[w634,w0,w4,w3,w1,w2],[w5,w21,w0,w4,w3,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_20 : LevelN true s10_T 5 s10_d_5_20 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 258 [6435073722946381023,13575221022037677279,16098484081110533877,2203273307041429908,9574554077579144203,14675346567571328506,5620040294412537330,17748107511138853607,18248537257381245739,16092380913437385517,16105152371172965268,5617063631762189460,8640523065045082057,5616129012715158127,5617970390284689369,2157686975004729098,2173984258949034956,3311171431417148127,17489066007604813735,3110714442817432141,11880366409371273327,14577584254413852153,17806155312046908639,12234344892984916557,11118818411700331743,13521177889369022251,4606089454864529271,5619178278695597022,11880331225076129594,18036350967259745786,13033148659291763935,16115836274755718641,17574135412913205940,5859085197447061268,7196483143548662479,1091758164026281463,13237450972406592858,8896715163569966577,16076529054938764532,2185340792166283444,9596597636556519823,13525681507741033439,13033341790175579639,16102597712840183292,11979004019383074484,18062399868449109336,16072306909176695629,5616357339053689458,17628460122466737978,20]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_21 : List (List Nat) := [[w91,w21,w0,w4,w3,w1],[w0,w348,w4,w3,w1,w2],[w5,w7,w21,w0,w4,w3],[w7,w0,w348,w3,w1,w2],[w7,w189,w0,w3,w1,w2],[w11,w21,w0,w3,w1,w2],[w7,w21,w0,w1,w2,w6],[w22,w7,w21,w0,w1,w2],[w7,w21,w0,w3,w12,w1],[w7,w21,w0,w3,w2,w13],[w5,w7,w21,w0,w3,w1],[w5,w7,w21,w0,w3,w2],[w5,w7,w21,w0,w3],[w635,w0,w4,w3,w1,w2],[w83,w21,w4,w3,w1,w2],[w77,w21,w0,w3,w1,w2],[w93,w21,w0,w4,w3,w1],[w349,w0,w4,w1,w2,w6],[w349,w0,w4,w1,w2],[w5,w21,w0,w4,w1,w6],[w0,w244,w4,w1,w2],[w22,w5,w21,w0,w4,w1],[w438,w0,w4,w3,w1,w2],[w39,w21,w0,w3,w1,w2],[w0,w146,w4,w3,w1,w2],[w5,w0,w146,w4,w3,w1],[w21,w0,w146,w4,w3,w1],[w319,w0,w3,w1,w2],[w0,w23,w1,w2,w33,w6],[w67,w0,w23,w1,w2],[w0,w23,w3,w118,w1,w2],[w67,w0,w4,w1,w34,w2],[w0,w4,w3,w1,w636,w2],[w11,w4,w3,w1,w2,w33],[w0,w4,w162,w3,w1,w2],[w67,w7,w0,w4,w1,w2],[w7,w11,w3,w1,w2,w33],[w11,w3,w1,w2,w33],[w169,w0,w3,w1,w2],[w7,w0,w162,w3,w1,w2],[w0,w162,w3,w1,w2],[w7,w0,w1,w2,w33,w6],[w22,w7,w0,w1,w2,w33],[w67,w7,w0,w3,w1,w2],[w67,w7,w0,w1,w2],[w7,w0,w3,w2,w33,w13],[w5,w7,w0,w3,w2,w33],[w7,w0,w3,w118,w1,w2],[w0,w4,w1,w33,w50,w6],[w67,w0,w4,w1,w2,w50],[w0,w4,w76,w1,w2,w33],[w40,w0,w4,w1,w33,w6],[w67,w40,w0,w4,w1,w2],[w68,w0,w4,w1,w2,w6],[w0,w170,w3,w1,w2],[w68,w0,w3,w1,w41,w2],[w51,w68,w0,w3,w1,w2],[w68,w0,w3,w1,w2,w6],[w68,w0,w1,w2,w6],[w22,w68,w0,w1,w2],[w35,w68,w0,w3,w1,w2],[w68,w0,w3,w12,w1,w2],[w68,w0,w3,w1,w2,w13],[w5,w68,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_21 : LevelN true s10_T 5 s10_d_5_21 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 285 [5617473784146928863,17565409998568480540,16094543428261830528,5617331100352117172,14186158841228746603,5619283830138228214,11880237381449998220,12271729883881533625,5617602427016203764,14186211617720819641,4345395043352989179,5619248646853622415,11880243264078798793,10749514744257392124,992163216042517471,14186241491896735334,7454506531179257717,5620145849071099814,5616424476939182060,14186077493306646428,4273348444434484730,9982372096133320177,5616020956037305567,9836626607899586573,2678883055758419275,5617067215177993713,5435086043539786573,16108617155625672523,17634922823049673172,17632076466967694208,17099602450913676621,16140142355649180172,5616803332221694180,16492178871850164061,17320366973456895475,16072869820681740150,13747078435464672996,9859750998464918708,11334989499047235064,13178903730843407583,17099599152385248752,16492000752327386335,1455568171126264,16741461247455658754,5619336609428009507,10515427908273889230,16085642144061382400,17644886989906771940,17415423834582896113,4561580057524158029,16075649262198672889,832192549614836]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_22 : List (List Nat) := [[w24,w68,w0,w3,w1,w2],[w77,w0,w3,w1,w2,w33],[w0,w4,w3,w1,w637,w2],[w0,w4,w3,w1,w152,w33],[w0,w4,w3,w255,w1,w33],[w10,w4,w3,w1,w2,w33],[w10,w4,w1,w2,w33,w6],[w10,w4,w1,w2,w33],[w0,w4,w12,w1,w33,w6],[w5,w0,w4,w1,w33,w6],[w0,w4,w118,w1,w2,w6],[w305,w0,w4,w1,w2,w6],[w37,w4,w1,w2,w33],[w22,w0,w4,w1,w33,w13],[w22,w24,w0,w4,w1,w33],[w22,w0,w4,w118,w1,w2],[w67,w0,w4,w12,w1,w2],[w67,w0,w4,w1,w2,w13],[w5,w67,w0,w4,w1,w2],[w24,w67,w0,w4,w1,w2],[w0,w4,w1,w38,w2,w33],[w638,w0,w4,w3,w1,w2],[w54,w4,w3,w1,w2,w33],[w39,w0,w3,w1,w2,w33],[w0,w4,w3,w118,w2,w13],[w32,w4,w3,w1,w2,w33],[w5,w0,w4,w3,w118,w2],[w5,w305,w0,w4,w3,w2],[w0,w43,w3,w1,w2,w33],[w0,w4,w42,w1,w2,w33],[w0,w4,w3,w223,w1,w2],[w0,w639,w3,w118,w1,w2],[w169,w0,w3,w118,w1,w2],[w0,w284,w3,w1,w2],[w19,w0,w4,w224,w1,w2],[w14,w484,w0,w4,w1,w2],[w484,w0,w4,w1,w2],[w0,w640,w4,w3,w1,w2],[w0,w4,w224,w1,w2,w6],[w14,w0,w4,w3,w135,w2],[w14,w0,w4,w3,w86,w2],[w19,w109,w0,w4,w1,w2],[w14,w37,w0,w4,w1,w2],[w14,w37,w4,w1,w2],[w108,w58,w0,w4,w1,w2],[w108,w0,w4,w49,w1,w2],[w108,w14,w61,w4,w1,w2],[w108,w14,w7,w0,w1,w2],[w108,w14,w0,w4,w12,w1],[w108,w14,w5,w0,w4,w1],[w7,w0,w3,w163,w1,w2],[w0,w4,w641,w3,w1,w2],[w0,w4,w3,w163,w12,w1],[w5,w0,w4,w3,w163,w1],[w14,w10,w4,w3,w1,w2],[w19,w14,w10,w4,w1,w2],[w14,w10,w0,w4,w1,w2],[w14,w10,w4,w1,w2],[w19,w14,w0,w4,w1,w17],[w19,w58,w0,w4,w1,w2],[w19,w0,w4,w1,w79,w2],[w147,w19,w0,w4,w1,w2],[w19,w0,w4,w49,w1,w2],[w19,w14,w61,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_22 : LevelN true s10_T 5 s10_d_5_22 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 265 [3111394566527573800,5617095178821444912,17425798304566735870,17562319869330538061,16109180119488073549,12102543546703395316,16112995112798254303,17705027683933355699,8921435131384639309,16103980421979889469,17864440451643079668,11051356262119362381,16136201735686303929,5617976305769699044,16124005709360771327,15061689788721498084,1117462113842777587,5616942953572201143,423086784544639983,1179368010005958128,4638140220408942069,12827904421407814879,5616941269073743346,12829776486574895871,6770066785744278705,12939320442279550784,1959154202333817634,17799878410871637471,15664487477786566647,11027920647844797945,10402745427249455005,15790429192098285023,16084876767516450294,423317338389200133,98515167561854457,1575997489927282588,16069228272421827538,1576150199166747413,18425179701622559700,423111606599827275,4278804461714929653,16100753444158234427,6771749039665707029,6770128360547677009,16081141911707115456,16081177095907691541,17345075064519654451,170572830320943453,1203705]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_23 : List (List Nat) := [[w19,w14,w0,w23,w1,w2],[w19,w14,w7,w0,w1,w2],[w19,w14,w0,w4,w12,w1],[w19,w14,w5,w0,w4,w1],[w14,w32,w4,w3,w1,w2],[w58,w0,w4,w3,w79,w2],[w14,w0,w23,w3,w79,w2],[w14,w202,w0,w3,w1,w2],[w14,w330,w0,w4,w1,w2],[w14,w5,w0,w4,w3,w79],[w0,w23,w3,w79,w2],[w202,w0,w3,w1,w2],[w330,w0,w4,w1,w2],[w0,w4,w1,w79,w2,w6],[w5,w0,w4,w3,w79,w2],[w14,w54,w4,w3,w1,w2],[w14,w0,w256,w3,w1,w2],[w147,w0,w4,w3,w49,w2],[w14,w0,w23,w3,w49,w2],[w14,w0,w4,w1,w197,w2],[w14,w5,w0,w4,w3,w49],[w0,w23,w3,w49,w1,w2],[w0,w23,w3,w49,w2],[w7,w0,w3,w49,w1,w2],[w0,w4,w49,w1,w197,w2],[w0,w4,w1,w197,w2],[w642,w0,w4,w49,w1,w2],[w0,w4,w3,w49,w41,w2],[w51,w0,w4,w3,w49,w2],[w0,w4,w49,w1,w2,w6],[w22,w0,w4,w49,w1,w2],[w0,w4,w3,w49,w2,w13],[w5,w0,w4,w3,w49,w2],[w14,w204,w4,w3,w1,w2],[w14,w7,w61,w3,w1,w2],[w14,w36,w0,w3,w1,w2],[w14,w0,w23,w1,w2,w6],[w14,w0,w23,w3,w12,w1],[w14,w5,w0,w23,w3,w1],[w643,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w644,w2],[w14,w5,w0,w4,w3,w34],[w14,w0,w4,w3,w1,w111],[w14,w91,w0,w4,w3,w1],[w350,w0,w4,w3,w1,w2],[w173,w0,w4,w3,w1,w2],[w14,w11,w4,w3,w1,w2],[w14,w5,w7,w0,w4,w3],[w7,w350,w0,w3,w1,w2],[w173,w7,w0,w3,w1,w2],[w14,w7,w71,w3,w1,w2],[w14,w7,w11,w3,w1,w2],[w14,w11,w0,w3,w1,w2],[w14,w11,w3,w1,w2],[w14,w7,w0,w1,w2,w6],[w14,w22,w7,w0,w1,w2],[w14,w7,w0,w3,w12,w1],[w14,w7,w0,w3,w2,w13],[w14,w5,w7,w0,w3,w1],[w14,w5,w7,w0,w3,w2],[w14,w5,w7,w0,w3],[w14,w0,w4,w76,w1,w2],[w645,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w646,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_23 : LevelN true s10_T 5 s10_d_5_23 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 258 [12780651636631625200,18387625626443847135,17948497297372489183,17392325316531143261,5935168525010413023,13933558585521200907,14624918481307590138,13596321361574700511,4903155959364635376,6772960699499029922,12939039239377787794,17330517609570704882,6495843493652959837,5935170213847702283,1576140456090006415,16084882209233502911,4106198600514920291,17716639624786159071,2157988117379871325,4125057424128163629,1576090945176221151,17381043576180465142,1395541240291140445,18353539651420947935,8241023491408278365,15158544762346874335,17600141970722648752,2611514099000874045,4917351574839006431,16092555478676730722,14624373123554604085,8313071198436285936,17449255990304654303,10681968465060791357,3881903898293457631,1576242680897428986,11834884376164982259,16090037529321984991,6772910125051935797,5034765302119129075,3882080906912978674,16135277362622324222,4464832908747471109,16072161031782522804,16090399254528261187,16446571560252165443,6770394442010328431,6770658322818588516,17299978824826806131,16094226740697579869,13328479923235323715,18029562507277383135,3897652160738837597,25446]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_24 : List (List Nat) := [[w14,w77,w0,w3,w1,w2],[w14,w0,w4,w3,w1,w121],[w14,w93,w0,w4,w3,w1],[w14,w10,w4,w1,w2,w6],[w14,w70,w4,w1,w2,w6],[w14,w0,w4,w12,w1,w6],[w14,w5,w0,w4,w1,w6],[w14,w22,w0,w4,w12,w1],[w14,w22,w5,w0,w4,w1],[w14,w0,w4,w1,w38,w2],[w14,w5,w0,w4,w3,w12],[w14,w0,w4,w3,w223,w1],[w0,w4,w3,w12,w223,w1],[w14,w0,w4,w12,w1,w38],[w14,w199,w0,w4,w12,w1],[w14,w39,w0,w3,w1,w2],[w14,w5,w24,w0,w4,w3],[w14,w5,w88,w4,w3,w1],[w14,w5,w32,w4,w3,w1],[w14,w0,w43,w3,w1,w2],[w14,w0,w4,w42,w1,w2],[w0,w647,w3,w1,w2],[w138,w0,w3,w1,w2],[w0,w156,w3,w1,w41,w2],[w51,w0,w156,w3,w1,w2],[w0,w156,w3,w1,w2,w6],[w0,w156,w1,w2,w6],[w22,w0,w156,w1,w2],[w0,w156,w3,w1,w2,w13],[w5,w0,w156,w3,w1,w2],[w7,w0,w3,w133,w1,w2],[w0,w23,w133,w1,w2],[w0,w4,w133,w1,w34,w2],[w7,w0,w4,w133,w1,w2],[w7,w0,w133,w1,w2],[w0,w4,w133,w1,w2,w13],[w5,w0,w4,w133,w1,w2],[w0,w23,w3,w101,w2],[w7,w0,w4,w3,w101,w2],[w7,w0,w3,w101,w2],[w198,w0,w3,w1,w2],[w0,w4,w1,w101,w2,w6],[w5,w0,w4,w3,w101,w2],[w0,w648,w3,w101,w2],[w198,w0,w4,w3,w101,w2],[w198,w0,w3,w101,w2],[w0,w4,w3,w101,w2,w6],[w0,w4,w101,w2,w6],[w22,w0,w4,w101,w2],[w485,w52,w0,w3,w1,w2],[w138,w52,w0,w3,w1,w2],[w52,w0,w23,w3,w1,w2],[w52,w0,w23,w3,w2],[w52,w0,w4,w3,w34,w2],[w7,w52,w0,w4,w3,w2],[w7,w52,w0,w3,w1,w2],[w7,w52,w0,w3,w2],[w52,w0,w4,w3,w41,w2],[w51,w52,w0,w4,w3,w2],[w52,w0,w4,w1,w2,w6],[w22,w52,w0,w4,w1,w2],[w52,w0,w4,w3,w2,w13],[w485,w52,w0,w3,w2],[w52,w0,w4,w649,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_24 : LevelN true s10_T 5 s10_d_5_24 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 251 [1576150828738351920,18020554937403831225,11555673646091228253,17538782625879947581,16110605061341513021,16076606426172738117,6770409835090277203,16076588833928634228,2199255713239246675,6770231544226425378,2891678185942883268,16103823194396536841,6769396226022014533,9864112378161866964,5425576067626207232,17317994182764257416,12706307206559626333,812982519755722375,5819331594130153291,17589711447279121698,3845493700125410653,6770130558182053343,13007720328976459861,4998419491233592496,6770992019076430761,6769486012906116949,9563206750640098165,11954951849391957176,13022252105386513594,6771537931502578500,559957042863667365,12644231847899579871,17808634073261218567,5440999146359673949,340767139908415976]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_25 : List (List Nat) := [[w138,w52,w0,w4,w3,w2],[w138,w52,w0,w3,w2],[w52,w0,w4,w3,w650,w2],[w651,w52,w0,w4,w3,w2],[w52,w0,w4,w3,w2,w6],[w52,w0,w4,w2,w6],[w22,w52,w0,w4,w2],[w0,w652,w3,w1,w2],[w36,w61,w3,w1,w2],[w653,w0,w4,w3,w1,w2],[w164,w0,w4,w3,w1,w2],[w7,w164,w0,w3,w1,w2],[w164,w0,w3,w1,w2],[w7,w61,w0,w1,w2,w6],[w22,w7,w61,w0,w1,w2],[w7,w61,w0,w3,w2,w13],[w5,w7,w61,w0,w3,w2],[w654,w0,w4,w3,w1,w2],[w61,w83,w4,w3,w1,w2],[w77,w61,w0,w3,w1,w2],[w61,w0,w4,w3,w1,w152],[w0,w244,w4,w1,w2,w6],[w5,w61,w0,w4,w1,w6],[w22,w61,w0,w4,w1,w13],[w39,w61,w0,w3,w1,w2],[w258,w36,w0,w1,w2],[w18,w36,w0,w3,w1,w2],[w440,w36,w0,w3,w1,w2],[w655,w36,w0,w3,w1,w2],[w36,w0,w1,w2,w6],[w36,w0,w3,w12,w1,w2],[w36,w0,w3,w1,w2,w13],[w5,w36,w0,w3,w1,w2],[w24,w36,w0,w3,w1,w2],[w7,w11,w0,w3,w1,w2],[w7,w0,w3,w1,w2,w47],[w7,w0,w45,w3,w1,w2],[w7,w0,w1,w2,w6],[w7,w0,w3,w12,w1,w2],[w7,w0,w3,w2,w13],[w5,w7,w0,w3,w1,w2],[w5,w7,w0,w3,w2],[w10,w0,w23,w1,w2,w6],[w10,w0,w23,w1,w2],[w70,w0,w23,w1,w2,w6],[w0,w23,w12,w1,w6],[w0,w23,w1,w2,w6,w13],[w5,w0,w23,w1,w2,w6],[w5,w0,w23,w1,w6],[w0,w23,w46,w1,w2,w6],[w44,w0,w23,w1,w2,w6],[w55,w0,w23,w3,w1,w2],[w0,w23,w1,w38,w2],[w54,w0,w23,w3,w1,w2],[w240,w0,w3,w1,w2],[w32,w0,w23,w3,w1,w2],[w59,w0,w23,w3,w1,w2],[w0,w85,w3,w1,w2],[w0,w23,w42,w1,w2],[w7,w80,w0,w3,w1,w2],[w18,w80,w0,w3,w1,w2],[w0,w4,w3,w1,w2,w656],[w80,w0,w4,w1,w2,w6],[w80,w0,w4,w3,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_25 : LevelN true s10_T 5 s10_d_5_25 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 408 [1504154300567566472,9252047254438667442,6771891863645414879,8795032490537056245,10891094119223344791,16108965346857539961,2388502818158671701,5429172161024919573,7340628102591405838,2764635564161785331,17966511640048059871,16094824888981748813,7340767740525917029,17608508594629008887,14186187497251593995,386731314483977721,4834092371621793627,6187729653034136107,12634107639698415468,16079247487028448759,1539653603308732356,9682161821651170331,6771344962140857823,14482254754492577974,14293849909195829680,16111168005168586224,17567046848514750245,16076792911171151453,17327001390609507972,16079924345217947485,18053448765651415925,8493713268717672285,16107255312679165830,17349237114368346229,12060068706168358749,16087471339212600799,10012980640266669173,17532491938673528747,9646473310800044002,13504946114211475459,12735669512422334735,1093323942506389318,5704642051590020597,6769620384255397361,12745943915716893496,10085351738374621368,17907683755925009887,16106834582566804813,10018123090684147077,4705684873260725727,11548319440134833375,16132721498387030863,12685138390794221701,16124379735387495925,17403561917317772933,6771590709085157469,11581109768057457320,12127624649639626207,3110800273505115947,8493595394762376671,6770728690628648438,9826277640981140952,17674163399977550859,16116823818255767389,13280539600443455861,16081127509279262122,5927863292502522741,12322515459510273503,18136160488598139279,244]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_26 : List (List Nat) := [[w5,w80,w0,w4,w3,w2],[w0,w4,w657,w1,w34,w2],[w11,w0,w3,w1,w34,w2],[w7,w0,w1,w34,w2,w6],[w5,w7,w0,w3,w34,w2],[w7,w0,w3,w1,w111,w2],[w91,w7,w0,w3,w1,w2],[w10,w0,w4,w1,w34,w2],[w0,w4,w12,w1,w34,w6],[w0,w4,w34,w2,w6,w13],[w5,w0,w4,w1,w34,w6],[w5,w0,w4,w34,w2,w6],[w5,w0,w4,w34,w6],[w0,w4,w1,w111,w34,w6],[w0,w4,w1,w111,w6],[w0,w4,w1,w2,w6,w360],[w91,w0,w4,w1,w34,w6],[w91,w0,w4,w1,w2,w6],[w91,w0,w4,w1,w6],[w0,w4,w1,w442,w2,w6],[w443,w0,w4,w1,w2,w6],[w0,w4,w1,w34,w38,w2],[w0,w4,w1,w34,w294,w2],[w658,w0,w4,w3,w1,w2],[w0,w4,w1,w294,w2],[w659,w0,w4,w3,w1,w2],[w39,w0,w3,w1,w2],[w660,w0,w4,w3,w1,w2],[w661,w0,w4,w3,w1,w2],[w0,w43,w3,w1,w2],[w0,w4,w662,w1,w2],[w260,w7,w0,w4,w1,w2],[w92,w11,w0,w3,w1,w2],[w0,w4,w3,w1,w2,w123],[w11,w0,w3,w1,w2,w50],[w40,w11,w0,w3,w1,w2],[w11,w0,w4,w1,w2,w6],[w11,w0,w4,w3,w2,w13],[w5,w11,w0,w4,w3,w2],[w98,w0,w4,w3,w1,w2],[w98,w4,w3,w1,w2],[w0,w4,w261,w1,w2],[w5,w7,w0,w4,w3,w47],[w187,w0,w4,w3,w1,w2],[w40,w0,w3,w1,w2,w47],[w39,w0,w3,w1,w2,w47],[w0,w4,w1,w2,w47,w6],[w0,w4,w3,w12,w1,w47],[w5,w0,w4,w3,w1,w47],[w303,w0,w4,w3,w1,w2],[w104,w0,w4,w1,w2,w6],[w7,w0,w4,w72,w1,w2],[w5,w7,w0,w4,w45,w3],[w245,w0,w4,w3,w1,w2],[w0,w4,w72,w1,w2],[w5,w0,w4,w45,w3,w1],[w7,w215,w0,w3,w1,w2],[w7,w0,w1,w2,w50,w6],[w7,w0,w3,w2,w50,w13],[w5,w7,w0,w3,w2,w50],[w7,w0,w3,w148,w1,w2],[w7,w0,w3,w148,w2],[w7,w82,w0,w3,w1,w2],[w7,w0,w76,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_26 : LevelN true s10_T 5 s10_d_5_26 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 262 [6146016415721774892,6770682551179113439,10799413507122388761,13165474569127550449,4321307195820563958,6770763876307695727,11939292157102477177,8252247187974624735,16128780692015111082,17408065517213578645,16112012464142366813,17768353974906630805,8609606132202878013,10799479854837653275,8745416597241755571,10799413507174712287,17984526387983021688,16081126546862983261,5286648391594278864,17416926154961593702,3036378676940103482,1955326705771327259,8349647724417016387,1092531789141237592,17996267424921285818,17340896998292654685,6070274570866515936,2285363438513464799,16087805632754692342,12498578698648572581,16655052158825001394,1004977966076863154,6662476803919014752,6770218517777563122,11952340165691925066,11952402148565658421,8817475940580821750,11952368305994814794,1994940562018555144,16072948907842556346,4463542286686298499,47954072851906584]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_27 : List (List Nat) := [[w7,w0,w3,w124,w2],[w7,w0,w97,w3,w1,w2],[w7,w0,w97,w3,w2],[w7,w40,w0,w1,w2,w6],[w7,w40,w0,w3,w2,w13],[w5,w7,w40,w0,w3,w2],[w306,w0,w4,w1,w2,w6],[w0,w4,w126,w1,w2,w6],[w7,w10,w0,w4,w1,w2],[w7,w0,w1,w2,w6,w127],[w7,w149,w0,w1,w2,w6],[w7,w0,w4,w12,w1,w6],[w7,w0,w4,w2,w6,w13],[w5,w7,w0,w4,w1,w6],[w5,w7,w0,w4,w2,w6],[w5,w7,w0,w4,w6],[w7,w0,w4,w1,w38,w2],[w5,w7,w0,w4,w3,w13],[w7,w39,w0,w3,w2,w13],[w5,w7,w0,w205,w3,w2],[w104,w5,w7,w0,w3,w2],[w7,w0,w4,w42,w1,w2],[w7,w0,w3,w1,w2,w171],[w7,w0,w216,w3,w1,w2],[w18,w0,w3,w1,w2,w47],[w18,w0,w45,w3,w1,w2],[w18,w7,w0,w1,w2,w6],[w18,w7,w0,w3,w2,w13],[w5,w18,w7,w0,w3,w2],[w260,w7,w0,w3,w1,w2],[w260,w7,w0,w1,w2],[w7,w0,w444,w3,w1,w2],[w445,w7,w0,w3,w1,w2],[w7,w0,w71,w1,w2,w6],[w22,w7,w0,w71,w1,w2],[w7,w0,w71,w3,w2,w13],[w5,w7,w0,w71,w3,w2],[w7,w0,w352,w1,w2],[w7,w0,w3,w1,w2,w446],[w7,w0,w447,w3,w1,w2],[w175,w7,w0,w1,w2,w6],[w175,w7,w0,w3,w2,w13],[w5,w175,w7,w0,w3,w2],[w11,w0,w3,w153,w1,w2],[w128,w11,w0,w3,w1,w2],[w131,w11,w0,w3,w1,w2],[w11,w0,w3,w1,w2,w47],[w104,w11,w0,w3,w1,w2],[w11,w0,w45,w3,w1,w2],[w7,w0,w3,w336,w1,w2],[w7,w0,w3,w1,w2,w123],[w7,w143,w0,w3,w1,w2],[w7,w11,w0,w1,w2,w6],[w22,w7,w11,w0,w1,w2],[w7,w11,w0,w3,w2,w13],[w5,w7,w11,w0,w3,w2],[w11,w0,w3,w336,w1,w2],[w300,w11,w0,w3,w1,w2],[w189,w11,w0,w3,w1,w2],[w11,w0,w3,w1,w2,w123],[w173,w11,w0,w3,w1,w2],[w143,w11,w0,w3,w1,w2],[w11,w0,w3,w1,w41,w2],[w51,w11,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_27 : LevelN true s10_T 5 s10_d_5_27 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 318 [17475056287292743154,1899941072023042653,16099035526628844117,18133145393195760805,13377344397145852509,11952372723343996592,6773314745716831165,13497036698537025465,6771360917659192819,13105397253792980779,11940695363629571571,25642114225647707,13665574228313634231,6591965793781504885,17704096395891178575,13797892026989017693,17705413610838029756,17699909278260476765,13105311944690461533,10042448491719815863,17415577266689012356,16125133774452140893,9213060811368545461,18112913333442059773,16969720970194503135,6769138574860793311,16069119851565014971,16107206853529563589,4637685011529462725,6769690751573286763,17925979582167060348,17342339592444914781,16126367655637269597,4464491357556226435,16090338878626848680,2461716234989598405,6769400372462125643,6769152536219082732,1005430634898519053,16120931711542747097,6770271294628691397,7880719625122462557,17493880741530424799,3269033705906895965,16078335154355295711,13318797434486569378,4464399305689161209,2382313347037388744,16122145546641966047,17348164401447698051,6773086044634733917,16099031723415849981,6770038197911941605,16564103356078219245,6770319672568864243,14919572610523455485,4345408310504938992,17957504319997031903,16076489176402312797,17993540635346205602,7952781432945662797,6769556492358357983,10655408270315216766,6772065697844321782,8736415816880987054,1001452569592935903,16090216181149130496,14993177492610]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_28 : List (List Nat) := [[w11,w0,w3,w1,w2,w6],[w11,w0,w1,w2,w6],[w22,w11,w0,w1,w2],[w35,w11,w0,w3,w1,w2],[w11,w0,w3,w12,w1,w2],[w11,w0,w3,w1,w2,w13],[w11,w0,w3,w2,w13],[w5,w11,w0,w3,w1,w2],[w5,w11,w0,w3,w2],[w24,w11,w0,w3,w1,w2],[w0,w45,w3,w153,w1,w2],[w51,w7,w0,w153,w1,w2],[w7,w0,w153,w1,w2,w6],[w7,w0,w3,w1,w2,w307],[w449,w7,w0,w3,w1,w2],[w7,w0,w3,w153,w2,w13],[w5,w7,w0,w3,w153,w2],[w7,w430,w0,w3,w1,w2],[w7,w0,w3,w1,w2,w353],[w7,w0,w3,w450,w1,w2],[w128,w0,w45,w3,w1,w2],[w128,w7,w0,w1,w41,w2],[w128,w7,w0,w1,w2,w6],[w128,w7,w0,w3,w2,w13],[w5,w128,w7,w0,w3,w2],[w7,w246,w3,w1,w2],[w7,w98,w0,w3,w1,w2],[w7,w98,w3,w1,w2],[w7,w0,w261,w1,w2],[w131,w0,w3,w1,w2,w47],[w131,w7,w0,w1,w2,w6],[w131,w7,w0,w3,w2,w13],[w5,w131,w7,w0,w3,w2],[w0,w45,w3,w1,w2,w47],[w7,w187,w0,w3,w1,w2],[w7,w0,w1,w2,w47,w6],[w22,w7,w0,w1,w2,w47],[w451,w7,w0,w3,w1,w2],[w7,w0,w3,w12,w1,w47],[w7,w0,w3,w2,w47,w13],[w5,w7,w0,w3,w1,w47],[w5,w7,w0,w3,w2,w47],[w5,w7,w0,w3,w47],[w7,w303,w0,w3,w1,w2],[w104,w0,w45,w3,w1,w2],[w104,w7,w0,w1,w2,w6],[w104,w7,w0,w3,w2,w13],[w245,w7,w0,w3,w1,w2],[w7,w0,w45,w72,w1,w2],[w7,w0,w3,w72,w1,w2],[w7,w0,w72,w1,w2],[w452,w7,w0,w45,w1,w2],[w7,w0,w45,w3,w2,w13],[w7,w262,w0,w45,w3,w2],[w7,w0,w45,w1,w2,w6],[w22,w7,w0,w45,w1,w2],[w7,w0,w45,w3,w12,w1],[w5,w7,w0,w45,w3,w1],[w5,w7,w0,w45,w3,w2],[w5,w7,w0,w45,w3],[w7,w83,w0,w3,w1,w2],[w7,w0,w1,w41,w2,w6],[w5,w7,w0,w3,w41,w2],[w7,w0,w3,w1,w121,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_28 : LevelN true s10_T 5 s10_d_5_28 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 378 [11736182623116030687,771243497744103860,2107118264906571248,18317792651232773343,16110569876432555869,6770025005750022901,17717001908447993679,13399862073160427959,17497574168812294393,16137345204513400909,18227720583278099189,11736362340922548112,7923160589709303295,16112490156216672000,11042250944494498805,12828186846164145119,6772205484325760500,3311279183789154190,12889048412442517493,1467603746273443312,17651259919803156191,15266974510630285149,17641690152041886896,16095686888381155661,7924091101092115206,17790871283285692208,16093382303905979997,5619529021494522515,18261994638046191436,16100190546527470685,17636085007143270389,11560169626441341021,2428848507083362203,495197773885015775,16072791676402753021,2363834412760431366,7922096099516165616,1648040444499526657,8493771777213005825,54873425040207357,3561767960852917744,1963971810231329970,6769486802487416543,2351968741656228019,2816684504410437087,16076603196328828699,12866043007407618582,18164951342320054706,16132296248225943917,6771468662859497238,1648056252030705610,7922038550971903477,7924953117956633890,2801222947873709009,5320403876877130929,5939671931360259576,16069970152700972591,6181012345257326374,17520937628356398260,16105556121411867245,12492417699951628054,4463738891440879791,495241331399384858,16080733529279983101,17305740956777496086,17335038844094859837,16123570541396206189,12879404191539133734,7921836846427041266,3953882768737755122,16069051784410394097,14666804566804001590,1949547413641333492,7921843849607263967,247126986674593619,1400042407459974644,3953970729568362331,15951184412795956726,17565409854338397663,16094244338202022509,7922455029434154022,67094330421469152,10623420010590352095,5203591921380505311,30127953782539743]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_29 : List (List Nat) := [[w93,w7,w0,w3,w1,w2],[w359,w7,w0,w3,w1,w2],[w103,w7,w0,w3,w1,w2],[w51,w7,w0,w1,w2,w6],[w5,w51,w7,w0,w3,w2],[w7,w0,w126,w3,w1,w2],[w7,w10,w0,w3,w1,w2],[w35,w7,w0,w1,w2,w6],[w7,w0,w3,w12,w1,w6],[w7,w0,w3,w2,w6,w13],[w5,w7,w0,w3,w1,w6],[w5,w7,w0,w3,w2,w6],[w5,w7,w0,w3,w6],[w7,w0,w3,w46,w1,w2],[w306,w7,w0,w1,w2,w6],[w7,w0,w1,w2,w6,w307],[w289,w7,w0,w1,w2,w6],[w7,w0,w126,w1,w2,w6],[w7,w10,w0,w1,w2,w6],[w7,w10,w0,w1,w2],[w7,w0,w1,w2,w6,w176],[w19,w7,w0,w1,w2,w6],[w7,w70,w0,w1,w2,w6],[w7,w0,w12,w1,w2,w6],[w7,w0,w12,w1,w6],[w7,w0,w1,w2,w6,w13],[w7,w0,w2,w6,w13],[w5,w7,w0,w1,w2,w6],[w5,w7,w0,w1,w6],[w5,w7,w0,w2,w6],[w5,w7,w0,w6],[w24,w7,w0,w1,w2,w6],[w7,w0,w46,w1,w2,w6],[w7,w0,w1,w2,w6,w130],[w103,w7,w0,w1,w2,w6],[w44,w7,w0,w1,w2,w6],[w7,w37,w0,w1,w2],[w22,w7,w0,w12,w1,w2],[w22,w7,w0,w2,w13],[w22,w5,w7,w0,w1,w2],[w22,w5,w7,w0,w2],[w7,w453,w0,w3,w1,w2],[w7,w81,w0,w3,w1,w2],[w35,w7,w0,w3,w114,w2],[w7,w0,w3,w114,w2],[w35,w7,w0,w95,w3,w2],[w7,w0,w95,w3,w1,w2],[w7,w0,w95,w3,w2],[w35,w7,w0,w3,w12,w1],[w35,w7,w0,w3,w2,w13],[w5,w35,w7,w0,w3,w1],[w5,w35,w7,w0,w3,w2],[w5,w35,w7,w0,w3],[w55,w7,w0,w3,w1,w2],[w7,w0,w3,w1,w38,w2],[w7,w0,w12,w1,w38,w2],[w7,w0,w1,w38,w2],[w199,w7,w0,w12,w1,w2],[w5,w7,w0,w3,w12,w2],[w7,w0,w3,w12,w2,w13],[w7,w0,w85,w3,w1,w2],[w7,w54,w0,w3,w1,w2],[w5,w7,w0,w3,w2,w13],[w5,w7,w0,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_29 : LevelN true s10_T 5 s10_d_5_29 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 396 [6577610561069905584,12929254746965799947,18173959462387324639,16128355588088131644,7926114204416603314,410027333952337156,5419764785727010224,2625024299573926747,6770105801088648927,6571154256229784574,8277435535052310239,3314146708729572859,16089212959638641498,17746116758893098054,1987334248685597805,18034347981581628895,16124133487591535725,4467085807553739281,18199023408174784323,10020331002064253213,16070371786322337675,17479841997483147606,16079378956882493005,7923334636370785110,6259851122139586405,3314307871005830648,6259795940416544649,8020062486490607098,7922028032600403448,6259909196204302309,1755839078818135538,18399139208921056735,16116781481482721373,9646441072015831894,16532137563460562418,18327080952339060447,6582960137531490356,18326518942446384095,16128584285159373133,7922754093711225190,17672093049127108662,16092045301054926685,5617894048379303861,6259834560801267534,17849418281629531637,6227899008981616237,13287553450347226847,10839587363867749877,6771661077974332895,5106940543962046301,14154245485712666102,17966793390171309791,16128918583620117869,16115689208376653957,9646453588288139366,2769146864672861691,17305983639896078047,7412879279398510388,16090901850284317950,17039072187251554549,16109479177792457483,3817476742238306150,16352780695532079963,17790590352199907631,12732104814567847517,17475619511140741349,6770985065808672861,14186149082986635199,6769322416480214520,17471397455856582863,16095299435446924141,13778445830131332139,10329855040602981440,5238494899962076670,17703708365022486379,16072011738435509218,8565577158497268357,2841195851599080945,17816020627106121439,11808167411844906845,17532235683459001847,5147036798442463084,249632395965735903,8565659244899622384,17344900243886306739,8565640914643412845,10911642128617437736,16114711157284367866,9961382608970314502,3024713439]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_30 : List (List Nat) := [[w7,w0,w85,w3,w2,w13],[w7,w0,w85,w3,w2],[w0,w85,w3,w2,w13],[w7,w54,w0,w3,w2,w13],[w7,w225,w0,w3,w2,w13],[w7,w32,w0,w3,w1,w2],[w7,w0,w3,w206,w1,w2],[w5,w24,w7,w0,w3,w2],[w5,w7,w262,w0,w3,w2],[w58,w5,w7,w0,w3,w2],[w5,w7,w0,w88,w3,w2],[w165,w5,w7,w0,w3,w2],[w5,w7,w32,w0,w3,w2],[w5,w7,w0,w3,w206,w2],[w103,w5,w7,w0,w3,w2],[w7,w240,w0,w3,w1,w2],[w7,w59,w0,w3,w1,w2],[w7,w0,w42,w1,w2],[w663,w0,w4,w3,w1,w2],[w82,w0,w3,w1,w2,w50],[w0,w97,w3,w1,w2,w50],[w10,w0,w4,w1,w2,w50],[w149,w0,w1,w2,w50,w6],[w5,w0,w4,w1,w50,w6],[w664,w0,w4,w3,w1,w2],[w0,w4,w1,w326,w2],[w665,w0,w4,w3,w1,w2],[w0,w486,w4,w76,w1,w2],[w666,w40,w0,w4,w1,w2],[w82,w0,w4,w76,w1,w2],[w109,w82,w0,w3,w1,w2],[w191,w82,w0,w4,w1,w2],[w667,w0,w4,w3,w1,w2],[w82,w0,w4,w1,w2,w6],[w0,w4,w76,w1,w124,w2],[w0,w97,w4,w76,w1,w2],[w668,w0,w4,w1,w2],[w0,w4,w76,w1,w2,w13],[w5,w0,w4,w76,w1,w2],[w669,w0,w4,w3,w1,w2],[w0,w4,w1,w124,w2,w6],[w670,w0,w4,w3,w1,w2],[w104,w0,w97,w3,w1,w2],[w0,w97,w4,w1,w2,w6],[w40,w10,w0,w4,w1,w2],[w40,w0,w1,w2,w6,w127],[w5,w40,w0,w4,w1,w6],[w77,w83,w0,w3,w1,w2],[w51,w83,w0,w4,w1,w2],[w183,w83,w0,w3,w1,w2],[w110,w83,w0,w4,w1,w2],[w0,w4,w3,w1,w2,w671],[w83,w0,w4,w1,w2,w6],[w0,w672,w3,w1,w41,w2],[w77,w487,w0,w3,w1,w2],[w77,w0,w3,w1,w121,w2],[w93,w77,w0,w3,w1,w2],[w673,w0,w3,w1,w2],[w77,w0,w1,w2,w6],[w77,w0,w3,w12,w1,w2],[w5,w77,w0,w3,w1,w2],[w93,w51,w0,w4,w1,w2],[w10,w0,w4,w1,w41,w2],[w0,w4,w12,w1,w41,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_30 : LevelN true s10_T 5 s10_d_5_30 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 284 [14258263851538216671,4466497338784701948,844264378522249882,11865485794813322207,7922030785671705770,16095985996046720919,2440681668544953462,7923445431927717374,7711972314148429671,17611009180779572725,11481485207767313981,14573084855255518704,17388125954667660767,17099594623466025549,495141207147644639,4464216158626016760,5106948309336317914,16079332016265059138,16139280318060166533,4463265330192314929,6509363295869468922,11952279598079971082,16104324653679601063,11723776540040442502,3892116139805910272,17487959181535891890,4553139624369884685,13142403121806863859,16078020397990719928,6769115152598416037,14582083506555826345,6942563019464617991,820502534289743728,7922032590871179957,4556831316323226456,217064624160796159,17992639971979305731,16084472886515678493,9718489821981046918,16137506556830676664,9718639608160187857,9718675116655144439,1976]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_31 : List (List Nat) := [[w5,w0,w4,w1,w41,w6],[w0,w4,w46,w1,w41,w2],[w0,w4,w1,w121,w6],[w93,w0,w4,w1,w2,w6],[w93,w0,w4,w1,w6],[w0,w4,w1,w38,w2],[w674,w0,w4,w3,w1,w2],[w99,w0,w4,w3,w1,w2],[w99,w4,w3,w1,w2],[w264,w0,w3,w1,w2],[w675,w0,w4,w3,w1,w2],[w103,w93,w0,w4,w1,w2],[w676,w0,w4,w3,w1,w2],[w0,w677,w3,w1,w2],[w0,w4,w42,w1,w2],[w0,w4,w3,w1,w2,w678],[w218,w0,w4,w1,w2,w6],[w679,w0,w4,w3,w1,w2],[w680,w0,w4,w3,w1,w2],[w337,w0,w3,w1,w2],[w0,w4,w1,w2,w152,w6],[w0,w4,w1,w152,w6],[w297,w0,w4,w3,w1,w2],[w681,w0,w4,w3,w1,w2],[w51,w10,w0,w4,w1,w2],[w51,w0,w4,w12,w1,w6],[w5,w51,w0,w4,w1,w6],[w35,w10,w0,w4,w1,w2],[w96,w10,w0,w4,w1,w2],[w120,w0,w4,w3,w1,w2],[w10,w0,w4,w1,w2,w6],[w10,w0,w4,w3,w12,w1],[w5,w10,w0,w4,w3,w1],[w0,w265,w3,w1,w2,w6],[w81,w0,w4,w1,w2,w6],[w0,w4,w1,w114,w2,w6],[w0,w4,w95,w1,w2,w6],[w5,w35,w0,w4,w1,w6],[w5,w0,w4,w3,w12,w6],[w0,w4,w12,w1,w38,w6],[w39,w0,w3,w1,w2,w6],[w0,w4,w3,w46,w2,w13],[w5,w0,w4,w3,w46,w2],[w5,w44,w0,w4,w3,w2],[w5,w0,w4,w206,w1,w6],[w103,w5,w0,w4,w1,w6],[w5,w0,w4,w3,w46,w6],[w5,w44,w0,w4,w3,w6],[w0,w43,w3,w1,w2,w6],[w179,w0,w4,w3,w1,w2],[w0,w4,w46,w1,w38,w2],[w0,w4,w46,w1,w2,w6],[w0,w73,w3,w1,w2,w6],[w248,w0,w4,w3,w1,w2],[w0,w73,w3,w1,w2],[w44,w0,w4,w1,w2,w6],[w0,w4,w327,w1,w2,w6],[w0,w4,w1,w141,w2,w6],[w120,w0,w4,w1,w2,w6],[w10,w0,w4,w1,w2,w127],[w149,w10,w0,w4,w1,w2],[w10,w0,w4,w12,w1,w6],[w5,w10,w0,w4,w1,w6],[w10,w0,w4,w46,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_31 : LevelN true s10_T 5 s10_d_5_31 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 253 [8905989165250174939,17488506968255618859,13143609704644580205,16081012344917663218,17488590010842298934,2157987442406606941,3678253895226952589,6137038777525486635,12913549712419402523,3510506118874077986,2680401956195034692,1945593351976913718,2010978118440563423,3142701043262451184,2159025442312104715,5097263282955445165,9718551833171850342,15123079224909176319,17086084414711455597,3314598609277465311,17539800285305888731,6959995530585831533,7009535575200292731,17480404303997115147,12796661004408666477,16082834304399601143,10871437821528666384,12889050506816598612,2985310527927743838,4085775173457515999,8749920778898458335,10871659186386876343,7925456693369202936,3737844882930589561,2157335134196330949,5106909620149215118,11393530615037945599,15872353343199]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_32 : List (List Nat) := [[w10,w0,w4,w1,w2,w130],[w103,w10,w0,w4,w1,w2],[w44,w10,w0,w4,w1,w2],[w10,w0,w4,w327,w1,w2],[w295,w10,w0,w4,w1,w2],[w172,w10,w0,w4,w1,w2],[w10,w0,w4,w1,w141,w2],[w180,w10,w0,w4,w1,w2],[w120,w10,w0,w4,w1,w2],[w10,w0,w4,w12,w1,w2],[w10,w0,w4,w12,w1],[w10,w0,w4,w1,w2,w13],[w5,w10,w0,w4,w1,w2],[w5,w10,w0,w4,w1],[w24,w10,w0,w4,w1,w2],[w355,w0,w1,w2,w6],[w0,w4,w12,w1,w6,w176],[w5,w0,w4,w1,w6,w176],[w0,w4,w456,w1,w2,w6],[w457,w0,w4,w1,w2,w6],[w0,w4,w1,w220,w2,w6],[w0,w4,w174,w1,w2,w6],[w19,w0,w4,w12,w1,w6],[w19,w5,w0,w4,w1,w6],[w19,w0,w4,w46,w1,w2],[w19,w44,w0,w4,w1,w2],[w0,w4,w265,w1,w2,w6],[w0,w265,w1,w2,w6],[w0,w4,w1,w458,w2,w6],[w459,w0,w4,w1,w2,w6],[w70,w0,w4,w12,w1,w6],[w5,w70,w0,w4,w1,w6],[w418,w0,w4,w1,w2,w6],[w0,w4,w12,w1,w6,w127],[w5,w0,w4,w1,w6,w127],[w44,w0,w4,w1,w2,w127],[w0,w4,w351,w1,w2,w6],[w460,w0,w4,w1,w2,w6],[w149,w0,w4,w12,w1,w6],[w5,w149,w0,w4,w1,w6],[w44,w149,w0,w4,w1,w2],[w55,w0,w4,w1,w2,w6],[w5,w0,w4,w1,w2,w6],[w84,w0,w4,w1,w2,w6],[w84,w0,w4,w1,w2],[w0,w4,w12,w1,w6,w13],[w5,w0,w4,w12,w1,w6],[w5,w0,w4,w12,w6],[w0,w4,w12,w1,w226,w6],[w55,w0,w4,w12,w1,w6],[w5,w0,w4,w1,w6],[w84,w0,w4,w12,w1,w6],[w84,w0,w4,w12,w1],[w84,w0,w4,w1,w6],[w0,w4,w12,w46,w1,w6],[w0,w4,w12,w1,w6,w130],[w103,w0,w4,w12,w1,w6],[w44,w0,w4,w12,w1,w6],[w54,w0,w4,w1,w2,w6],[w0,w201,w1,w2,w6,w13],[w39,w0,w4,w1,w2,w6],[w39,w0,w1,w2,w6,w13],[w39,w0,w1,w2,w6],[w5,w0,w4,w1,w6,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_32 : LevelN true s10_T 5 s10_d_5_32 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 395 [16108033502153990623,4304911226421247126,2056994313439993659,16000720577026980127,2160486330792063883,351278700753772526,17919918434076872179,3057367666388830829,16076877852875527903,4266218223988243028,17390332478416351711,12894333340017711725,10474800939426016755,12024501411438372575,1005893568938504376,16203773467204575112,12280746254014553599,17691792492006278367,17428899735743178093,7922882494861430260,16420093440687049525,17871654820930630588,16092889764354559821,7925955874591209382,10871475521946460026,16134723964135697919,5617943525523846881,7268686988130443008,6439574097052126706,13138934452190361055,7922032814444932595,16068983237168302875,17489411613943576406,13177298786058845037,3314494155494485492,16085571396227751720,8461683421753505462,10046957609035443703,17306061705329520112,4504408295471029101,18137929987111728095,18007693641201470317,7151152965026294637,14895338951110448863,18117403657335696889,12947865107288619819,2048570855562964467,16085852847586068191,14330389615292937414,17938364608852815349,5507328067533499501,11551164871101236959,3400764034680444639,16103867261065822220,16068971794937153734,10119015520253376454,6583692652388703728,14330289559897683712,17825436913430453753,837877093022547053,12082962065453459302,7925709583124494091,3433848531917339372,6043683837715079035,12224704167412725664,14458488902492604127,11271941037002178745,4599015726867244663,9646455718603502558,2120618828875001331,11579553845385915898,12037398312188356363,16123721703743338251,16192348172602703345,16086134324576313185,13145283790003741910,16069853781696540144,12204190046188601073,17230201351138324315,6043771798481917663,7039610925575073267,155503413909215]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_33 : List (List Nat) := [[w0,w4,w46,w2,w6,w13],[w44,w0,w4,w2,w6,w13],[w32,w0,w4,w1,w2,w6],[w0,w4,w205,w1,w2,w6],[w0,w4,w1,w2,w6,w13],[w5,w24,w0,w4,w1,w6],[w5,w0,w4,w46,w2,w6],[w5,w44,w0,w4,w2,w6],[w58,w5,w0,w4,w1,w6],[w5,w0,w88,w4,w1,w6],[w165,w5,w0,w4,w1,w6],[w5,w32,w0,w4,w1,w6],[w5,w0,w4,w205,w1,w6],[w104,w5,w0,w4,w1,w6],[w0,w4,w12,w1,w6],[w5,w0,w4,w1,w6,w130],[w5,w0,w4,w1,w263,w6],[w5,w0,w4,w46,w1,w6],[w5,w0,w4,w46,w6],[w5,w44,w0,w4,w1,w6],[w5,w44,w0,w4,w6],[w59,w0,w4,w1,w2,w6],[w0,w43,w1,w2,w6],[w0,w4,w238,w1,w2,w6],[w0,w4,w238,w1,w2],[w179,w0,w4,w1,w2,w6],[w0,w4,w1,w463,w2,w6],[w44,w0,w4,w46,w1,w2],[w0,w4,w46,w1,w2,w130],[w99,w0,w4,w1,w2,w6],[w99,w4,w1,w2,w6],[w247,w4,w1,w2,w6],[w264,w0,w1,w2,w6],[w297,w0,w4,w1,w2,w6],[w103,w44,w0,w4,w1,w2],[w248,w0,w4,w1,w2,w6],[w44,w0,w73,w1,w2,w6],[w0,w4,w73,w1,w2,w6],[w0,w73,w1,w2,w6],[w44,w0,w464,w1,w2,w6],[w44,w0,w4,w1,w263,w6],[w259,w37,w0,w1,w2],[w682,w37,w0,w4,w1,w2],[w465,w37,w0,w4,w1,w2],[w19,w37,w0,w4,w1,w2],[w37,w0,w4,w12,w1,w2],[w37,w0,w4,w1,w2,w13],[w5,w37,w0,w4,w1,w2],[w24,w37,w0,w4,w1,w2],[w22,w55,w0,w4,w1,w2],[w22,w54,w0,w4,w1,w2],[w22,w39,w0,w1,w2],[w22,w32,w0,w4,w1,w2],[w22,w59,w0,w4,w1,w2],[w22,w0,w43,w1,w2],[w35,w683,w0,w3,w1,w2],[w19,w81,w0,w4,w1,w2],[w684,w0,w4,w3,w1,w2],[w81,w0,w4,w3,w12,w1],[w5,w81,w0,w4,w3,w1],[w35,w301,w0,w3,w1,w2],[w685,w0,w4,w3,w1,w2],[w301,w0,w3,w1,w2],[w686,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_33 : LevelN true s10_T 5 s10_d_5_33 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 353 [4138234857357678303,12993974541758673887,14330308506671964917,17825360434635304446,18277541412003630445,16127475963144394349,15201812432779851091,17755124675299432159,12055568806678625645,15201749282008260475,7923612815410983087,8889536622982717318,8626421862224754890,7922367065215596043,16086415809036901158,10871541508238697366,17980023221022256627,8889663608793798253,13262525750101044727,16642743322191720879,18421375584933099231,16099645135895092845,17538951713064859878,16117941036493266541,7925463292912201828,16636184177517453278,14415443612577721855,1060280681079505631,823582563790881503,8448174243750882810,11993569025178171136,11598704157019013855,9286202080327526111,9110209092696763901,17435368604076717575,14412326965390290797,3112555650978017969,7922591645826283231,17358807268676776886,12948740886840418157,2192677797313801714,14514521068552773433,2031601611580468723,16071010568671789791,17347423750603095298,16126948226889633645,7925494077643947494,16104148720369983465,7925445699920853718,7924659232632937454,4138242595127484414,10378253832557556448,7268696509679924959,18259526933400641429,17789038835068280685,17788984454945365770,13793955682374777144,7922035204728423903,4458403075814453494,10409753537297147103,18405647588400088799,12391336682118869232,1016669259034636299,16076629515781863135,7999202038878568455,1977556253781313247,8070937001211197151,3312896977055736759,16079941875378634235,13065232648886177942,475637011459569]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_34 : List (List Nat) := [[w35,w39,w0,w3,w1,w2],[w290,w0,w3,w12,w1,w2],[w0,w4,w1,w226,w38,w2],[w687,w0,w4,w12,w1,w2],[w55,w0,w4,w1,w38,w2],[w55,w199,w0,w4,w1,w2],[w5,w55,w0,w4,w3,w2],[w688,w55,w0,w4,w1,w2],[w193,w55,w0,w4,w1,w2],[w55,w0,w4,w3,w2,w13],[w125,w0,w4,w3,w1,w2],[w125,w0,w4,w12,w1,w2],[w5,w0,w4,w1,w38,w2],[w0,w4,w12,w1,w38,w13],[w125,w0,w4,w1,w38,w2],[w125,w0,w4,w1,w2],[w689,w0,w4,w1,w38,w2],[w0,w4,w1,w38,w2,w13],[w466,w0,w4,w12,w1,w2],[w5,w0,w4,w3,w12,w13],[w59,w0,w4,w3,w12,w1],[w0,w4,w42,w12,w1],[w39,w0,w3,w12,w1,w2],[w89,w0,w4,w3,w1,w2],[w54,w0,w4,w3,w12,w1],[w89,w0,w4,w3,w12,w1],[w89,w0,w4,w3,w1],[w39,w0,w3,w12,w2,w13],[w89,w0,w4,w3,w2,w13],[w89,w0,w4,w3,w2],[w54,w0,w201,w3,w1,w2],[w39,w54,w0,w3,w1,w2],[w5,w54,w0,w4,w3,w1],[w690,w54,w0,w3,w1,w2],[w184,w54,w0,w3,w1,w2],[w0,w691,w3,w1,w2,w13],[w0,w4,w286,w1,w2,w13],[w39,w225,w0,w3,w1,w2],[w467,w0,w3,w1,w2,w13],[w129,w0,w4,w3,w1,w2],[w129,w0,w3,w1,w2,w13],[w5,w39,w0,w3,w1,w2],[w39,w0,w692,w3,w1,w2],[w39,w129,w0,w3,w1,w2],[w129,w0,w3,w1,w2],[w59,w0,w4,w3,w2,w13],[w0,w43,w3,w2,w13],[w58,w88,w4,w3,w1,w2],[w5,w462,w0,w3,w1,w2],[w5,w454,w0,w4,w1,w2],[w5,w0,w291,w3,w1,w2],[w5,w0,w4,w287,w1,w2],[w165,w32,w4,w3,w1,w2],[w693,w0,w4,w3,w1,w2],[w694,w0,w4,w3,w1,w2],[w5,w0,w43,w3,w1,w2],[w5,w0,w4,w42,w1,w2],[w5,w89,w0,w4,w3,w1],[w5,w59,w0,w4,w3,w1],[w5,w0,w4,w42,w1],[w5,w89,w0,w4,w3,w2],[w5,w59,w0,w4,w3,w2],[w5,w0,w43,w3,w2],[w0,w361,w43,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_34 : LevelN true s10_T 5 s10_d_5_34 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 226 [10522625131538978271,9075513045503952607,9077628043525348128,14330307388536469056,1215800572960563001,3705046382278074209,17584268669456594651,7364289223122958189,18196195134338535647,16137508757723629421,17986314235842573686,12831564178227417213,567250655642336752,16097956317266571704,16072045789227040454,4878488060535107984,17499458172850568692,9075412357850555949,4661431256814324640,16101769479472117471,13508034688536499712,5619375091784015656,13549044090526682039,2704983182741801793,15023439943215832242,567202456255520619,6574684134568174126,8045239832248178399,16088959329545089206,5619884163853057799,5616014982153428946,7922139466600734701,1720358006542360344,15483211924217363952,5166718902913654603,12961090902045589319,5156953575453183479,12961243376792035236,16076490193645199224,535]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_35 : List (List Nat) := [[w0,w361,w4,w42,w1,w2],[w24,w469,w0,w3,w1,w2],[w24,w468,w0,w4,w1,w2],[w59,w0,w43,w3,w1,w2],[w59,w0,w190,w3,w1,w2],[w59,w0,w4,w42,w1,w2],[w59,w0,w4,w181,w1,w2],[w695,w59,w0,w3,w1,w2],[w142,w59,w0,w3,w1,w2],[w696,w59,w0,w4,w1,w2],[w144,w59,w0,w4,w1,w2],[w0,w43,w42,w1,w2],[w0,w43,w181,w1,w2],[w334,w0,w3,w1,w2],[w0,w190,w42,w1,w2],[w24,w357,w0,w3,w1,w2],[w324,w0,w4,w1,w2],[w24,w358,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_35 : LevelN true s10_T 5 s10_d_5_35 := levelStep_fast (nl := 1767) (nx := s10_x_4) (decHints s10_P 115 [16080156015284136715,1117481905054061335,3099139253828956759,808045586249160671,4719194416373522864,1720123785391788720,4463267457889984310,13552140133169310610,13435438867397950960,2482740138375770545,12964397944393621333,4899991346246417906,12396184221981210664,851512328680597043,511122623828670782,1807]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := (((((s10_d_5_0 ++ s10_d_5_1) ++ (s10_d_5_2 ++ s10_d_5_3)) ++ ((s10_d_5_4 ++ s10_d_5_5) ++ (s10_d_5_6 ++ (s10_d_5_7 ++ s10_d_5_8)))) ++ (((s10_d_5_9 ++ s10_d_5_10) ++ (s10_d_5_11 ++ s10_d_5_12)) ++ ((s10_d_5_13 ++ s10_d_5_14) ++ (s10_d_5_15 ++ (s10_d_5_16 ++ s10_d_5_17))))) ++ ((((s10_d_5_18 ++ s10_d_5_19) ++ (s10_d_5_20 ++ s10_d_5_21)) ++ ((s10_d_5_22 ++ s10_d_5_23) ++ (s10_d_5_24 ++ (s10_d_5_25 ++ s10_d_5_26)))) ++ (((s10_d_5_27 ++ s10_d_5_28) ++ (s10_d_5_29 ++ s10_d_5_30)) ++ ((s10_d_5_31 ++ s10_d_5_32) ++ (s10_d_5_33 ++ (s10_d_5_34 ++ s10_d_5_35))))))
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_5_0 s10_l_5_1) (LevelN_append s10_l_5_2 s10_l_5_3)) (LevelN_append (LevelN_append s10_l_5_4 s10_l_5_5) (LevelN_append s10_l_5_6 (LevelN_append s10_l_5_7 s10_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s10_l_5_9 s10_l_5_10) (LevelN_append s10_l_5_11 s10_l_5_12)) (LevelN_append (LevelN_append s10_l_5_13 s10_l_5_14) (LevelN_append s10_l_5_15 (LevelN_append s10_l_5_16 s10_l_5_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_5_18 s10_l_5_19) (LevelN_append s10_l_5_20 s10_l_5_21)) (LevelN_append (LevelN_append s10_l_5_22 s10_l_5_23) (LevelN_append s10_l_5_24 (LevelN_append s10_l_5_25 s10_l_5_26)))) (LevelN_append (LevelN_append (LevelN_append s10_l_5_27 s10_l_5_28) (LevelN_append s10_l_5_29 s10_l_5_30)) (LevelN_append (LevelN_append s10_l_5_31 s10_l_5_32) (LevelN_append s10_l_5_33 (LevelN_append s10_l_5_34 s10_l_5_35))))))
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 2258 = s10_d_5.length := by decide +kernel
def s10_d_6_0 : List (List Nat) := [[w9,w0,w3,w1,w2],[w29,w0,w3,w1,w2],[w8,w25,w0,w1,w2],[w25,w15,w0,w3,w1,w2],[w20,w25,w0,w3,w1,w2],[w25,w21,w0,w3,w1,w2],[w14,w25,w0,w3,w1,w2],[w25,w0,w1,w2,w6],[w25,w0,w3,w12,w1,w2],[w25,w0,w3,w1,w2,w13],[w5,w25,w0,w3,w1,w2],[w24,w25,w0,w3,w1,w2],[w7,w0,w64,w3,w1,w2],[w166,w0,w4,w1,w2],[w0,w4,w119,w3,w1,w2],[w293,w0,w4,w3,w1,w2],[w0,w4,w292,w3,w1,w2],[w177,w0,w4,w3,w1,w2],[w0,w4,w64,w1,w2,w6],[w0,w4,w64,w3,w12,w1,w2],[w0,w4,w64,w3,w1,w2,w13],[w5,w0,w4,w64,w3,w1,w2],[w24,w0,w4,w64,w3,w1,w2],[w18,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w112,w2],[w92,w0,w4,w3,w1,w2],[w0,w4,w16,w3,w1,w2],[w134,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w2,w90],[w109,w0,w4,w3,w1,w2],[w0,w4,w151,w3,w1,w2],[w8,w9,w0,w4,w1,w2],[w9,w15,w0,w4,w3,w1,w2],[w20,w9,w0,w4,w3,w1,w2],[w9,w21,w0,w4,w3,w1,w2],[w14,w9,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1082 [9420266577780933973,199249503135588482,5452467152743054336,2111437610459892811,15280449030611119997,5409092228138202300,12610080190870369551,998584169616318970,3122394407215115086,2166072189164493343,18388111460292620769,17143900541946109719,2291559188942416811,2288385036647575572,3426484988134154669,868310772826334449,18019186550567608149,9291173151011311363,16231518962873080079,9212950523674563569,120085428587616851,16113890647438389946,18062278109627917408,44220522724419085,15127769212168232747,1495504455126286255,11619024344537435980,37426618235089169,4274470063097176108,16114089729601855711,11797776444120628576,2592481237484171823,6508767987899509547,17411385787261038506,18026509972072299156,12259636842268237867,13532396221661619898,14653794770164510956,1127885572225588405,1977326367857963771,3099233767600889103,6138243197789251455,968519187514616683,12424247554284202795,17401728343634546283,17705989234746425188,9796788953179062066,1271522179361516122,11532077783282485775,18171930890577029835,2471106386607598129,16162013772468314795,17618327071745765409,9286181360024836109,12109605173899353895,17958447875497132128,80512598171432973,16077291571794281953,1008666540713573760,2732367627104096521,1004917046234898213,9183145525187239752,17735049854968204793,6143581634367410599,16245742856668537654,1005441300082991683,11696501210408358297,8531848213972526271,10439193788945588036,16084159483325011228,4868636854299082128,8650839589984472564,16071673587073867554,17852052319167840672,16069621582086748685,8338573998533179520,17627334388164386619,17563054342971546125,18281166451423275533,1006300120957310989,18142365028708310794,17609635847446668635,1007575821575105037,12109610729848377657,17983119224729558907,5943077989706090765,18162631230528286996,7076881299940630283,16943363627175244418,3364781703111434011,5700303628811547371,4765957486725874939,12744965076374852933,1005556551235281076,2748152550261466219,16076479334565601060,16769140137911273648,9590439067972096337,10065790531885516929,16108671688708704242,2767515575956041648,16099414255278808946,3630504666532279232,13897866722362638559,2495472377802172198,2946752825641568119,1004726379014262258,5209469458903891116,1005466422020842018,9433930702948082380,16079190205452628556,6374987458920165584,646414022267588977,7382293752132806514,17640845430743757943,10376399508893490445,16069125052720678687,9191424114569478320,1004572028533997711,2704502091548709037,901936144874400594,10061266220733715026,5514685164164556114]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := [[w9,w0,w3,w1,w34,w2],[w9,w7,w0,w3,w1,w2],[w9,w0,w3,w1,w2,w50],[w9,w40,w0,w3,w1,w2],[w9,w0,w4,w1,w2,w6],[w9,w0,w4,w3,w12,w1,w2],[w9,w0,w4,w3,w1,w2,w13],[w5,w9,w0,w4,w3,w1,w2],[w24,w9,w0,w4,w3,w1,w2],[w9,w0,w3,w266,w1,w2],[w102,w9,w0,w3,w1,w2],[w18,w9,w0,w3,w1,w2],[w18,w0,w3,w1,w2],[w9,w0,w3,w1,w112,w2],[w92,w9,w0,w3,w1,w2],[w9,w0,w16,w3,w1,w2],[w0,w16,w3,w1,w2],[w134,w9,w0,w3,w1,w2],[w9,w0,w3,w1,w2,w90],[w109,w9,w0,w3,w1,w2],[w9,w0,w151,w3,w1,w2],[w9,w26,w0,w1,w2],[w8,w9,w0,w3,w1,w2],[w8,w9,w0,w1,w2],[w9,w15,w0,w3,w1,w2],[w20,w9,w0,w3,w1,w2],[w9,w21,w0,w3,w1,w2],[w14,w9,w0,w3,w1,w2],[w9,w0,w3,w1,w41,w2],[w51,w9,w0,w3,w1,w2],[w9,w0,w3,w1,w2,w6],[w9,w0,w1,w2,w6],[w22,w9,w0,w1,w2],[w35,w9,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1109 [2426071011057345109,18234496964707156257,429337476270661921,2471928579547329295,2441044598828702386,16497489238128796226,328705538351302898,10236104151296791838,7563108393354595824,2387227151089267285,2152966005727427841,2521468178165461522,6129998469048365279,16328941686183817728,2319087665898529041,16079241410756271088,4251399558942512624,8772964746545564656,9155245252955259103,16068908341793972019,13770022353458035184,6845487940219604750,18378626850406588161,6561171983856304607,72584419652911327,18210344833346695391,16074059701030326021,17778944437878149633,2676407015579225904,741983380282924882,396459394935554590,9347250730632683525,134861848011978779,134869402836324133,6857013965474627592,2459115962947280643,16080137798589938879,2428261731938544897,17474801285961478683,1993117228143014428,12888397184986053519,2157993342631090977,17632946158904930977,5440898925239623509,13100719851657540927,10312074328759046897,18027788490779882494,17476492115794965021,94947127172039237,17447401296677166856,17884671471274365725,1006008242815910685,2680168616692920573,8295052316732961247,16076605051756470043,16106774322518817329,2157936908837226753,16723296442076614515,616766511630907393,16085160633331319328,6378655970534224705,16101527520425146056,13616823659906697281,9556512248366383583,11487697838653316600,16108478161899975413,5899553080989893457,10806043510384162501,2160144134054695391,5899685953845452741,2319087665898529327,7052390734990794523,17447431112948309793,7052385375236256380,2157929899805633780,17753716487715979830,7052503004632610333,14847790601773906057,7052392933924659423,2160991007196716539,14925530181971116774,9345375904481538495,6903780906800209710,2157912376205017425,2158475326290692151,16078544590268762199,5544411492970788977,584203196463808952,16081808914054897680,15500823058483911537,1496397173912031,9358369385447808769,513269622506643346,17293840163236869471,7502416815519189021,2158034042417061360,17989661669367609736,2770898092416965,2159620186068875663,16249112660365401988,656962053938355701,6824402230697890271,18072826686106161643,1155206236382101973,7574480155172216305,10511152349669986783,13339093175769832952,18064643946042695154,17370583863446667733,13952679299348687133,2036154509264690960,8786850656063444465,2677005009180032783,9941851491479581093,11664211013428961025,2157237011372056058,2260781852965068617,11664060369485138705,2157627772100014354,2157657370390589195,9358367822639464491,12817078641835384307,4545470227141354997,11461969598107634166,8714465583693806074,8051061685233776079,17360002164077855365,7704414104012829,8739046998941168,2161199823406096128,2157523846467977820,17852795588979056492,17955571244331928605,873118164029822237,17582579740370394880,4253694025270685832,15861111372269388255,13969906017641611743,17501194988728479775,3251020389733888163,5556876377974886879,3593602012306535136,7052616088460147193,6709792187809734134,17929357320005276127,4253354868074055965,18073472645519882911,15933159049007185181,15123066786632532447,3323078052481474047,17717687935655207391,16180903461672414749,1945558079334391291,10805052357480152719,16111379115942207259,11213841505771821457,2161621985056711135,2157526045491233502,2159407710608179182,17428947179275411454,4541741544160485235,828890555478026]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2 : List (List Nat) := [[w9,w0,w3,w12,w1,w2],[w9,w0,w3,w1,w2,w13],[w5,w9,w0,w3,w1,w2],[w24,w9,w0,w3,w1,w2],[w8,w0,w4,w1,w2],[w0,w4,w1,w2,w30],[w26,w15,w0,w4,w1,w2],[w20,w26,w0,w4,w1,w2],[w26,w21,w0,w4,w1,w2],[w14,w26,w0,w4,w1,w2],[w7,w26,w0,w1,w2],[w26,w0,w4,w12,w1,w2],[w26,w0,w4,w1,w2,w13],[w5,w26,w0,w4,w1,w2],[w24,w26,w0,w4,w1,w2],[w140,w0,w3,w1,w2],[w7,w0,w3,w69,w1,w2],[w0,w4,w69,w1,w2,w6],[w0,w4,w3,w178,w1,w2],[w299,w0,w4,w3,w1,w2],[w0,w4,w3,w298,w1,w2],[w122,w0,w4,w3,w1,w2],[w0,w4,w3,w69,w12,w1,w2],[w0,w4,w3,w69,w1,w2,w13],[w5,w0,w4,w3,w69,w1,w2],[w24,w0,w4,w3,w69,w1,w2],[w110,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w154,w2],[w137,w0,w4,w3,w1,w2],[w0,w4,w3,w94,w1,w2],[w96,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w2,w17],[w19,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_2 : LevelN true s10_T 6 s10_d_6_2 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1080 [16074224440896029354,14347899276571309121,4548056495052194271,17650133620482579953,572483848573509405,18433760065953972703,16077602158104481309,18082480255313561841,10361599341532143538,16114756852038901243,2945105653550492753,15500826906788306424,17699673927988511199,16077320644541349933,2157508853499890657,1945486521595015087,16098431270515683244,6930464794274239490,17355175330264318687,17777603015339708189,3593804461688086332,656960885706006011,5112271028579176927,17573572610140328415,17343238048819830777,10016813892755230765,206933598246011615,16073068752210042366,2157807920739119122,4592575338157104988,11309156452305380299,18406739395903115743,4602148806817945885,7394961135660636923,3752307264482123270,16081797783331146029,16105204278903047698,17335465337758284050,3311196940288110893,14102758092415922129,16081795385979550158,17559300747374232610,18096272140376846154,13972103581111869290,12767130748366642277,17450869869494995804,3310201659761938203,12817582286903107347,3313874775976369936,1204162093972119395,3126474969297072,12757450832529525521,1228094065571918000,14064163047877959857,3310639527573440156,131499330485317585,16071951803485264667,3313367155787832882,3312593046497988931,7420546998560022515,2103989591688703995,17343558096563319216,1136032670913999917,15065054422803398583,7218695445307207161,4818600136537125344,10677456029790514679,16168254646224346907,795962786910973429,5423510380463972171,4818785827901096671,15809446528518729213,15811494000130474719,18162977556574183198,1248305307401045789,1946030389595226847,13236733375549406223,17343558234018148576,17345063524823433517,16072048744378523568,797332113445663826,883513718224236721,13137808301783887883,13237780778115134448,12715119636366155623,12731884720168567217,8888685849098661367,4572048617566591867,17358480737096183294,803098678622409773,5971503774539374347,11902434444291649721,3126689717661872,12734511645529411083,17806665780681649648,360293503497874955,15361206758021132830,17573149169112089218,7124682713172337965,17632914578781646320,16089994100782872109,3311471062279306322,1359888204789047398,5423607383126846966,16090136810020758239,3726275352585960290,7124428884618240051,3977775980937096695,16083251964212030963,16079871517008277874,10182944516979712882,10215621857682335013,15433258900105224927,8535129809346826588,4978273671324332767,1252904861156453874,17524706685609258484,7125177493472667181,3933381876942967137,5131696978158628343,7050154280850238964,16658238220342011158,17811160684732310227,17739102402343720417,3310289621475160799,3311894430460279320,589398785132533543,3310346034540109771,3311402665343377208,1254021574874448200,7124437522191909599,9740709243774905852,17402718025395434207,12142512810629298221,2472673700268368607,9430423467858670389,584890413796520762,6644432089786790748,4944707058396447465,4842733191211328837,4844158158232445254,3310307213749792247,3614470694242104345,3130909035470205781,807063811494296415,17780864823456784873,10583232170079701293,10583304339758904213,8277391068047816599,2157988625074041905,17830763772314328104,8970204405322852653,17952796814569502665,16802360495963752749,16084898736808058681,3310587083014889890,3788734747746950954,3311064038748003379,12916239626698199898,18116342971454665407,17844070138290847667,35373]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3 : List (List Nat) := [[w0,w4,w3,w116,w1,w2],[w8,w15,w0,w4,w3,w1,w2],[w20,w8,w0,w4,w3,w1,w2],[w8,w21,w0,w4,w3,w1,w2],[w14,w8,w0,w4,w3,w1,w2],[w8,w7,w0,w3,w1,w2],[w8,w0,w4,w1,w41,w2],[w8,w51,w0,w4,w1,w2],[w8,w0,w4,w1,w2,w6],[w8,w35,w0,w4,w1,w2],[w8,w0,w4,w3,w12,w1,w2],[w8,w0,w4,w3,w1,w2,w13],[w5,w8,w0,w4,w3,w1,w2],[w24,w8,w0,w4,w3,w1,w2],[w8,w0,w4,w338,w1,w2],[w102,w8,w0,w4,w1,w2],[w110,w8,w0,w4,w1,w2],[w8,w0,w4,w1,w154,w2],[w137,w8,w0,w4,w1,w2],[w8,w0,w4,w94,w1,w2],[w96,w8,w0,w4,w1,w2],[w8,w0,w4,w1,w2,w17],[w0,w4,w1,w2,w17],[w19,w8,w0,w4,w1,w2],[w19,w0,w4,w1,w2],[w8,w0,w4,w116,w1,w2],[w8,w15,w0,w4,w1,w2],[w20,w8,w0,w4,w1,w2],[w8,w21,w0,w4,w1,w2],[w14,w8,w0,w4,w1,w2],[w8,w0,w23,w1,w2],[w8,w0,w4,w1,w34,w2],[w8,w7,w0,w4,w1,w2],[w8,w7,w0,w1,w2],[w8,w0,w4,w1,w2,w50],[w8,w40,w0,w4,w1,w2],[w8,w0,w4,w12,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_3 : LevelN true s10_T 6 s10_d_6_3 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1137 [16114532960792830441,8320173156676495778,4015572540438273860,3874841039878067766,13350414636188300134,3586610673241960633,11736151628086207334,9430261298746764797,3312840488610821196,17681020184281931705,16076493806645541421,16162062212450419378,12889026924361286835,3312594196907613958,16083251498388217755,4436853855930758546,12889086297993911792,17527453065576387356,12889089596530809645,17524691841102058303,17348674116453132589,3657731272041569325,12889026713908134623,3311245435097450086,3677802621405442921,2157245193084146487,1375219525150236520,17781019598883315459,11253918468981881901,16084149965958615910,16117307688439656866,3311214648771873730,10028936343912998620,17830758061002638047,17781019702753720877,4880263666347273261,6976884005498981267,3702472224223605603,3312319060630908406,3788648985909190571,8332467877789749983,196235956245880843,10571024605638582377,17510890393067239723,7867211705614552365,15194863873937976819,3310271002693525304,877624905949900973,16083360336085893855,18361984044590038226,17523755598406221101,16081096556663741997,16347847650723861218,7017146147688016176,651058093098937841,16110281739587740383,18078257705095395554,3313438622568005165,3459675883855098059,810334431417130809,3527127740970033963,16798195655632871211,10588771551700531505,17943452380126339433,17500868536902307629,14041998045922647958,17500759671256657402,3311021183158378296,3310913743028433839,8978452720750092223,3312712183717899769,18370991274273487119,17435374186528557,10521498384366371807,17655200431232713695,17853173837602578493,10953844581408176468,12699581418797859807,11054539400321973753,9002763816309587094,1431999620022539231,10670117666665920450,8159948665076661753,18019992348942406623,11083708310809981245,17500757182277096415,12708082777797374783,3468861600014741554,4480504571163310905,3314353416241622515,13583383327208764415,4773238515475561970,3653435668487807967,16105503333233324843,17488624006254690034,16081184517574835105,2584850279144077603,18168610698519049147,17455387160779412029,16074259607563001643,4464250164361425459,17431590542675009363,1628352797559963949,3737865109095094550,4465797584277159417,7197664787174470595,2584925714802367587,16068848134556696057,7345565464673513795,4464267756564246800,2248385959303569236,17961445497951962079,17302605327163958333,16128584319200375869,4890646415874586800,2683566295508925951,1883594879779049739,17370932685107658651,17677718450844284221,9601100698114549053,16109688552989908790,16112511535489612291,16072924467817355603,4467363983472325443,6043568145324761541,6043801279360392985,8049671108670406143,9157574993730854710,6043591272504221455,279102209431846385,6043568575658081788,16093118438311923993,3310909751243437667,17436832562096974,3737919787062133727,9746879245688184329,7196626120933135327,7196503740996583556,14284849999461629433,15149545113645191936,1779167170134013168,16133650819965644800,17326438440118519314,16084392705712396093,17569350287573464179,18312725706245713197,8349411018004171533,16590689778856836598,4466009384643588096,779368248959557559,969363536149208862,17330942044041802719,16084674180957542461,6786347269735056515,18154818647769608927,16078481725295890493,7346923363664527139,16102688588906618699,2959746122250371,18267690564671210463,6142334539053131837,5428594522216193867,17407502215504954335,20615789667100989,15029518023598937055,8349394398585896447,17767790174250401805,16120421502731385149,10655403734834612371,2754542841356090,17380480789539181279,17323445600974213607,16088896357416277821,17358911392895209363,11808319320470087997,11808203193548684784,2584909222184673171,16118931945448226291,17386777417590111873,406413609931896125,18411805537998566367,16103251557589412413,4465780686006909458,128180074]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4 : List (List Nat) := [[w8,w0,w4,w1,w2,w13],[w5,w8,w0,w4,w1,w2],[w24,w8,w0,w4,w1,w2],[w20,w15,w0,w4,w3,w1,w2],[w20,w15,w4,w3,w1,w2],[w20,w0,w4,w3,w1,w2],[w107,w15,w0,w3,w1,w2],[w15,w0,w4,w157,w3,w1,w2],[w0,w4,w157,w3,w1,w2],[w18,w15,w0,w4,w3,w1,w2],[w18,w15,w0,w3,w1,w2],[w15,w0,w4,w3,w222,w1,w2],[w0,w4,w3,w222,w1,w2],[w110,w15,w0,w4,w3,w1,w2],[w150,w15,w0,w4,w3,w1,w2],[w150,w0,w4,w3,w1,w2],[w15,w0,w4,w3,w1,w2,w48],[w0,w4,w3,w1,w2,w48],[w58,w15,w0,w4,w3,w1,w2],[w58,w0,w4,w3,w1,w2],[w78,w15,w0,w4,w3,w1,w2],[w78,w0,w4,w3,w1,w2],[w15,w4,w3,w1,w60,w2],[w15,w21,w0,w4,w3,w1,w2],[w14,w15,w0,w4,w3,w1,w2],[w15,w0,w23,w3,w1,w2],[w15,w0,w4,w3,w1,w34,w2],[w7,w15,w0,w4,w3,w1,w2],[w7,w15,w0,w3,w1,w2],[w15,w0,w4,w3,w1,w2,w50],[w40,w15,w0,w4,w3,w1,w2],[w15,w0,w4,w3,w1,w41,w2],[w51,w15,w0,w4,w3,w1,w2],[w15,w0,w4,w3,w1,w2,w6],[w15,w0,w4,w1,w2,w6],[w22,w15,w0,w4,w1,w2],[w35,w15,w0,w4,w3,w1,w2],[w15,w0,w4,w3,w12,w1,w2],[w15,w0,w4,w3,w1,w2,w13],[w15,w0,w4,w3,w2,w13],[w5,w15,w0,w4,w3,w1,w2],[w5,w15,w0,w4,w3,w2],[w24,w15,w0,w4,w3,w1,w2],[w0,w23,w3,w1,w60,w2],[w7,w0,w4,w3,w1,w60,w2],[w7,w0,w3,w1,w60,w2],[w132,w0,w4,w3,w1,w2],[w132,w0,w3,w1,w2],[w0,w4,w3,w1,w60,w2,w50],[w40,w0,w4,w3,w1,w60,w2],[w155,w0,w4,w3,w1,w2],[w155,w0,w4,w1,w2],[w0,w4,w3,w1,w60,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_4 : LevelN true s10_T 6 s10_d_6_4 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1150 [16105221860699867915,4124509867740100883,16110569934615999225,17371859245804156499,16138435956807018045,17346245016195821715,18276697772515141437,16112258754981915197,4465902729666887587,4148934825817071371,4463367514402145247,4463149960177901355,7419297614504648539,16103600687346066399,4464232574020877810,17334881734733586259,16070600452791575613,4463194635396577123,11808219686214295304,8880525292661784054,4465771195996519923,17374680515616830379,18353259039194925885,16068856930691702738,7419579091456487603,16118732663876946699,3602373786747141139,17623675809366643167,16099029396985182781,9363196840838559667,16281425182053057009,4340892538930021457,14114070902326903825,3703458791558500677,1449621722761216278,13506084965516788753,14114171547283013342,16135249356775288506,16116272189438739139,305673968344234947,14114143534988410360,3364421880608848094,4463547880164998869,6131143343153553940,1958289523058012785,6718795931207324639,16099592365645967032,2159990453401679827,17417705902453739412,17632913861333986621,16135621200329035069,17632230120228782035,2179166847639686717,13034507204960642015,16420101578405264882,7162345583265313461,13178622341838754483,7015538790630309362,16109576222561744662,4311034647023581667,6691854252683275612,18320076846134125535,16084435792238468983,12065974492768711155,11764491856370766303,4466378818524017631,18354225934076469213,5728365381901311805,17380199485824311056,16118169735129941053,16086291568387169267,21944049812304863,7863370646953076005,351069999555871967,1658696167496835941,9245317529775821844,18362266174025696479,6318487579349962557,351228329219810594,16127952136981921278,5617470735861544593,1503957419205910273,5620127386754371059,17869507040700750929,1473044272434356301,8255465295695662577,8171345710545073749,3312276440727230276,16116998641469873971,15081983113816419348,4466941770081820535,4622064442176114958,8147364330461928980,17572856605485822943,16083002937212985209,18074111745868037859,5618561452357222733,17572874174018674514,6824156459558850042,194411637724077749,16978593546673977992,10208602619589681131,5616251210522117087,16110024548231208818,1519163488629578276,12388609505466110943,5619125504253539621,16999836515730448322,5407841148972429380,1504166257743880011,5441542407676055025,16132542564835216196,12606665132002377508,2543955529260245546,3809837811893482719,10621122929477153365,17296943078501048299,3809872895336801170,6636393660492411703,17853358866377094367,2179164786510588989,351126511561537727,16083395841710181875,5617036096917601332,16128320399649005330,5618561454888058420,4962916546703056644,4921857444912844273,14251179663040005343,13205925260129750517,1958570996202524848,351121607895879311,7011527465857207796,835859595196976631,17889669782886209803,12992308387041743949,956135055124022495,12472557517853816639,5619616982360935921,14629184663220870388,10542350675083862495,6115647835909072095,4464144614617379907,17605942548226592574,3665834567768429901,5617770902240640502,6115752289304371061,351024660646022640,5617964418980509368,3809942265498165217,9605601126098685424,1271508193341166815,4463154321084339423,17641689413307821916,4465250989604032061,13339088492501983103,17592431940923241183,16088069505898472013,5620005112061490500,6693842177649598405,4821249971146694735,1104753310160144452,7268535255477978116,5618878416405414065,14147580991490704438,7268640808526751104,7268607811826109943,4919255364129840969,16087051658966287435,5617189452600179556,17604400381218911446,1247801942636169037,9503002592780050998,2832186383030977154,2617297829673128219,17945512576481919576,17687007465299720013,5221043366025717581,18035356161423568933,16124942688609548109,17304491465184025972,2693458277067913037,9503003765591380306,1410633026696821043,17958442405199221014,17923791227878316109,13136426601212544589,9574643247068171768,3906676896104243011,5617823679985350966,78200]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5 : List (List Nat) := [[w0,w4,w1,w60,w2,w6],[w22,w0,w4,w1,w60,w2],[w35,w0,w4,w3,w1,w60,w2],[w0,w4,w3,w12,w1,w60,w2],[w5,w0,w4,w3,w1,w60,w2],[w0,w4,w3,w1,w100,w2],[w0,w4,w3,w1,w100],[w53,w0,w4,w3,w1,w2],[w53,w0,w4,w3,w1],[w15,w0,w4,w3,w1,w2],[w20,w0,w4,w28,w3,w1,w2],[w20,w0,w28,w3,w1,w2],[w0,w4,w28,w3,w1,w2],[w0,w28,w3,w1,w2],[w20,w0,w159,w3,w1,w2],[w0,w4,w3,w474,w1,w2],[w251,w0,w4,w3,w1,w2],[w20,w0,w4,w3,w1,w2,w56],[w0,w4,w3,w1,w2,w56],[w147,w0,w4,w3,w1,w2],[w20,w0,w4,w3,w1,w74,w2],[w0,w4,w3,w1,w74,w2],[w20,w31,w4,w3,w1,w2],[w20,w21,w0,w4,w3,w1,w2],[w14,w20,w0,w4,w3,w1,w2],[w20,w0,w23,w3,w1,w2],[w20,w7,w0,w4,w3,w1,w2],[w20,w7,w0,w3,w1,w2],[w20,w0,w4,w3,w1,w2,w50],[w20,w40,w0,w4,w3,w1,w2],[w20,w0,w4,w3,w1,w2,w6],[w20,w0,w4,w1,w2,w6],[w22,w20,w0,w4,w1,w2],[w20,w35,w0,w4,w3,w1,w2],[w20,w0,w4,w3,w12,w1,w2],[w20,w0,w4,w3,w2,w13],[w5,w20,w0,w4,w3,w1,w2],[w5,w20,w0,w4,w3,w2],[w0,w4,w65,w3,w1,w2],[w0,w65,w3,w1,w2],[w0,w4,w3,w66,w1,w2],[w0,w4,w66,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_5 : LevelN true s10_T 6 s10_d_6_5 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1050 [5617083510228454971,16069881663045558038,13241672826742878836,16101417073116728819,9574573977753598596,12963697278637259644,9574440136889130803,670466344714903199,49735210381185977,11028004104950188297,5616715373351620087,16070133056151992121,2760132166400829044,16130652056506027514,16102502680471925636,17779477815441094804,10974696718494041933,11392863370702879599,3925070853244866042,6363013661837577719,5148059536600878583,359747737626113131,4915201773419040248,5294166038285870303,18008010336537374900,2167543472951130445,11880274130737517093,11391649010462023473,13208485992403854559,9574486016912805368,10727338252299685371,10727372641659342323,4201280817344930123,11880313632890085272,16088187513423416822,11011879397693986964,5618351445231685112,17088168476514994455,17315767796360436402,17808605027279706029,2595566454767907917,812068784408839436,11880294214984286644,4950649994477510905,5617127461318050891,17416867867598654650,4759215955066930237,8435618351434965186,16076683323149798898,3296833801305325220,16090098327062891186,4738876543541836962,12877162748232725684,16091997333169578420,1948726147081511860,13033165994316903647,13033216887826894327,5671242170497715706,5617189419930234636,4463274565422589147,13033210660874896612,15644927585742176446,804777800927064843,3509278351660630835,4759264609167298036,4928700631049520725,5711653994684611188,13033287914099066740,4591122139223913549,14186063114959546864,5616460527544585715,8957081669366767452,18069813467333313759,4713887016708127821,3225948580358643524,17781301238117393748,16088007124650450896,4466051640092310980,18180451972901979244,16109923019625117425,15339103166124880467,16101321198479400864,5618026465173398228,5148766022707672909,4919304375208112414,5618037878198490335,823400031142672923,3836489234642718196,813692428535518431,3120424809512182751,17383627715143589708,748968682003410253,910954514516018219,5207363201481347551,17585357312502795020,15339050071276178765,4661351293476228605,17425798353246962752,4995581651108106113,15339050044206564532,2468224242934760751,17585200082303901461,16096768891289550413,5642433313857468356,4962769143387709195,13033375875085950727,8337200912403518710,17997755804575515871,17641971380173921357,436277301294100045,15339043981715437471,13640833878356545013,18078820675178386655,855206727813938765,18367050500456625675,13886783338801004109,50023058342873861,1124616479428278672,17514303177119862975,14186066924172222285,5616820925103333243,17602764306900115263,17633556152405675853,3335677347822957572,817999257722425671,12559963508990956511,13496715877072727819,16126631558632129643,17723035919953297364,5617611473901678413,13033411059474816773,4032770398996117500,5618051281235386847,16492004049467793293,4561566932114755068,9404222470540579297,9399669407134941826,14849794386375429618,2893750949606074408,5618697167369620985,5619635676282937263,423337600451141599,3711354649535602160,4112103522641793625,16229063439039412537,6771323910325932388,6770324072372231984,4143414978799335520,4180993677404879161,18232224683782768095,57437]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6 : List (List Nat) := [[w0,w4,w3,w1,w2,w117],[w0,w304,w4,w3,w1,w2],[w31,w0,w23,w3,w1,w2],[w31,w0,w4,w3,w1,w34,w2],[w7,w31,w0,w4,w3,w1,w2],[w7,w31,w0,w3,w1,w2],[w31,w0,w4,w3,w1,w2,w50],[w40,w31,w0,w4,w3,w1,w2],[w31,w0,w4,w3,w1,w41,w2],[w51,w31,w0,w4,w3,w1,w2],[w31,w0,w4,w3,w1,w2,w6],[w31,w0,w4,w1,w2,w6],[w22,w31,w0,w4,w1,w2],[w35,w31,w0,w4,w3,w1,w2],[w31,w0,w4,w3,w12,w1,w2],[w31,w0,w4,w3,w1,w2,w13],[w5,w31,w0,w4,w3,w1,w2],[w24,w31,w0,w4,w3,w1,w2],[w14,w21,w0,w4,w3,w1,w2],[w14,w21,w4,w3,w1,w2],[w14,w0,w4,w3,w1,w2],[w0,w4,w479,w3,w1,w2],[w21,w0,w4,w3,w27,w1,w2],[w21,w0,w4,w27,w1,w2],[w0,w4,w3,w27,w1,w2],[w0,w4,w27,w1,w2],[w161,w21,w0,w4,w1,w2],[w21,w0,w4,w3,w1,w75,w2],[w0,w4,w3,w1,w75,w2],[w57,w21,w0,w4,w3,w1,w2],[w57,w0,w4,w3,w1,w2],[w21,w4,w3,w1,w2,w33],[w21,w0,w23,w3,w1,w2],[w21,w0,w4,w3,w1,w34,w2],[w7,w21,w0,w4,w3,w1,w2],[w7,w21,w0,w3,w1,w2],[w21,w0,w4,w3,w1,w41,w2],[w51,w21,w0,w4,w3,w1,w2],[w21,w0,w4,w3,w1,w2,w6],[w21,w0,w4,w1,w2,w6],[w22,w21,w0,w4,w1,w2],[w21,w0,w4,w3,w12,w1],[w21,w0,w4,w3,w1,w2,w13],[w5,w21,w0,w4,w3,w1,w2],[w5,w21,w0,w4,w3,w1],[w0,w23,w3,w1,w2,w33],[w0,w4,w3,w1,w34,w2,w33],[w7,w0,w4,w3,w1,w2,w33],[w7,w0,w3,w1,w2,w33],[w0,w4,w3,w1,w2,w33,w50],[w40,w0,w4,w3,w1,w2,w33],[w68,w0,w4,w3,w1,w2],[w68,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_6 : LevelN true s10_T 6 s10_d_6_6 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1130 [5931264760801524193,6769862510944280050,17538166898171436849,15339346050148159837,1576039302110503242,11606607329939056439,6073409622012073439,423104720186948488,12173333116466759811,9820178739141407208,18164670329993950392,5470470595639693661,16091966068422169169,6536045036107728133,170561462452833099,423092477905355912,5436493413510067382,1030059180321412575,16078516909969982644,6770359255642796837,16114197255755354722,1338235331138156325,16071101726993294815,16105195383711533300,717443479369030437,3702151643008458595,10507564218157306646,17644961837838515003,17830962533692060603,423113736962380125,4319618338740190009,16069791196697124654,2729094916288524597,11054528619943779827,690095182018000351,8487315633364398521,16099255062682015199,5617028002356335653,12708589629221515487,8436895157135995355,8313077658068147697,6772498998094945785,2729116837744675776,1932875329604804485,6770792629070421489,16096249829996329936,5616892393805445397,16112531326060846869,15086479025694023941,2286761943146684188,16254966587753204218,8579888757937135441,314679643541994001,15246641212138071319,1674809117702925666,18096692493522258961,1968735124696464751,11975742603618046943,8510737987633746498,17825747789661615583,2160170244234499165,8591656693433294730,13278264780566945703,3899022383244778994,6769669256535814838,17517937337430717332,12996809520373277789,14716415640898127327,3719080892270551519,7876219269789195309,12912585131347392315,17491776305641681586,16101136613737694557,7045379360691270229,6187758275049938803,13939449476435762678,12752918136177901041,18048040670333726833,17840268829225761309,4464317054494680413,17400877479393353519,16072161925204598564,4737573452042337107,5041038664312681537,16084102520174290213,4904776542061637989,6770675914497933675,12615054738088490885,1635958361078178391,14212795493510413999,17538670053136720863,16097657226639918685,2195898304026244965,1974229934618384145,11554729542517069681,17602882792507957035,16117369177765328477,12288820167055031653,16138189645919182330,6769516373068746565,6770906257242316551,16091965591033606695,18038708704422854741,7448375815792904029,18389850576677369151,17962008379722306653,42043098022221149,17680556771928962015,8529244186705550836,5468845488790784843,8493590930869937631,13212992265944260088,8518752034700948959,8180190184578699059,7149010804257490399,16100502818030318025,9646560285839815013,17831786150751657459,8680089782960767789,7520438652887205343,18119983106924732188,8617178252650246576,17840831779179140858,16119612285310695517,18047127758392751189,8211537597703326493,16079248662900636183,8493657359358408021,18052080031282618283,6768987066022454621,16102471337632980951,5034873826683255685,14149738583250198000,8815197763361265119,1454084814978020468,17930201492337222623,16088931485450499677,9562523695198174325,6772716609746786392,9646572621432650984,2687387582220295679,17375189272274492912,5933573176885918045,7592493603794312962,10799433068903259979,12204179643164468408,6769443208433700427,16070163206744956857,18416872444598205845,6770118885172513373,16069588798230121236,6109496136909804453,5842693043280043506,16236186401130034705,6769616686938227331,17474672788845435770,9404231108103014749,11143558704004045793,15735007320657864159,17345015806299121119,11641232221]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_7 : List (List Nat) := [[w0,w4,w3,w1,w41,w2,w33],[w51,w0,w4,w3,w1,w2,w33],[w0,w4,w3,w1,w2,w33,w6],[w0,w4,w1,w2,w33,w6],[w22,w0,w4,w1,w2,w33],[w35,w0,w4,w3,w1,w2,w33],[w67,w0,w4,w3,w1,w2],[w67,w0,w4,w1,w2],[w0,w4,w3,w12,w1,w2,w33],[w0,w4,w3,w1,w2,w33,w13],[w5,w0,w4,w3,w1,w2,w33],[w24,w0,w4,w3,w1,w2,w33],[w0,w4,w3,w118,w1,w2],[w305,w0,w4,w3,w1,w2],[w21,w0,w4,w3,w1,w2],[w14,w0,w4,w224,w3,w1,w2],[w0,w4,w224,w3,w1,w2],[w109,w14,w0,w4,w3,w1,w2],[w108,w14,w0,w4,w1,w2],[w14,w0,w4,w3,w163,w1,w2],[w0,w4,w3,w163,w1,w2],[w19,w14,w0,w4,w3,w1,w2],[w19,w14,w0,w4,w1,w2],[w58,w14,w0,w4,w3,w1,w2],[w14,w0,w4,w3,w1,w79,w2],[w0,w4,w3,w1,w79,w2],[w147,w14,w0,w4,w3,w1,w2],[w14,w0,w4,w3,w49,w1,w2],[w0,w4,w3,w49,w1,w2],[w14,w61,w4,w3,w1,w2],[w14,w0,w23,w3,w1,w2],[w14,w0,w4,w3,w1,w34,w2],[w14,w7,w0,w4,w3,w1,w2],[w14,w7,w0,w3,w1,w2],[w14,w0,w4,w3,w1,w2,w50],[w14,w40,w0,w4,w3,w1,w2],[w14,w0,w4,w3,w1,w41,w2],[w14,w51,w0,w4,w3,w1,w2],[w14,w0,w4,w3,w1,w2,w6],[w14,w0,w4,w1,w2,w6],[w14,w22,w0,w4,w1,w2],[w14,w35,w0,w4,w3,w1,w2],[w14,w0,w4,w3,w12,w1,w2],[w14,w0,w4,w3,w12,w1],[w14,w0,w4,w3,w1,w2,w13],[w14,w5,w0,w4,w3,w1,w2],[w14,w5,w0,w4,w3,w1],[w14,w24,w0,w4,w3,w1,w2],[w0,w4,w156,w3,w1,w2],[w0,w156,w3,w1,w2],[w0,w4,w3,w133,w1,w2],[w0,w4,w133,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_7 : LevelN true s10_T 6 s10_d_6_7 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1081 [16084212847453363704,7736609896374801589,6769871925511500051,1600526759707476347,16085581832959966051,9646494054046628021,6511627430484598270,16085585037964805040,6772206436939070629,2620529515775605707,10821362325248514363,10850925883174543134,8609045861825902998,17949950674285748092,16072324523027847773,17364538345307869637,1248101145649801821,13345155124890604355,7005693613297982962,16110382553811345681,17896733989590086674,16815866607720043999,14258231897107357176,6655744955014471154,13105359217281883642,15490067005676846522,6772498590072358367,17347784261660178443,2235156827322924125,14114019195089711380,6769391686092742134,16126367671580064699,16109030479866232261,17489130609839153093,17698607525207411805,6769708344268889437,3906338717561118601,5617977873701582303,2073309134877666800,3915108282405111070,4891318678545764707,1719352460501016052,7382269700315959845,16114290551729026119,17416867550900747877,5486727768420601181,13957255674098464037,7880722252036358692,6770336659821911542,12492415638371113869,10880621751995943976,18148765413874334509,129819198053170990,16071952809312918299,3881868811562491861,17430583798451272093,10877951991848316509,6212428987020468011,12911032118417732178,6770618207827811839,18129493047663517550,12564473301124050867,18159604199921018335,3148647251520245821,16564006046817113567,1107322446172544509,3881990691577871163,17507144452285903806,17608896374720380765,16135656372353068893,17347026697662103013,18304000285701303901,6773336830252978013,16139478120288083887,4982352443119547825,17716963773938930911,5617641586156655692,16136219293354706443,1675346617005293557,2336788793499926804,17653650877745258316,17586378423291293805,16086978759527223373,16095985953683780870,4463985182996560224,17943712079254853430,17800160168376638797,7922791647713001581,17540402205344325536,16136518402672939117,16087165379235672086,16074216642609803542,7931390757143706213,5497868920366227367,16080998975006575061,17622407152647736355,17800160045044125533,18002320233800958061,5034758630831441469,7923827219055603185,17449503381784490113,16118785424362545517,16132296229880986646,17429561610256854806,2800993944086512237,7340853502458097138,6770288885787155966,5616255083275804479,7202580410849510417,17737109727570306783,4464266657456222829,4714693442066046806,18025340378600187615,16128074145318548077,11898879874204773926,13773941784095761793,3675902654373905263,3953917953019295455,807886718639500787,6770653404817393375,1006789670597538190,5620481198666936333,3922551385048408028,4285912869120063855,6770377949152409403,17732606200957726654,18123450234013975149,8602684225771759118,17343559067225928112,18218713123040854381,18001527484884704605,7924407761196652473,12845918937752723347,3954003061728558589,7924425352677294011,16099909015716198339,7922733204395390197,17541367666264432595,8173453977214473261,17313772054087608031,4845293431177593709,1183867541447077364,6769269639792979441,16092274027565002052,16100190483102167046,7924143879294414917,5616310265109208995,6769560070065832377,11736204011146436414,7923041163838438904,16088104651052212064,4818648158615043126,12487907979996577270,17376822165402818271,827639777684603501,5106884427967312863,1521673819710226358,2893325438546357781,1277374500511965990,5106943999682367765,16110082270154401831,18106405068157720902,5106932256723289197,4041442171557277182,10452950251628471699,1397931468421034899,16107462196667160142,16083882556770873686,7594040474416608342,2081847778926451]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_8 : List (List Nat) := [[w0,w4,w3,w1,w101,w2],[w0,w4,w3,w101,w2],[w52,w0,w4,w3,w1,w2],[w52,w0,w4,w3,w2],[w61,w0,w23,w3,w1,w2],[w61,w0,w4,w3,w1,w34,w2],[w7,w61,w0,w4,w3,w1,w2],[w7,w61,w0,w3,w1,w2],[w61,w0,w4,w3,w1,w41,w2],[w51,w61,w0,w4,w3,w1,w2],[w61,w0,w4,w3,w1,w2,w6],[w61,w0,w4,w1,w2,w6],[w22,w61,w0,w4,w1,w2],[w61,w0,w4,w3,w1,w2,w13],[w5,w61,w0,w4,w3,w1,w2],[w36,w0,w3,w1,w2],[w7,w0,w3,w1,w2],[w0,w23,w1,w2,w6],[w0,w23,w3,w12,w1,w2],[w0,w23,w3,w1,w2,w13],[w5,w0,w23,w3,w1,w2],[w24,w0,w23,w3,w1,w2],[w80,w0,w4,w3,w1,w34,w2],[w80,w0,w4,w3,w1,w2],[w697,w0,w4,w3,w1,w34,w2],[w7,w0,w3,w1,w34,w2],[w0,w4,w1,w34,w2,w6],[w0,w4,w3,w12,w1,w34,w2],[w0,w4,w3,w34,w2,w13],[w5,w0,w4,w3,w1,w34,w2],[w5,w0,w4,w3,w34,w2],[w0,w4,w3,w1,w111,w34,w2],[w0,w4,w3,w1,w111,w2],[w0,w4,w3,w1,w2,w360],[w91,w0,w4,w3,w1,w34,w2],[w91,w0,w4,w3,w1,w2],[w480,w0,w4,w3,w1,w2],[w7,w0,w71,w4,w3,w1,w2],[w7,w11,w0,w4,w3,w1,w2],[w11,w0,w4,w3,w1,w2],[w131,w0,w4,w3,w1,w2],[w7,w0,w4,w3,w1,w2,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_8 : LevelN true s10_T 6 s10_d_6_8 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1089 [6259797278214883809,16087511341150429000,6259781612813458006,13003235100168622267,9908254391678263622,6259974267481183967,463297964456512127,16088953979967465183,17461922976036375638,1599733912101340781,17683066761613063281,17899239541670110829,11197883377747203693,9108213408464660191,17878753500733597407,16079941878398519149,10770041056783860598,1144329185770499575,16102491247215697792,9765895235194189430,13260102025290418264,7923107180316028402,12134507146756719733,13297057019936502248,16086899023162288260,16074679089215182694,17308861642478529654,15523330158271366509,13278546065343569739,6259804490652221668,5425430499483282928,16111185614733667828,16081874772177500774,7921980041031709718,5057705581478338328,7922824462131226335,16074203682100445512,16072048590991619718,7923577084841950310,12034664465991917318,13073377353860400863,8565800784073156319,13432089206333601655,17829181632137115507,9646562618586822522,15307156476942298772,17830426982869303415,10914921715555362413,7923969667335905191,7412714659265891300,9718628937166773759,17613006971581525498,16124414951553425259,9830780222702942548,9718499194785629525,9718692733305981628,9673153521427865485,10511272629180841456,7340804024567193484,4470516282501291917,7921997629067593439,13452878181293285145,2690089396905369380,16077294964817893087,6770234357498971666,16086300078441974758,18333952420872193942,7922359834779822445,5616381121434349816,7925919589913190333,12879616397250787937,7921847785706634738,751537736303239289,4210296286801405663,7924646514291321643,12024481907992170249,7924859103554625413,12288473981545458289,1092978358253232816,11836704101471018924,11978995229406513994,14664925068661433567,9974897906285857547,16475340633019557599,11127823483292042929,4947770107105818293,16120140041691783019,7926165881091914276,13361611195372432257,3057365421068610411,12280740609438407515,14586581623226425252,808798531354886212,11865486477713236959,15739502500880467018,6535543767206062882,16139333122617598774,18234496964499306774,15739516323075710861,13177281193849173727,5413659561522230562,18330740111857905138,6588187775548447341,17472680085711439184,4254615161530387309,946846205335551311,7923440188418088704,16121600214680141945,7925973466794032310,7922331880809953275,7923886104506720044,9902835067554575196,13165915855252866783,1976516615894402556,13505719500752768180,18034300036179063819,6110098242498685805,8349492500023757477,16075420729674001904,13517236984098503446,8481895165871222261,13177260684955315703,17573291633526729567,8186539106410684352,2473135588328085215,13903570182923580258,6299224536978845175,2827681891273033588,14330210077634184927,7720355198511377916,4811779041830327986,2728176356555153186,17776313927012136530,2836691019307372045,6566964511066887903,4925631001280104159,8054370324687221010,12043793506395152178,1329818787678908850,16070288595753050636,5919220220834185686,17676841983453421346,874497532589378381,17570476690127598437,10316831010704585069,16112603199914488004,6772874938698037363,14533337758499790649,17349157549266136560,7885228825809538413,1234704751301943195,2747949410504072993,12044510405188218355,16655052160383185330,15483134885350830626,23740]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_9 : List (List Nat) := [[w0,w4,w3,w1,w2,w47],[w104,w0,w4,w3,w1,w2],[w7,w0,w4,w45,w3,w1,w2],[w0,w4,w45,w3,w1,w2],[w7,w0,w3,w1,w2,w50],[w7,w40,w0,w3,w1,w2],[w7,w0,w4,w1,w2,w6],[w7,w0,w4,w3,w12,w1,w2],[w7,w0,w4,w3,w1,w2,w13],[w7,w0,w4,w3,w2,w13],[w5,w7,w0,w4,w3,w1,w2],[w5,w7,w0,w4,w3,w2],[w24,w7,w0,w4,w3,w1,w2],[w18,w7,w0,w3,w1,w2],[w7,w0,w71,w3,w1,w2],[w175,w7,w0,w3,w1,w2],[w7,w11,w0,w3,w1,w2],[w11,w0,w3,w1,w2],[w7,w0,w3,w153,w1,w2],[w128,w7,w0,w3,w1,w2],[w131,w7,w0,w3,w1,w2],[w7,w0,w3,w1,w2,w47],[w104,w7,w0,w3,w1,w2],[w7,w0,w45,w3,w1,w2],[w7,w0,w3,w1,w41,w2],[w51,w7,w0,w3,w1,w2],[w7,w0,w3,w1,w2,w6],[w7,w0,w1,w2,w6],[w22,w7,w0,w1,w2],[w35,w7,w0,w3,w1,w2],[w7,w0,w3,w12,w1,w2],[w7,w0,w3,w1,w2,w13],[w7,w0,w3,w2,w13],[w5,w7,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_9 : LevelN true s10_T 6 s10_d_6_9 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1147 [18047014082969657291,7925405094755032429,5965966408341965657,1039765020084104690,16636049006113549071,2587000300651172946,17416101229324804962,13035351528765634365,16636053629091065009,10236112880281176837,14356908466321678103,12304663720489776933,16636076444575241951,16654968329870927672,2690011131377774065,8349409580991522594,857618292858056189,16636260112505691950,2460463215652822830,5766251151690090207,7922477304684928805,4765336306327756815,17789006794583111391,17320683631523333460,4268158968978698093,16100369060536440543,3715309126544126182,17308451025296422623,13177251095440764781,429776056671469573,16099802380153648863,17296039182094759647,8207492915585355901,16099788265262556453,3494215321324927595,14675673471786023759,17815671746202236351,14874822980285435659,16088341983490662347,9076647776127677447,17502922545725526576,7923721490953641581,6248556838859038719,16093250463382666741,7924319800929334023,8567781414525168491,16094575791962120043,13164345926197571715,16099205856837875381,12756409662756468726,12713800239863870901,2315325512868831916,17474105036208209023,3210859766615281789,17483112235732677147,13870512374103650429,2644422762940587803,12837666613802491723,5617822583189532900,12683460529630170034,4972000239196959924,5413746716972670804,17660829936135641055,17415987874416976253,16089125001816600957,2961080643311576448,13409431929196006178,2644945691896544753,9077485201810584639,9074965221861744593,2873035419395022833,5830523189953757730,7923001484916946244,7124540876258795314,9817267413781593587,17768354132617077983,16101070113987318381,12378412129705654311,908516003982860187,16123588109511226549,17996146478526889255,1958490118466274349,13439831089551606751,2374726123658231289,16090085339055906635,13021919588436014997,17992223419839774201,4863317720761836413,17813952469495265247,16114862400999490429,3315213175459265335,12804774836596891419,15239600734789578228,4025966622388664287,9075113747306901951,16150831712399654948,16079337068308193057,17322108545612779031,596690698013461293,17632123212248205279,15311671693746025597,16077853067510225696,17467613517215298550,3406937015182946685,17415516377422098866,16114017946541430141,16082151818217173031,3311086768105583447,16090030501120958356,457079445479797542,9619116335909779423,18111190328369829855,13107437921311769981,12742229200311559260,17509553342825570337,2460850038896744813,6332017361666594783,9076450753479831999,6331877929855213488,16080848247106797043,5433414822423110487,9502494256060786655,7484761020278759182,16091367412276166132,2690733511168444007,11997019206911950322,18187751595049379807,9074757088681383549,1323482537966952564,17583178865366165471,9074885049886766717,3310239202448110615,8637622627689237448,9077338249432527027,13164829980921159443,394028684587195888,159842009534160651,16077851238762166239,17826055498254724919,11736182199256382253,394028749678380214,9077418323762208558,8637841954223677351,8637709986596093437,1720332159654232132,3710392319139216883,9076257239416565760,9790553452058238965,15154036086061694449,17520656135663412447,16105556144748988253,9076310017098776438,9790810462886551400,13294057136546414072,18340874128409266143,16076018817169356925,9076046134056448663,7922922913164681305,16076515304226626425,9075228239307077415,856332612738685797,10799516861241614091,8754417712745311740,10943634385854258955,17439202176623648954,9078297934168824109,9075729475780341911,16139069230501721305,9076792843665535143,10916145552377774163,12096451436756852480,16099513968809901556,16106418157826418231,4467434352198679143,12060064446800677695,11132327253814945503,8637635425949362143,12141134532428922355,18205765392263518175,12096462215584917869,4026097249251130877,13521740460143365303,6770123159624039920,12988580011860025170,16087051658088447472,4907654691780775335,18027857072781618676,16105573734821089661,13350884899468392503,467804092116598256,17561750649844426719,13127425852994964349,8493519625285907167,1760339173756722683,16072057883915040735,17913031284590771063,17345577729319975549,5616645288591604077,13249317115053951761,10871630667746606584,13166616419499897928,15289152733545070070,18258963994552472543,16124960302602124621,8637722698056055846,16752824948904918518,5523628979027285983,11204379846881884127]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_10 : List (List Nat) := [[w5,w7,w0,w3,w2],[w24,w7,w0,w3,w1,w2],[w215,w0,w4,w3,w1,w2],[w40,w0,w3,w1,w2,w50],[w0,w4,w1,w2,w50,w6],[w0,w4,w3,w1,w2,w50,w13],[w5,w0,w4,w3,w1,w2,w50],[w0,w4,w3,w148,w1,w2],[w249,w0,w4,w3,w1,w2],[w40,w0,w486,w4,w3,w1,w2],[w40,w82,w0,w4,w3,w1,w2],[w82,w0,w4,w3,w1,w2],[w40,w0,w4,w76,w1,w2],[w0,w4,w76,w1,w2],[w40,w0,w4,w3,w1,w124,w2],[w0,w4,w3,w1,w124,w2],[w40,w0,w97,w4,w3,w1,w2],[w0,w97,w4,w3,w1,w2],[w40,w0,w4,w1,w2,w6],[w40,w0,w4,w3,w1,w2,w13],[w5,w40,w0,w4,w3,w1,w2],[w83,w0,w4,w3,w1,w41,w2],[w83,w0,w4,w3,w1,w2],[w487,w0,w4,w3,w1,w41,w2],[w77,w0,w3,w1,w41,w2],[w77,w0,w3,w1,w2],[w51,w0,w4,w1,w41,w2],[w0,w4,w1,w41,w2,w6],[w0,w4,w3,w12,w1,w41,w2],[w5,w0,w4,w3,w1,w41,w2],[w0,w4,w3,w1,w121,w41,w2],[w0,w4,w3,w1,w121,w2],[w0,w4,w3,w1,w2,w130],[w93,w0,w4,w3,w1,w41,w2],[w93,w0,w4,w3,w1,w2],[w475,w0,w4,w3,w1,w2],[w218,w0,w4,w3,w1,w2],[w359,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w2,w152],[w103,w0,w4,w3,w1,w2],[w0,w4,w3,w255,w1,w2],[w51,w0,w4,w1,w2,w6],[w51,w0,w4,w3,w12,w1,w2],[w5,w51,w0,w4,w3,w1,w2],[w10,w0,w4,w3,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_10 : LevelN true s10_T 6 s10_d_6_10 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1119 [16093250066612357087,9078333120423260759,16139632184032485339,17417635324329570503,1720307016750587878,11780846149924126198,16094638554181263195,9078227567206330967,16094693529932521312,4466078654663622210,11952424757273516857,2913263976895901168,9790798643236167515,9077734984479505919,7922332981298454362,17344491122378192010,16090920856494292093,17344676321379809430,16088054900375636285,7148992315672111543,16080688858399634506,6430569337360166112,14402267425186642602,4463118180979515429,67647633288014441,18018073024638658015,857617971023936637,14402415709747873536,2164628805019688873,5932545129047875590,14402474697199605026,10655447448603830953,16115935491945001383,7922441571152844581,14402409811967139822,5378517803817200235,3442684312439742225,16115943534165714260,9393933268051603696,14402313776309879332,16078447463454888605,4463108591200368071,2366605480635278009,10655290046614497749,1526014336784719724,3390632309671742545,16492119498234781597,16073186493149599601,9075489086536730055,16079539532398981852,17415982734091691223,15849820892180953405,13588449912680214960,3336601577354120689,17468887522896127455,12905942150945926663,16104166342458212401,2788327080383707351,16806854044342536997,2599731299854071007,16087511341043474242,2453245178499263686,9076661860768105799,17375817489725938525,16094562206916656509,6247588755919470483,5919475269862154021,17788974897894741684,9076643068573085171,8347386122446789597,4471467359887417200,16135691541264855391,9074760971349590323,9042647513510670589,6679496815654160139,17867714275905994226,3688789747082202749,10174527101624377229,7333363166673236565,16100762388389158710,18094892480203716071,4957106339692016476,16108633204049444399,14332669729904643687,17884134720598343157,2162575251234328189,641726882571481861,17554606867285738240,16080985057105522301,12838395844766862311,5058913531372445186,4277840778357792244,9075844344488015583,17185160989548478670,16069700341767080756,3918980512453882049,3706038013639256031,16210282379333852987,2269240679658413875,16100900004661753823,3960879998523618551,9077680278892699443,12926535660153562078,9078948845584875005,4013661225286779951,1723521850048372643,9077624546308716511,8538681919236547863,7401229983842005814,17861048233857069892,4806206200112209721,3696320457181647700,6589720060582179595,7922733337603139551,7472916939382132995,3708264276095917878,9646705101699424091,8637723195690151410,16095722080145635250,17257214412204783351,16083292371793343029,818562160567529480,6968513739180422211,1192881472682527542,3311002710034724619,639297889548235532,3828713930785632434,2157988621326450163,1113294546972957564,6769687453118504443,1202813553955233627,10227870820369500939,639335834894142288,12732626906494939319,6343565340117853280,15704809137117541666,8878762310021329787,10228083509538056698,838323016061284752,3995597174851106614,10228584259106595910,16096021143951106080,17293978647735252744,6304459185436212253,7364568192766380255,7183397494280905571,10229495403465368374,13971252490195384000,13667825]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_11 : List (List Nat) := [[w10,w0,w4,w3,w1,w2],[w70,w0,w4,w3,w1,w2,w6],[w35,w0,w4,w1,w2,w6],[w0,w4,w3,w12,w1,w2,w6],[w0,w4,w3,w12,w1,w6],[w0,w4,w3,w1,w2,w6,w13],[w5,w0,w4,w3,w1,w2,w6],[w5,w0,w4,w3,w1,w6],[w24,w0,w4,w3,w1,w2,w6],[w0,w4,w3,w46,w1,w2,w6],[w0,w4,w3,w46,w1,w2],[w44,w0,w4,w3,w1,w2,w6],[w44,w0,w4,w3,w1,w2],[w10,w0,w4,w1,w2,w6],[w10,w0,w4,w1,w2],[w0,w4,w1,w2,w6,w176],[w19,w0,w4,w1,w2,w6],[w70,w0,w4,w1,w2,w6],[w0,w4,w1,w2,w6,w127],[w149,w0,w4,w1,w2,w6],[w0,w4,w12,w1,w2,w6],[w0,w4,w12,w1,w6],[w0,w4,w1,w2,w6,w13],[w5,w0,w4,w1,w2,w6],[w5,w0,w4,w1,w6],[w24,w0,w4,w1,w2,w6],[w0,w4,w46,w1,w2,w6],[w0,w4,w1,w2,w6,w130],[w103,w0,w4,w1,w2,w6],[w44,w0,w4,w1,w2,w6],[w37,w0,w4,w1,w2],[w0,w4,w1,w2,w6],[w22,w0,w4,w12,w1,w2],[w22,w0,w4,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_11 : LevelN true s10_T 6 s10_d_6_11 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1141 [4415180639361443123,16096361912420365023,10022305706561259316,2084073681721614219,2043558853897745211,17849418792765568223,16107999877880647261,639260524972984439,18233068402787611082,6931477372438778253,4121132291947873843,1792206015959003963,18032137061134819125,1792284732466385037,10227876906920011367,8277575558233853825,3310454550832098802,8637834806312368762,18282201843227293546,10229780356641005437,826374539981847425,12794149724579567839,17740635728039339956,10229672426723858301,7384726421754142593,10229499881018235103,15122906569446448001,17849949912065505202,16078288231935746893,17358482329835124898,3422163689298446205,16100806237977370491,155619457928282152,3690196369237828406,13903509426725641179,3809917938936566239,18162776663373963031,9186767271286470525,10228760244431044022,18093456996433124178,13142407537680695693,1455527505408769469,4792549025162366449,4843132118944138837,814340076589049444,4842570316636603103,4402514119991306463,5616128433339293443,2945193962528890803,13823251446603671164,13627323959943699959,17921475497745593567,4464002081681527661,10036410293411593058,2945321780715006175,2561968989605694975,16076755846275741919,4098147212968457507,10229707611362790901,3665828451869843331,4271656222322355916,18073472653841375455,16128320421258977061,3881886886195871540,6771643485113232881,15667452129527062446,9790737001785964255,18363391795808565429,16128390804969337741,12875871461353324088,7529441003639616435,10228036352200421424,16083274070732889892,517337770875917640,3473031783379053875,10583238435466004703,18289644938361187839,3113029001970668093,9551557236186646495,5250972472386865375,16124168643665936315,16469087349665676616,10228720829538557755,17086092657844526081,4279384964391257311,16107262599696954291,16072767185437454424,266612160228829407,216190201948272351,6403894751450729971,5622560375458598389,7921887491923636447,16169614496164162447,17788940068889558001,9623611874445393404,18014580538563188959,16102538613970435357,16119383585222163125,12283998853279646259,18255586793826606967,8099969667870745997,1004918090010552543,16103198939627446122,16074558694159676008,10228296938261706884,5250955882777862130,12081592477378887160,16099799857111209695,6404016797249079263,5083984987091799544,17827744756507437279,16115724418937751181,2616012910985214824,17596654268779783391,7922884822731310733,9790807370580287242,7922067649663106555,10232012189264113692,16100783044135804679,16071952301862810232,7161964614808108120,322252818845093363,10229768560749934815,16083187919916424983,6772539587233182433,9718631029286494040,1904447820595957240,18268815606658479839,9076364892132079741,10228071537608023822,10230059454749531927,13226503077709446039,8709781185716058335,10227790062288342526,17404406396409667350,17689958340095897997,6574725422668282381,17979741165547898079,16083302039318150733,10228599305389600824,16094481392803766164,17707791857174311590,16134284139227512685,6403937549436694679,1769339097324228089,8541322264740567263,9839796121840252731,9862732995611787383,2160224299007926128,9077694708780162894,2589771509494937369,9862667350257820127,16071738343168013243,16085289935168277640,616420881298829975,10560375465560141238,17548521309027723487,3740395571939084173,7934765015242737887,11015593070664235231,9075511469242823472,10228566470623933241,9862628707018530601,9075610014208439102,16083395727765402463,17533232374176482200,2157984220417319053,17624801043373678462,5300159788810741389,10228716776793782195,10229813163911409753,3675106130943991689,17849610262553398775,3409943987935447181,13010323423649209844,17679125912701150943,16084480705112810893,10229514097520407944,7377090473712546776,17999073450807652832,4696684337083046285,11393528579156252895,16492173374234316272,6771590015961943550,3317425996278652907,10232064962457933791,13970212833236410122,4286369062310960898,11241422237500044215,16175080426589334835,6403951054467686261,16083289463962635772,12519893576339319080,616421246817400795,17830781027965869562,8617602320377615213,760528582862403451,17345063549606505995,16072085165674979248,834477509258903477,619208715092930745,13089957555743076363,789057047408]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_12 : List (List Nat) := [[w22,w5,w0,w4,w1,w2],[w22,w24,w0,w4,w1,w2],[w35,w0,w698,w4,w3,w1,w2],[w35,w81,w0,w4,w3,w1,w2],[w81,w0,w4,w3,w1,w2],[w35,w0,w4,w3,w1,w114,w2],[w0,w4,w3,w1,w114,w2],[w35,w0,w4,w95,w3,w1,w2],[w0,w4,w95,w3,w1,w2],[w35,w0,w4,w3,w12,w1],[w35,w0,w4,w3,w1,w2,w13],[w5,w35,w0,w4,w3,w1,w2],[w5,w35,w0,w4,w3,w1],[w0,w4,w3,w12,w1,w226,w2],[w55,w0,w4,w3,w12,w1,w2],[w55,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w481,w2],[w0,w4,w3,w12,w1,w38,w2],[w0,w4,w3,w1,w38,w2],[w0,w4,w12,w1,w38,w2],[w0,w4,w1,w38,w2],[w199,w0,w4,w12,w1,w2],[w5,w0,w4,w3,w12,w1,w2],[w5,w0,w4,w3,w12,w2],[w5,w0,w4,w3,w1,w2],[w24,w0,w4,w3,w12,w1],[w24,w0,w4,w3,w1,w2],[w0,w4,w3,w12,w1,w2,w13],[w0,w4,w3,w12,w1,w13],[w0,w4,w3,w12,w2,w13],[w54,w0,w4,w3,w1,w2,w13],[w54,w0,w4,w3,w1,w2],[w225,w0,w4,w3,w1,w2,w13],[w0,w201,w3,w1,w2,w13],[w39,w0,w4,w3,w1,w2,w13],[w39,w0,w4,w3,w1,w2],[w39,w0,w3,w1,w2,w13],[w39,w0,w3,w1,w2],[w476,w0,w4,w3,w1,w2],[w5,w0,w4,w3,w1,w2,w13],[w5,w0,w4,w3,w1,w13],[w24,w0,w4,w3,w2,w13],[w58,w5,w0,w4,w3,w1,w2],[w5,w0,w88,w4,w3,w1,w2],[w165,w5,w0,w4,w3,w1,w2],[w5,w32,w0,w4,w3,w1,w2],[w32,w0,w4,w3,w1,w2],[w5,w0,w4,w205,w3,w1,w2],[w0,w4,w205,w3,w1,w2],[w104,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w3,w206,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_12 : LevelN true s10_T 6 s10_d_6_12 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 1150 [16695310971441997750,3552764412333231602,13218094709222203289,5618597738883428528,1034600232111169295,8120192066739869663,12873784777027483403,13188695711546805152,12065344614359010801,8578133586815607263,11136821558607165195,2674634883886952758,7121222962453609298,6995984190018372831,4234192064560095133,16125558452792312543,18278105148741891096,16072669631255630221,13826578282167303848,12168528576874556912,6816162074520196127,7161621403027001940,7225027464791166451,16083305956588827718,16073098536291102615,14042077479210785604,12849423898522177021,3702424945070829797,13121482926203364150,9862843037420320631,2242223566821287776,7449701312775774171,4214797189372672887,18183528735912463856,7352983422758771325,1792391480045920119,17428749431746721719,5620005113804224434,7673558341948169023,10716560760206160250,17572806662177742811,8016735257434615664,17850262776119261101,17663776864509834893,4464100281816619917,8148384251182241338,3313029873806584143,3882048169309363989,10229829656332072822,13321572441137930165,3031514474062394024,11900095411540862754,7462902136027895162,15795209450969806043,3110636227726719199,3736648151928973279,11774228253785305971,7750119608634700255,3954005046015528439,10229814944458783359,8610804282476574699,17489571411083729119,17428666803875274539,5617841274788639414,14474301531269488463,16101152478883345201,7669052611285087941,12096422849455572703,2945198826437423802,16973490614697833268,13026908054780339063,10229886419216096173,13321532795004811016,16115851647068796791,18034514123961367463,472305934461291133,6669256513436814836,11808197627369086887,8623327719938645878,15125082672545762807,8602779439651811610,5618542761183308612,16623988949231824645,10229851335267282416,5135361105998700485,5172629411518138591,11808169615614564164,6346943040127988807,16083591581500104484,863749140228878344,16115924865252987615,809678132681354663,14474459860835457247,11808169594738671429,863439827929697784,17635126321540362420,4467359393310362765,15892634065099945882,18198481807969894887,359428013774638583,15627309828526050068,10228874152888864240,16077272659690411325,16070214635614516069,5971491828408573722,4664220543697678516,8821972256911285748,17629586785220667359,14654024836693601421,13780434658002393311,9047160367015531531,16121265920228777931,849918368740755028,14730699112789101380,16475340633020393695,14645844476556953265,7076881924545909314,13596979381635732037,4812977675629641201,16076696792167296178,8017541893897190641,16130273119424001102,9047155790105757524,16087056063198619871,2157870566292213192,10231572381497352159,2723310334736708333,17749494391886567135,2011488288113637421,9646573366404076767,12136621857534926329,10230516850035999771,16081102980696185607,5814449810394007752,3126355099918742818,12917180436357120735,13658844483744133344,16101596332454672607,795717867812898248,3282548213202002911,4907654706689340484,10230577296402825396,17343836764333335566,2408846664959003453,9078253125893555423,8858895537155923899,18038287715622191839,10229841791845872749,5616639332570160958,16117740461887053753,14258250591317177576,13249430184666422780,8568344336625274365,12961166410895391599,16968987556239986162,3914232454436452575,7799655314880534371,207088677131706132,8443676468094967286,4463580561914329711,14258276977080590155,8898542933862473211,16092042523940518111,16079748945927386375,2460570542241093608,6155122332389239579,18037397513343251026,8709786298483879533,5627494005642508223,123]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_13 : List (List Nat) := [[w0,w4,w3,w206,w1,w2],[w103,w5,w0,w4,w3,w1,w2],[w0,w4,w3,w12,w1,w2],[w0,w4,w3,w1,w2,w13],[w5,w24,w0,w4,w3,w1,w2],[w5,w24,w0,w4,w3,w1],[w5,w24,w0,w4,w3,w2],[w24,w0,w361,w4,w3,w1,w2],[w24,w59,w0,w4,w3,w1,w2],[w59,w0,w4,w3,w1,w2],[w24,w0,w43,w3,w1,w2],[w0,w4,w43,w3,w1,w2],[w0,w43,w3,w1,w2],[w24,w0,w190,w3,w1,w2],[w24,w0,w4,w42,w1,w2],[w0,w4,w3,w42,w1,w2],[w0,w4,w42,w1,w2],[w24,w0,w4,w181,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_13 : LevelN true s10_T 6 s10_d_6_13 := levelStep_fast (nl := 2258) (nx := s10_x_5) (decHints s10_P 534 [1794929881910533931,10051456791060067091,12926288036017437491,9076920437061842535,8534280872572542732,11696513915454176753,7451196647593776863,4930165542303530419,17875595112491992948,5527114393327629316,18214491218888646255,12818498215587047309,16099135625584238406,8614816230356269800,8991682173167683339,16780143124581769028,16072098222318755405,17189663927874483891,12105268941572312567,16113930019544299743,8585107699367016530,10229961248185048852,5732502556477729071,10229637241883194433,14474566513601339263,4948116719769149350,16080939056767826143,17933112078577393154,8149004321962581820,4465973102251997711,3205994104378311883,17782708846133217503,17653703706717191565,12989969430530498445,5690543437395234288,851230883285208564,2497039592084845535,1955383839512666538,7144444206468702642,16116872037361210405,3310632673100312568,13632164272523108277,16103242650665438705,11680967129794739909,8121188263541416997,12168474991489329375,16113472582616827768,16115128022121857272,19140976798076870,14114011923200242756,4825852497908692032,12992314139451324639,16101569749883854322,12339283193086584776,12759506072021268292,3112879128327533360,8305494451659941157,795789576851828915,17510523022543048491,17524079953621754157,6770122266271005501,3131768518708426675,9075963428650822451,4831081170416951152,17617111935269692275,10228963716005605005,4612898749136191631,1359989524063117067,8377952341573103795]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := (((s10_d_6_0 ++ (s10_d_6_1 ++ s10_d_6_2)) ++ ((s10_d_6_3 ++ s10_d_6_4) ++ (s10_d_6_5 ++ s10_d_6_6))) ++ ((s10_d_6_7 ++ (s10_d_6_8 ++ s10_d_6_9)) ++ ((s10_d_6_10 ++ s10_d_6_11) ++ (s10_d_6_12 ++ s10_d_6_13))))
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append (LevelN_append (LevelN_append s10_l_6_0 (LevelN_append s10_l_6_1 s10_l_6_2)) (LevelN_append (LevelN_append s10_l_6_3 s10_l_6_4) (LevelN_append s10_l_6_5 s10_l_6_6))) (LevelN_append (LevelN_append s10_l_6_7 (LevelN_append s10_l_6_8 s10_l_6_9)) (LevelN_append (LevelN_append s10_l_6_10 s10_l_6_11) (LevelN_append s10_l_6_12 s10_l_6_13))))
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 564 = s10_d_6.length := by decide +kernel
def s10_d_7_0 : List (List Nat) := [[w25,w0,w3,w1,w2],[w0,w4,w64,w3,w1,w2],[w9,w0,w4,w3,w1,w2],[w9,w0,w3,w1,w2],[w26,w0,w4,w1,w2],[w0,w4,w3,w69,w1,w2],[w8,w0,w4,w3,w1,w2],[w8,w0,w4,w1,w2],[w15,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w60,w2],[w20,w0,w4,w3,w1,w2],[w31,w0,w4,w3,w1,w2],[w21,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w2,w33],[w14,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 564) (nx := s10_x_6) (decHints s10_P 967 [13970199423362640725,16149839733718072322,16509437418647060691,1537382242731615505,28710577947207083,17370936754313031696,78829559651307840,2256568460040015678,2751143041214819057,3147875604516274719,16503432733961550045,2247026967356724498,5788622974724542847,6638118195558699093,3404164000472964949,15055602965103443969,15776116151630628181,16930263410993394559,1008717763129532639,1006641478245597078,17373745119891026134,17595284738858221874,17563888956245274772,16596598518129338125,526672694269644279,5699884906102855807,4039150386856255514,2163064105956835551,136900273943733761,540677215180817669,5976670459675074350,1909771529304667110,2053886694649814801,16134160994288066321,7377336952213602176,16112049012174151760,11132676313306837904,10439230209255772383,17754899360145939977,17422471965302452587,3316444142755764493,17946271008592662751,1877427537799149158,5336189005773665894,16070644926004961503,16112205943630854048,1007857299383777952,12745180408495267802,16118929712806333424,16074667442291281248,8867007221609731504,1004505015484199135,16129639526561214651,11236974609478582192,16092852466469814495,2298241533092951488,17996629739177719794,1611329874220264461,13898068927721824017,15050758310084999166,9219696631127805426,1280419494690249748,1268873530717310449,16973481055167566047,18397181495350389596,14725853702869724429,14019702401427443548,16203738213935678965,16203808582705073140,1006710736772120088,7563108672331094258,17423879338441396561,5331714367672606221,17356615751549980852,15848994881687052048,13897851099371474425,16073707644925337363,12614004082673055984,17003831995327910495,18442486747472387924,5837191834731020317,855952347978839621,17582579817985085718,2159196603854114845,797751863884385408,5408255327179075807,134859609773706737,12738907297278932473,2160885454646866112,4903138997735197920,17496215296408488715,4917716369250357144,16258309100353442273,1499611943094588753,1539968421336278558,1801966521280782097,17893918558808098846,10346843711719460707,2159877305480941469,18168048327889399698,2157680561754333176,8479670219235284755,5989211574507871734,8295051940710461919,2159530858863523686,2160093805932312467,1278795733249626547,6561177931297197852,9002996053470678513,18022465325934178463,10159894121141100329,17814535643932162727,8619029612101317661,17888824884704199135,5627193862592631837,2159683806733895624,4746658353076363204,1175966259294311711,16110310312884802975,5899677000311632977,16075984893256275479,14203784088495454545,16081824656371044831,1869168741558722385,2157613308314673631,18425717708912975654,16097586898320901661,10085970655198443361,11969987884110182139,2157452671323955679,15131052484465909718,15640422771894334206,11463788705963487455,5520653367499626992,5482883989886684411,8205360845701673439,18426548224117306564,10889132642024519453,18190566347501027323,16138400768374855453,11923585]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := [[w61,w0,w4,w3,w1,w2],[w0,w23,w3,w1,w2],[w0,w4,w3,w1,w34,w2],[w7,w0,w4,w3,w1,w2],[w7,w0,w3,w1,w2],[w0,w4,w3,w1,w2,w50],[w40,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w41,w2],[w51,w0,w4,w3,w1,w2],[w0,w4,w3,w1,w2,w6],[w0,w4,w1,w2,w6],[w22,w0,w4,w1,w2],[w35,w0,w4,w3,w1,w2],[w0,w4,w3,w12,w1,w2],[w0,w4,w3,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 564) (nx := s10_x_6) (decHints s10_P 934 [4043654680055730657,16089142590075916769,7502418504652297601,2159618816606699999,14917327212072866200,18050954563231473551,9979275147457984709,16104733589937184663,16102574258531463313,10511153415543714705,4588025056712581205,2160266750440999155,6238012555223228167,2157224741704032286,10511306001512259465,10019930691755515483,16125452879942392048,17431496750134275473,6656064191823078173,6238012605065502590,16569271207000727582,11664113723405324288,2158809576870214130,11105305630289293930,1991117847172619762,390113279598518034,17397131523439078918,2157982743453109021,2163236485708731707,18231098339905965391,8205492679206887267,16502689890971426290,2158725716104276466,12245287846884401243,8051061694529993631,16135023021644258805,13969884702473846705,6637740836342778354,16096692434044895711,15050761123694246016,17928650887608101114,17354654095496959005,13970141789784411165,13970126590479294219,16077039205435055614,419382207197344465,5039545562524868382,16116772410482469167,11488209490577269969,6709788768794000985,6917636644172329952,18061917063376402944,2160081794415893789,1304867276472014253,6709789349891592671,1139937435445036549,2157472569520973342,2158035522211934750,900471458696062270,16102443940210335677,17718574181640961857,384315726461491997,6781848193343807294,2188846115266683359,2161040921858117855,2161181575266557822,9358343672535839134,631030811577419374,16117853033118827781,11486142725588126689,17158138328245991023,17428665704285871604,17428718480809647921,1373801842365030196,11485637023804546827,17428661723538333295,17429123101051535160,13118810483607887907,16083794576420696240,11470107392476051313,12894622644370284045,13686965984368129638,17752053274228235776,3390647367046142477,4980404227188979759,18370709585271484895,207034800888086301,16857783083993556496,2159025222898963168,1165858249752602334,3310619662622056294,206989858382733120,17428711767449546231,7710971391070912306,17335746052253339750,4908350538308763432,17406939874899349983,16131944429939310637,10511120136365932290,847203856079185399,1359810980645097951,1359859685893791489,9308366963076887252,18091768536454730463,18007310155416781101,17356598019003375734,18289009205603937524,2165318685152862099,4442787412731558975,3316073327556948273,17428710034455584613,5401489269047896823,2188797736753980847,17982696350630766527,16607993255415379874,17646825234333904385,3312998819043872813,1120454928464523186,17546270282736428273,15842271454233094157,2512760252229488119,1581855142905589247,16097023917811432079,18049708087503092305,8476111909823560384,18021749812312907887,3311966150132359081,13636692061333937955,15816393364757208941,790327987344957919,18281257537215787439,3312171987034306499,3665899280817221507,8299569182770671100,5836045787611017951,17618326984020718095,16072177140872771597,13987612610435740896,2161290076560507359,17587687040390192953,13599480039983996684,17593907830654368944,18210938395292823481,8024488617794305309,3311063678010913881,4903122767874023236,8138201150309468939,7219021663130297055,3665863223892172555,10677463257673051645,18033222028099857908,162925162497069]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_2 : List (List Nat) := [[w5,w0,w4,w3,w1,w2],[w24,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_2 : LevelN true s10_T 7 s10_d_7_2 := levelStep_fast (nl := 564) (nx := s10_x_6) (decHints s10_P 180 [16076798295501652703,7778893026442550594,2679062691586584053,5971759870873350767,3665762675621965300,9524539622756134391,2255577139409142495,1006473953614431217,12745004486398893912,9155246162704922559,16106031150841197519,2161571552059849025,13237967951020285704,8028775707044290038,3251020389735407092,8894079259603230571,16103710212396933599,7419138186740102402,3665879716556958843,10677463257666760183,5355588738711311071,3310499447509811679,18325955734783844293,12295353925327910189,2751119613030916831,6853902790183576287,18033221351386570507,2136486193413977389,13766285187267754671,868621473950535156,17861872007136730891,11581783772804142365,8345697149053014495,17799034352475092906,16089425742337376557,3312770120873278018,165]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (s10_d_7_0 ++ (s10_d_7_1 ++ s10_d_7_2))
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append s10_l_7_0 (LevelN_append s10_l_7_1 s10_l_7_2))
def s10_x_7 := toC16 s10_d_7
theorem s10_n_7 : 32 = s10_d_7.length := rfl
def s10_d_8 : List (List Nat) := [[w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 32) (nx := s10_x_7) (decHints s10_P 48 [14612991478986422965,12645295548976095455,1138661183802308345,1294029481420853080,6930834175468940022,2236030752489593775,11]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 17169072275813624546
def s11_R : List Nat := [0,1,2,3,4,5]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,3,11),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (281470681808895,9,[1,3,2,0,5],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(281470681808895,9,[1,3,2,0,5],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,7,11,14,21,42,61,62],[0,3,10,17,33,39,45,53,60])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,128,2048,16384,2097152,4398046511104,2305843009213693952,4611686018427387904]
def s11_QM : List Nat := [1,8,1024,131072,8589934592,549755813888,35184372088832,9007199254740992,1152921504606846976]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_9 : List (List Nat) := [[w0,w4,w3,w1,w2,w699]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_9 : LevelN true s11_T 9 s11_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [208864]) s11_cfg (LevelN_nil true s11_T 8) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 10 := lowSearch s11_B s11_l_9 (by decide +kernel)

def T_raw : Nat := 17169072275813624546
def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s11_T) (V := 12) (p0 := 1) (p1 := 3) (p2 := 7) (p3 := 39) (by decide +kernel) (by decide +kernel) s11_B (by change LowN true s11_R s11_T 10; exact s11_L) h hlt

end PEqualNP.Outside.V_meta_129832__k12

theorem PEqualNP.Outside.V_meta_129832__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169072275813624546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169072275813624546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129832__k12.upper, PEqualNP.Outside.V_meta_129832__k12.lower⟩
