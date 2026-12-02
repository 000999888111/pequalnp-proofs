import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130678__k13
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
def w0 : Nat := 18446462603027742720
def w1 : Nat := 12297829382473034410
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18446744069414584320
def w6 : Nat := 18446462598732840960
def w7 : Nat := 12297641735351828480
def w8 : Nat := 225179981368524
def w9 : Nat := 18085043209519168250
def w10 : Nat := 281470681743360
def w11 : Nat := 3689348813882916864
def w12 : Nat := 6149102336926023680
def w13 : Nat := 18446687778714209484
def w14 : Nat := 14757170082422194176
def w15 : Nat := 187649984473770
def w16 : Nat := 18085032171453214960
def w17 : Nat := 18446518892869189632
def w18 : Nat := 5787390436101386480
def w19 : Nat := 187647121205930
def w20 : Nat := 723401728380766730
def w21 : Nat := 225176545447116
def w22 : Nat := 6148820870539182080
def w23 : Nat := 12297641732488560640
def w24 : Nat := 13889313184910721216
def w25 : Nat := 12297829379609722880
def w26 : Nat := 18442521884633399280
def w27 : Nat := 18374686483949813760
def w28 : Nat := 6148820867675914240
def w29 : Nat := 14757395255531667456
def w30 : Nat := 6124988953138320640
def w31 : Nat := 18442240478376099840
def w32 : Nat := 3689292520605548544
def w33 : Nat := 17723071912712929280
def w34 : Nat := 13527462199873765376
def w35 : Nat := 264913582878960
def w36 : Nat := 6149008514797120170
def w37 : Nat := 18446687779573189836
def w38 : Nat := 4919281870686178508
def w39 : Nat := 1085086035472220160
def w40 : Nat := 18446650250148948650
def w41 : Nat := 18442505391958978800
def w42 : Nat := 18084767257870336000
def w43 : Nat := 18446727516357980400
def w44 : Nat := 18446650248717314730
def w45 : Nat := 17361376567555522560
def w46 : Nat := 71776119077928960
def w47 : Nat := 18422818335611355050
def w48 : Nat := 3689517697150995660
def w49 : Nat := 264917625139440
def w50 : Nat := 18446727516610621680
def w51 : Nat := 9838263505978427528
def w52 : Nat := 1080880403494997760
def w53 : Nat := 6125175870115086080
def w54 : Nat := 18446556422293422080
def w55 : Nat := 18446744072850558156
def w56 : Nat := 18446650250148904960
def w57 : Nat := 18422724877122972330
def w58 : Nat := 12297679262485455394
def w59 : Nat := 12297641735351872170
def w60 : Nat := 4557361348983324672
def w61 : Nat := 18446674533894045888
def w62 : Nat := 2459715994191571626
def w63 : Nat := 12297652773417781770
def w64 : Nat := 12297652770722941450
def w65 : Nat := 12297679264776069666
def w66 : Nat := 11574427654092267680
def w67 : Nat := 868082074056920076
def w68 : Nat := 3689573990428311552
def w69 : Nat := 12297923203170304000
def w70 : Nat := 280375465148160
def w71 : Nat := 14974187289516638208
def w72 : Nat := 14757170078986272768
def w73 : Nat := 17654379923751630080
def w74 : Nat := 4919131752989213764
def w75 : Nat := 18229723555195321596
def w76 : Nat := 275955859520250
def w77 : Nat := 18085043205308416000
def w78 : Nat := 18446473641093696010
def w79 : Nat := 17216961135462248174
def w80 : Nat := 5787213827046133840
def w81 : Nat := 3472328296227680304
def w82 : Nat := 12659337080509235200
def w83 : Nat := 3435973836
def w84 : Nat := 4919281872976792780
def w85 : Nat := 1085367505901322240
def w86 : Nat := 18085032171284787440
def w87 : Nat := 18446473636967221770
def w88 : Nat := 17216923606038006988
def w89 : Nat := 14757170083281174528
def w90 : Nat := 14757170082422246604
def w91 : Nat := 4557430887737720832
def w92 : Nat := 12297641736783462400
def w93 : Nat := 8608349214746279936
def w94 : Nat := 6148820866244280320
def w95 : Nat := 12249977906276641280
def w96 : Nat := 16927554084232937664
def w97 : Nat := 18422817605466914560
def w98 : Nat := 6147507294877799760
def w99 : Nat := 12297679261912793088
def w100 : Nat := 211934302227660
def w101 : Nat := 4919131755279862988
def w102 : Nat := 18085034379066405618
def w103 : Nat := 13527612317570695168
def w104 : Nat := 2459565876494606882
def w105 : Nat := 3038287259199220266
def w106 : Nat := 18377781652132396810
def w107 : Nat := 18429010879589711808
def w108 : Nat := 6149091298860072960
def w109 : Nat := 868294008157031628
def w110 : Nat := 18446744069414636748
def w111 : Nat := 13527405908887011328
def w112 : Nat := 17361641477096079360
def w113 : Nat := 1085086039514480640
def w114 : Nat := 6148914689804861440
def w115 : Nat := 17506321826814554866
def w116 : Nat := 723578337436019370
def w117 : Nat := 17294086455919964160
def w118 : Nat := 18446742978492890880
def w119 : Nat := 6147694899049332720
def w120 : Nat := 4629912351239097548
def w121 : Nat := 6147694901911945200
def w122 : Nat := 11574515955925053680
def w123 : Nat := 18442334277599253840
def w124 : Nat := 18446537658726630468
def w125 : Nat := 4919338164822492228
def w126 : Nat := 13527405905737416704
def w127 : Nat := 10127482910086532108
def w128 : Nat := 14757183328101338124
def w129 : Nat := 12659353634660679680
def w130 : Nat := 13527405906596397056
def w131 : Nat := 17216886076613765802
def w132 : Nat := 12297923206033615530
def w133 : Nat := 18446650245854003200
def w134 : Nat := 13889313185112837324
def w135 : Nat := 1085086035219578880
def w136 : Nat := 768438411859724970
def w137 : Nat := 578937728797297868
def w138 : Nat := 1081144286285725440
def w139 : Nat := 17294102948594384640
def w140 : Nat := 67555025218437360
def w141 : Nat := 5787401474167339770
def w142 : Nat := 12321567108377804800
def w143 : Nat := 12321754755499010730
def w144 : Nat := 18446462602168762368
def w145 : Nat := 18446744070559943884
def w146 : Nat := 9838394858963241096
def w147 : Nat := 18446674532832952512
def w148 : Nat := 361695349368094720
def w149 : Nat := 18084767257870400250
def w150 : Nat := 723672160828129280
def w151 : Nat := 13889359544787725034
def w152 : Nat := 3472480621537835706
def w153 : Nat := 17361652515162073770
def w154 : Nat := 9838113389426822348
def w155 : Nat := 6149046044221361356
def w156 : Nat := 12297866911897275596
def w157 : Nat := 12659337077814394880
def w158 : Nat := 15408221703705526272
def w159 : Nat := 13889382724726210752
def w160 : Nat := 1085350949055099120
def w161 : Nat := 4557361348781211648
def w162 : Nat := 5787390438796226800
def w163 : Nat := 12297904442466823918
def w164 : Nat := 18085034378931663602
def w165 : Nat := 18446612720724707464
def w166 : Nat := 275951648832250
def w167 : Nat := 17723342341202247680
def w168 : Nat := 868294004923223244
def w169 : Nat := 868082077290777804
def w170 : Nat := 14757245141270676548
def w171 : Nat := 5787213829741015280
def w172 : Nat := 12297904441321516782
def w173 : Nat := 17361376563513262080
def w174 : Nat := 12731870419501494448
def w175 : Nat := 17940362863843014904
def w176 : Nat := 11719107999768421026
def w177 : Nat := 17578393774649966592
def w178 : Nat := 67818908009165040
def w179 : Nat := 13902824189954408688
def w180 : Nat := 71776995251257548
def w181 : Nat := 1152640029898506240
def w182 : Nat := 6147678406374912240
def w183 : Nat := 18446744072277852160
def w184 : Nat := 18442334280461866320
def w185 : Nat := 6147413495654645760
def w186 : Nat := 206411833278464
def w187 : Nat := 3617229403222899450
def w188 : Nat := 14468089757945101050
def w189 : Nat := 18084988019189401800
def w190 : Nat := 18084822448200102450
def w191 : Nat := 14467813806296268800
def w192 : Nat := 18374348710541708492
def w193 : Nat := 289581452671372492
def w194 : Nat := 3616953451574067200
def w195 : Nat := 14178457530170343424
def w196 : Nat := 18302009641510227148
def w197 : Nat := 3544614382542585856
def w198 : Nat := 14901859258551110154
def w199 : Nat := 4268016110923352586
def w200 : Nat := 4919281869540818944
def w201 : Nat := 13527462202737033216
def w202 : Nat := 12297923206033571840
def w203 : Nat := 2315037856128608938
def w204 : Nat := 18446537661876260044
def w205 : Nat := 18446550907555410160
def w206 : Nat := 6149064807501843660
def w207 : Nat := 18446674533894048972
def w208 : Nat := 6149008516228754090
def w209 : Nat := 6149046046225648844
def w210 : Nat := 12297866912469929164
def w211 : Nat := 18374967589570543530
def w212 : Nat := 12297917688348080890
def w213 : Nat := 2459715994191536674
def w214 : Nat := 8608349212741992448
def w215 : Nat := 9838394856672591872
def w216 : Nat := 8608480565726806016
def w217 : Nat := 18446612718720419976
def w218 : Nat := 4919338163677167616
def w219 : Nat := 14468034567615334600
def w220 : Nat := 12297791853048793224
def w221 : Nat := 18084767253659648000
def w222 : Nat := 361976815754936320
def w223 : Nat := 17723071908586455040
def w224 : Nat := 723390694441287680
def w225 : Nat := 723672160996559370
def w226 : Nat := 12659337077561753600
def w227 : Nat := 5787406991852830720
def w228 : Nat := 18446550904607887440
def w229 : Nat := 5787406993200271440
def w230 : Nat := 13455119822572105776
def w231 : Nat := 18446515585744318512
def w232 : Nat := 18446479155831767040
def w233 : Nat := 18085032170105733120
def w234 : Nat := 3689480167726754474
def w235 : Nat := 14757357729543400106
def w236 : Nat := 17361464872083148880
def w237 : Nat := 187647121162240
def w238 : Nat := 150121132903628
def w239 : Nat := 9838338564826909900
def w240 : Nat := 9838301035402668714
def w241 : Nat := 16927600443402535104
def w242 : Nat := 17216886076041068544
def w243 : Nat := 12297904438458240204
def w244 : Nat := 18084954904823070720
def w245 : Nat := 12297917684137390320
def w246 : Nat := 4557361347922231296
def w247 : Nat := 13889382721492353024
def w248 : Nat := 17578661995559780352
def w249 : Nat := 13889326430589865164
def w250 : Nat := 18446727512315658240
def w251 : Nat := 12297917687000660730
def w252 : Nat := 17361658034195005440
def w253 : Nat := 17361376567555584240
def w254 : Nat := 1085102592318504960
def w255 : Nat := 17072280789786094828
def w256 : Nat := 12153149036796881064
def w257 : Nat := 3617008641903833650
def w258 : Nat := 57421771435671756
def w259 : Nat := 17524350579108937728
def w260 : Nat := 8102099357864587376
def w261 : Nat := 4539697694678990592
def w262 : Nat := 17510262536618963712
def w263 : Nat := 11574438692158220970
def w264 : Nat := 16204198715729174752
def w265 : Nat := 15914838024376868060
def w266 : Nat := 16927600444109941482
def w267 : Nat := 17799060269427783426
def w268 : Nat := 578721382704613384
def w269 : Nat := 144680345676153346
def w270 : Nat := 47851476196393130
def w271 : Nat := 18428941610357145792
def w272 : Nat := 13889382454143287232
def w273 : Nat := 281251638476748
def w274 : Nat := 18446518678120772352
def w275 : Nat := 18389322083230547712
def w276 : Nat := 18432332555757604044
def w277 : Nat := 18432388630850633676
def w278 : Nat := 3674993371882992384
def w279 : Nat := 6872211557990727680
def w280 : Nat := 17723336826295808240
def w281 : Nat := 18062524867779689130
def w282 : Nat := 1080863910820577280
def w283 : Nat := 17365598692207165440
def w284 : Nat := 6149102340361997516
def w285 : Nat := 6147643087426482416
def w286 : Nat := 6147678409237524720
def w287 : Nat := 6147643086853951696
def w288 : Nat := 3906534904245439692
def w289 : Nat := 4123552111339883724
def w290 : Nat := 18085032170611065024
def w291 : Nat := 6125176965331703040
def w292 : Nat := 18446744070559926408
def w293 : Nat := 13527537258722230272
def w294 : Nat := 8102170001486688432
def w295 : Nat := 17361641478443540640
def w296 : Nat := 6149008514510784648
def w297 : Nat := 12297735558339773508
def w298 : Nat := 17361641480329937088
def w299 : Nat := 6125176600259526570
def w300 : Nat := 18422630688490149120
def w301 : Nat := 18422537229990625280
def w302 : Nat := 18422537230001766400
def w303 : Nat := 15987065605219942400
def w304 : Nat := 17940356241003442930
def w305 : Nat := 18422574759414857728
def w306 : Nat := 18422548268067719690
def w307 : Nat := 6125176603122794410
def w308 : Nat := 18422630685626881280
def w309 : Nat := 18422574759417094690
def w310 : Nat := 18157162616810635264
def w311 : Nat := 18374348709699570892
def w312 : Nat := 289581456039922892
def w313 : Nat := 18302009640684932300
def w314 : Nat := 578937732098477260
def w315 : Nat := 17289265985899777228
def w316 : Nat := 18397485888349208560
def w317 : Nat := 12610095452247822080
def w318 : Nat := 12659348118575188490
def w319 : Nat := 16927554083525542080
def w320 : Nat := 15408503174033621184
def w321 : Nat := 4919206811837696136
def w322 : Nat := 15987196961927065326
def w323 : Nat := 1229801702959424034
def w324 : Nat := 9838188447129945156
def w325 : Nat := 6149008513365442560
def w326 : Nat := 18446744070846261930
def w327 : Nat := 1431677610
def w328 : Nat := 12297735556049141760
def w329 : Nat := 12297866913042582732
def w330 : Nat := 13889359544787714240
def w331 : Nat := 18374967589559402410
def w332 : Nat := 18446697712771449024
def w333 : Nat := 6149046046511975628
def w334 : Nat := 4557407708860317696
def w335 : Nat := 18422818335600213760
def w336 : Nat := 8608405506878341120
def w337 : Nat := 15408433635279225024
def w338 : Nat := 1519120450368503808
def w339 : Nat := 23925373037117440
def w340 : Nat := 16927342152659238912
def w341 : Nat := 6148891514161316032
def w342 : Nat := 13816949829978226688
def w343 : Nat := 3038240902909722624
def w344 : Nat := 18446508959317240362
def w345 : Nat := 3038522370003970602
def w346 : Nat := 13889359545495120618
def w347 : Nat := 16927554084232948458
def w348 : Nat := 2459678464767330440
def w349 : Nat := 13527668614856699630
def w350 : Nat := 1229839232383665220
def w351 : Nat := 9838150917705703970
def w352 : Nat := 17578671933911989500
def w353 : Nat := 217030452773587980
def w354 : Nat := 6125138486719732992
def w355 : Nat := 18085034378897977584
def w356 : Nat := 1085350948802396160
def w357 : Nat := 17361393120612188160
def w358 : Nat := 6125164874998805760
def w359 : Nat := 18374779939586069760
def w360 : Nat := 6125138489001434368
def w361 : Nat := 1085350952844718320
def w362 : Nat := 6125164877683160320
def w363 : Nat := 6148820870370754560
def w364 : Nat := 18446612716429770752
def w365 : Nat := 18446593951717654528
def w366 : Nat := 8608349217036894208
def w367 : Nat := 18446537657581305856
def w368 : Nat := 3978648796731473920
def w369 : Nat := 18446468117765816320
def w370 : Nat := 18446738554676510720
def w371 : Nat := 4268005072857399296
def w372 : Nat := 18446473636798791680
def w373 : Nat := 18446733035643535360
def w374 : Nat := 17723288258805613764
def w375 : Nat := 723618074473451214
def w376 : Nat := 18446550903260446720
def w377 : Nat := 15914873346187918588
def w378 : Nat := 11574251046384496880
def w379 : Nat := 75062284438732
def w380 : Nat := 14757245137834737664
def w381 : Nat := 3689498931579846656
def w382 : Nat := 868223361301122188
def w383 : Nat := 1085279201373716480
def w384 : Nat := 176613097533680
def w385 : Nat := 3689498931579890346
def w386 : Nat := 4919056696431398092
def w387 : Nat := 4919056696431345664
def w388 : Nat := 9838338562536295628
def w389 : Nat := 5787125525213347840
def w390 : Nat := 8608349213600972800
def w391 : Nat := 9838113389426769920
def w392 : Nat := 4919281869540871372
def w393 : Nat := 15987028079231631360
def w394 : Nat := 15408456810922770432
def w395 : Nat := 18446674529599094784
def w396 : Nat := 3038240899322216448
def w397 : Nat := 9259588483150817962
def w398 : Nat := 8463671076683317248
def w399 : Nat := 9982791526344425472
def w400 : Nat := 15987028075795709952
def w401 : Nat := 6149064807501791232
def w402 : Nat := 6148839630956396544
def w403 : Nat := 8608349214173626368
def w404 : Nat := 17723165732147036160
def w405 : Nat := 17723071910018088960
def w406 : Nat := 723390693009653760
def w407 : Nat := 11574438689463380650
def w408 : Nat := 9838338565972217036
def w409 : Nat := 2459715996482185898
def w410 : Nat := 723578340130859690
def w411 : Nat := 13889326430791978188
def w412 : Nat := 723578337435978250
def w413 : Nat := 9838113388281462784
def w414 : Nat := 150117696964744
def w415 : Nat := 9838263503687778304
def w416 : Nat := 17216698429492559872
def w417 : Nat := 262705969688302
def w418 : Nat := 15046755950319947984
def w419 : Nat := 18446500132451983906
def w420 : Nat := 15986934255957377024
def w421 : Nat := 18446537661876225092
def w422 : Nat := 14178673876263027908
def w423 : Nat := 10127624197330734220
def w424 : Nat := 18446550907555369040
def w425 : Nat := 12659530243715891200
def w426 : Nat := 14757320200119158920
def w427 : Nat := 14757432788391882478
def w428 : Nat := 9838263507123752140
def w429 : Nat := 18446556426588323840
def w430 : Nat := 18229445395933298688
def w431 : Nat := 278159262022908
def w432 : Nat := 18446475848706886668
def w433 : Nat := 9982943851654580874
def w434 : Nat := 225176545394688
def w435 : Nat := 9838263506551089834
def w436 : Nat := 18446518897164091392
def w437 : Nat := 14757382013288497344
def w438 : Nat := 723401731075648170
def w439 : Nat := 18446727516610560000
def w440 : Nat := 14974415777431342284
def w441 : Nat := 18446479160126668800
def w442 : Nat := 17361376567808163840
def w443 : Nat := 17361658038237327600

def s0_T : Nat := 2893606913523066920
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32]
def s0_QM : List Nat := [1,2,4,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,3,2]]
def s0_d_1 : List (List Nat) := [[w51,w66],[w20,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w51,w1,w2],[w20,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [4896]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1736164148113840152
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,2,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s1_d_2 : List (List Nat) := [[w51,w79,w2],[w1,w4,w115],[w1,w174,w4],[w1,w255,w2],[w105,w4,w2],[w256,w4,w2],[w257,w1,w2],[w20,w80,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 8 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w51,w1,w4,w2],[w1,w4,w79,w2],[w104,w1,w4,w2],[w66,w1,w4,w2],[w1,w4,w2,w9],[w20,w1,w4,w2],[w81,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 8) (nx := s1_x_2) (decHints s1_P 10 [581519483136]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (decHints s1_P 12 [451118976617130256]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 1781200831592798392
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16,32,128,2048,4096]
def s2_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [45024]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 623758066183571624
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,32,128,2048]
def s3_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 4095 4 12 4096 68736258049 281474976710655 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9845019008500271264
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [32,128,2048,32768]
def s4_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 4095 4 12 4096 68736258049 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 776882790012029640
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,64,128,512,2048]
def s6_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,1,3]]
def s6_d_3 : List (List Nat) := [[w258,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 4 [12816]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 550010496986777506
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,32,128,256,512,1024]
def s7_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [45024]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 12442509728149187756
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 550218158655587456
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12249977906276641280,5,[1,2,4],false) := mkSlice (w := 9) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3689348814741910323,4,[4,0,3,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (281470681808895,4,[1,2,3,0],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (6148914691236517205,4,[3,1,4,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (1085102592571150095,5,[3,4,0,1],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (12297829382473034410,6,[2,1,4,3],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_8 : SliceProp true s9_R s9_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_9 : SliceProp true s9_R s9_T (71777214294589695,4,[0,2,4,1],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_10 : SliceProp true s9_R s9_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_11 : SliceProp true s9_R s9_T (6124988953138320640,3,[1,4,2],false) := mkSlice (w := 8) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_12 : SliceProp true s9_R s9_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_13 : SliceProp true s9_R s9_T (225176545447116,3,[2,3,0],false) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_14 : SliceProp true s9_R s9_T (11574427654092267680,3,[1,4,3],false) := mkSlice (w := 5) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_15 : SliceProp true s9_R s9_T (14757170082422194176,5,[0,2,3],false) := mkSlice (w := 18) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_16 : SliceProp true s9_R s9_T (3689292520605548544,3,[0,3,2],false) := mkSlice (w := 16) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_17 : SliceProp true s9_R s9_T (1080880403494997760,3,[4,1,0],false) := mkSlice (w := 8) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_18 : SliceProp true s9_R s9_T (47851476196393130,3,[2,4,1],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_19 : SliceProp true s9_R s9_T (1085086035472220160,3,[3,0,1],false) := mkSlice (w := 16) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_20 : SliceProp true s9_R s9_T (12297641735351828480,3,[3,1,2],true) := mkSlice (w := 17) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12249977906276641280,5,[1,2,4],false),(3689348814741910323,4,[4,0,3,2],false),(281470681808895,4,[1,2,3,0],false),(6148914691236517205,4,[3,1,4,2],false),(17361641481138401520,5,[0,1,3,4],false),(1085102592571150095,5,[3,4,0,1],false),(12297829382473034410,6,[2,1,4,3],false),(14757395258967641292,6,[2,0,3,4],false),(18374966859414961920,6,[1,0,2,4],false),(71777214294589695,4,[0,2,4,1],false),(18446462603027742720,6,[0,1,2,3],false),(6124988953138320640,3,[1,4,2],false),(13889313184910721216,3,[0,3,4],false),(225176545447116,3,[2,3,0],false),(11574427654092267680,3,[1,4,3],false),(14757170082422194176,5,[0,2,3],false),(3689292520605548544,3,[0,3,2],false),(1080880403494997760,3,[4,1,0],false),(47851476196393130,3,[2,4,1],false),(1085086035472220160,3,[3,0,1],false),(12297641735351828480,3,[3,1,2],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_20
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[(0,0,1)]),(15,[]),(16,[]),(0,[(2,0,1),(3,3,2)]),(17,[]),(18,[]),(15,[(0,1,2),(3,3,0)]),(19,[]),(15,[(3,1,2)]),(15,[(2,0,1)]),(20,[]),(15,[(0,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[0,3],[]],[7,10,14,15,17,21,23,24,25,26],[1,2,3,5,6,8,11,12,13,16,18,19,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,1024,16384,32768,131072,2097152,8388608,16777216,33554432,67108864]
def s9_QM : List Nat := [2,4,8,32,64,256,2048,4096,8192,65536,262144,524288,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 27 27 524287 10 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1023]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,6,5,8,4,10,7,16,3,9,1,2,20,12,22,14],[11,15,23,17,30,29,18,28,19,21,31,32,34,24,25,37],[35,26,38,39,40,13,27,43,44,33,51,52,47,57,58,36]]
def s9_d_5 : List (List Nat) := [[w136,w4,w2,w73,w0],[w137,w1,w2,w3,w0],[w1,w4,w2,w259,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 6 [168536576]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 3 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w51,w1,w4,w2,w175,w3,w0],[w260,w51,w1,w4,w2,w3,w0],[w105,w1,w4,w2,w3,w0],[w261,w1,w4,w2,w3,w0],[w52,w1,w24,w4,w3,w0],[w176,w1,w4,w2,w3,w0],[w1,w4,w2,w177,w3],[w1,w4,w2,w262,w3,w0],[w20,w1,w4,w45,w3,w0],[w136,w4,w2,w3,w0],[w116,w1,w4,w2,w3,w0],[w138,w1,w4,w2,w3,w0],[w263,w1,w4,w2,w3,w0],[w1,w4,w139,w2,w3,w0],[w1,w4,w2,w27,w3,w41,w0],[w178,w1,w4,w2,w27,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 3) (nx := s9_x_5) (decHints s9_P 309 [6995850625900757576,9633809285185573688,3910923832036894130,7080268433905492579,2612989545321087526,816709761744900625,7729785231283602600,12734126617381838452,5109259416146523323,10959818153655995166,7161755171986649547,4776265463138456036,2500256652669818196,9923365237702541851,12951985154500442139,7503592922590088883,5384479086851724710,12110602402981356561,1955744497370618470,9529820367438946745,4760631582297234022,7679961293034883972,4770196301926382442,628177308564]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 16 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[w51,w1,w4,w2,w3,w0],[w66,w1,w4,w2,w3,w0],[w20,w1,w4,w2,w3,w0],[w7,w1,w4,w2,w3,w0],[w1,w4,w117,w2,w3,w0],[w52,w1,w4,w2,w3,w0],[w1,w4,w2,w27,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 16) (nx := s9_x_6) (decHints s9_P 366 [206119177470206305,1690386390988292864,3342200274209871390,1288062967872970336,4814428061180434,1851632909513928752,4281548864189502046,1288305669016939323,16145704574783865874,6076557577699918641,4768767120369390020,4468330329597403172,8606749552244051906,161083142542161526,1575722337511342848,3337695219685531249,59109814178946640,14006795372087950849,4281830547365176868,2676583087829380155,72059669281235836,2441949656419418113,2177455906638611523,13236610524719686112,16375723961250658226,5787176309159464449,5900686825007408926,2176525311738550062,3527748694501]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
theorem s9_n_7 : 7 = s9_d_7.length := rfl
def s9_d_8 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 7) (nx := s9_x_7) (decHints s9_P 40 [13920909353768018204,8518166627853473044,13890613872847996502,13625]) s9_cfg s9_l_7 s9_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T : Nat := 7957419012188434030
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64]
def s10_QM : List Nat := [1,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,3,1]]
def s10_d_1 : List (List Nat) := [[w176,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w66,w1,w4],[w20,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [12321]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 3377751260921868000
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[2,3,1],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,3,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(0,[(2,0,2)]),(3,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[2]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,64,128,512,1024,2048,8192]
def s11_QM : List Nat := [1,2,4,8,16,256,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,5,3,6,0,7,2,4,9,10,8]]
def s11_d_2 : List (List Nat) := [[w179,w79,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w1,w179,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 1) (nx := s11_x_2) (decHints s11_P 1 [3]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w1,w24,w4,w2,w3],[w81,w1,w4,w2,w3],[w1,w4,w117,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 7 [24454660]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 17 [1914637120271418368,18]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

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
def s12_d_1 : List (List Nat) := [[w4,w264],[w265,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w4,w79,w2],[w104,w4,w2],[w66,w4,w2],[w80,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [16]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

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
def s13_d_1 : List (List Nat) := [[w4,w115]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w4,w79,w2],[w20,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 1 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12321]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 272471935047697352
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,256,512]
def s14_QM : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [53216]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 1079191527864536826
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s15_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 1880844493789993498
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16]
def s16_QM : List Nat := [1,4,32,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_1 : List (List Nat) := [[w1,w174],[w266,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w1,w79,w2],[w74,w1,w2],[w1,w24,w2],[w81,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 2 [16]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (decHints s16_P 4 [12816]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 572528838726256626
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false),(12297829382473034410,3,[3,1,2],true),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,0,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(2,0,1)]),(3,[(3,0,1)]),(3,[(0,1,2)]),(2,[(2,0,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s17_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[2,1,0,8,9,10,11,3,4,5,6,7,12,13,14]]
def s17_d_1 : List (List Nat) := [[w175,w106],[w115,w73],[w2,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 3 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w51,w2,w106],[w104,w2,w73],[w268,w2,w106],[w269,w2,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 3) (nx := s17_x_1) (decHints s17_P 6 [5526339]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w1,w4,w2,w106],[w1,w4,w2,w73],[w20,w4,w2,w106],[w20,w4,w2,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 4 [25923]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 4 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w4,w2,w9,w3],[w20,w1,w4,w2,w3],[w20,w4,w2,w3],[w95,w1,w4,w2,w3],[w270,w1,w4,w2,w3],[w1,w4,w2,w3,w26],[w52,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 4) (nx := s17_x_3) (decHints s17_P 23 [1837917538354336034,195176017]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 7 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 7) (nx := s17_x_4) (decHints s17_P 23 [1274907183751918048,65020206384896]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 12172289627275438316
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s18_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 17994658843979276
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (5787213827046133840,5,[1,3,4],false) := mkSlice (w := 4) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (1085102592571150095,5,[1,0,4,3],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (281470681808895,4,[3,1,0,2],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (23925738098196565,3,[4,1,2],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (3472328296227680304,4,[0,4,3],false) := mkSlice (w := 4) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (47851476196393130,3,[4,1,2],false) := mkSlice (w := 1) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(723401728380766730,4,[1,3,4],false),(217020518514230019,4,[0,4,3],false),(5787213827046133840,5,[1,3,4],false),(17361641481138401520,6,[0,3,1,4],false),(1085102592571150095,5,[1,0,4,3],false),(4919131752989213764,3,[4,2,3],true),(9838263505978427528,3,[4,2,3],true),(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(281470681808895,4,[3,1,0,2],false),(23925738098196565,3,[4,1,2],false),(3472328296227680304,4,[0,4,3],false),(47851476196393130,3,[4,1,2],false)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[]),(7,[]),(8,[]),(2,[(3,1,2)]),(9,[]),(10,[]),(8,[(1,0,2)]),(11,[]),(12,[]),(3,[(0,1,3)]),(8,[(1,2,3)]),(7,[(1,2,3)]),(3,[(1,1,3)]),(3,[(2,1,3)]),(8,[(3,2,3)]),(7,[(3,2,3)]),(3,[(3,1,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,9,10,13,14,15,16,17,18,20,21],[1,4,5,6,7,8,12,22,23,25,26,28,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,512,1024,8192,16384,32768,65536,131072,262144,1048576,2097152]
def s19_QM : List Nat := [2,16,32,64,128,256,4096,4194304,8388608,33554432,67108864,268435456,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 24 24 8191 12 13 8192 (ofL [4504149450301441,144132782409646112,8389632]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,11,4,8,3,7,5,9,12,0,6,14,24,27,28,17],[25,26,29,31,18,2,30,32,33,15,36,37,38,19,21,22],[23,10,13,34,35,16,39,20]]
def s19_d_3 : List (List Nat) := [[w70,w1,w107,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w1,w3,w107,w0,w37],[w1,w4,w107,w0,w118],[w70,w1,w4,w107,w0],[w1,w24,w27,w3,w37],[w70,w1,w24,w3,w37],[w1,w4,w3,w271,w0],[w1,w272,w4,w3,w0],[w70,w180,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 2 [3611]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 8 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w1,w4,w3,w107,w0],[w1,w24,w3,w0,w37],[w1,w24,w4,w27,w3,w0],[w1,w24,w4,w3,w0,w118],[w70,w1,w24,w4,w3,w0],[w46,w1,w24,w4,w3,w0],[w273,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w274],[w1,w4,w2,w27,w3,w37],[w70,w1,w4,w2,w3,w37],[w180,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w275,w0],[w70,w32,w1,w4,w2,w3],[w140,w1,w4,w3,w0,w118],[w140,w46,w1,w4,w3,w0],[w1,w2,w3,w276,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 8) (nx := s19_x_4) (decHints s19_P 91 [12988393117617597193,7379893460131324417,2861351483821391899,13164790910918404870,4251445822890206611,5774867664648419211,461760895079859609]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 16 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w1,w24,w4,w3,w0],[w1,w4,w2,w3,w277,w0],[w278,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w37],[w32,w1,w4,w2,w3,w0],[w140,w1,w4,w3,w0],[w1,w4,w2,w27,w3,w0],[w1,w4,w2,w3,w0,w118],[w70,w1,w4,w2,w3,w0],[w46,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 16) (nx := s19_x_5) (decHints s19_P 376 [6166933526511768149,6574697875171853381,558560375289065472,3316522237354719840,811283459249038854,3996508395568238596,10020511508506653190,792739089322737686,519663723446165504,2308956902922388912,14296918683098031136,801661836850180104,11970013766304793668,6195563351809982481,6133379617049957714,14437983320532409945,9741628041857801344,1157631907090313496,1736282934225412555,13021236629886538113,198922868245109561,1261434661343774214,2334557268742473857,9866062426412696648,9333987149168217784,4756188454033232664,1424479727192944932,423388309211057]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 10 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 10) (nx := s19_x_6) (decHints s19_P 33 [1964470432411039539,4877445704170799588,989869134414379806]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 777135643326738624
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s20_B s11_B s11_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[1,3,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[6,12,19,22,25],[2,3,4,17,18,24,28,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [64,4096,524288,4194304,33554432]
def s20_QM : List Nat := [4,8,16,131072,262144,16777216,268435456,536870912,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 5 9 512 68853957121 35184372088831 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [118752]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 48128544536722600
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[3,5,10,12,17],[1,2,4,8,16,25,26,28])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32,1024,4096,131072]
def s21_QM : List Nat := [2,4,16,256,65536,33554432,67108864,268435456]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 5 8 256 4311810305 1099511627775 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2272]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 9838298793429739680
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[5,13,23,27],[1,3,4,9,21,25,26,29])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [32,8192,8388608,134217728]
def s22_QM : List Nat := [2,8,16,512,2097152,33554432,67108864,536870912]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 4 8 256 16843009 4294967295 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_4 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12306273760625339080
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12153223082033081344
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s24_B s18_B s18_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,4,[1,0,3,4],false),(17361641481138401520,4,[0,3,1,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[10,13,14,19,21,27,29],[2,5,8,9,12,17,18,25,26])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [1024,8192,16384,524288,2097152,134217728,536870912]
def s24_QM : List Nat := [4,32,256,512,4096,131072,262144,33554432,67108864]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3]]
def s24_d_4 : List (List Nat) := [[w70,w1,w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 1) (nx := s24_x_4) (decHints s24_P 6 [3277072]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 272696235419815880
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[3,6,9,10,15,19,23,24],[1,2,13,18,26,28,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,64,512,1024,32768,524288,8388608,16777216]
def s25_QM : List Nat := [2,4,8192,262144,67108864,268435456,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 127 8 7 128 567382630219905 72057594037927935 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [135136]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 1925881177268951738
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s26_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 767875453316237992
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s27_B s13_B s13_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,128,512,2048]
def s27_QM : List Nat := [1,2,4,16,64,256,1024,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [2016]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 550271072652686496
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1080880403494997760,3,[4,1,0],false) := mkSlice (w := 8) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (12297829382473034410,5,[2,1,4,3],false) := mkSlice (w := 1) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (6148914691236517205,5,[3,1,2,4],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (1085102592571150095,5,[3,4,0,1],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s28_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (12249977906276641280,4,[2,1,4],false) := mkSlice (w := 9) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (14699973487531969536,3,[4,0,2],true) := mkSlice (w := 10) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_14 : SliceProp true s28_R s28_T (225176545447116,3,[2,3,0],false) := mkSlice (w := 2) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_15 : SliceProp true s28_R s28_T (14757170082422194176,5,[0,2,3],false) := mkSlice (w := 18) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_16 : SliceProp true s28_R s28_T (12297641735351828480,3,[3,1,2],true) := mkSlice (w := 17) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_17 : SliceProp true s28_R s28_T (281470681808895,4,[2,3,1,0],false) := mkSlice (w := 0) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_18 : SliceProp true s28_R s28_T (1085086035472220160,3,[3,0,1],false) := mkSlice (w := 16) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_19 : SliceProp true s28_R s28_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s28_B s5_B s5_L (by decide +kernel)
def s28_Z : List SliceD := [(1080880403494997760,3,[4,1,0],false),(1229782938247303441,4,[3,2,4],false),(12297829382473034410,5,[2,1,4,3],false),(6148914691236517205,5,[3,1,2,4],false),(18374966859414961920,6,[1,0,2,4],false),(1085102592571150095,5,[3,4,0,1],false),(18446462603027742720,6,[0,1,2,3],false),(3689348814741910323,6,[0,3,2,4],false),(14757395258967641292,6,[2,0,3,4],false),(6124988953138320640,4,[1,2,4],false),(3472328296227680304,3,[0,3,4],false),(2459565876494606882,4,[2,4,3],false),(12249977906276641280,4,[2,1,4],false),(14699973487531969536,3,[4,0,2],true),(225176545447116,3,[2,3,0],false),(14757170082422194176,5,[0,2,3],false),(12297641735351828480,3,[3,1,2],true),(281470681808895,4,[2,3,1,0],false),(1085086035472220160,3,[3,0,1],false),(13889313184910721216,3,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_19
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[(1,0,1)]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(12,[]),(5,[(2,0,2)]),(4,[(1,0,2)]),(9,[(1,0,1)]),(8,[(0,1,2)]),(8,[(3,1,2)]),(15,[(3,0,2)]),(11,[(0,1,2)]),(18,[]),(7,[(0,1,3)]),(4,[(2,0,2)]),(1,[(0,0,2)]),(4,[(3,2,3)]),(19,[]),(6,[(3,2,3)]),(15,[(3,1,2)]),(4,[(1,2,3)]),(6,[(0,0,3)]),(7,[(0,1,2)]),(8,[(0,0,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[5,10,12,13,14,15,17,21,23,24,25,26],[1,2,3,4,8,9,11,16,18,19,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [32,1024,4096,8192,16384,32768,131072,2097152,8388608,16777216,33554432,67108864]
def s28_QM : List Nat := [2,4,8,16,256,512,2048,65536,262144,524288,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 38 38 65535 12 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[3,5,4,6,2,15,1,7,8,9,10,11,18,17,0,26],[19,14,20,16,43,39,42,30,13,38,40,41,27,24,28,31],[45,46,47,48,49,50,51,52,62,12,21,23,25,44,35,55],[56,57,58,66,22,29,32,33,34,53,54,59,60,36,37,61],[63,64,65,67,68,69]]
def s28_d_5 : List (List Nat) := [[w1,w2,w73,w75,w0],[w138,w95,w1,w4,w2,w0],[w181,w30,w1,w4,w2,w0],[w30,w1,w4,w139,w2,w0],[w39,w30,w1,w4,w2,w27],[w67,w39,w1,w2,w27,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 9 [73555928635]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 6 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w279,w1,w4,w2,w3,w0],[w1,w2,w9,w75,w3,w0],[w1,w4,w2,w42,w3,w0],[w1,w4,w2,w73,w0],[w1,w4,w2,w33,w3,w0],[w20,w1,w2,w75,w3,w0],[w1,w82,w4,w2,w3,w0],[w95,w1,w2,w75,w3,w0],[w95,w1,w4,w45,w2,w3,w0],[w39,w95,w1,w4,w2,w3,w0],[w30,w1,w2,w75,w3,w0],[w30,w1,w4,w117,w2,w0],[w30,w1,w4,w45,w2,w3,w0],[w39,w30,w1,w4,w2,w3,w0],[w30,w1,w4,w2,w27,w0],[w1,w4,w2,w16,w3,w0],[w1,w4,w2,w280,w3,w0],[w52,w1,w2,w75,w3,w0],[w67,w52,w1,w2,w3,w0],[w67,w39,w1,w2,w3,w0],[w67,w1,w2,w27,w3,w0],[w4,w2,w281,w3,w0],[w136,w4,w2,w3,w0],[w181,w1,w4,w2,w3,w0],[w282,w1,w4,w2,w3,w0],[w1,w4,w2,w283,w3,w0],[w138,w1,w4,w2,w3,w0],[w1,w4,w139,w2,w3,w0],[w39,w1,w4,w2,w27,w3],[w1,w4,w2,w27,w3,w41,w0],[w1,w4,w2,w3,w41,w0],[w178,w1,w4,w2,w27,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 6) (nx := s28_x_5) (decHints s28_P 676 [10532023096222090032,13407521830497817056,13747106428329636016,4914606648769691056,3472469619043776180,12804931873846507696,11017752363036933633,217019310063377182,3920513734124463792,1590052771194446900,17004578975192086663,7017657570518545750,3492690238281851297,12804262898220276483,6969017543896471137,15060512273639828309,1202654730972213865,6128104952767910074,971470641953814123,11025287495879961723,2458503161696684315,10675138659047766875,4108183369507979849,14461571641760657555,3472277699508417970,2491250013015406240,838517272570245961,12804213438812752519,819711214557967026,7734265057524164107,1911645731352060321,6170232369321828842,6163043161114517819,5450404849905612453,14347471523434287441,12474192562450996305,12818717153244617237,16230486938449362451,1157390545737965125,8089592932481754686,12760019506335786888,9728971786617233340,766371375768808312,3653765617367299076,4255386054777610802,3103316746162340928,16270868910472637218,8678661555476411057,2455221225302308024,2455364880676600481,1852593303009241874,4621556208467357995,3594640913219430976,3103606986524271154,43]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 32 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w66,w1,w4,w2,w3,w0],[w1,w4,w2,w9,w3,w0],[w20,w1,w4,w2,w3,w0],[w80,w1,w4,w2,w3,w0],[w95,w1,w4,w2,w3,w0],[w30,w1,w4,w2,w3,w0],[w7,w1,w4,w2,w3,w0],[w28,w1,w4,w2,w3,w0],[w1,w2,w75,w3,w0],[w67,w1,w2,w3,w0],[w1,w4,w117,w2,w3,w0],[w52,w1,w4,w2,w3,w0],[w1,w4,w45,w2,w3,w0],[w39,w1,w4,w2,w3,w0],[w1,w4,w2,w27,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 32) (nx := s28_x_6) (decHints s28_P 839 [33496074266112480,217017245732306948,1578017000294441195,1154051810766231854,4629772642247959552,5136433719706038449,200159983438696,4774295685905363345,13338329712405726274,288354073364783249,216173645404316190,7011551565867694851,11644366423687521947,5208558410039159201,4734448846451509108,4899987038960567108,13131955570938740992,10499545545267612512,31666486517049627,3472275450695254448,6658059693331448240,4425945664741844582,5136434845951622205,3761706493548972356,207731007791579284,2170929318472672260,10064452431964233910,6292429309059710091,4504617535101016,3882136220684263456,2202791480913711166,6365984683421045475,2613235970321172340,289358359926256676,3337362921762075652,13452637129592123875,2186717210930702361,6190231037461337975,13120686761686853406,1572103787388472160,1986572579430559061,4688512198705758465,1986572991087088097,2585489985322975601,1288646270943104798,16230449754252972306,8793631989221105186,4313500740811917962,10456111184983864227,11609032688738081051,2651015588827486797,80591877155401249,14101815802051232065,9615595895742864954,1239392794995659237,16365539069862682913,5423095135568257811,15864830425141106512,16515041847368921675,2178559955672607249,4186678471026987493,10500457343249890865,14042858814749477147,9616689138323306812,1086129670159762805,3594677530274009336,37614823574830]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 15 = s28_d_7.length := rfl
def s28_d_8 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 15) (nx := s28_x_7) (decHints s28_P 42 [2502608292995102855,9783908044108934555,12437854257855039367,9442212915]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T : Nat := 47475297190718088
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s29_B s15_B s15_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[3,7,9,11,19,21],[1,2,5,8,17,20,25,27,29])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,128,512,2048,524288,2097152]
def s29_QM : List Nat := [2,4,32,256,131072,1048576,33554432,134217728,536870912]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 511 6 9 512 35253226045953 18014398509481983 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [3552]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 6147477515578902536
def s30_R : List Nat := [0,1,2,3,4,5]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,18,26),(4,6,22),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (216176080698999552,4,[5,0,4],false) := mkSlice (w := 8) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (57421771422302208,5,[2,4,0],false) := mkSlice (w := 34) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (67555025218437360,6,[4,1,5,0],false) := mkSlice (w := 4) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (45036683478958240,5,[1,4,5],false) := mkSlice (w := 5) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (71777214294589695,9,[1,2,4,5,0],false) := mkSlice (w := 0) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (864704322795998208,4,[0,4,5],false) := mkSlice (w := 10) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (57421771435671756,6,[4,2,0,5],false) := mkSlice (w := 2) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (1080880403494997760,6,[1,5,0,4],false) := mkSlice (w := 8) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (868082073854803968,4,[3,0,4],false) := mkSlice (w := 34) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (18446744069414584320,8,[3,2,1,4,0],false) := mkSlice (w := 32) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (47851476196393130,6,[1,2,4,5],false) := mkSlice (w := 1) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (1085102592571150095,7,[3,1,0,5,4],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (18446462603027742720,6,[1,2,3,5,0],false) := mkSlice (w := 16) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (4294967295,5,[1,4,0,3,2],false) := mkSlice (w := 0) s30_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (12249977906276641280,6,[1,2,4,5],false) := mkSlice (w := 9) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_15 : SliceProp true s30_R s30_T (217020518463700992,4,[3,0,4],false) := mkSlice (w := 32) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_16 : SliceProp true s30_R s30_T (14757395255531667456,6,[3,4,2,0],false) := mkSlice (w := 34) s30_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_17 : SliceProp true s30_R s30_T (6148914691236517205,6,[4,2,3,5,1],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_18 : SliceProp true s30_R s30_T (71777214277877760,6,[2,1,4,0],false) := mkSlice (w := 32) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_19 : SliceProp true s30_R s30_T (11529390970613309440,5,[1,4,5],false) := mkSlice (w := 13) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_20 : SliceProp true s30_R s30_T (3674993371027341312,4,[2,0,4],false) := mkSlice (w := 40) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_21 : SliceProp true s30_R s30_T (17294086455919964160,6,[4,1,5,0],false) := mkSlice (w := 12) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_22 : SliceProp true s30_R s30_T (14757395258967641292,7,[3,4,2,0,5],false) := mkSlice (w := 2) s30_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_23 : SliceProp true s30_R s30_T (18374966859414961920,9,[1,2,4,5,0],false) := mkSlice (w := 8) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_24 : SliceProp true s30_R s30_T (3689348814741910323,6,[5,2,3,0,4],false) := mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_25 : SliceProp true s30_R s30_T (18374966855136706560,6,[2,1,4,0],false) := mkSlice (w := 40) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_26 : SliceProp true s30_R s30_T (14699973484109365248,4,[4,2,0],false) := mkSlice (w := 42) s30_B s16_B s16_L (by decide +kernel)
def s30_Z : List SliceD := [(216176080698999552,4,[5,0,4],false),(57421771422302208,5,[2,4,0],false),(67555025218437360,6,[4,1,5,0],false),(45036683478958240,5,[1,4,5],false),(71777214294589695,9,[1,2,4,5,0],false),(864704322795998208,4,[0,4,5],false),(57421771435671756,6,[4,2,0,5],false),(1080880403494997760,6,[1,5,0,4],false),(868082073854803968,4,[3,0,4],false),(18446744069414584320,8,[3,2,1,4,0],false),(47851476196393130,6,[1,2,4,5],false),(1085102592571150095,7,[3,1,0,5,4],false),(18446462603027742720,6,[1,2,3,5,0],false),(4294967295,5,[1,4,0,3,2],false),(12249977906276641280,6,[1,2,4,5],false),(217020518463700992,4,[3,0,4],false),(14757395255531667456,6,[3,4,2,0],false),(6148914691236517205,6,[4,2,3,5,1],false),(71777214277877760,6,[2,1,4,0],false),(11529390970613309440,5,[1,4,5],false),(3674993371027341312,4,[2,0,4],false),(17294086455919964160,6,[4,1,5,0],false),(14757395258967641292,7,[3,4,2,0,5],false),(18374966859414961920,9,[1,2,4,5,0],false),(3689348814741910323,6,[5,2,3,0,4],false),(18374966855136706560,6,[2,1,4,0],false),(14699973484109365248,4,[4,2,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_26
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(2,[]),(3,[(0,1,2)]),(3,[(3,1,2)]),(4,[]),(5,[]),(1,[]),(2,[(3,0,1),(3,4,2)]),(6,[]),(2,[(0,0,2),(1,4,1)]),(1,[(2,1,2)]),(7,[]),(8,[(0,0,2)]),(2,[(0,0,2),(3,4,1)]),(9,[]),(3,[]),(3,[(2,1,2)]),(10,[(0,0,2)]),(3,[(0,0,1)]),(11,[]),(8,[]),(12,[(1,1,4)]),(10,[(2,0,2),(3,4,3)]),(10,[(0,2,3),(1,4,0)]),(10,[(0,2,3),(3,4,0)]),(13,[]),(14,[(0,2,3),(1,4,0)]),(15,[]),(16,[]),(12,[]),(3,[(0,1,2),(3,3,0)]),(3,[(0,1,2),(1,3,0)]),(6,[(0,0,2),(1,4,1)]),(17,[(2,3,4)]),(9,[(0,3,4),(1,5,1)]),(18,[]),(17,[]),(3,[(2,0,1),(3,3,2)]),(19,[(2,0,1),(3,3,2)]),(20,[]),(21,[(0,0,2),(1,4,1)]),(21,[(0,0,2),(3,4,1)]),(22,[(0,1,3),(1,5,2)]),(6,[(0,0,2),(3,4,1)]),(19,[(3,1,2)]),(19,[]),(19,[(0,0,1)]),(1,[(0,1,2),(3,3,0)]),(19,[(2,0,1)]),(21,[(0,0,2)]),(22,[]),(23,[]),(9,[(0,3,4)]),(9,[(2,2,3),(0,3,4)]),(10,[]),(14,[]),(14,[(0,0,2)]),(12,[(2,2,4)]),(12,[(1,2,4)]),(6,[(3,0,2)]),(6,[(0,0,2)]),(9,[(2,3,4)]),(16,[(2,1,3)]),(16,[(0,1,3)]),(3,[(1,0,2),(0,3,1)]),(12,[(1,1,2)]),(2,[(3,0,1),(1,4,2)]),(16,[(0,1,3),(1,4,2)]),(12,[(1,0,3),(1,1,2)]),(12,[(2,0,3),(1,1,2)]),(14,[(0,2,3)]),(14,[(0,2,3),(3,4,0)]),(1,[(3,1,2)]),(1,[(1,1,2)]),(7,[(0,1,3)]),(4,[(0,0,4),(1,5,2)]),(24,[]),(4,[(0,0,4),(3,5,2)]),(22,[(2,1,3)]),(25,[]),(16,[(1,1,3)]),(22,[(0,1,3)]),(9,[(1,3,4)]),(16,[(3,1,3)]),(11,[(0,2,4)]),(9,[(1,1,4),(0,3,4)]),(12,[(2,1,4)]),(14,[(3,2,3)]),(10,[(2,0,2)]),(10,[(1,0,2)]),(3,[(1,1,2)]),(14,[(2,2,3)]),(9,[(2,3,4),(1,1,4)]),(9,[(0,1,2),(1,1,4)]),(14,[(3,0,3)]),(10,[(3,0,3)]),(3,[(3,0,2)]),(2,[(1,0,1)]),(3,[(1,0,1)]),(21,[]),(10,[(3,0,2)]),(2,[(3,0,1)]),(9,[(1,1,4),(0,5,3)]),(3,[(3,0,1)]),(2,[(0,1,2)]),(10,[(0,0,3)]),(2,[(3,1,2)]),(9,[(1,1,4),(2,5,3)]),(14,[(1,2,3)]),(9,[(1,1,4),(3,5,3)]),(26,[]),(12,[(1,0,3)]),(12,[(2,0,3)]),(9,[(3,1,4),(1,5,3)]),(9,[(3,1,4),(2,5,3)]),(9,[(3,1,4),(3,5,3)]),(21,[(3,0,2)]),(9,[(3,1,4),(0,5,3)]),(21,[(2,0,2)]),(9,[(3,1,4),(0,3,4)]),(3,[(2,0,1)]),(19,[(2,1,2)]),(9,[(3,1,4),(2,3,4)]),(19,[(3,0,2)]),(7,[(2,1,3)]),(19,[(1,0,1)]),(9,[(0,3,4),(3,5,2)]),(9,[(1,3,4),(0,3,4)]),(21,[(0,0,1)]),(21,[(2,0,1)]),(21,[(0,1,2)]),(3,[(0,0,2)]),(9,[(0,3,4),(3,5,1)]),(9,[(0,3,4),(0,1,2)]),(9,[(3,3,4)]),(7,[(0,2,3)]),(3,[(2,0,2)]),(22,[(3,1,3)]),(9,[(2,2,3),(2,3,4)]),(22,[(1,1,3)]),(9,[(2,2,3),(1,3,4)]),(9,[(2,2,3),(3,3,4)]),(9,[(3,3,4),(0,1,2)]),(16,[(3,1,3),(2,1,3)]),(7,[(2,2,3)]),(11,[(2,2,4)]),(10,[(2,0,3)]),(14,[(3,0,2)]),(9,[(3,3,4),(2,3,4)]),(23,[(0,3,4),(3,5,2)]),(4,[(0,3,4),(3,5,2)]),(9,[(2,3,4),(3,5,2)]),(9,[(2,3,4),(0,1,2)]),(3,[(1,0,2)]),(9,[(0,1,2),(1,5,3)]),(10,[(2,0,2),(1,4,3)]),(7,[(0,1,2)]),(7,[(3,2,3)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(7,[(2,1,2)]),(9,[(3,3,4),(0,3,4)]),(9,[(2,2,3)]),(4,[(0,0,2),(0,5,4)]),(23,[(0,0,4),(1,5,2)]),(23,[(0,0,4),(3,5,2)]),(23,[(3,0,4),(1,5,2)]),(23,[(3,0,4),(3,5,2)]),(9,[(3,1,4)]),(9,[(1,1,4)]),(23,[(3,2,4),(0,2,4)]),(4,[(3,2,4),(0,2,4)]),(23,[(0,2,4),(1,5,0)]),(4,[(0,2,4),(3,5,0)]),(23,[(0,2,4),(3,5,0)]),(23,[(0,2,4),(3,5,1)]),(4,[(0,2,4),(3,5,1)]),(23,[(0,3,4),(0,5,2)]),(4,[(0,2,3),(0,5,4)]),(23,[(0,2,4),(3,5,3)]),(4,[(0,2,4),(3,5,3)]),(23,[(0,0,2),(0,2,4)]),(4,[(0,0,2),(0,2,4)]),(23,[(1,0,2),(0,2,4)]),(23,[(2,0,2),(0,2,4)]),(4,[(2,0,2),(0,2,4)]),(23,[(3,0,2),(0,2,4)]),(23,[(0,0,3),(0,2,4)]),(23,[(3,0,3),(0,2,4)]),(23,[(2,1,2),(0,2,4)]),(23,[(0,2,3),(0,2,4)]),(4,[(0,2,3),(0,2,4)]),(23,[(3,2,3),(0,2,4)]),(4,[(3,2,3),(0,2,4)]),(14,[(0,0,3)]),(23,[(3,2,4),(1,5,0)]),(4,[(3,2,4),(3,5,0)]),(23,[(3,2,4),(3,5,0)]),(23,[(3,2,3),(0,5,4)]),(4,[(3,2,3),(0,5,4)]),(23,[(3,2,4),(3,5,3)]),(4,[(3,2,4),(3,5,3)]),(23,[(3,2,4),(0,0,2)]),(4,[(3,2,4),(0,0,2)]),(23,[(3,2,4),(3,0,2)]),(23,[(0,0,3),(3,2,4)]),(23,[(3,0,3),(3,2,4)]),(23,[(3,2,4),(0,2,3)]),(4,[(3,2,4),(0,2,3)]),(23,[(0,3,4),(1,5,2)]),(4,[(0,3,4),(1,5,2)]),(9,[(0,1,2)]),(23,[(3,0,3),(0,3,4)]),(23,[(2,1,2),(0,3,4)]),(4,[(0,0,1),(1,5,2)]),(4,[(0,0,1),(3,5,2)]),(4,[(0,0,2),(3,5,4)]),(23,[(0,0,2),(3,5,4)]),(4,[(2,0,2),(0,0,2)]),(23,[(0,0,2),(1,0,2)]),(23,[(0,0,2),(1,1,2)]),(23,[(1,0,2),(0,5,4)]),(23,[(2,0,2),(3,5,4)]),(4,[(2,0,2),(3,5,4)]),(4,[(2,0,2),(3,5,3)]),(23,[(2,0,2),(3,5,3)]),(23,[(2,0,2),(3,0,2)]),(9,[(3,1,3)]),(23,[(3,0,2),(3,5,4)]),(23,[(3,0,2),(1,1,2)]),(23,[(0,0,3),(1,1,2)]),(23,[(3,0,3),(1,1,2)]),(23,[(3,0,3),(0,2,3)]),(4,[(0,1,2),(3,5,0)]),(4,[(0,1,2),(3,5,3)]),(4,[(0,1,2),(0,2,3)]),(4,[(3,2,3),(0,1,2)]),(9,[(1,1,3)]),(23,[(0,2,3),(1,1,2)]),(4,[(2,1,2),(3,5,4)]),(4,[(2,1,2),(3,5,0)]),(4,[(2,1,2),(3,5,3)]),(4,[(2,1,2),(0,2,3)]),(23,[(2,1,2),(0,2,3)]),(4,[(0,1,3),(1,5,2)]),(4,[(0,1,3),(3,5,2)]),(23,[(0,2,3),(0,5,4)]),(23,[(0,2,3),(3,5,4)]),(4,[(0,2,3),(3,5,4)]),(23,[(0,2,3),(1,5,0)]),(23,[(0,2,3),(3,5,0)]),(4,[(0,2,3),(3,5,0)]),(4,[(0,2,3),(0,5,1)]),(23,[(0,2,3),(1,5,1)]),(4,[(0,2,3),(3,5,1)]),(23,[(0,2,3),(3,5,1)]),(23,[(3,2,3),(0,2,3)]),(4,[(3,2,3),(0,2,3)]),(23,[(3,2,3),(3,5,4)]),(4,[(3,2,3),(3,5,4)]),(4,[(3,2,3),(3,5,1)]),(23,[(0,0,4)]),(4,[(0,0,4)]),(23,[(3,0,4)]),(4,[(3,2,4)]),(23,[(0,2,4)]),(4,[(0,2,4)]),(23,[(3,2,4)]),(23,[(0,3,4)]),(4,[(0,3,4)]),(4,[(0,0,1)]),(23,[(0,0,2)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(23,[(1,0,2)]),(23,[(2,0,2)]),(23,[(3,0,2)]),(23,[(0,0,3)]),(23,[(3,0,3)]),(4,[(0,1,2)]),(23,[(1,1,2)]),(4,[(2,1,2)]),(23,[(2,1,2)]),(4,[(0,1,3)]),(23,[(0,2,3)]),(4,[(0,2,3)]),(23,[(3,2,3)]),(4,[(3,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,11,19,22,23,26,27,30,31,33,35,36,37,41,43,44,45,52,54,56,58,60,62],[1,2,4,5,6,7,9,10,12,14,15,17,18,20,24,25,28,29,32,34,38,39,40,42,46,47,48,49,50,51,53,55,57,59,61,63])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,2048,524288,4194304,8388608,67108864,134217728,1073741824,2147483648,8589934592,34359738368,68719476736,137438953472,2199023255552,8796093022208,17592186044416,35184372088832,4503599627370496,18014398509481984,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def s30_QM : List Nat := [2,4,16,32,64,128,512,1024,4096,16384,32768,131072,262144,1048576,16777216,33554432,268435456,536870912,4294967296,17179869184,274877906944,549755813888,1099511627776,4398046511104,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 289 289 68719476735 23 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[55,29,28,2,20,30,16,51,0,77,37,15,9,26,6,7],[12,5,52,3,56,4,80,36,40,21,53,19,135,100,62,18],[104,17,46,25,14,82,85,96,22,101,83,64,89,10,24,138],[35,106,34,1,71,121,84,98,63,90,11,102,79,107,91,99],[23,105,140,151,88,75,146,8,97,81,31,43,113,32,228,61],[73,163,170,169,54,139,78,150,292,50,289,38,74,125,238,299],[60,103,112,293,116,290,298,300,302,340,68,132,295,296,316,317],[338,339,341,342,343,381,117,472,473,145,294,320,323,324,326,49],[328,331,399,86,122,142,160,225,297,301,311,312,313,314,334,352],[361,371,372,87,111,133,456,532,304,41,42,318,319,44,322,325],[335,337,344,345,346,350,354,360,362,364,366,369,370,373,374,375],[385,407,413,423,474,475,480,136,158,182,291,27,303,307,309,310],[315,330,332,336,347,348,349,363,365,367,368,377,378,379,382,383],[389,392,397,398,72,401,406,408,415,416,420,421,424,434,95,109],[120,126,435,440,451,466,469,476,305,308,321,329,333,351,357,359],[376,380,384,390,393,394,395,396,400,405,409,410,411,414,417,418],[422,425,426,428,429,431,432,433,76,92,436]]
def s30_d_4 : List (List Nat) := [[w284,w24,w9,w3,w0],[w22,w9,w3,w61,w55],[w182,w1,w34,w4,w0],[w8,w12,w1,w2,w31],[w8,w12,w2,w57,w0],[w8,w12,w1,w41,w0],[w8,w182,w1,w0,w5],[w285,w1,w4,w0,w17],[w8,w286,w1,w0,w5],[w8,w287,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 10 = s30_d_4.length := rfl
def s30_d_5_0 : List (List Nat) := [[w141,w4,w96,w3,w0,w5],[w23,w24,w9,w3,w0,w55],[w83,w12,w24,w9,w3,w0],[w8,w12,w2,w9,w3,w0],[w22,w4,w9,w3,w61,w5],[w22,w24,w9,w3,w0,w55],[w25,w9,w3,w0,w61,w55],[w288,w1,w2,w3,w0,w5],[w76,w22,w4,w2,w3,w5],[w289,w1,w2,w3,w0,w5],[w8,w20,w12,w2,w3,w0],[w1,w34,w16,w3,w0,w55],[w1,w142,w34,w4,w2,w0],[w36,w34,w4,w2,w3,w0],[w119,w1,w34,w4,w2,w0],[w7,w1,w34,w4,w2,w31],[w7,w34,w4,w2,w57,w0],[w7,w1,w34,w4,w41,w0],[w7,w143,w34,w4,w2,w0],[w38,w1,w290,w3,w0,w5],[w38,w1,w16,w3,w144,w5],[w36,w4,w2,w3,w0,w145],[w38,w7,w14,w2,w57,w5],[w38,w7,w1,w14,w41,w5],[w1,w34,w4,w41,w0],[w8,w12,w1,w16,w3,w0],[w8,w1,w16,w3,w0,w183],[w1,w16,w3,w0,w17,w55],[w8,w1,w16,w3,w0,w17],[w21,w1,w16,w3,w144,w5],[w8,w1,w16,w3,w0,w55],[w18,w12,w1,w4,w31,w5],[w120,w18,w53,w1,w0,w5],[w120,w18,w12,w1,w3,w0],[w18,w12,w4,w57,w0,w5],[w8,w18,w12,w1,w3,w0],[w18,w7,w14,w4,w57,w5],[w18,w53,w1,w4,w0,w17],[w21,w18,w7,w4,w57,w5],[w8,w18,w53,w1,w0,w5],[w18,w291,w1,w4,w0,w5],[w84,w1,w41,w0,w5],[w11,w23,w1,w4,w2,w31],[w35,w121,w1,w4,w0,w5],[w35,w23,w1,w4,w31,w5],[w8,w12,w1,w2,w97,w0],[w8,w53,w12,w1,w2,w0],[w12,w1,w29,w4,w2,w31],[w35,w12,w1,w4,w31,w5],[w8,w12,w1,w2,w47,w0],[w8,w30,w12,w1,w2,w0],[w8,w12,w1,w2,w26,w0],[w8,w52,w12,w1,w2,w0],[w8,w12,w1,w2,w27,w0],[w8,w46,w12,w1,w2,w0],[w12,w1,w4,w2,w31,w6],[w12,w4,w2,w57,w6,w0],[w12,w1,w4,w41,w6,w0],[w36,w4,w2,w3,w0,w292],[w36,w293,w4,w2,w3,w0],[w36,w294,w4,w3,w0,w5],[w36,w4,w295,w3,w0,w5],[w296,w4,w2,w3,w0,w5],[w297,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 10) (nx := s30_x_4) (decHints s30_P 21 [17868173264907534111,9438735215674034317,68669690277396287]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w36,w4,w298,w3,w0,w5],[w36,w4,w2,w3,w144,w5],[w62,w7,w14,w4,w41,w5],[w119,w1,w4,w2,w0,w17],[w7,w1,w4,w2,w31,w17],[w119,w1,w2,w0,w13,w5],[w7,w1,w2,w31,w13,w5],[w7,w143,w2,w0,w13,w5],[w8,w299,w1,w2,w0,w5],[w8,w1,w2,w300,w0,w5],[w8,w119,w1,w2,w0,w5],[w8,w7,w1,w2,w31,w5],[w8,w7,w2,w57,w0,w5],[w8,w7,w1,w41,w0,w5],[w8,w7,w143,w2,w0,w5],[w11,w1,w4,w2,w31,w54],[w1,w2,w184,w0,w13,w5],[w19,w1,w2,w31,w13,w5],[w8,w1,w2,w184,w0,w5],[w19,w8,w1,w2,w31,w5],[w11,w22,w1,w4,w2,w301],[w185,w122,w1,w4,w0,w5],[w22,w1,w2,w3,w61,w55],[w11,w22,w1,w4,w2,w302],[w35,w185,w1,w4,w0,w5],[w48,w1,w303,w2,w3,w0],[w48,w1,w304,w3,w0,w5],[w48,w98,w1,w2,w0,w5],[w1,w4,w2,w305,w0,w17],[w99,w4,w2,w57,w0,w17],[w99,w1,w4,w41,w0,w17],[w8,w1,w142,w2,w0,w17],[w8,w1,w2,w57,w0,w17],[w8,w1,w41,w0,w17],[w15,w11,w98,w4,w2,w0],[w15,w11,w1,w4,w2,w31],[w11,w1,w4,w31,w6,w43],[w85,w1,w4,w41,w6,w0],[w108,w4,w2,w306,w0,w5],[w108,w63,w4,w41,w0,w5],[w100,w1,w142,w2,w0,w5],[w100,w1,w41,w0,w5],[w35,w1,w4,w123,w0,w5],[w15,w35,w98,w4,w0,w5],[w15,w35,w1,w4,w31,w5],[w84,w1,w41,w6,w0,w5],[w8,w1,w86,w3,w0,w55],[w121,w1,w2,w0,w13,w5],[w23,w1,w2,w31,w13,w5],[w8,w307,w1,w2,w0,w5],[w8,w1,w2,w308,w0,w5],[w8,w121,w1,w2,w0,w5],[w8,w23,w1,w2,w31,w5],[w8,w23,w2,w57,w0,w5],[w8,w23,w1,w41,w0,w5],[w49,w121,w1,w4,w0,w5],[w49,w23,w1,w4,w31,w5],[w1,w2,w123,w0,w13,w5],[w15,w98,w2,w0,w13,w5],[w15,w1,w2,w31,w13,w5],[w8,w1,w2,w123,w0,w5],[w15,w8,w98,w2,w0,w5],[w15,w8,w1,w2,w31,w5],[w15,w8,w1,w41,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 10) (nx := s30_x_4) (decHints s30_P 37 [5409940818878235576,9564536801037041471,10054404139232001039,18289672494774950795,25882492167772207]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_2 : List (List Nat) := [[w49,w1,w4,w123,w0,w5],[w15,w49,w98,w4,w0,w5],[w15,w49,w1,w4,w31,w5],[w1,w31,w6,w13,w43,w5],[w1,w31,w0,w13,w43,w5],[w1,w31,w13,w43,w5],[w10,w1,w2,w31,w6,w13],[w8,w1,w41,w6,w0,w17],[w8,w1,w31,w6,w43,w5],[w8,w1,w31,w0,w43,w5],[w8,w10,w1,w2,w31,w6],[w8,w1,w2,w309,w0,w5],[w8,w58,w2,w57,w0,w5],[w8,w58,w1,w41,w0,w5],[w109,w1,w41,w6,w0,w5],[w10,w1,w4,w31,w6,w43],[w64,w4,w41,w6,w0,w5],[w49,w10,w1,w4,w31,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_2 : LevelN true s30_T 5 s30_d_5_2 := levelStep_fast (nl := 10) (nx := s30_x_4) (decHints s30_P 13 [5420992341244444895,9490405732292271149]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := (s30_d_5_0 ++ (s30_d_5_1 ++ s30_d_5_2))
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append s30_l_5_0 (LevelN_append s30_l_5_1 s30_l_5_2))
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 146 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := [[w146,w1,w4,w2,w3,w6,w0],[w10,w1,w4,w2,w3,w0,w124],[w186,w1,w4,w2,w3,w0,w124],[w125,w1,w4,w2,w3,w6,w0],[w125,w1,w126,w4,w2,w3,w0],[w7,w34,w4,w2,w9,w3,w0],[w127,w7,w4,w9,w3,w0,w5],[w18,w12,w4,w9,w3,w0,w5],[w141,w7,w24,w4,w3,w0,w5],[w23,w24,w4,w9,w3,w0,w5],[w11,w23,w4,w2,w9,w3,w0],[w35,w23,w4,w9,w3,w0,w5],[w12,w24,w4,w9,w3,w0,w5],[w12,w29,w4,w2,w9,w3,w0],[w35,w12,w4,w9,w3,w0,w5],[w12,w4,w2,w9,w3,w6,w0],[w7,w4,w96,w9,w3,w0,w5],[w7,w24,w9,w3,w0,w5,w55],[w83,w7,w24,w9,w3,w0,w5],[w187,w7,w4,w2,w3,w0,w5],[w7,w4,w2,w9,w3,w0,w17],[w7,w188,w4,w2,w3,w0,w5],[w7,w128,w4,w9,w3,w0,w5],[w7,w2,w9,w3,w0,w13,w5],[w8,w7,w2,w9,w3,w0,w5],[w76,w7,w4,w2,w3,w0,w5],[w22,w122,w4,w9,w3,w0,w5],[w22,w24,w4,w9,w3,w0,w5],[w11,w22,w4,w2,w9,w3,w0],[w35,w22,w4,w9,w3,w0,w5],[w25,w4,w9,w3,w0,w61,w5],[w1,w9,w3,w0,w61,w5,w55],[w83,w1,w9,w3,w0,w61,w5],[w1,w24,w4,w77,w3,w6,w0],[w1,w4,w9,w3,w0,w147,w5],[w59,w24,w4,w9,w3,w0,w5],[w48,w1,w2,w9,w3,w0,w5],[w1,w14,w2,w189,w3,w0,w5],[w32,w1,w2,w190,w3,w0,w5],[w1,w4,w2,w42,w3,w0,w17],[w148,w11,w1,w4,w2,w3,w0],[w76,w11,w1,w4,w2,w3,w0],[w63,w4,w9,w3,w6,w0,w5],[w1,w191,w2,w192,w3,w0,w5],[w1,w4,w2,w42,w310,w3,w0],[w193,w194,w1,w2,w3,w0,w5],[w1,w2,w42,w311,w3,w0,w5],[w312,w1,w2,w42,w3,w0,w5],[w1,w2,w42,w3,w0,w13,w5],[w8,w1,w2,w42,w3,w0,w5],[w1,w2,w77,w3,w0,w13],[w23,w2,w9,w3,w0,w13,w5],[w8,w23,w2,w9,w3,w0,w5],[w49,w23,w4,w9,w3,w0,w5],[w76,w23,w4,w2,w3,w0,w5],[w76,w1,w2,w3,w0,w13,w5],[w8,w76,w1,w2,w3,w0,w5],[w64,w4,w9,w3,w6,w0,w5],[w1,w4,w2,w149,w3,w6,w0],[w11,w1,w4,w2,w3,w6,w78],[w1,w2,w3,w6,w78,w13,w5],[w8,w1,w2,w3,w6,w78,w5],[w1,w195,w2,w196,w3,w0,w5],[w137,w197,w1,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 146) (nx := s30_x_5) (decHints s30_P 89 [10046584085384011275,9197193901175914367,9436397983320802511,16939147878553141055,4576700723635274168,3252712802023424242,12887271097660939067,4412837465954701747,17199404469807955691,5712484041480747808,2898993832927671229,11729711]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w1,w4,w2,w33,w3,w0,w17],[w11,w1,w4,w2,w33,w3,w6],[w1,w2,w33,w313,w3,w0,w5],[w314,w1,w2,w33,w3,w0,w5],[w150,w1,w4,w2,w33,w3,w6],[w1,w2,w33,w3,w0,w13,w5],[w8,w1,w2,w33,w3,w0,w5],[w10,w1,w4,w2,w33,w3,w6],[w1,w2,w33,w3,w6,w13,w5],[w8,w1,w2,w33,w3,w6,w5],[w20,w12,w29,w4,w2,w3,w0],[w20,w12,w4,w2,w3,w6,w0],[w7,w4,w198,w2,w3,w0,w5],[w20,w7,w4,w2,w3,w0,w17],[w199,w7,w4,w2,w3,w0,w5],[w7,w4,w2,w3,w0,w87,w5],[w20,w7,w2,w3,w0,w13,w5],[w8,w20,w7,w2,w3,w0,w5],[w20,w11,w22,w4,w2,w3,w0],[w20,w48,w1,w2,w3,w0,w5],[w23,w4,w2,w3,w0,w87,w5],[w1,w2,w3,w0,w87,w13,w5],[w8,w1,w2,w3,w0,w87,w5],[w64,w4,w2,w3,w0,w87,w5],[w20,w23,w2,w3,w0,w13,w5],[w8,w20,w23,w2,w3,w0,w5],[w7,w151,w4,w2,w3,w0,w5],[w152,w7,w4,w2,w3,w0,w5],[w19,w7,w4,w71,w2,w3,w5],[w7,w4,w2,w153,w3,w0,w5],[w1,w14,w88,w16,w3,w0,w5],[w36,w4,w88,w2,w3,w0,w5],[w200,w1,w4,w16,w3,w0,w5],[w38,w1,w4,w16,w3,w0,w145],[w38,w1,w34,w4,w16,w3,w0],[w38,w53,w1,w34,w4,w2,w0],[w1,w34,w4,w16,w3,w0,w5],[w1,w34,w4,w16,w3,w0],[w53,w1,w34,w4,w2,w0],[w7,w34,w4,w2,w3,w0,w40],[w7,w1,w34,w4,w2,w26,w0],[w52,w7,w1,w34,w4,w2,w0],[w7,w1,w34,w4,w2,w27,w0],[w46,w7,w1,w34,w4,w2,w0],[w38,w1,w14,w16,w3,w0,w5],[w32,w38,w1,w16,w3,w0,w5],[w38,w1,w16,w3,w0,w5,w55],[w83,w38,w1,w16,w3,w0,w5],[w38,w36,w4,w2,w3,w0,w5],[w38,w53,w1,w14,w2,w0,w5],[w38,w7,w1,w14,w2,w27,w5],[w30,w1,w34,w4,w2,w0],[w1,w34,w4,w2,w27,w0],[w154,w1,w4,w16,w3,w0,w5],[w12,w1,w29,w4,w16,w3,w0],[w12,w1,w4,w16,w3,w6,w0],[w7,w1,w4,w16,w3,w0,w17],[w1,w201,w4,w16,w3,w0,w5],[w7,w1,w16,w3,w0,w13,w5],[w8,w7,w1,w16,w3,w0,w5],[w1,w72,w4,w16,w3,w0,w5],[w68,w1,w4,w16,w3,w0,w5],[w1,w14,w4,w16,w3,w6,w5],[w10,w1,w14,w4,w16,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 146) (nx := s30_x_5) (decHints s30_P 114 [5420956854978197579,1982761978678145304,4825644380083422134,3435320554420248799,17356925181074331612,16499175623534080525,17406280631229316493,10198404620405496021,17478345149390912943,4106913064269935117,432151529369061626,10182912380807729640,6861830523255097563,6862216724962402178,14006011196094776030,1497]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w1,w4,w16,w3,w0,w17,w5],[w1,w4,w16,w3,w0,w17],[w21,w1,w16,w3,w0,w5,w55],[w83,w21,w1,w16,w3,w0,w5],[w21,w1,w4,w16,w3,w6,w5],[w1,w89,w4,w16,w3,w0,w5],[w11,w1,w4,w16,w3,w6,w0],[w1,w16,w3,w6,w0,w13,w5],[w1,w16,w3,w0,w13,w5],[w8,w1,w4,w16,w3,w0,w5],[w8,w1,w16,w3,w6,w0,w5],[w8,w1,w16,w3,w0,w5],[w1,w90,w4,w16,w3,w0,w5],[w120,w7,w1,w2,w3,w0,w5],[w18,w12,w1,w4,w26,w0,w5],[w52,w18,w12,w1,w4,w0,w5],[w18,w53,w127,w1,w4,w0,w5],[w18,w53,w1,w129,w4,w0,w5],[w18,w12,w1,w129,w4,w3,w0],[w18,w7,w1,w315,w3,w0,w5],[w120,w18,w7,w1,w3,w0,w5],[w18,w12,w1,w4,w316,w0,w5],[w18,w12,w1,w317,w4,w0,w5],[w18,w12,w1,w29,w4,w3,w0],[w18,w12,w1,w4,w27,w0,w5],[w46,w18,w12,w1,w4,w0,w5],[w18,w12,w1,w4,w3,w6,w0],[w18,w7,w318,w4,w3,w0,w5],[w18,w36,w4,w3,w0,w5],[w18,w53,w1,w14,w4,w0,w5],[w18,w7,w1,w14,w4,w27,w5],[w18,w155,w1,w4,w3,w0,w5],[w18,w1,w156,w4,w3,w0,w5],[w18,w7,w1,w4,w3,w0,w17],[w21,w18,w53,w1,w4,w0,w5],[w21,w18,w7,w1,w4,w27,w5],[w18,w53,w1,w4,w6,w0,w5],[w18,w7,w1,w3,w0,w13,w5],[w8,w18,w7,w1,w3,w0,w5],[w18,w1,w202,w4,w3,w0,w5],[w10,w18,w53,w1,w4,w0,w5],[w18,w30,w1,w4,w6,w0,w5],[w18,w1,w4,w27,w6,w0,w5],[w10,w18,w30,w1,w4,w0,w5],[w84,w1,w2,w27,w0,w5],[w1,w4,w319,w2,w3,w0,w5],[w11,w23,w1,w4,w2,w26,w0],[w46,w11,w23,w1,w4,w2,w0],[w35,w23,w1,w4,w26,w0,w5],[w36,w12,w4,w2,w3,w0,w5],[w12,w1,w29,w4,w2,w97,w0],[w12,w1,w4,w2,w97,w6,w0],[w53,w12,w1,w4,w2,w6,w0],[w8,w12,w7,w1,w2,w3,w0],[w1,w4,w320,w2,w3,w0,w5],[w12,w1,w14,w4,w2,w3,w6],[w21,w12,w1,w4,w2,w3,w6],[w12,w1,w29,w4,w2,w47,w0],[w12,w1,w29,w4,w2,w26,w0],[w46,w12,w1,w29,w4,w2,w0],[w35,w12,w1,w4,w26,w0,w5],[w12,w1,w4,w2,w47,w6,w0],[w30,w12,w1,w4,w2,w6,w0],[w8,w12,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 146) (nx := s30_x_5) (decHints s30_P 156 [4554260789605908380,8013027222355951860,15140992940982524352,18284860911642866146,16847701515504135446,17488305253375800817,9376273375018774276,12337315388960338543,2189399510786117114,9723849903284446844,14073623243631846511,16106085256170364775,17560332433004062529,14293058465616665638,862505170359789159,2199603306066135174,13170924786394299191,12925185390208938883,8013577533728577270,7417912986030570357,557881736118123]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := [[w8,w12,w1,w2,w3,w0],[w12,w1,w4,w2,w26,w6,w0],[w52,w12,w1,w4,w2,w6,w0],[w12,w1,w4,w2,w27,w6,w0],[w46,w12,w1,w4,w2,w6,w0],[w36,w4,w2,w3,w0,w5,w183],[w321,w36,w4,w2,w3,w0,w5],[w36,w4,w322,w2,w3,w0,w5],[w323,w36,w4,w2,w3,w0,w5],[w36,w324,w4,w2,w3,w0,w5],[w325,w36,w4,w2,w3,w0,w5],[w36,w4,w2,w3,w0,w5,w326],[w327,w36,w4,w2,w3,w0,w5],[w36,w328,w4,w2,w3,w0,w5],[w36,w29,w4,w2,w3,w0,w5],[w36,w4,w2,w3,w0,w5,w55],[w83,w36,w4,w2,w3,w0,w5],[w11,w36,w4,w2,w3,w0,w5],[w1,w96,w2,w3,w0,w5,w55],[w83,w1,w96,w2,w3,w0,w5],[w203,w7,w4,w71,w2,w3,w5],[w62,w7,w14,w4,w2,w27,w5],[w7,w1,w4,w2,w97,w0,w17],[w53,w7,w1,w4,w2,w0,w17],[w7,w1,w4,w2,w47,w0,w17],[w30,w7,w1,w4,w2,w0,w17],[w8,w7,w1,w2,w3,w0,w17],[w7,w1,w4,w2,w26,w0,w17],[w52,w7,w1,w4,w2,w0,w17],[w100,w7,w1,w2,w3,w0,w5],[w7,w2,w3,w0,w44,w13,w5],[w8,w7,w2,w3,w0,w44,w5],[w15,w7,w2,w3,w0,w13,w5],[w15,w8,w7,w2,w3,w0,w5],[w7,w1,w2,w97,w0,w13,w5],[w7,w1,w2,w47,w0,w13,w5],[w7,w1,w2,w26,w0,w13,w5],[w46,w7,w1,w2,w0,w13,w5],[w8,w1,w329,w2,w3,w0,w5],[w8,w7,w1,w2,w97,w0,w5],[w8,w53,w7,w1,w2,w0,w5],[w8,w7,w1,w2,w47,w0,w5],[w8,w30,w7,w1,w2,w0,w5],[w8,w7,w1,w2,w26,w0,w5],[w8,w52,w7,w1,w2,w0,w5],[w8,w7,w1,w2,w27,w0,w5],[w8,w46,w7,w1,w2,w0,w5],[w1,w330,w4,w2,w3,w0,w5],[w11,w1,w4,w2,w331,w0,w54],[w1,w4,w2,w3,w0,w332,w5],[w11,w1,w4,w2,w47,w0,w54],[w11,w1,w4,w2,w26,w0,w54],[w46,w11,w1,w4,w2,w0,w54],[w19,w1,w2,w47,w0,w13,w5],[w19,w1,w2,w26,w0,w13,w5],[w19,w8,w1,w2,w47,w0,w5],[w19,w8,w30,w1,w2,w0,w5],[w19,w8,w1,w2,w26,w0,w5],[w19,w8,w52,w1,w2,w0,w5],[w1,w69,w14,w4,w2,w3,w6],[w21,w1,w69,w4,w2,w3,w6],[w1,w69,w89,w4,w2,w3,w0],[w1,w69,w2,w3,w0,w13],[w8,w28,w1,w2,w3,w0,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 146) (nx := s30_x_5) (decHints s30_P 184 [4563259333679429919,17778310840043168502,17901645189625638882,12175920933235158915,12712094985798773168,7017135185938287033,7052517229651753392,3817943646807920115,1131263299613065263,10092332657955585932,10092368319182413304,17487884939882694812,3265940626148637669,4259081394184993595,13327825515300912239,8019596993245871540,15489356086208164085,13587228806073333916,17634016189295354612,15634315699039018099,17634114814647517039,2260683362801515411,9610636462538617780,15984334752143767135,15140867940175127027,2334395743141855]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_4 : List (List Nat) := [[w15,w11,w28,w4,w2,w3,w0],[w15,w28,w2,w3,w0,w13,w5],[w15,w8,w28,w2,w3,w0,w5],[w8,w333,w1,w2,w3,w0,w5],[w22,w1,w4,w2,w3,w204,w5],[w1,w130,w4,w2,w3,w56,w5],[w22,w1,w130,w4,w2,w3,w5],[w11,w101,w1,w2,w3,w0,w56],[w22,w1,w4,w2,w3,w205,w5],[w1,w157,w4,w2,w3,w56,w5],[w22,w1,w157,w4,w2,w3,w5],[w60,w1,w4,w2,w3,w56,w5],[w334,w1,w4,w2,w3,w0,w5],[w11,w22,w1,w4,w2,w335,w0],[w22,w336,w1,w4,w2,w3,w0],[w22,w122,w1,w4,w26,w0,w5],[w1,w4,w337,w2,w3,w0,w5],[w338,w1,w4,w2,w3,w0,w5],[w22,w1,w4,w2,w3,w61,w5],[w60,w22,w1,w4,w2,w3,w5],[w91,w22,w1,w4,w2,w3,w0],[w68,w22,w1,w4,w2,w3,w0],[w22,w1,w4,w2,w3,w0,w17],[w339,w11,w22,w1,w4,w2,w0],[w11,w22,w1,w4,w2,w47,w0],[w11,w22,w1,w4,w2,w26,w0],[w46,w11,w22,w1,w4,w2,w0],[w35,w22,w1,w4,w26,w0,w5],[w1,w4,w340,w2,w3,w0,w5],[w341,w1,w4,w2,w3,w0,w5],[w1,w342,w4,w2,w3,w0,w5],[w92,w1,w34,w4,w2,w3,w0],[w92,w1,w4,w2,w3,w0,w17],[w206,w99,w1,w4,w2,w3,w0],[w1,w4,w158,w2,w3,w6,w5],[w10,w1,w4,w158,w2,w3,w5],[w343,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w344,w5],[w345,w1,w4,w2,w3,w0,w5],[w15,w91,w1,w4,w2,w3,w0],[w1,w346,w4,w2,w3,w0,w5],[w1,w159,w4,w2,w3,w6,w0],[w1,w4,w347,w2,w3,w0,w5],[w48,w1,w131,w2,w3,w0,w5],[w62,w48,w1,w2,w3,w0,w5],[w15,w68,w1,w4,w2,w3,w0],[w348,w48,w1,w2,w3,w0,w5],[w48,w1,w349,w2,w3,w0,w5],[w350,w48,w1,w2,w3,w0,w5],[w48,w351,w1,w2,w3,w0,w5],[w48,w1,w2,w352,w3,w0,w5],[w353,w48,w1,w2,w3,w0,w5],[w48,w1,w2,w47,w0,w5],[w48,w1,w2,w26,w0,w5],[w1,w14,w4,w86,w3,w6,w5],[w65,w1,w4,w102,w3,w0,w110],[w1,w4,w102,w3,w0,w110],[w65,w1,w4,w102,w3,w0,w17],[w1,w4,w102,w3,w0,w17],[w354,w65,w1,w4,w2,w0,w17],[w30,w65,w1,w4,w2,w0,w17],[w15,w1,w4,w2,w3,w0,w17],[w1,w4,w355,w3,w0,w17],[w30,w99,w1,w4,w2,w0,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_4 : LevelN true s30_T 6 s30_d_6_4 := levelStep_fast (nl := 146) (nx := s30_x_5) (decHints s30_P 116 [2879964991707614507,3421446519744313331,18211627253936441336,16099096769935149915,12734165126156300608,13288850827049139008,16264893674095188865,12805633184315078784,9644498244430204401,17879910705217670648,17924599754849530893,17910195660203608256,1081695933983328448,13670431336303751724,9179012]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_5 : List (List Nat) := [[w99,w1,w4,w2,w27,w0,w17],[w8,w30,w1,w2,w0,w17],[w8,w1,w2,w27,w0,w17],[w21,w1,w4,w86,w3,w6,w5],[w11,w1,w4,w26,w6,w0,w50],[w8,w11,w1,w2,w3,w0,w44],[w15,w11,w1,w4,w2,w26,w0],[w15,w46,w11,w1,w4,w2,w0],[w11,w1,w4,w26,w6,w0,w43],[w85,w30,w1,w4,w2,w6,w0],[w85,w1,w4,w2,w27,w6,w0],[w356,w160,w1,w4,w3,w0,w5],[w160,w1,w4,w357,w3,w0,w5],[w1,w26,w6,w0,w13,w50,w5],[w1,w26,w0,w13,w50,w5],[w8,w1,w26,w6,w0,w50,w5],[w8,w1,w26,w0,w50,w5],[w30,w63,w4,w2,w6,w0,w5],[w108,w63,w4,w2,w27,w0,w5],[w358,w63,w4,w2,w6,w0,w5],[w100,w30,w1,w2,w0,w5],[w100,w1,w2,w27,w0,w5],[w15,w35,w1,w4,w26,w0,w5],[w161,w1,w2,w3,w0,w207,w5],[w84,w30,w1,w2,w6,w0,w5],[w84,w1,w2,w27,w6,w0,w5],[w1,w86,w3,w0,w13,w5],[w8,w1,w4,w86,w3,w0,w5],[w8,w1,w86,w3,w0,w5],[w162,w30,w1,w4,w6,w0,w5],[w162,w1,w4,w27,w6,w0,w5],[w208,w4,w2,w3,w0,w5],[w209,w1,w2,w3,w0,w5],[w23,w1,w2,w47,w0,w13,w5],[w23,w1,w2,w26,w0,w13,w5],[w46,w23,w1,w2,w0,w13,w5],[w8,w1,w210,w2,w3,w0,w5],[w1,w210,w2,w3,w0,w5],[w8,w23,w1,w2,w47,w0,w5],[w8,w30,w23,w1,w2,w0,w5],[w8,w23,w1,w2,w26,w0,w5],[w8,w52,w23,w1,w2,w0,w5],[w8,w23,w1,w2,w27,w0,w5],[w8,w46,w23,w1,w2,w0,w5],[w49,w23,w1,w4,w26,w0,w5],[w58,w4,w2,w3,w0,w44,w5],[w8,w10,w1,w2,w3,w0,w44],[w8,w58,w2,w3,w0,w44,w5],[w8,w1,w2,w3,w0,w17,w44],[w15,w208,w4,w2,w3,w0,w5],[w15,w10,w1,w2,w3,w0,w13],[w15,w1,w2,w211,w0,w13,w5],[w15,w1,w2,w47,w0,w13,w5],[w15,w1,w2,w26,w0,w13,w5],[w15,w46,w1,w2,w0,w13,w5],[w15,w8,w1,w2,w211,w0,w5],[w15,w8,w1,w2,w359,w0,w5],[w15,w8,w163,w2,w3,w0,w5],[w15,w8,w58,w2,w3,w0,w5],[w15,w8,w1,w2,w3,w0,w17],[w15,w8,w1,w2,w47,w0,w5],[w15,w8,w30,w1,w2,w0,w5],[w15,w8,w1,w2,w26,w0,w5],[w15,w8,w52,w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_5 : LevelN true s30_T 6 s30_d_6_5 := levelStep_fast (nl := 146) (nx := s30_x_5) (decHints s30_P 234 [17554833040138631243,13240384217269816137,2890735608216941748,16081431723079372363,7740379281693209473,17560243802940356799,15110108592421681953,17908604273276596658,5448312698377730288,7635714490217564235,14920294293993482299,17490840890325834889,5412001956948315083,17500529785219184799,1093095940101443314,2270863747414354383,15681408133220762558,16073221231586362032,17560132166843234520,17365245999327317073,13375475277135723167,2449909621733534482,2159740951290969597,17914256218781990697,3407287546382786403,15510267119697521662,7492757794156218831,4281022805807771791,15112032920288228792,3443316314499511224,17551054738228032689,13319944345809856797,4]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_6 : List (List Nat) := [[w15,w8,w1,w2,w27,w0,w5],[w15,w8,w46,w1,w2,w0,w5],[w15,w109,w1,w2,w3,w0,w5],[w15,w49,w1,w4,w26,w0,w5],[w8,w209,w1,w2,w3,w0,w5],[w1,w26,w6,w0,w13,w43,w5],[w1,w26,w0,w13,w43,w5],[w10,w1,w2,w47,w6,w0,w13],[w10,w1,w2,w26,w6,w0,w13],[w8,w1,w164,w3,w6,w0,w5],[w8,w30,w1,w2,w6,w0,w17],[w8,w1,w2,w27,w6,w0,w17],[w8,w1,w26,w6,w0,w43,w5],[w8,w1,w26,w0,w43,w5],[w8,w10,w1,w2,w47,w6,w0],[w8,w10,w30,w1,w2,w6,w0],[w8,w10,w1,w2,w26,w6,w0],[w8,w10,w52,w1,w2,w6,w0],[w8,w58,w1,w164,w3,w0,w5],[w8,w1,w164,w3,w0,w5],[w8,w360,w58,w1,w2,w0,w5],[w8,w30,w58,w1,w2,w0,w5],[w8,w58,w1,w2,w27,w0,w5],[w109,w30,w1,w2,w6,w0,w5],[w109,w1,w2,w27,w6,w0,w5],[w361,w1,w4,w3,w0,w5],[w10,w1,w4,w26,w6,w0,w43],[w10,w212,w4,w2,w3,w6,w0],[w30,w64,w4,w2,w6,w0,w5],[w362,w64,w4,w2,w6,w0,w5],[w64,w4,w2,w3,w6,w78,w5],[w363,w64,w4,w2,w3,w6,w5],[w64,w4,w2,w27,w6,w0,w5],[w10,w64,w4,w2,w3,w6,w0],[w49,w10,w1,w4,w26,w6,w0],[w213,w132,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_6 : LevelN true s30_T 6 s30_d_6_6 := levelStep_fast (nl := 146) (nx := s30_x_5) (decHints s30_P 105 [11266681961390061983,12741705751202090843,2446250313266594994,16999730891296124717,17415898818400688923,7853910166621334919,14539818194953683496,13411140130518119609,11285046260662044747,13317014117870509192,12805055072838851828,5462648709366656244,17603673208161286203,42]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := ((s30_d_6_0 ++ (s30_d_6_1 ++ s30_d_6_2)) ++ ((s30_d_6_3 ++ s30_d_6_4) ++ (s30_d_6_5 ++ s30_d_6_6)))
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append s30_l_6_0 (LevelN_append s30_l_6_1 s30_l_6_2)) (LevelN_append (LevelN_append s30_l_6_3 s30_l_6_4) (LevelN_append s30_l_6_5 s30_l_6_6)))
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 420 = s30_d_6.length := by decide +kernel
def s30_d_7_0 : List (List Nat) := [[w93,w1,w4,w2,w3,w0,w165,w5],[w1,w4,w2,w3,w0,w364,w5],[w1,w4,w2,w3,w0,w365],[w214,w93,w1,w4,w2,w3,w0,w5],[w214,w1,w4,w2,w3,w0,w5],[w93,w215,w1,w4,w2,w3,w0,w5],[w215,w1,w4,w2,w3,w0,w5],[w93,w1,w4,w2,w3,w6,w0,w5],[w10,w93,w1,w4,w2,w3,w0,w5],[w366,w1,w4,w2,w3,w0,w5],[w216,w1,w4,w2,w3,w6,w0],[w1,w4,w2,w3,w6,w0,w217,w5],[w1,w4,w2,w3,w0,w217,w5],[w10,w51,w1,w4,w2,w3,w6,w0],[w10,w146,w1,w4,w2,w3,w0,w5],[w146,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w367,w5],[w1,w126,w111,w4,w2,w3,w0,w5],[w1,w126,w4,w2,w3,w0,w5],[w218,w1,w111,w4,w2,w3,w0,w5],[w218,w1,w4,w2,w3,w0,w5],[w1,w111,w4,w2,w3,w6,w0,w5],[w10,w1,w111,w4,w2,w3,w0,w5],[w1,w103,w4,w2,w3,w6,w0],[w10,w1,w103,w4,w2,w3,w0],[w1,w126,w103,w4,w2,w3,w0],[w186,w1,w103,w4,w2,w3,w0],[w74,w25,w4,w2,w3,w0,w56,w5],[w74,w22,w25,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w6,w0,w124,w5],[w1,w4,w2,w3,w0,w124,w5],[w10,w74,w1,w4,w2,w3,w6,w0],[w10,w125,w1,w4,w2,w3,w0,w5],[w125,w1,w4,w2,w3,w0,w5],[w10,w66,w1,w4,w2,w3,w6,w0],[w7,w4,w88,w2,w9,w3,w0,w5],[w38,w7,w4,w2,w9,w3,w0,w5],[w18,w7,w4,w9,w3,w0,w5],[w141,w7,w4,w2,w3,w0,w5],[w23,w4,w2,w9,w3,w0,w5],[w12,w7,w4,w2,w9,w3,w0,w5],[w12,w4,w2,w9,w3,w0,w5],[w7,w24,w4,w9,w3,w0,w5],[w7,w14,w4,w2,w9,w3,w0,w5],[w7,w4,w2,w9,w3,w0,w37,w5],[w21,w7,w4,w2,w9,w3,w0,w5],[w32,w7,w4,w2,w9,w3,w0,w5],[w7,w29,w4,w2,w9,w3,w0,w5],[w11,w7,w4,w2,w9,w3,w0,w5],[w35,w7,w4,w9,w3,w0,w5],[w7,w4,w2,w9,w3,w6,w0,w5],[w10,w7,w4,w2,w9,w3,w0,w5],[w25,w4,w2,w9,w3,w0,w56,w5],[w22,w25,w4,w2,w9,w3,w0,w5],[w22,w4,w2,w9,w3,w0,w5],[w25,w24,w4,w9,w3,w0,w5],[w11,w25,w4,w2,w9,w3,w0],[w35,w25,w4,w9,w3,w0,w5],[w1,w4,w9,w3,w0,w61,w5],[w1,w24,w4,w77,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 1043 [1368453868970151375,16317270612891533569,13237970150056215361,16536832904359644048,2198290149965110945,2959129602026275813,8586964813017701373,7744919684812898343,15851859454345751330,7634468313234699,16698703878430488465,2502043212382122672,3160398006842490331,17487680810162830514,1153409463122143504,8893320624671594361,11676438732138330040,12732284164133480734,12271142563046856080,1286704904594333969,18280921180515937807,567725140507821842,13167875701798609522,795827665368495799,18437096734199247349,3749088841278667761,7740558623215676227,18292250254777561273,12159071321384276962,2172750917912567968,827373134378513460,3108216845248037040,10554030393006979706,12837149787538338633,2499694274447887906,8893275782331846661,13669035100987222907,795767330925387306,804747621121044656,147223544762944475,1230096304498037253,13022633977394398386,3098478925995749661,12747928786115763730,1234587407524892676,13668577712958387378,7388597265704231608,12889912629322816264,10455426195129548216,2306600477123446376,18220345069535935922,13531930110923622832,8830392885058446064,2172750957103932026,8893355184534271028,17438131320547670891,6710186969106425250,851737497161147127,7729079210678383915,802204442499447675,13453345739629932302,14320386661337453053,1439962659947040619,14297391955840498794,7360001275127195063,699859629613942262,13174418695367288320,4947849233291408905,10066383795720464570,13560072996055611471,12301880504343974120,18067966346631293764,12328868870871338962,13608462245829349166,7948768638683344207,2530457625892252614,16929238156235399823,14905138418619534348,2151739374410177389,10071969581478382534,8966050375071589423,18171855617361573478,431605636519028248,698919022799642975,7848922785557186242,12596405577230281802,4899160890172239882,17073962851486297258,14277233069013160159,7477701503893581671,7377510064462897519,14100526542302085244,1090658558325768956,7477714962091002925,2765333054355169894,15914820975095211618,3713289298475003338,14797490052388286543,3180160800908239963,3337412662931452451,9973889759064770]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w1,w24,w4,w9,w3,w6,w0,w5],[w10,w1,w24,w4,w9,w3,w0,w5],[w368,w1,w4,w2,w3,w0,w5],[w32,w1,w219,w2,w3,w0,w5],[w187,w1,w4,w2,w3,w0,w5],[w1,w14,w2,w9,w3,w0,w37,w5],[w1,w14,w4,w2,w42,w3,w0,w5],[w220,w4,w2,w9,w3,w0,w5],[w1,w4,w2,w42,w3,w0,w37,w5],[w1,w4,w2,w189,w3,w0,w5],[w65,w4,w2,w9,w3,w0,w5],[w1,w4,w2,w190,w3,w0,w5],[w1,w4,w2,w9,w3,w0,w17],[w21,w32,w1,w2,w9,w3,w0,w5],[w21,w1,w4,w2,w42,w3,w0,w5],[w1,w188,w4,w2,w3,w0,w5],[w32,w1,w4,w2,w42,w3,w0,w5],[w1,w29,w4,w2,w42,w3,w0,w5],[w166,w1,w29,w4,w2,w3,w0,w5],[w11,w1,w4,w2,w42,w3,w0,w5],[w166,w11,w1,w4,w2,w3,w0,w5],[w11,w1,w4,w2,w77,w3,w0],[w11,w1,w4,w2,w9,w3,w6,w0],[w63,w4,w9,w3,w0,w5],[w1,w128,w4,w9,w3,w0,w5],[w35,w1,w4,w42,w3,w0,w5],[w35,w1,w4,w9,w3,w6,w0,w5],[w1,w191,w4,w2,w42,w3,w0,w5],[w1,w4,w2,w42,w192,w3,w0,w5],[w193,w1,w4,w2,w42,w3,w0,w5],[w194,w1,w4,w2,w42,w3,w0,w5],[w1,w4,w2,w221,w42,w3,w0,w5],[w1,w4,w2,w221,w3,w0,w5],[w222,w1,w4,w2,w42,w3,w0,w5],[w222,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w42,w3,w6,w0,w5],[w10,w1,w4,w2,w42,w3,w0,w5],[w1,w4,w2,w3,w0,w369,w5],[w1,w4,w2,w77,w3,w0,w370,w5],[w148,w1,w4,w2,w77,w3,w0,w5],[w148,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w77,w3,w6,w0],[w23,w4,w2,w9,w3,w6,w0,w5],[w1,w2,w9,w3,w6,w0,w13,w5],[w1,w2,w9,w3,w0,w13,w5],[w8,w1,w2,w9,w3,w6,w0,w5],[w8,w1,w2,w9,w3,w0,w5],[w49,w1,w4,w9,w3,w6,w0,w5],[w76,w1,w4,w2,w3,w6,w0,w5],[w76,w1,w4,w2,w3,w0,w5],[w10,w1,w4,w2,w9,w3,w6,w0],[w10,w59,w4,w2,w9,w3,w0,w5],[w59,w4,w2,w9,w3,w0,w5],[w10,w1,w4,w2,w149,w3,w0,w5],[w1,w4,w2,w149,w3,w0,w5],[w371,w1,w4,w2,w3,w0,w5],[w1,w29,w4,w2,w3,w0,w78,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 1116 [16505121142765218607,32470243512116079,13165920323435001607,2355578977117764487,4123890497037639368,6454272653496258563,3789631289251776649,8554223282851179331,14893206614152259328,3815032974312480388,13958920889601473591,13743297944019575972,12951723280085513139,10147664249287433939,15254945903818906907,4268063307443650238,7726995239964456939,689168854270507835,5378489748023872491,9991684935096379556,10509292483670216136,2159609584205792404,17907301885303620212,7740312332605503488,17908595944479393648,2472743992290306128,15891040313441589640,17632917517603485736,8035845732257715540,17337711892981997460,8390718168988208994,8136856551844398004,17009668337760941831,16936643930018638699,8750630154435050299,13118731838679647689,7862083806378250683,13885356020840998695,14711864821474087548,12684669864710906368,11437210991676033838,1418576759303090722,16891017294869966722,16581869987528655937,13275349153900258737,17718768812769338803,5696027979199292004,12950157059218874575,15881294002989021315,14295318313632449331,3417217211132238642,8918125210599394156,5497910847919276187,3422403336694757263,2097973804242902006,13097417096375802819,10068985055184601523,3126334568404130571,10892933763969993355,12984637774768339243,3102552619722967858,11352214751215840107,12349700011985971979,8893275782331846661,12333999286448581499,6050145620188532526,49736119574315915,13522912970774620939,3132546056220027851,13308906973085379479,13237970150056215368,3112256375478029056,2349477266332518085,10425833897080573647,13165911499420514679,12694287715307089143,864234691214704816,628448628793347692,13132263327047300848,12910460279404506802,12197067254727346,15419569617930198411,10662474700861734447,3119752040794021423,15254738753281290045,4268072167638426547,4264129547806174187,8006022711895333646,4412251356257252310,4268826484008173547,3119828551709703998,10993823332393578380,2936733487434613480,10096653343046274178,1336462949581015883,4290668152233692193,13046008594001797368,5240649513685455856,7729079210683744068,3214334382472093,12853145292009157899,7565027987314576888,917525518148767371,48039468157439829,15856800087522212538,652928672890989483,4991619768595953935,4848010214624963499,1043587128086293171,804737717289839531,11974958129678592779,13237969586310560375,11050850569603880631,13482503058173222024]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_2 : List (List Nat) := [[w11,w1,w4,w2,w3,w0,w78,w5],[w1,w4,w2,w3,w6,w78,w5],[w1,w4,w2,w3,w0,w372,w5],[w1,w195,w4,w2,w33,w3,w0,w5],[w1,w4,w2,w33,w196,w3,w0,w5],[w137,w1,w4,w2,w33,w3,w0,w5],[w197,w1,w4,w2,w33,w3,w0,w5],[w1,w14,w4,w2,w33,w3,w0,w5],[w1,w4,w2,w33,w3,w0,w37,w5],[w21,w1,w4,w2,w33,w3,w0,w5],[w32,w1,w4,w2,w33,w3,w0,w5],[w1,w29,w4,w2,w33,w3,w0,w5],[w11,w1,w4,w2,w33,w3,w0,w5],[w1,w4,w2,w223,w33,w3,w0,w5],[w1,w4,w2,w223,w3,w0,w5],[w150,w1,w4,w2,w33,w3,w0,w5],[w150,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w33,w3,w6,w0,w5],[w1,w4,w2,w33,w3,w6,w5],[w10,w1,w4,w2,w33,w3,w0,w5],[w10,w1,w4,w2,w33,w3,w5],[w1,w4,w2,w167,w3,w0,w373,w5],[w224,w1,w4,w2,w167,w3,w0,w5],[w224,w1,w4,w2,w3,w0,w5],[w20,w12,w4,w2,w3,w0,w5],[w20,w7,w14,w4,w2,w3,w0,w5],[w20,w7,w4,w2,w3,w0,w37,w5],[w21,w20,w7,w4,w2,w3,w0,w5],[w20,w32,w7,w4,w2,w3,w0,w5],[w20,w7,w29,w4,w2,w3,w0,w5],[w20,w11,w7,w4,w2,w3,w0,w5],[w20,w7,w4,w2,w3,w6,w0,w5],[w10,w20,w7,w4,w2,w3,w0,w5],[w20,w22,w4,w2,w3,w0,w5],[w20,w11,w25,w4,w2,w3,w0],[w1,w4,w198,w2,w3,w0,w5],[w20,w1,w14,w2,w3,w0,w37,w5],[w1,w4,w2,w374,w3,w0,w5],[w375,w1,w4,w2,w3,w0,w5],[w20,w1,w4,w2,w3,w0,w17],[w21,w20,w32,w1,w2,w3,w0,w5],[w199,w1,w4,w2,w3,w0,w5],[w20,w11,w1,w4,w2,w3,w6,w0],[w1,w4,w2,w3,w6,w0,w87,w5],[w1,w4,w2,w3,w0,w87,w5],[w20,w23,w4,w2,w3,w6,w0,w5],[w20,w1,w2,w3,w6,w0,w13,w5],[w20,w1,w2,w3,w0,w13,w5],[w8,w20,w1,w2,w3,w6,w0,w5],[w8,w20,w1,w2,w3,w0,w5],[w10,w20,w1,w4,w2,w3,w6,w0],[w10,w225,w1,w4,w2,w3,w0,w5],[w225,w1,w4,w2,w3,w0,w5],[w10,w20,w59,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w376,w5],[w1,w226,w82,w4,w2,w3,w0,w5],[w1,w226,w4,w2,w3,w0,w5],[w227,w1,w82,w4,w2,w3,w0,w5],[w227,w1,w4,w2,w3,w0,w5],[w1,w82,w4,w2,w3,w6,w0,w5],[w10,w1,w82,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w6,w0,w228,w5],[w1,w4,w2,w3,w0,w228,w5],[w10,w80,w1,w4,w2,w3,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_2 : LevelN true s30_T 7 s30_d_7_2 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 995 [3146041080426276695,12032368427539532555,3714215875435355986,10019114257115832149,8731238515557927563,12917248114337935583,3510475334719199410,9279996841781252875,3658941822798492351,12997231060353762809,17878025779346379697,2159809391532098304,1837954054223305494,8051058613839141657,13168723642881023483,13308207554198757880,12700229644686899096,13169289160562227384,12336252233845355186,46091059062325163,16695607653686671258,12876647902372868784,2159809361050004146,3508500629116206950,10055349387787971339,13184621984389997226,1011970846475127691,12377848627723997939,18104377850109018895,4553410187913046726,12331607482966670011,14081721053713481486,10914931852807187282,3128730136146031371,8133270494262637355,306784272661000887,1004560782962784928,5820578116728156114,12612818691595808941,14481420160450557685,576019892962023384,12018605818769371519,8133220184698045514,13190473001577768443,2453067526551859423,3364787112071197388,2478659698757020943,9803214907444690191,12970445643122052876,795772861149591478,14805005123205515394,8353029200587027515,14788478702784822131,10622719915292584811,305063809163979577,16697213541175228736,12732300065392754928,2486004073279584288,17431265392601405832,1593699618901412800,17797116906483712482,8500756470330171439,13186666664759345592,12735820427473434550,6694871066968706736,14680392677661076459,17477106724387617423,17938374636445400887,8133372301423670411,12700230907376146610,12901541259095302648,16071702141914363184,13357423541069740912,6195703127983256244,12948926122462146719,8282913225827279793,2212313549578034989,572749779022626481,15254746089101963807,11261236251353932722,9939710046415515435,5448263204592176777,2383050688891427915,2517777722089441480,17565997651974462600,4612999985485294515,16698009773274339193,12876647902372870832,2210021647727112368,13067965217647188799,8753117659716954296,13166192925543186914,7510609028457382071,2351057893575930404,13013475994271004850,2480211789808411442,2349484416599122475,10914843154896269227,7722281908229063476,13452852606073353323,13596968373684215338,5081101276608662315,13309314182646204850,3755482671218729128,13237970150135663412,14680403324081277760]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_3 : List (List Nat) := [[w10,w229,w1,w4,w2,w3,w0,w5],[w229,w1,w4,w2,w3,w0,w5],[w19,w7,w24,w4,w2,w3,w0,w5],[w19,w81,w7,w4,w2,w3,w0,w5],[w19,w7,w29,w4,w2,w3,w0,w5],[w19,w11,w7,w4,w2,w3,w0,w5],[w19,w7,w4,w112,w2,w3,w0,w5],[w1,w4,w88,w16,w3,w0,w5],[w7,w4,w88,w2,w3,w0,w40,w5],[w7,w1,w14,w88,w2,w3,w0,w5],[w200,w7,w1,w4,w2,w3,w0,w5],[w38,w7,w1,w4,w2,w3,w0,w145],[w38,w7,w1,w34,w4,w2,w3,w0],[w7,w1,w34,w4,w2,w3,w0,w5],[w7,w1,w34,w4,w2,w3,w0],[w38,w1,w4,w16,w3,w0,w5],[w38,w12,w1,w4,w2,w3,w0,w5],[w38,w7,w4,w2,w3,w0,w40,w5],[w38,w7,w1,w14,w2,w3,w0,w5],[w32,w38,w7,w1,w2,w3,w0,w5],[w1,w34,w4,w2,w3,w0],[w32,w38,w1,w2,w3,w0,w5],[w12,w1,w4,w16,w3,w0,w5],[w7,w1,w14,w4,w16,w3,w0,w5],[w7,w1,w4,w16,w3,w0,w37,w5],[w21,w7,w1,w4,w16,w3,w0,w5],[w32,w7,w1,w4,w16,w3,w0,w5],[w7,w1,w29,w4,w16,w3,w0,w5],[w11,w7,w1,w4,w16,w3,w0,w5],[w7,w1,w4,w16,w3,w6,w0,w5],[w10,w7,w1,w4,w16,w3,w0,w5],[w1,w14,w4,w16,w3,w0,w5],[w1,w4,w16,w3,w0,w37,w5],[w21,w1,w4,w16,w3,w0,w5],[w32,w1,w4,w16,w3,w0,w5],[w1,w29,w4,w16,w3,w0,w5],[w11,w1,w4,w16,w3,w0,w5],[w1,w4,w16,w3,w6,w0,w5],[w10,w1,w4,w16,w3,w0,w5],[w127,w7,w1,w4,w2,w3,w0,w5],[w7,w1,w129,w4,w2,w3,w0,w5],[w18,w12,w1,w4,w2,w3,w0,w5],[w18,w7,w1,w4,w377,w3,w0,w5],[w18,w127,w7,w1,w4,w3,w0,w5],[w18,w7,w1,w82,w4,w3,w0,w5],[w18,w7,w1,w129,w4,w3,w0,w5],[w18,w12,w1,w4,w3,w0,w5],[w18,w7,w4,w3,w0,w40,w5],[w18,w7,w1,w14,w4,w3,w0,w5],[w18,w7,w1,w4,w3,w0,w37,w5],[w21,w18,w7,w1,w4,w3,w0,w5],[w32,w18,w7,w1,w4,w3,w0,w5],[w18,w7,w1,w29,w4,w3,w0,w5],[w11,w18,w7,w1,w4,w3,w0,w5],[w18,w7,w1,w4,w3,w6,w0,w5],[w10,w18,w7,w1,w4,w3,w0,w5],[w18,w1,w4,w3,w6,w0,w5],[w10,w18,w1,w4,w3,w0,w5],[w84,w1,w2,w3,w0,w5],[w23,w1,w24,w4,w2,w3,w0,w5],[w23,w1,w14,w4,w2,w3,w0,w5],[w21,w23,w1,w4,w2,w3,w0,w5],[w11,w23,w1,w4,w2,w3,w0],[w23,w1,w4,w45,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_3 : LevelN true s30_T 7 s30_d_7_3 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 1044 [8741493249311187700,12747353187028251799,795769389013448378,18064689201390727714,8461120875153454882,13058733442525515931,1099144298188417545,4683513822858660340,1138675322165923635,16433355720665018208,12949150302300236528,15602016659280208307,10198445465240435992,16107185768654043917,13319542817785291905,13247302504814916130,3422041981026742818,9835172778607479792,17658470618795399128,1006510358533144051,14698552554204134903,14034251301285176938,9358295264789321266,10085142003935405522,8428662048872387050,8124415958550502847,9286412596056697851,9834166759779690992,17845974845349859807,7962901931832084617,10740941423010681311,16761995264554277161,2493211450381233144,7675294335028992375,12374185467144667046,7691521659936942899,15456260096411741098,11951603235660425909,13943390219925059238,8965220822859958880,17604447520483165199,9939479178223725824,6339646582579269112,18043660731810319864,15136535735435271948,17714529427982853591,14055674092494759625,868185834555437671,3182972651538747356,3239730628494361075,16072797322824499231,7695878800593777024,143488195558907754,4453167009805164335,13839329504078775245,15899513029178225405,16342933031644827404,6763523517124378864,1129643691587984477,17555558958486113728,7700041547875618809,14034162239486680230,3412986355532177202,14825885003089823183,17311672496806555877,14078519848671731040,2302181419796869826,1036091930470850800,2375039512509382879,15853219534366445363,1139681250042564572,1084906823364890866,13309782317075395298,14923504333192865448,17302703305761193206,12902403398523989977,15410789657510855480,7398787285179350469,12914839183838805450,1070787621177580602,13901131894972197771,4668328078107595245,13009545509537254491,7254914031778736309,4809768231049540363,4277501531498214502,11619018925109847720,7329165081441450598,12635810185357322854,5063648931627904802,17848292449403413494,7510662269184225189,17919645509965208411,12817151209751306149,14749815885881845243,7384898099705701991,12817112853289503850,16079813083137964654,6874676394626670785,2159950460846087674,8036738804161604172,2319599586235801842,15163481474062264495,7668042599370820391,17780738711032296075,17451355543365975069,11597404841175653405,4289881739690164703,7329078582354394091,2909081959118528347,4290354451300507422,7387575633098795067,14708178242513690402,2909082334447971243,18223816985765996834,17014023377597815837,12896773432540370762,8617216633023990685,15623760827327236473,9800107060396341725,3139775487129755419,16337250419570650107,13970040139238536130,3695268421780953311,628456496307745844]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_4 : List (List Nat) := [[w35,w23,w1,w4,w2,w3,w0,w5],[w154,w7,w1,w4,w2,w3,w0,w5],[w12,w7,w4,w2,w3,w0,w40,w5],[w12,w7,w1,w29,w4,w2,w3,w0],[w12,w7,w1,w4,w2,w3,w6,w0],[w12,w154,w1,w4,w2,w3,w0,w5],[w12,w378,w1,w4,w2,w3,w0,w5],[w12,w1,w24,w4,w2,w3,w0,w5],[w12,w1,w14,w4,w2,w3,w0,w5],[w21,w12,w1,w4,w2,w3,w0,w5],[w12,w1,w29,w4,w2,w3,w0],[w12,w1,w4,w45,w2,w3,w0,w5],[w35,w12,w1,w4,w2,w3,w0,w5],[w12,w1,w4,w2,w3,w6,w0],[w36,w7,w4,w2,w3,w0,w5],[w36,w4,w2,w3,w0,w5],[w7,w29,w4,w2,w3,w0,w40,w5],[w11,w7,w4,w2,w3,w0,w40,w5],[w7,w1,w4,w96,w2,w3,w0,w5],[w1,w4,w96,w2,w3,w0,w5],[w60,w7,w1,w4,w2,w3,w0,w5],[w91,w7,w1,w4,w2,w3,w0,w5],[w7,w1,w230,w4,w2,w3,w0,w5],[w1,w230,w4,w2,w3,w0,w5],[w7,w1,w4,w2,w3,w231,w5],[w7,w1,w4,w71,w2,w3,w0,w5],[w7,w1,w4,w71,w2,w3,w5],[w7,w14,w4,w131,w2,w3,w0,w5],[w62,w7,w14,w4,w2,w3,w0,w5],[w7,w1,w72,w4,w2,w3,w0,w5],[w68,w7,w1,w4,w2,w3,w0,w5],[w7,w1,w14,w4,w2,w3,w6,w5],[w10,w7,w1,w14,w4,w2,w3,w5],[w155,w7,w1,w4,w2,w3,w0,w5],[w155,w1,w4,w2,w3,w0,w5],[w7,w1,w156,w4,w2,w3,w0,w5],[w1,w156,w4,w2,w3,w0,w5],[w7,w1,w4,w2,w3,w0,w17,w5],[w7,w1,w4,w2,w3,w0,w17],[w21,w7,w1,w4,w2,w3,w6,w5],[w7,w1,w201,w4,w2,w3,w0,w5],[w7,w1,w89,w4,w2,w3,w0,w5],[w11,w7,w1,w4,w2,w3,w6,w0],[w168,w7,w1,w4,w2,w3,w0,w5],[w85,w7,w1,w4,w2,w3,w0,w5],[w7,w1,w128,w4,w2,w3,w0,w5],[w7,w1,w4,w2,w3,w0,w232,w5],[w7,w1,w4,w2,w233,w3,w0,w5],[w1,w4,w2,w233,w3,w0,w5],[w169,w7,w1,w4,w2,w3,w0,w5],[w113,w7,w1,w4,w2,w3,w0,w5],[w7,w4,w2,w3,w6,w0,w44,w5],[w15,w7,w4,w2,w3,w6,w0,w5],[w7,w1,w2,w3,w6,w0,w13,w5],[w7,w1,w2,w3,w0,w13,w5],[w8,w7,w1,w4,w2,w3,w0,w5],[w8,w7,w1,w2,w3,w6,w0,w5],[w8,w7,w1,w2,w3,w0,w5],[w7,w1,w202,w4,w2,w3,w0,w5],[w7,w1,w90,w4,w2,w3,w0,w5],[w234,w1,w14,w4,w2,w3,w0,w5],[w234,w1,w4,w2,w3,w0,w5],[w1,w72,w4,w2,w3,w0,w40,w5],[w68,w1,w4,w2,w3,w0,w40,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_4 : LevelN true s30_T 7 s30_d_7_4 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 1003 [6576244710306384748,863451643069317875,10446865525834223831,16107958045427940015,13483210619259245521,7862716135646745055,12660379632549899159,10899476160212285711,1007320944588008244,14121282590196437096,3169315401820585905,12067304215032230295,9207887819319244587,10207391868408477913,18062604067322769293,1128914816659598224,13677958841545767609,12732443654733144346,16135586018573546160,3150251320945651665,3323090550381470175,13106001917227819487,13808564888926162866,986815440509116327,18045393717540008091,2159442896841907114,136988282450993038,16275936614178396958,16149467230199750140,16073098579951951441,6917699452733878769,2157757613661675614,7708970757001437182,4991406442972251151,16121832196606649359,14065657492136653809,7728441838560832379,1092979477161721963,12010890148200595700,11945151896501224452,1347901973742396082,699835497219607255,15318846444370490629,1043503565051278138,795777070111878061,6075090558757284907,18074158361186486133,13858985536339891520,4665860766033432794,908331015756323675,4645305197271448703,13838731578524875788,920971695934610928,2159925752930830604,3104308935255984495,5442649602240618400,4545466499782021419,8412076396856528828,15298459782102714800,12813923230408079249,8100704124124247734,2138397468776934151,6147935556895630621,11235754231931551991,16056476082182286592,7707545944509056350,3100570475142385275,4683129051318782731,12732138733945443821,10761667496280920754,13903966377430976785,9835613048105255391,3122418732715941368,18010422636572519185,2159791928874741533,18110626796431073215,17846872456675664047,8622091447043994124,2602975148461743344,9010343633503158097,12466233922020610995,7451675467045022499,12740488785343596859,12406051428996176712,3529836171370623455,3527179723346654800,12924540070703337404,9181639376109321152,306362882787960764,10644759041012707507,334592059582052634,195561012544080388,52354543235751723,17438745967715332794,1346878330973973274,17951084429475700523,3273258012130364786,3471696641889059295,1221550485108887099,17320610044637378476,17811522404749598471,17590851190103424370,10782159614916714541,2285560642628548881,1347910763814976201,2318773278290416305,2159792207982243313,11297594091525709759,16090104160371460303,14174157349233133570,15122824873328222712,16075582785751741110,1292849257143728642,207113003802484620,18113250036710125054,17949502653313781578,8618050845667985564,33416046924018505,2185588059648602807,12878126411941235724,5025083648]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_5 : List (List Nat) := [[w1,w14,w4,w2,w3,w6,w40,w5],[w1,w14,w4,w2,w3,w0,w133,w5],[w1,w235,w4,w2,w3,w0,w5],[w1,w89,w4,w2,w3,w0,w40,w5],[w11,w1,w4,w2,w3,w6,w0,w40],[w11,w1,w4,w2,w3,w0,w133],[w1,w2,w3,w6,w0,w40,w13,w5],[w1,w2,w3,w0,w40,w13,w5],[w8,w1,w4,w2,w3,w0,w40,w5],[w8,w1,w2,w3,w6,w0,w40,w5],[w8,w1,w2,w3,w0,w40,w5],[w379,w1,w4,w2,w3,w0,w133,w5],[w1,w170,w4,w2,w3,w0,w54,w5],[w19,w1,w380,w4,w2,w3,w0,w5],[w19,w381,w1,w4,w2,w3,w0,w5],[w1,w4,w236,w2,w3,w0,w54,w5],[w19,w382,w1,w4,w2,w3,w0,w5],[w19,w383,w1,w4,w2,w3,w0,w5],[w237,w1,w24,w4,w2,w3,w0,w5],[w238,w19,w1,w4,w2,w3,w0,w5],[w19,w11,w1,w4,w2,w3,w0,w54],[w1,w24,w4,w2,w3,w0,w54,w5],[w1,w14,w4,w2,w3,w0,w54,w5],[w238,w1,w4,w2,w3,w0,w54,w5],[w11,w1,w4,w2,w3,w0,w54],[w1,w4,w45,w2,w3,w0,w54,w5],[w384,w1,w4,w2,w3,w0,w54,w5],[w19,w28,w29,w4,w2,w3,w0,w5],[w19,w11,w28,w4,w2,w3,w0,w5],[w19,w1,w151,w4,w2,w3,w0,w5],[w1,w151,w4,w2,w3,w0,w5],[w19,w60,w1,w4,w2,w3,w0,w5],[w19,w91,w1,w4,w2,w3,w0,w5],[w19,w152,w1,w4,w2,w3,w0,w5],[w152,w1,w4,w2,w3,w0,w5],[w19,w1,w4,w71,w2,w3,w0,w5],[w19,w1,w4,w71,w2,w3,w5],[w1,w14,w235,w4,w2,w3,w0,w5],[w19,w1,w72,w4,w2,w3,w0,w5],[w19,w68,w1,w4,w2,w3,w0,w5],[w19,w1,w14,w4,w2,w3,w6,w5],[w19,w385,w1,w4,w2,w3,w0,w5],[w19,w1,w89,w4,w2,w3,w0,w5],[w19,w11,w1,w4,w2,w3,w6,w0],[w19,w168,w1,w4,w2,w3,w0,w5],[w19,w85,w1,w4,w2,w3,w0,w5],[w19,w1,w4,w2,w153,w3,w0,w5],[w1,w4,w2,w153,w3,w0,w5],[w19,w169,w1,w4,w2,w3,w0,w5],[w19,w113,w1,w4,w2,w3,w0,w5],[w19,w1,w2,w3,w6,w0,w13,w5],[w19,w1,w2,w3,w0,w13,w5],[w19,w8,w1,w4,w2,w3,w0,w5],[w19,w8,w1,w2,w3,w6,w0,w5],[w19,w8,w1,w2,w3,w0,w5],[w32,w239,w1,w2,w3,w0,w5],[w386,w1,w69,w4,w2,w3,w0,w5],[w1,w69,w14,w4,w2,w3,w0,w5],[w21,w1,w69,w4,w2,w3,w0,w5],[w11,w1,w69,w4,w2,w3,w0],[w1,w69,w4,w2,w3,w6,w0],[w62,w28,w14,w4,w2,w3,w0,w5],[w62,w28,w4,w2,w3,w0,w5],[w28,w1,w72,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_5 : LevelN true s30_T 7 s30_d_7_5 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 785 [13817800944363719676,8576365307481847058,33416046924018496,6829081368919585463,2070471733280879829,42042091273726720,3139775347324406928,5407428125565701391,3403897731885554015,8139991606447297495,3399438427904733727,12804773540102107889,17569904507598648275,545693198726925936,1118226968691153233,9286168554594219191,17926790655880466941,14540025916182989985,10125420496851505656,1136924783679377912,15182134669380596409,5906594822531023252,3106411402441118386,13140049854345996614,5769919550173436720,14531867990451042676,16092858971686531249,16089313993450189074,9286307168073237010,2245919810369885007,3146374755856971029,2247628238003721500,2289502862701609653,13389395983924679157,15716589816892143176,1005989496366577849,6693461932209463049,6641109355290992795,16698854199063426931,12732437009809192384,6654927047508738736,7111548141535648176,11583268896576072695,16426514823249369719,3130009898961342075,15043921663742380811,17417028412801933508,8127378725773357219,15839386660588549575,5767999395893133323,12777028027193168631,8197885796897489584,13055683786882494427,17706248725319371963,3110498286132636928,5353101787749368735,8749562749964479596,7759978200619486073,19904144406460751,6033016963394636596,6889107501270480313,4299938124179502265,17357918801764232493,5581973209552198482,3410058428786872619,1359890607525581783,1809969256384647927,13671326844128926103,17374765425284877812,9836177470448584849,12759463866727182623,1359947646808073458,11614204131862647289,653287061716669151,17044132856388004240,3114535976837332088,1359853149484519705,8265161513829612572,10379973467862801289,13696254793573175296,12878549789494263984,18216160058122578834,3103264584717208378,795777041226051627,17488250390807567659,13389457590935601453,47963225489736642,16090319185968385177,729478156557289776]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_6 : List (List Nat) := [[w68,w28,w1,w4,w2,w3,w0,w5],[w28,w1,w14,w4,w2,w3,w6,w5],[w10,w28,w1,w14,w4,w2,w3,w5],[w28,w1,w4,w2,w3,w0,w17,w5],[w28,w1,w4,w2,w3,w0,w17],[w21,w28,w1,w4,w2,w3,w6,w5],[w28,w240,w4,w2,w3,w0,w5],[w28,w1,w89,w4,w2,w3,w0,w5],[w11,w28,w1,w4,w2,w3,w6,w0],[w15,w28,w4,w2,w3,w6,w0,w5],[w15,w28,w4,w2,w3,w0,w5],[w28,w1,w2,w3,w6,w0,w13,w5],[w28,w1,w2,w3,w0,w13,w5],[w8,w28,w1,w4,w2,w3,w0,w5],[w8,w28,w1,w2,w3,w6,w0,w5],[w8,w28,w1,w2,w3,w0,w5],[w28,w1,w90,w4,w2,w3,w0,w5],[w25,w1,w4,w2,w3,w0,w204,w5],[w25,w1,w130,w4,w2,w3,w0,w5],[w101,w1,w4,w2,w3,w0,w56,w5],[w101,w22,w1,w4,w2,w3,w0,w5],[w11,w101,w25,w1,w2,w3,w0],[w1,w130,w4,w2,w3,w0,w5],[w25,w1,w4,w2,w3,w0,w205,w5],[w25,w1,w157,w4,w2,w3,w0,w5],[w171,w1,w4,w2,w3,w0,w56,w5],[w171,w22,w1,w4,w2,w3,w0,w5],[w22,w1,w4,w2,w3,w0,w56,w5],[w11,w25,w1,w4,w2,w3,w0,w56],[w1,w24,w4,w2,w3,w0,w56,w5],[w11,w22,w25,w1,w4,w2,w3,w0],[w387,w22,w1,w4,w2,w3,w0,w5],[w22,w388,w1,w4,w2,w3,w0,w5],[w389,w22,w1,w4,w2,w3,w0,w5],[w22,w122,w1,w4,w2,w3,w0,w5],[w22,w1,w24,w4,w2,w3,w0,w5],[w22,w1,w14,w4,w2,w3,w0,w5],[w21,w22,w1,w4,w2,w3,w0,w5],[w11,w22,w1,w4,w2,w3,w0],[w22,w1,w4,w45,w2,w3,w0,w5],[w35,w22,w1,w4,w2,w3,w0,w5],[w25,w1,w4,w241,w2,w3,w0,w5],[w1,w4,w241,w2,w3,w0,w5],[w25,w1,w4,w2,w3,w0,w61,w5],[w60,w25,w1,w4,w2,w3,w0,w5],[w91,w25,w1,w4,w2,w3,w0],[w25,w1,w4,w242,w2,w3,w0,w5],[w1,w4,w242,w2,w3,w0,w5],[w68,w25,w1,w4,w2,w3,w0],[w25,w1,w243,w4,w2,w3,w0,w5],[w1,w243,w4,w2,w3,w0,w5],[w25,w1,w4,w2,w3,w0,w17],[w25,w1,w4,w2,w244,w3,w0,w5],[w1,w4,w2,w244,w3,w0,w5],[w25,w1,w245,w4,w2,w3,w0,w5],[w1,w245,w4,w2,w3,w0,w5],[w390,w1,w4,w2,w3,w0,w5],[w391,w92,w1,w4,w2,w3,w0,w5],[w392,w92,w1,w4,w2,w3,w0,w5],[w92,w1,w14,w4,w2,w3,w0,w5],[w21,w92,w1,w4,w2,w3,w0,w5],[w1,w4,w393,w2,w3,w0,w5],[w206,w1,w4,w2,w3,w0,w5],[w114,w1,w4,w2,w3,w0,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_6 : LevelN true s30_T 7 s30_d_7_6 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 1090 [13020488349470359847,15801760086471401245,17487779386734217291,18162886530821660577,9822623789564885072,17658380016684437323,3312994927174291202,15801790054687321858,8857632623855480305,767421590163869383,12065223726183925184,13047667959444618011,11722889818599898044,7546399298529976107,17488245536848874150,13390020489617824013,17569299894855505396,3259322947971523117,4268633009436834621,1222570135982512955,17378813391213288747,8282370265205317437,12817542545800155679,11671161520897659088,3103737787261956367,2239453256204083084,11279485994293764602,5442754651272824972,17363842429106069388,11496718915235425932,17677183261330731273,5884427945492763181,11561353728583765383,1815216283191533402,2512860267603829471,1750652774220180981,13268412969078914578,8852752278637883938,3695653705842481274,795775486465128116,12347613266840194450,12878518558263487989,16114492962908624544,17667890373477837602,5063653898342146605,17952156809730959043,11866757375027753517,2512780970650242827,16092222708250358728,14245375053821987874,3169938399899139254,10365559474310229495,17566307672339111319,13977603383702319661,3870496900896389135,9294338532127983300,16074242021064045967,2248415982279934514,4342364988269101308,10923333119481557727,18167254141459744795,2270297547192876160,18435925638222430762,16097540995250094893,18276502255301548338,6571935151149998077,2280730954173643372,3665656274046189820,12725777312073636684,10439303532213117440,16698703891318388538,6715675646823566832,17429494266746580469,14797505496551762189,8062338289726860789,18389006148414541297,2512828665608938285,1297076292352683516,4767984972664539915,12835563721219328987,1368454213302691005,1368443423093301259,8893275780563302777,2450152469218945915,2306564291293983023,3310907402896870155,13021228461503680867,795374139626871709,17509391848719450288,15810804809972959501,2352983932116209275,13822077274974785035,15801866826176926253,8299559423834372171,341625001856272642,15801806321357991970,12725777279844158964,5158753591631285056,15640428326113387331,240158313450245755,17594878607479540491,12980512162235575444,10914793020974834720,13168780093518725940,2170747162436282038,682256890712379244,2996784601733804864,14450254438696356619,301177913978308494,702232553556775129,833766090755727355,13653076944177967289,13670596089739490114,3029527986232014775,8617931506275169474,8576744540045849417,2173589549893071520,1309898582708264411,5958795261492400718,2383153630146735605,5425467639531355570,219]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_7 : List (List Nat) := [[w1,w4,w158,w2,w3,w0,w5],[w1,w4,w394,w2,w3,w0,w5],[w105,w1,w4,w2,w3,w6,w0,w5],[w10,w105,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w395,w5],[w396,w60,w1,w4,w2,w3,w0,w5],[w60,w397,w1,w4,w2,w3,w0,w5],[w246,w60,w1,w4,w2,w3,w0,w5],[w246,w1,w4,w2,w3,w0,w5],[w60,w1,w247,w4,w2,w3,w0,w5],[w1,w247,w4,w2,w3,w0,w5],[w60,w1,w4,w2,w3,w6,w0,w5],[w10,w60,w1,w4,w2,w3,w0,w5],[w91,w1,w4,w2,w3,w6,w0],[w15,w1,w24,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w6,w0,w147,w5],[w1,w4,w2,w3,w0,w147,w5],[w10,w1,w24,w4,w2,w3,w6,w0],[w59,w1,w24,w4,w2,w3,w0,w5],[w10,w1,w159,w4,w2,w3,w0,w5],[w1,w159,w4,w2,w3,w0,w5],[w1,w4,w2,w248,w3,w6,w0],[w10,w67,w1,w4,w2,w3,w6,w0],[w398,w1,w4,w2,w3,w0,w5],[w399,w1,w4,w71,w2,w3,w0,w5],[w203,w1,w4,w71,w2,w3,w0,w5],[w1,w14,w131,w2,w3,w0,w37,w5],[w62,w1,w14,w2,w3,w0,w37,w5],[w1,w4,w400,w2,w3,w0,w5],[w62,w1,w4,w2,w3,w6,w0,w5],[w10,w62,w1,w4,w2,w3,w0,w5],[w68,w1,w4,w2,w3,w6,w0],[w48,w1,w14,w2,w3,w0,w5],[w48,w1,w2,w3,w0,w5],[w15,w1,w14,w4,w2,w3,w0,w5],[w10,w1,w14,w4,w2,w3,w6],[w23,w1,w14,w4,w2,w3,w6,w5],[w1,w14,w4,w2,w3,w6,w44,w5],[w15,w1,w14,w4,w2,w3,w6,w5],[w94,w1,w14,w4,w2,w3,w6,w5],[w59,w1,w14,w4,w2,w3,w0,w5],[w10,w1,w132,w14,w4,w2,w3,w5],[w10,w59,w1,w14,w4,w2,w3,w5],[w1,w172,w4,w2,w3,w0,w110],[w1,w172,w4,w2,w3,w0,w17],[w65,w1,w4,w2,w3,w0,w110],[w65,w1,w4,w2,w3,w0,w17],[w21,w65,w1,w4,w102,w3,w0,w5],[w21,w1,w4,w102,w3,w0,w5],[w401,w1,w4,w2,w3,w0,w5],[w65,w1,w4,w2,w3,w6,w0,w5],[w1,w4,w2,w3,w6,w0,w17],[w99,w1,w4,w2,w3,w0,w17],[w402,w1,w4,w2,w3,w0,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_7 : LevelN true s30_T 7 s30_d_7_7 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 1036 [14123367147747542020,7744920151697831600,9155268471499205546,811391489999646205,7728181880337375412,11908325921614691195,16117463539010236970,4281291767760528962,12782828083254320985,17946279040799169723,16317271437525256714,13237970150056215363,6654989565814901568,14252217711922105727,5704155323021648885,8610517037525708219,2789900489564844850,13497039779624854194,11945149488109514941,4842662048313487520,13000602582005832555,3160318518800105648,12875989294177303730,795760256478458515,3119828120224744770,4921063379312329439,4848850873907010379,17889105983563438939,813903445440067597,723664528632583413,3971654954790629858,13237976785169097271,17657219219630110646,4818654495423964205,17460361960573121707,13421535807961082768,3995736296090807483,13497022533377684279,16288124726747547318,5466009039456154868,12831073170438720299,15801764752569742132,290324327452502801,13239878647599029312,2207521040324273847,17417025097784299100,8193649469855239184,18320375411830213132,13342710139832550445,3693558176338807696,3071736518414939828,18193622970849251826,5515304325633855770,797331415559687099,13023760358413765483,13020488306413284850,16124063114410925492,8206042961465089346,18393509370101505559,17880748410045138221,16653778727202665773,1953303706677550609,12817559347206116063,1289452379135930801,801097444823538462,16442063626292012815,6106231372280370463,16078168751267164337,13821472761464956754,4377830830489322685,12765693572053205273,15602754533212083389,13315770297305146719,803067198556852459,17908597544164295179,9561679193773856080,1235412728289759006,16107424893600565538,13315770298400737362,803067198556393707,9809497004735828491,11902442692293513813,16077433619407515128,10525234560507362386,2707267408755656841,3313193913973823625,11991398025299943301,4039214856966191240,17476382378586328451,9812719649567585581,11027920834911072271,484057480300808567,13317745437087277073,11660102124837742781,5971580634261207468,12830950027403596478,6779375714407303968,17450192441621788962,13297119017264411949,3130896679376827570,2500098153080795874,1237243247590563646,3119737024771823905,1142557657006268177,15071297020597]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_8 : List (List Nat) := [[w8,w1,w2,w3,w0,w17],[w39,w1,w4,w2,w3,w0,w17],[w15,w21,w1,w4,w2,w3,w0,w5],[w21,w23,w1,w4,w2,w3,w6,w5],[w21,w1,w4,w2,w3,w6,w44,w5],[w15,w21,w1,w4,w2,w3,w6,w5],[w21,w94,w1,w4,w2,w3,w6,w5],[w32,w1,w249,w2,w3,w0,w5],[w403,w1,w4,w2,w3,w0,w5],[w11,w1,w4,w2,w3,w6,w0,w50],[w11,w1,w4,w2,w3,w0,w250],[w39,w11,w1,w4,w2,w3,w6,w0],[w11,w1,w4,w2,w3,w6,w0,w44],[w15,w11,w1,w4,w2,w3,w6,w0],[w15,w11,w1,w4,w2,w3,w0],[w8,w11,w1,w2,w3,w6,w0],[w11,w1,w4,w2,w3,w6,w0,w43],[w1,w4,w2,w404,w3,w0,w5],[w116,w1,w4,w2,w3,w6,w0,w5],[w10,w116,w1,w4,w2,w3,w0,w5],[w85,w1,w4,w2,w3,w6,w0],[w160,w1,w4,w3,w0,w5],[w15,w1,w4,w45,w2,w3,w0,w5],[w1,w4,w45,w3,w6,w0,w43,w5],[w59,w1,w4,w45,w2,w3,w0,w5],[w1,w2,w3,w6,w0,w13,w50,w5],[w1,w2,w3,w0,w13,w50,w5],[w8,w1,w2,w3,w6,w0,w50,w5],[w8,w1,w2,w3,w0,w50,w5],[w251,w4,w2,w3,w6,w0,w5],[w108,w1,w4,w2,w3,w0,w5],[w63,w1,w4,w2,w3,w6,w0,w5],[w108,w63,w4,w2,w3,w0,w5],[w63,w4,w2,w3,w6,w0,w5],[w100,w1,w2,w3,w0,w5],[w15,w35,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w252,w3,w6,w0],[w39,w1,w2,w3,w6,w0,w13,w5],[w39,w1,w2,w3,w0,w13,w5],[w8,w39,w1,w2,w3,w6,w0,w5],[w8,w39,w1,w2,w3,w0,w5],[w49,w39,w1,w4,w3,w6,w0,w5],[w1,w4,w2,w405,w3,w0,w5],[w406,w113,w1,w4,w2,w3,w0,w5],[w113,w407,w1,w4,w2,w3,w0,w5],[w161,w1,w4,w2,w3,w0,w5],[w1,w134,w2,w3,w0,w207,w5],[w161,w1,w134,w2,w3,w0,w5],[w84,w1,w2,w3,w6,w0,w5],[w1,w4,w86,w3,w6,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_8 : LevelN true s30_T 7 s30_d_7_8 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 1009 [1232175491261445609,17465767820402143720,2315658426574683933,16090075610021907230,2487315528764064610,1802272247033630481,5412909713930016145,16509777049295065688,10060382621239611794,13678874236709691164,15273040809699439135,15839657683655326733,4124133774276563904,14449651613657934227,18249487321591187333,12280044580849281899,15851859394424778930,2463102565858291189,12830703632126661939,16078116900218458354,1106685602393275504,5971715635412348405,15553624084291769022,3310400614202126519,3311587537904131858,15785434528262001286,15801806330020421451,16864644373976838673,13237964006289282961,1006759742066046647,7677277748809415450,14680439261661386811,12732310249922630059,4819673650208313120,16582993779487613995,2180686829928004481,3595796845326787295,9359920617403659699,2184777275008071739,13310908433587004939,12990829607792881336,13454802587605120170,12885512526248685050,4268617762402915251,16407408268074475323,12804527248232338128,12762839860023374259,10489687597388788670,11280656122258245761,14455480037465360524,3352006657554745801,9406621798944678162,2172181669132102459,3337824398205805668,5293862932731077714,11553147805219861504,16117013805584229034,7274732226887757088,4290640074156931599,6585501015539943976,3360427125790565979,17411161587501378210,6243858746680865380,5925473237087795339,2690256856097898978,3312089684126278373,17361692200642142039,16311622728321761762,15747719396909026113,1229073092307368121,3653179659666991915,12732292657736526635,13357477632996324016,15192958408116646174,1953204595578762195,16950272525543874107,4264080069514488593,9300737296686591291,10132123351482221233,16738555575751610252,14449971486865786033,4263574731284400265,289489837170376776,13239878647599009419,17920580140219934391,12019403083886280919,6599170687658184556,3977689466333563500,12732407783442049907,9825878681679415328,3312847655941705677,3544764544631830919,10576752321424603341,9740711801531797801,1236681390619177753,6667748054192970882,3314001584842019480,15791916220601125527,2500111021958467000,3398927349621402398,17490981357976679103,5056969891910506285,14067190435697863517,12877430423550635058,14857682]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_9 : List (List Nat) := [[w162,w1,w4,w3,w6,w0,w5],[w23,w4,w2,w3,w0,w44,w5],[w23,w1,w2,w3,w0,w13,w5],[w8,w23,w1,w4,w2,w3,w0,w5],[w8,w23,w1,w2,w3,w0,w5],[w49,w23,w1,w4,w2,w3,w0,w5],[w1,w72,w4,w2,w3,w0,w44,w5],[w1,w2,w3,w6,w0,w44,w13,w5],[w1,w2,w3,w0,w44,w13,w5],[w8,w1,w4,w2,w3,w0,w44,w5],[w8,w1,w2,w3,w6,w0,w44,w5],[w8,w1,w2,w3,w0,w44,w5],[w10,w1,w4,w2,w3,w6,w0,w44],[w15,w94,w4,w2,w3,w0,w5],[w15,w1,w72,w4,w2,w3,w0,w5],[w15,w1,w2,w3,w6,w0,w13,w5],[w15,w1,w2,w3,w0,w13,w5],[w15,w8,w1,w4,w2,w3,w0,w5],[w15,w8,w1,w2,w3,w6,w0,w5],[w15,w8,w1,w2,w3,w0,w5],[w15,w1,w4,w173,w2,w3,w0,w5],[w15,w49,w1,w4,w2,w3,w0,w5],[w15,w10,w1,w4,w2,w3,w6,w0],[w408,w1,w2,w3,w6,w0,w5],[w94,w1,w2,w3,w0,w13,w5],[w8,w94,w1,w4,w2,w3,w0,w5],[w8,w94,w1,w2,w3,w0,w5],[w409,w1,w4,w2,w3,w6,w0,w5],[w1,w2,w3,w6,w0,w13,w43,w5],[w1,w2,w3,w0,w13,w43,w5],[w135,w1,w2,w3,w0,w13,w5],[w10,w1,w2,w3,w6,w0,w13],[w58,w1,w4,w2,w3,w6,w0,w5],[w8,w10,w1,w4,w2,w3,w6,w0],[w8,w1,w163,w2,w3,w6,w0,w5],[w8,w58,w1,w2,w3,w6,w0,w5],[w8,w1,w2,w3,w6,w0,w17],[w8,w1,w2,w3,w6,w0,w43,w5],[w8,w1,w2,w3,w0,w43,w5],[w8,w135,w1,w2,w3,w0,w5],[w8,w10,w1,w2,w3,w6,w0],[w8,w1,w163,w2,w3,w0,w5],[w8,w58,w1,w2,w3,w0,w5],[w410,w1,w4,w2,w3,w6,w0,w5],[w109,w1,w2,w3,w6,w0,w5],[w1,w4,w173,w3,w0,w43,w5],[w10,w1,w4,w2,w3,w6,w0,w43],[w212,w4,w2,w3,w6,w0,w5],[w64,w1,w4,w2,w3,w6,w0,w5],[w64,w4,w2,w3,w6,w0,w5],[w49,w135,w1,w4,w3,w0,w5],[w49,w10,w1,w4,w2,w3,w6,w0],[w1,w411,w2,w3,w6,w0,w5],[w1,w132,w90,w4,w2,w3,w0,w5],[w59,w1,w90,w4,w2,w3,w0,w5],[w59,w1,w4,w253,w2,w3,w0,w5],[w10,w213,w1,w4,w2,w3,w0,w5],[w10,w412,w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_9 : LevelN true s30_T 7 s30_d_7_9 := levelStep_fast (nl := 420) (nx := s30_x_6) (decHints s30_P 1086 [12570355392296665570,13269922183548942987,8277435294218395171,14259154955152826623,10028156309401547446,16081557379986726190,12876270394007534450,15185525179195502819,720064852878962160,10199870501163270879,15181866009583977183,9855896857288556477,17489028624701685579,13305026048583231533,5442647616970947010,11669588272655927339,17410762167151438635,16111678212288772141,10046548766136072834,17921428803494132186,15182403833654599555,12961344192993548491,2446214076995531442,10309569488073503023,2166197283051516336,3109578235483854607,1085501548306377489,17753998800087781781,10157919512627456992,16129657396607881951,3137883237817827730,17927080297641217822,17374633106853088153,193956872697403405,9430303600602481375,3030342980842673760,5444306166765792043,16209784780314507855,3110642837265263403,13011707581476711739,5580225037036810467,10583225002092230433,13628505935535100405,2256855998959135677,15245493080442875381,10037266903056096219,14176692054342365642,9417793255911898072,17908714748711050396,12759252728392948013,18127797367833014546,10583416440878194596,17488237265386745342,16076212331400395053,15249997293409755810,13309742783990024377,12446740606796668328,12889884424037176031,470206287389571261,2171493879788449947,12948608501140106027,18289875455675970481,17572785020734236717,648482964937456929,13411597752615116509,11669252004510313970,9821087146856688427,17363842436192742219,2277124627963546764,13631166407826453178,12885838860540063225,12957651977317982718,16946217377394979550,13744527763617557262,1418966706913784254,15185769739019873083,4268035768718586547,12885396578768118299,12876370690943671998,3119739096820445460,3407900668603896543,13525025605085240855,985869263737745836,17928216738878132409,943819866742958381,3103309223034528479,16265082040504787441,3310914984285507873,12862986571427798809,2441474134412643204,2486746594406215954,1125038931728013593,3360494133764016335,5473555534339808290,13741081776426681528,12838620088022250019,3012643317426206852,12876387364979997122,16071990271174192658,17488285610861051778,11009485355275591441,5442682744193189918,10126380126052620575,4264337369924734104,16077433619400568312,3035163992444417458,3312545628743565841,12878654051633051771,12817872436184988035,4192287268771933693,6618985074113389099,3106958941598888671,13988429766043863910,11599216736752077606,10018450947605999091,4477624937479879554,3030794572242379876,12883441675938770418,1123353184569109691,17887043901837749754,11943456820089123478,12950114120206835595,12844903726154154942,3030672057965262264,12838687154631355890,3364954945750773234,11597024892404521819,17639398163951170271,2983835051279203373,3657829136835090801,194184933849926444,1822692930072396511,12986891120745681159,1561501102110366538,14680417538702237552,6605288662062795541,45999700907]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := (((s30_d_7_0 ++ s30_d_7_1) ++ (s30_d_7_2 ++ (s30_d_7_3 ++ s30_d_7_4))) ++ ((s30_d_7_5 ++ s30_d_7_6) ++ (s30_d_7_7 ++ (s30_d_7_8 ++ s30_d_7_9))))
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append (LevelN_append (LevelN_append s30_l_7_0 s30_l_7_1) (LevelN_append s30_l_7_2 (LevelN_append s30_l_7_3 s30_l_7_4))) (LevelN_append (LevelN_append s30_l_7_5 s30_l_7_6) (LevelN_append s30_l_7_7 (LevelN_append s30_l_7_8 s30_l_7_9))))
def s30_x_7 := toC16 s30_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_7 : 599 = s30_d_7.length := by decide +kernel
def s30_d_8_0 : List (List Nat) := [[w413,w1,w4,w2,w3,w0,w5],[w51,w1,w4,w2,w3,w0,w165,w5],[w1,w4,w2,w3,w0,w165,w5],[w414,w1,w4,w2,w3,w0,w5],[w93,w51,w1,w4,w2,w3,w0,w5],[w93,w1,w4,w2,w3,w0,w5],[w415,w1,w4,w2,w3,w0,w5],[w216,w1,w4,w2,w3,w0,w5],[w51,w25,w4,w2,w3,w0,w5],[w114,w51,w4,w2,w3,w0,w5],[w51,w1,w4,w2,w3,w6,w0,w5],[w10,w51,w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_0 : LevelN true s30_T 8 s30_d_8_0 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 887 [5301743061852658329,13373361558505745300,833370000830600886,14883808534010652969,11068319435650801887,14954648555838085272,3004462937711525533,10565568360380733993,638656304856368905,1340273379795209679,17917763371410716961,6511588621936122381,9938778762219902766,8433370276288891273,9628941779217249545,2897298030340726008,7734850357652940072,16544422007370635189,11140028660364714738,8906268023977120798,16814636395306400123,16859210469222690993,4507515119842197153,17430371484640903653,9684999178157513201,2995064844533631775,16107573323446784529,11466052067836663456,9913037035757802014,10925992244224242168,3874362965758513392,9707151791647654748,13483631579361048699,801837009334147478,10010562639900704575,12299888170683654026,10995713081365801708,10561239751249729688,6668458344007465090,2272945286076859848,2467834665988317067,10634006498090538226,8884330460624630964,17985505102347848523,13423905709261689266,9562461765940191460,1742412698360483403,797162494501787502,13021176609594413233,3397601670001570998,9955820611469387048,14748385042482547531,1029957298255028641,3323008795375904808,8145622702204261423,12725951748161052672,1270308736213261988,11216690575742955889,13380227546988061872,7082765501680050441,989015774209368418,8101976829656150171,43628889288744160,207459224153924256,1289718384896106782,2387999746564481054,11294100637499968286,17488201511673721490,1300989510602281602,1198138635523789871,9561738045445052177,17374241647090140806,17444967578504126930,1689307302620112341,1154241922470020712,12883424286661006065,2112000400892932331,2441315877549837067,18817054624587]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_1 : List (List Nat) := [[w1,w4,w416,w2,w3,w0,w5],[w417,w1,w4,w2,w3,w0,w5],[w1,w4,w115,w3,w0,w5],[w1,w4,w418,w3,w0,w5],[w1,w4,w2,w3,w0,w419,w5],[w1,w4,w420,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w421,w5],[w1,w111,w4,w2,w3,w0,w5],[w1,w103,w4,w2,w3,w0,w5],[w1,w103,w4,w2,w3,w0],[w74,w25,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_1 : LevelN true s30_T 8 s30_d_8_1 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 632 [7232939224041652711,12716766427101815651,4797240922175350,11195387790615380123,3910917186784203232,12716893878573090358,1202761780275097607,1145887920165949707,16149367192361218048,12818122447473478069,8205873397498036657,16221456653765778398,16653768133127102897,7642075695805046337,12889790200170013034,13411053279393210805,11893473876965962163,18334682972093260517,5828141294359878408,3322282218483831854,12805899463674999221,1690853288483205558,5519757764256140142,1953220442345228960,14602018684172542175,14054682962724068884,12805623464781429552,7717898156956840375,12804033568171956087,4254840679735889393,1984413922629902604,504410880583393566,11050027645596198430,43628798179383669,16149454596612566624,482020428788468146,6750665308529990523,504410854936065291,5087232252104476414,554078022823982646,802361064614264939,10511434943247872178,698060770927811273,5256229197214770688,504597153533873954,5048828823577102590,554078022823982646,1152959241567924843,6917699454595358750,6776143791156977950,10398776449495533041,6409226940479072529,11168954671547113826,4514263496286208,3096983810105345,2726796992124689,16149362907123692538,16221508463551872529,33062131543553]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_2 : List (List Nat) := [[w74,w1,w4,w2,w3,w6,w0,w5],[w10,w74,w1,w4,w2,w3,w0,w5],[w66,w1,w4,w2,w3,w6,w0,w5],[w10,w66,w1,w4,w2,w3,w0,w5],[w7,w4,w2,w9,w3,w0,w5],[w25,w4,w2,w9,w3,w0,w5],[w1,w24,w4,w9,w3,w0,w5],[w1,w219,w4,w2,w3,w0,w5],[w1,w14,w4,w2,w9,w3,w0,w5],[w1,w4,w2,w9,w3,w0,w37,w5],[w21,w1,w4,w2,w9,w3,w0,w5],[w32,w1,w4,w2,w9,w3,w0,w5],[w1,w29,w4,w2,w9,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_2 : LevelN true s30_T 8 s30_d_8_2 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 992 [917533368212656657,17488042508214006274,1300989511223038504,1198138635507015775,9561738045445052177,17374241647090140806,17508570405704687876,1689307300053198134,1154241922470020712,13531942633002304753,1011922285060344763,2167565888866311954,2243092802541237426,12830398189066653992,3126664073454963900,2489119162334139686,4317610091402016946,698115341227898920,17429516538197543835,11836135292026504468,3387889205013875200,2455853916256004530,1061491280763234335,2355579054052916402,3434872309669831339,7237181589113935090,522944241153810020,18051822928808418048,17717194358843150091,5731100383824166776,43628647267927288,16165635877341437536,17892666037722024375,145353669321079522,18047037854139325184,136927637616017283,2819010285253320194,16573257280248645362,49552369182480113,5124852773755591486,3700607887071397406,4908474371097907043,8301511358762202179,17561852183846991667,17934243996087411981,17450198541090087848,2323822500112265382,13380312171502056672,6456309648126052279,2957616707112008089,10563551310571766755,12889405693795958937,9568038835747692041,4055634558925622302,14411677174179579955,9491346907811159540,17903153872618685058,16725103239880018102,5500362022139835585,9866687159842119954,2158274173980300216,4268264466475425862,13741014320567318905,3763676391882866387,13751806898983877428,16085712097676882353,16934573049988449889,12725769227520043793,9960594302906774457,4049941715140378624,8006696488686684483,2919379295768524812,2198276160472254239,9770445601284251421,9227743821925543816,6181456234060834843,13402890784225694237,4284123582473913267,1040309778979488695,4317609692370082715,13746516498020077256,8751725445582667454,4317891937215153979,17042667978899545147,12762848148902058779,2199683514979565262,10678958865260253037,13380228238485225880,10923625726436358153,1983289764530913927,7923786339983616952,37948591752797839]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_3 : List (List Nat) := [[w11,w1,w4,w2,w9,w3,w0,w5],[w35,w1,w4,w9,w3,w0,w5],[w1,w4,w2,w42,w3,w0,w5],[w166,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w77,w3,w0,w5],[w1,w4,w2,w9,w3,w6,w0,w5],[w10,w1,w4,w2,w9,w3,w0,w5],[w1,w422,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w78,w5],[w1,w4,w2,w33,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_3 : LevelN true s30_T 8 s30_d_8_3 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 798 [4265810121230884874,2573533409644361540,13295254074424007426,14728737548906581123,8753092475939648204,2374439051872863160,1953379227038063419,1725666783915724687,2764994444136591883,3765712075177813220,12913020928860108260,16615734946295067445,4288473835939323441,6606274324728230371,20513434395734499,8115369701623586880,3899538798670746015,17739669026135143359,3690686898935664482,4482065890514344704,12684300919913514672,13127891718970017462,13105556226342347504,6338305627680349705,8463834923487478240,8906720042161488789,6124902874930983035,6692393155402879157,18342913144304580576,11168935856417261069,16509643960746913792,15997912533315579393,16974769279115438323,2819010285253303815,14367538300524530,8906720043156373659,11813705668299829371,11477456589184795103,2489350073433677317,13308737829911836447,626176634994679720,10068068681414915647,13801772994834993682,2262486100913929210,3804402834607237304,13308396077552271243,10018451589284019388,13067122862111455135,12733680605866408120,17449716523267195568,12368941910955859828,9490131879997468672,17295230679947494196,13334880946725005597,13195394016487321833,12385737604981762858,2387236257705096991,13523126452377846258,13453753469207554830,2832642097053479090,3739806585581872927,16583069885500962350,12928487835404017201,16112073628785539895,9093489722052416657,16369460936984568809,3657826894388534817,7232891314543879731,6437712247893732960,11468150311049227255,3201549385812192827,14389963121356388019,14551945580647430066,5052530697295319221,9107179136400901638,17950493849897660899,11469814476345690397,5546516724285696509,13164039178490676035,3705116380560063286,3389964771112132083,16369509554226655417,7852359733463713777,1999]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_4 : List (List Nat) := [[w1,w4,w2,w167,w3,w0,w5],[w20,w7,w4,w2,w3,w0,w5],[w20,w25,w4,w2,w3,w0,w5],[w20,w1,w14,w4,w2,w3,w0,w5],[w20,w1,w4,w2,w3,w0,w37,w5],[w21,w20,w1,w4,w2,w3,w0,w5],[w20,w32,w1,w4,w2,w3,w0,w5],[w20,w1,w29,w4,w2,w3,w0,w5],[w20,w11,w1,w4,w2,w3,w0,w5],[w20,w1,w4,w2,w3,w6,w0,w5],[w10,w20,w1,w4,w2,w3,w0,w5],[w423,w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_4 : LevelN true s30_T 8 s30_d_8_4 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 928 [820887368064971238,13340193703217802291,16946678290698703486,17163271725317304802,18010658741790684011,4165703164963299807,5071811992455687262,13158143729800209994,16592983574975735305,11529321266995201185,700784861784432430,17847531113597958863,6961273857910353754,12725773734898262126,12817063075775192569,3342903158401353318,6968728927818423810,12702999115440219659,554469620590426057,12892434210970789376,13158120284584276526,12717209913798354441,10630889797463284489,11067657904711499971,12803946943252580727,723427053352079553,9376717414802687176,2899052190952076104,2486200199355955240,13275234270807816584,3661239361486966147,16085676405998990139,13275465523717389233,723456265971104979,4290437168754503739,4309157817400159006,13297356984901370800,2157241277785777086,12285820377036851659,1052575969668465800,17476361232678879240,9347253563023743773,11481083863119171358,14916195229345386797,9812976211712944860,16085552161096204536,8617786817971437489,13098784953015189193,16938579063593091505,13380268384528867338,4317983045181999113,13325002703596012472,9490706966519078787,8762176468931000632,13118720438051564951,2580387758755344817,17908684317456993035,4842645179006955360,9491595212888848816,3619530102646185602,13603535646440534843,1953191082513904051,12732323699059454479,12701052803122989600,13603272361368029625,15059210308064066435,17560575650847427314,12831069939395672864,14666832810129191416,2157718862344401867,13312534032898634540,3106068119707615064,10055175366763023115,6565668311735638778,5484807894987186059,8943575747566879199,10055143915891139131,3323528548021449780,6584019121847907826,13090871179554709299,13969884615200189274,4540810709620722347,2284998605392636347,12379113322301170216,6173216606025092795,12731872649105177269,7718601016151354146,4543757238761168811,5129044732973069819,8865248365181880126,13373786099279304368,13691475297184582544,12889511341007438820,31596041]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_5 : List (List Nat) := [[w1,w4,w2,w3,w0,w424,w5],[w1,w82,w4,w2,w3,w0,w5],[w1,w425,w4,w2,w3,w0,w5],[w80,w1,w4,w2,w3,w6,w0,w5],[w10,w80,w1,w4,w2,w3,w0,w5],[w19,w7,w4,w2,w3,w0,w5],[w7,w1,w4,w88,w2,w3,w0,w5],[w38,w7,w1,w4,w2,w3,w0,w5],[w38,w1,w4,w2,w3,w0,w5],[w7,w1,w4,w16,w3,w0,w5],[w1,w4,w16,w3,w0,w5],[w18,w7,w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_5 : LevelN true s30_T 8 s30_d_8_5 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 819 [16149416163042804192,4289495401786923089,7712892512108430264,8906847956716160688,13099878345179677152,10223239641148230480,5640270665920246713,8897875946127452928,17014033976391911088,945192704953491634,13275354115872784868,11181881403344436099,795640845236564448,11015246017422471168,810846139635185467,17468064034246275140,316628709883964445,4288468874040686622,3324184957073351739,1061491280763234079,16086046370368896178,5975183733823784145,10025611663754730997,16950284699184969906,4867041263795841083,1120159398244168514,17601680266701238826,4910372188020960541,17312739132802899978,3147772050820471586,16983860492211745266,12732427067162610464,12339347010391581216,12682174121692560050,5808334758247542358,12730104269783322624,7799986752183114665,10948783999047226358,11171881644245295327,6223025664920625375,699472094818650870,8352521829475878299,15122877519066081991,12266463575764351661,768441056019225371,2210935223307357957,14297733487955792351,13812769120646306570,16087407761583635151,7767207425801375136,13254187164450360262,16081824240037388767,12306537513012294625,9991388218385214766,11718888404185897640,2157763287061029343,16113349471556840062,1008701725337321328,8762309488039485418,13351265488398297465,8753037708482935702,17481016144682936585,9847306031764975133,11718887526413426570,9915001804119060114,7665656936509005774,6781852225650948778,3198332848666199718,18062352243040334694,2160574021927095837,17428928487730831326,7129725277191478768,6719122093851279870,3658017042037071709,2158897538054612531,17428806441823756143,13844034120821626329,2158866737026506290,14684666083334645455,16841140896817609418,16139770474591682656,5648721790196166385,17428827903475211132,14313256168041965167,7377090663175407211,13577164014202499295,31846]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_6 : List (List Nat) := [[w18,w7,w1,w4,w3,w0,w5],[w18,w1,w4,w3,w0,w5],[w23,w1,w4,w2,w3,w0,w5],[w12,w7,w1,w4,w2,w3,w0,w5],[w12,w1,w4,w2,w3,w0,w5],[w7,w4,w2,w3,w0,w40,w5],[w7,w1,w24,w4,w2,w3,w0,w5],[w81,w7,w1,w4,w2,w3,w0,w5],[w7,w1,w14,w4,w2,w3,w0,w5],[w7,w1,w4,w2,w3,w0,w37,w5],[w21,w7,w1,w4,w2,w3,w0,w5],[w32,w7,w1,w4,w2,w3,w0,w5],[w7,w1,w29,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_6 : LevelN true s30_T 8 s30_d_8_6 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 1041 [16121948109590378086,1006490814533844994,16121873032463940619,11746196779467260418,13094915646388058942,7377372138218829765,7668011881774852778,7684551497700764262,6930466416116541094,17943149607017448159,7710971415974879277,6967314348951843039,11959977039445345916,6587193983251579615,13161390195644358446,12950166165421523429,3315457872046525941,8824709538544365042,4193882912836155818,8910292400064840874,16932314401563437994,10055149482282734835,15137407088283454221,3102693355628342768,10055177932042189919,1359958793268736223,1006751053341964470,12876548759073037627,12660392332549603263,3313183451252786443,5767344966550862961,13449685687780698629,3314633793713610234,12369781849911700032,12299254349559083231,16077472518765453503,17703895648643823890,18131824103733025549,15648788295172488026,12340630099580103536,1111029338811085491,18087219966535448505,13450878388827532043,12303449213966986154,11939288540454641579,3310913939984530091,10446398038005754833,1004634704421511083,13453009580407840555,17703896063599644154,12878801947270517293,13334977137266048959,13816958670927270138,18026518405521994418,3310962105413987613,17312450447329132624,9308370917345874477,2512760110583775718,8227496530564091382,3342480294526622464,2162261108135146208,16121903899963190335,5293862940242127138,1034556995970806582,16073647434166809014,5721272180807855378,8937020066466053734,11686266382508756635,12422734419678985148,7402904484587143391,2512940619832731516,12393913229725117565,436457170891728550,16117360670321330880,1007675657853730594,5459263680434236735,7357504519224672692,7694070057899200781,11071351768587545702,9210388524941420400,14835384429603577719,13296318106866490864,1953290163329755121,16225890092414094412,730478116349337354,5511013955732830095,13380401642350136405,18428645231305731081,1008383744726025005,1006467514840648827,3665740078711262331,18221249492587877718,1962310509064449821,1953227397801750751,973672476664788461,17920068919909879057,6150439693890966849,14132167047703610796,13086063795121775979,17956660224661181785,14296087634295235373,13813073321642276107,10762533145873872223,17428650181953292663,1004787086183563511,2097300472958847131,3890849352346840565,6150422715553414351,1006870703446447389,1005742722175262619,776773479471994283,12303834923557023856,13878857151548147034,14507517150554286074,10079583293044389754,16094896527155196383,4290717542281611522,1228898772153221624,4754588304164613901,12745005275538019820,14519529392270426619,11076586902798571937,2158929697691965305,16076593516376362911,14326427296979467440,3139340927840006835,17847634415360942815,10949977887009000205,13380209227826199405,17274331343189368585,12745061110618389185,12]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_7 : List (List Nat) := [[w11,w7,w1,w4,w2,w3,w0,w5],[w7,w1,w4,w45,w2,w3,w0,w5],[w35,w7,w1,w4,w2,w3,w0,w5],[w7,w1,w4,w112,w2,w3,w0,w5],[w7,w1,w4,w2,w3,w6,w0,w5],[w10,w7,w1,w4,w2,w3,w0,w5],[w1,w14,w4,w2,w3,w0,w40,w5],[w32,w1,w4,w2,w3,w0,w40,w5],[w1,w426,w4,w2,w3,w0,w5],[w1,w29,w4,w2,w3,w0,w40,w5],[w11,w1,w4,w2,w3,w0,w40,w5],[w1,w4,w2,w3,w6,w0,w40,w5],[w1,w4,w2,w3,w0,w133,w5],[w19,w1,w4,w427,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_7 : LevelN true s30_T 8 s30_d_8_7 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 1007 [11707889182538934183,848483020313329834,12462355125677104027,17428800229587189755,206920370054177010,17360177755984706443,6857712557677550401,14944899254169088188,8227510013554003455,17361300489842248319,18280356361858439949,5081102409170355245,14065696304482616068,17754093591316935755,6944657427805655341,3313184528555969212,27278573180398612,2189385898628201574,6513612448518123109,16841140872474916268,6071660849807097952,4952889998433794950,1359917983344211907,4496069510891958822,14188122709491148389,4818645614948961015,4953022575953181637,1034557103462888292,6945307848317756214,14683646783973407840,13866502699160448506,4818664392258283959,2383061145624460904,17923185084467191282,12745129634185789485,13460075163960798143,193666928545411234,1359821057110523019,6565674583061295802,4818581173200466143,10040083822112799241,4818768235883344607,17594998882382917116,16139725883953045420,7764417825808969794,16072236536239425212,6195822056475443120,17702623192738190047,5830390254785598765,16078432471883273472,207073013931881713,13482666763627978541,3124016810173718286,16098994270516218635,3313159853300380096,3337942338315875683,6108381989491575547,1083601351132712021,3311081270159794007,1104883098022902853,6128367221602752407,3311650236439573787,6485364957812487525,1083601352474915061,18190311929767464791,17720632439888285692,6165082400949097840,4276197883933054300,16172426744284712789,12712259198099153087,10923926849464597255,10511470123338501017,6800436103051864409,723481202791133920,15260120602587893357,11168996783265140678,7898767655361704091,18190304345672187929,1085082147596244697,17786420850177410039,13482575635932724237,3101585049516817261,15057335722526416906,10749517639866497456,17495401563448373495,14755801045524085872,8751282012642132940,14758560891520644879,14707413865370455240,14707836971072076571,13055357787570852575,759853979127249931,17605379444230687498,5971726024400101232,16100632975304371710,13426039712923145810,627498264061239528,14680551009384247451,4490587029122037179,12691108912119854588,17428963980823166976,9083640318428280109,12749623162074915551,3341671589240712690,698867450755965796,3106929247223525483,18182486714851546379,15370072075533287509,6031363454543447444,768634568563601845,15450459638383094282,13964489266921446148,1501036511360209]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_8 : List (List Nat) := [[w19,w1,w170,w4,w2,w3,w0,w5],[w1,w170,w4,w2,w3,w0,w5],[w19,w1,w4,w236,w2,w3,w0,w5],[w237,w1,w4,w2,w3,w0,w5],[w19,w1,w4,w2,w3,w0,w54,w5],[w1,w4,w2,w3,w0,w54,w5],[w19,w28,w4,w2,w3,w0,w5],[w19,w1,w24,w4,w2,w3,w0,w5],[w19,w81,w1,w4,w2,w3,w0,w5],[w19,w1,w14,w4,w2,w3,w0,w5],[w19,w32,w1,w4,w2,w3,w0,w5],[w19,w1,w29,w4,w2,w3,w0,w5],[w19,w11,w1,w4,w2,w3,w0,w5],[w19,w1,w4,w45,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_8 : LevelN true s30_T 8 s30_d_8_8 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 989 [873228671248553381,6179184207697827205,2206940436715491925,12731947086255577685,13962111981038406073,1006203632204787185,11666990078476506460,11943791997877790889,4123399403525000277,8749253523995539785,2957616707117058313,17575391341539055593,6220919296434199565,13241399035554071867,456602943138717925,16090711615989736966,11203836942396741218,2025688503024616974,6509245611385512671,6076291943994185561,13165525522659890539,17431778687809498710,17946751871212029485,12876285851581393808,13898015728097688250,12962814502187507288,17707408464893034946,15372301614504551981,6539472448471698937,12273806267445353557,15231982811126323797,18042228369853394420,12751573985970330637,2184334165419951446,17922791223874791610,13067946444776446989,14600866506564815528,13658163909502352033,15374271940195622283,8266874083933524667,13312186259193338923,18068687495446138360,16084804168267986477,12876285851602731122,13384943959385312760,13236843159267956402,12808326068674085314,17316391495977316432,16184529953816400429,16149452930072714835,16093910074050682449,6917699452600710544,14119318223957712990,8277529199781037142,5293862937098391380,16552911935521108790,17372744274211969888,16628400219427878445,1080970467495404754,17420428100393366875,16138664609902389037,17831295080140795776,15370038353681282861,12984802928619681652,13647625525196601281,8936915612656385297,5572453386940714651,2025579312836080351,15449120674055939773,3311808142540958676,9587136076956491703,1248994295358719259,16121776093218497247,17756302815007169728,14352397298724090032,16090610903512194076,16092699324266183616,16090611495061511360,13282739930371216210,1248994295358404689,796968141402933949,13626797690977295259,6113051920434053343,13366496033991876437,3904041524794333535,1983289595065235865,1953244958584389855,723438016578452589,17786642919206076639,852986892073572141,5601727825476361115,2256864992622878236,2519533057395658229,10915031870738847013,13817288966011822328,3169632654556590315,3310913609882536732,1109659141328079590,589396870881319691,14591472576109681741,2039317530122517708,1005762125311827726,9600361939809263612,3895151316731905638,6944673095849498211,15168932019711665750,17753196390902400596,7286370660872101040,31790]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_9 : List (List Nat) := [[w19,w1,w4,w112,w2,w3,w0,w5],[w19,w1,w4,w2,w3,w6,w0,w5],[w239,w1,w4,w2,w3,w0,w5],[w1,w69,w4,w2,w3,w0,w5],[w28,w1,w14,w4,w2,w3,w0,w5],[w28,w1,w4,w2,w3,w0,w37,w5],[w21,w28,w1,w4,w2,w3,w0,w5],[w32,w28,w1,w4,w2,w3,w0,w5],[w28,w1,w29,w4,w2,w3,w0,w5],[w11,w28,w1,w4,w2,w3,w0,w5],[w28,w1,w4,w2,w3,w6,w0,w5],[w10,w28,w1,w4,w2,w3,w0,w5],[w101,w25,w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_9 : LevelN true s30_T 8 s30_d_8_9 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 955 [5201081724038573231,12751292487762311951,3702211471116284996,7351570223667555174,7506925375589870767,1052571303609569101,4496706648679706630,10039105622126650908,14252708994156448549,15050795806130266063,17693329062662835696,10965693908692879149,15889508417454899935,16075649386329615860,7714502399365083344,5891523172412098992,7161678195936387184,34629907811166980,11074907258807217003,2188872427454042297,11036525547263791584,11181881410208772105,16143997292194439648,16101133780080582759,481962358781419138,13165904107736365979,16954517267102882,16131322316526198368,3310903168342020242,12889405899954389017,12746245306453794313,11071941866592732498,9565866169273382089,17636580496191986508,342466548303219943,886088255541947898,893415136713576012,6426072348462004656,1104807934801427516,10583339337494347969,15913635830695538167,1962319121468878222,15068721315259012589,5811144416789855965,18289416461440323824,12704748442770992448,6141887162741005065,7299308053586960157,13971573766505171670,6526524659007312835,1953860543962511253,1233231834154915867,3337415653820764895,6133249178746179855,2300232162845889247,1220476515314662011,416126734070001146,14105572327277239195,16113535834662460883,9345460471938715010,15068704392590113004,1222142706248437453,5264143703500722421,7854560422610926701,13175400973127350681,13173516799936541105,17784891549095604927,17565095670789860611,3310316816143705603,1221007392328471897,2812282522989678655,14555809928008659660,11212570057057039299,4328238049156993264,14468975954899893452,13959957889510650300,17491067124121255868,3310969041548220717,15055783972623404071,6142040375397698764,14684984016985268498,4324212981303577531,13310999617806011147,3310911745894367935,10583354168374627113,3311706314027707903,17483782006938603353,1106247187200686637,3311213982722371057,12721414854285364201,14219337629531085577,1106197069627216835,11191633530044211025,2383060870450119950,12374708476741073586,12731872639917472699,12346779866343074482,49734695122101518,11212558334943080449,12756625023853322016,3034890798639358176,3312993785582603146,2385247654472710810,17429248396795923370,15069776886317]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_10 : List (List Nat) := [[w101,w1,w4,w2,w3,w0,w5],[w171,w25,w1,w4,w2,w3,w0,w5],[w25,w1,w4,w2,w3,w0,w56,w5],[w1,w4,w2,w3,w0,w56,w5],[w22,w25,w1,w4,w2,w3,w0,w5],[w22,w1,w4,w2,w3,w0,w5],[w25,w1,w24,w4,w2,w3,w0,w5],[w25,w1,w14,w4,w2,w3,w0,w5],[w21,w25,w1,w4,w2,w3,w0,w5],[w11,w25,w1,w4,w2,w3,w0],[w25,w1,w4,w45,w2,w3,w0,w5],[w35,w25,w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_10 : LevelN true s30_T 8 s30_d_8_10 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 994 [10705497266054434993,13022075544373859219,11736268021756769463,10448510612210257948,1030062851511329249,10583803331492777466,1030062851481508321,7376359826787275240,2382979297389338803,3310709092308729962,7638299241909973722,16552913249673716666,805575860789339744,2477659423870184038,12542431124814702182,12655923794299953887,16082629846535981818,16114357613983867856,12051408280940167602,2389915834403261230,1005095323777761217,3246518984830509629,15050918945609289200,11532323377028704690,11749789240388464143,15050802330751333135,11551932077472373331,3530275904754273020,6777718419252903439,3526863622684236078,16082621515845989135,17276745312394695632,6248035670387543633,16572154066080609659,11651620398718563586,17466685661761241269,12252528478873387136,11736290308617449648,17874692411049536682,3313147946778733249,16898618780991744539,18167322082571625411,13887459867888193408,15966864724954463238,5166437560886459863,17874585379143074668,2270086582099471232,273218106111276988,14618016145261464380,12017769704836787366,14602938838386079759,11181861499757120166,15961036183821970653,4385867418335621855,13976938490214145838,12889140347182049295,14708526039364257486,16082269466362189795,1330656546742509762,16552911935372473929,4264329485544528736,434059269834826463,1233537076097518118,27278573174855265,797467184868371954,17370771975246385678,11607964342599896333,11719987868951830425,13668908802386631058,5914034568205912964,2382580817515458037,2765793239072292274,17375134416984717744,13021228209022266413,14042078699950084381,7359209448451248792,801095396052546050,2843774785700172302,13022241726973225105,12889114328270221748,15064905633072484827,13021228210362442017,1225263739029171741,16086313476391243275,18139569300400380834,18185301424885947661,14640627012736854829,2931791647887598561,15329333621230123979,16121703171050953927,1093546934980556240,6705292208246144189,12406841149349935202,4842570447226416626,6130207454566660035,2739884443003727349,441952139693254154,795771953021361020,3310790348202188386,462360317415055308,11203836716377596416,9665299892806878734,8949851147213486907,16092875693460164187,2586921020990844594,2189424987427201574,124]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_11 : List (List Nat) := [[w428,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w429,w5],[w92,w1,w4,w2,w3,w0,w5],[w114,w1,w14,w4,w2,w3,w0,w5],[w21,w114,w1,w4,w2,w3,w0,w5],[w105,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w61,w5],[w60,w1,w4,w2,w3,w0,w5],[w91,w1,w4,w2,w3,w0,w5],[w254,w1,w24,w4,w3,w0,w5],[w1,w24,w4,w2,w3,w6,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_11 : LevelN true s30_T 8 s30_d_8_11 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 832 [7232781482777948272,12716766427101815651,1233637613556308374,16240269419284050187,698063309104029185,2164457771575141888,49539643246248417,10769675596675016222,3341671589230812277,698867313317012324,11203555853062287467,815647296809394299,17294016130394181813,949686733545012269,554060420758070377,12736103858427048059,16640244674241474751,3255522889635405313,6800436103051410189,10381147864327369440,1842537412993950912,13957979820519489911,1198134849159689556,7066729546195513889,1202655787243647014,40846533585932817,720621197744533970,5408430764903764640,6714287742990278912,12806023512543687137,2102387132714824884,1301841372700090641,3910321972306031150,13218878976383415926,13237688679380924085,3313059821337144165,9020140556541143661,3340296835767068310,16551260924844862054,13710005356178520977,16078568848204609115,4942969186402671058,406139241684460980,16447412065974289749,10904223608659371441,10439233507790919507,6574770864593454011,6591962996161045941,4908461229254335339,5815566978531667540,3310246906063302133,5135114281732512461,6587477133528250158,4930134802995829627,12829399446728814068,4268164375958597104,3312627182905007689,3183470740005412002,10644699609984949282,16094702075790463929,16078446802413926608,801106508999434978,4662363914931146929,13094134242235299255,4918534584671592230,2512809779565314529,3310656958001828091,6619814131551822140,16230460628272044875,1689150307238634289,3869491348592059159,837178341555562035,2729563103294472372,5466010466609454987,1230156573798634207,4777400788981625547,12844907027438120434,1233473879627607538,1234289638002265611,1499943996251838231,1971199022608960289,2168451193307351899,516831]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_12 : List (List Nat) := [[w10,w1,w24,w4,w2,w3,w0,w5],[w1,w4,w2,w430,w3,w0,w5],[w431,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w432,w5],[w1,w4,w2,w177,w3,w0,w5],[w1,w4,w2,w248,w3,w0,w5],[w67,w1,w4,w112,w3,w0,w5],[w67,w1,w4,w2,w3,w6,w0,w5],[w10,w67,w1,w4,w2,w3,w0,w5],[w433,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w231,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_12 : LevelN true s30_T 8 s30_d_8_12 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 747 [17601631046706160351,4910372398742806061,15788286811730048785,16347803980497882715,12873243341780333079,5408466003142190269,12732008396477352907,13020210753214484752,7053514912365948413,16263274173301153894,3693806008299232864,4481329788603806531,13236562753720791521,1228093676076889777,7377988133984153115,1964382265974087776,1980206678320880491,12757309161942510363,12880771786834080016,1945834804085678305,16263027386635891483,3328694753865872066,461061398600008502,8451384674795532774,8307702307659281737,3941611964708647747,6116868149875225467,3595654859589020462,3687378297484109342,4272072940916530787,10644604723582803511,3944840407815504699,12746228403812152187,16369509592422462384,7377427383113100977,1289774636404336224,14848562864357404182,3666350346624659723,1025531227135489715,1351892509214331829,2180273413080407854,4819145242581525313,1289774649021056100,3575376386846049310,1238123670596049710,16950196858968063153,16957499273899090747,2935189029870504721,1665789153122143195,1388028641959973399,17374241629928796593,12913454203281722925,7398063047888319422,6618914052801786283,2081471242360802062,13527629179929702066,3076252162858504907,13020210753214499803,13106757431836159485,13236562779473819313,16115468993975202225,4499395855300763106,7665374736271127524,12889790200170144030,1954071749223113141,16564852909949016859,648080607658968482,12805337797895382129,12805617992993255862,13177945315664704951,1116944]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_13 : List (List Nat) := [[w1,w4,w71,w2,w3,w0,w5],[w1,w14,w4,w131,w2,w3,w0,w5],[w62,w1,w14,w4,w2,w3,w0,w5],[w62,w1,w4,w2,w3,w0,w5],[w21,w1,w14,w2,w3,w0,w5],[w1,w72,w4,w2,w3,w0,w5],[w68,w1,w4,w2,w3,w0,w5],[w1,w14,w2,w3,w0,w37,w5],[w1,w14,w4,w2,w3,w0,w50,w5],[w39,w1,w14,w4,w2,w3,w0,w5],[w1,w14,w4,w2,w3,w6,w0,w5],[w1,w14,w4,w2,w3,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_13 : LevelN true s30_T 8 s30_d_8_13 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 848 [16347786043957572071,1971199065190304943,16072224666267344654,18334683002462665074,12805623464781538312,8608263140384551351,16266408190983319825,344975338337580466,10718904522761169161,10420092623235206297,17500873354239973135,8455257096795883920,10721261089712513298,1004839395054417808,11034120857216293789,3665821305026811081,9910603679079673330,9912971296869881049,8825417625067392504,13449642165155809945,755033997703882679,3312973260838828554,5273148823251360047,15658339260599669226,16107314342806065812,17636802580359973328,10212704763440045325,16811706452005805954,1988780903772157809,1954144325497091961,1234520373021751432,16255592340433608338,1261541715949919121,5411938847673373112,16215677792016470309,3310397206305644161,10583396649530482483,10634006517639622165,13022075548668966068,13279790398162148886,16249801858143387876,12757309173362862629,13165346086034112784,799132424313550772,5440955478271529137,3311327559623105355,3310542847340633941,1029957298255028588,3323008795375904808,16073116143083451103,1984594160215691762,16653837402528341787,17430933986381209105,12804826101892738861,2193786342264868337,8206037802155094497,9279117723570397561,3771004191155208392,2899007921024512835,15050898535006688552,1968553891051440269,887510746400129461,5148589931128179788,12737685632461097289,7503298829955793329,9454045543623591436,9404223799101338436,10025619753966626901,13984485309830918879,3311609035644415476,16291060465532067685,12733665286519766193,1011935625794489104,1698445397392023314,3325952627955541265,1286863247858420507,16221449030936632853,16072867525365014049,3313790468636932850,1233505940723130847,1202761752699252919,4474064621050863883,12817559141097818955,28530917118436]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_14 : List (List Nat) := [[w10,w1,w14,w4,w2,w3,w0,w5],[w10,w1,w14,w4,w2,w3,w5],[w220,w1,w4,w2,w3,w0,w5],[w39,w1,w4,w2,w3,w0,w37,w5],[w21,w1,w172,w4,w2,w3,w0,w5],[w21,w65,w1,w4,w2,w3,w0,w5],[w65,w1,w4,w2,w3,w0,w5],[w434,w1,w4,w2,w3,w0,w5],[w21,w1,w4,w2,w3,w0,w110],[w21,w1,w4,w2,w3,w0,w17],[w1,w4,w2,w3,w0,w17,w5],[w1,w4,w2,w3,w0,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_14 : LevelN true s30_T 8 s30_d_8_14 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 904 [5870193757573305541,12805058344151791698,15791013235930517777,1551822078342258507,797450201655456226,12850217459052044555,1232283013020865508,8277897856203828725,16482528899424735601,16293480164668661520,1526175898346501297,16216073235973059042,10265358377167402170,13410430080379402826,12012984432906581943,1202754743406515536,1993586525336125041,8350133191740340763,12745678224740785118,1005113820961633619,18365359124446583789,13266227696068163904,12762841083589376899,13066497598900982718,3771017274424245075,6175942750208480564,2130712805350989493,40789377565497754,4463798475715418457,10914848757241735456,8438368138688573928,6163337003575349847,10970366106082072914,16203821303799450008,16080545589341296016,9584750213484614659,1004839395054191583,11034120728870591246,10545628593051793544,12220420432034157960,12280089449435708068,5811533281962392443,16114084026001696599,16882863234479658755,10995706271292333655,10363028518478654613,15168839143847235064,15851841623644048881,10419523201196226600,5424930144346774160,13022075548719467371,2169696089783318196,1289452585823285736,2184497299463013630,16112073936885559777,11031869669577953539,13526926292301748617,2169816604798071995,9562463519310106393,5444317234952736331,16479200031847790667,11065911493292187986,13022327201705755615,5446181889886882196,12819655876058946639,10511997862052333700,10745053872773181841,2186580668802242849,5441673625194508776,13021234881032704600,10583271877402223805,1856291256949287465,2382698657613012782,12889691304296650271,3623186960346719412,15793643556419220040,8884312661853694795,799125812538119345,10489256135863693681,9563634730438461713,14064174628847411423,16078589807723470677,10489247559373134595,9561634856293757329,16092923115675508959,9562765939037080835,10393736518273523935,277]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_15 : List (List Nat) := [[w21,w32,w1,w2,w3,w0,w5],[w21,w39,w1,w4,w2,w3,w0,w5],[w21,w1,w4,w2,w3,w6,w0,w5],[w21,w1,w4,w2,w3,w6,w5],[w21,w10,w1,w4,w2,w3,w5],[w240,w1,w4,w2,w3,w0,w5],[w32,w1,w4,w2,w3,w0,w50,w5],[w39,w32,w1,w4,w2,w3,w0,w5],[w1,w29,w4,w2,w3,w0,w50,w5],[w39,w1,w29,w4,w2,w3,w0,w5],[w435,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w436,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_15 : LevelN true s30_T 8 s30_d_8_15 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 840 [6438275383223514967,5972185907576773403,16129352307362470887,16263589928202112689,4471495750544596560,13055402185756839451,12494766247488917985,5995714264315409541,1139478816745452062,69059739527533008,9372313538500500251,16509776599887564815,2672182957515167010,2070728600645389093,13670962400525683534,17428371864772750836,1663828904962806573,12831144509142538130,12805055020011782788,6130839543577531620,12847444984912286290,1301734953301446884,17358207447616053790,16073696646396899389,6779907654421451283,12817559141097818955,1202662384505590244,13020439876362137867,5839779694497385300,5425481103428358446,13020436685254616245,5425431267303013812,11791735436031878322,1980312395644515491,723560476295502715,16650101463683543546,3359933511453318819,17415910034895573727,6646007083824799245,2169431059511488993,3761426348487455201,12948477323300264795,10287723231678019022,7930262472074171733,5887705801180068667,5845308737505572123,14251487334875481971,16111002556902526670,13275346926863471379,14295479310137983411,6571952193178125653,6646164314350191451,4277390882069239896,285432704801368936,6571934142833233773,4112658964868858715,16728754377464081171,6987441418264251889,12807025360853763599,15424583192048876427,1238805129118086870,1972849732174191000,804035176793946907,3785382106930512395,4291566885393511235,16683038948057081896,5348651598955114675,13236562779547855643,16115468993975202225,4499395855300760595,1290859755034751466,4255368529441580862,16266354111553807282,12804774031922765329,6147512646332693937,16648531773628030480,4820274485862184721,1968884141218153781,1975703077087026027,16235889462649271675,76755878925365588]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_16 : List (List Nat) := [[w1,w89,w4,w2,w3,w0,w5],[w11,w1,w4,w2,w3,w0,w50,w5],[w39,w11,w1,w4,w2,w3,w0,w5],[w11,w1,w4,w2,w3,w6,w0],[w116,w1,w4,w2,w3,w0,w5],[w168,w1,w4,w2,w3,w0,w5],[w85,w1,w4,w2,w3,w0,w5],[w1,w4,w45,w3,w0,w50,w5],[w1,w4,w45,w2,w3,w6,w0,w5],[w10,w1,w4,w45,w2,w3,w0,w5],[w1,w437,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w6,w0,w50,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_16 : LevelN true s30_T 8 s30_d_8_16 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 880 [12836298968675779234,17522926577509314995,2131010799923712735,2610811300010751774,1980206607992337187,12757309161942489979,16263091007183024400,15793590759203742640,4268047281525169691,8238556195211920180,9809468305406408507,18216232701985534479,9491469776037334048,13275269807910138802,12948428512845500291,13491582836496081137,1431900654969020296,2572249393999323318,18216147964487480243,1954830184370108880,12864562828697910043,3693993698174640304,4289719686492019508,4268049307926589967,1431928219241029880,279097905060634919,17752949905839736057,13519258506266545181,16105221896591330251,17312645296047388947,16278592843413431597,1007606426714062331,12880644520119352222,13598359448989196066,18139579784076442811,12081368087598439949,8888798806198340007,7162613151714466683,16114084026001875040,11989397718802787603,13267141737792840422,7330703762739706755,17383316416435805787,4932694917803215257,7735912417780788059,833369998808938809,1005118219056223161,12477273322905853870,10642825186019000802,12541950724639658937,10998355450338106971,810846139635185467,6591963064959720260,9530797734797390443,16203720953187285819,3076946867584773627,9491401643773781022,13538066065539708987,4748515980498380261,3595617658234750052,16365608131818022430,4486362876775775105,12890179823588029507,10025543964905733685,16126842683307987935,1336314968070382866,16301766778549418002,5529490218843682129,3653275865685472066,2584822154845630962,2540667022857159200,14847797005792260693,2690094427186979039,6364629994516669778,3823093546852037106,3399958095057802579,6134220634778897906,2678723351315950773,16094372297881815819,6946345468115705312,6801336127193277246,12932990899279065571,13373853924125666103,2515640375749184400,2675669431786289561,9850877300988635317,4465427048783142715,17388720471597637490,18306561532526583602,5989599840977587083,13527887265629156787,5926264673194957756,84609835]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_17 : List (List Nat) := [[w1,w4,w2,w3,w0,w250,w5],[w251,w4,w2,w3,w0,w5],[w63,w1,w4,w2,w3,w0,w5],[w63,w4,w2,w3,w0,w5],[w1,w128,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w232,w5],[w35,w39,w1,w4,w3,w0,w5],[w35,w1,w4,w2,w3,w6,w0,w5],[w1,w249,w4,w2,w3,w0,w5],[w1,w4,w2,w252,w3,w0,w5],[w39,w1,w4,w2,w3,w6,w0,w5],[w10,w39,w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_17 : LevelN true s30_T 8 s30_d_8_17 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 820 [6939593147261268454,10586648970279149670,17447841206564890603,16360226355706814781,4013669579894764234,5959476933510769438,13691475159736866085,13275349141495349732,2584817738138566211,5307395032926671449,8888798806197290564,6946440369600682875,16114084026001679203,5063249303870007843,1005910676879591263,11990454016386967055,13275298342997451878,16095402610770852739,8499498264797797155,7375223892356740164,9360082996628945450,17706997304201329493,5934939326211886861,2878998530941847961,4818604271079896132,4932694915472737619,7735912417780788059,833369999878470009,6815521966753989561,6799062207263663163,16551261359870333522,2933343378490723826,16551260923603066922,2992403614321563009,4288468874984039391,12962498015250801723,8888816136388283893,5814743447149177691,3667149615367785251,3683455216780387295,2189280776206138934,2184777288782142259,16509692326419596216,18096553286323534003,16984704930027000381,6148309812209503056,17356768451358755595,10040478767209590259,2473104577121924024,5999711855015076082,17356689026330604837,7377008774196045139,3883848021781454432,13236857120050001694,8753108076480133943,10944636649089898825,18318841363146465070,2175773112088603649,7148105631229412966,4029475364582581086,3678088371356217886,13236857119157661875,12732312125657283383,12818137747540799666,16767661308949773810,13527894882216186145,795803612142615480,12907082483207549107,1047934902893850848,3737727372543682742,2466639154267807618,10030795701077537567,6572200064632217411,5919230893556807091,3695295533987287589,3599877156041504052,14685019392087039659,804827993397242811,5957043303683402507,606]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_18 : List (List Nat) := [[w438,w1,w4,w2,w3,w0,w5],[w169,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w439,w5],[w113,w1,w4,w2,w3,w0,w5],[w1,w440,w2,w3,w0,w5],[w1,w134,w4,w2,w3,w0,w5],[w1,w134,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w441,w5],[w1,w4,w442,w2,w3,w0,w5],[w23,w1,w4,w2,w3,w6,w0,w5],[w1,w4,w2,w3,w6,w0,w44,w5],[w15,w1,w4,w2,w3,w6,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_18 : LevelN true s30_T 8 s30_d_8_18 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 814 [16432308649812665412,13238249421737930930,6510703589657524149,3894312638504713722,3344598022561350118,13275347150136680042,16552518353184897923,10416994816744391157,13092162529022123594,11067232934941930934,16216073235961977237,17817048589824368195,16255758207402612749,6610797038699363905,5204819240550292299,6498225805367073566,2180638468507456848,13291694207462088283,16432302710195501955,13093852438570161587,16552898756055840183,5815610453802697793,486508225141617931,10985325382678885343,13182281691436040372,13238249421754709686,801836666309592757,16551261359870325535,3312054765519572466,12818425355444382840,4879715633173594597,3600036051040558046,16365644673730093855,16221509430318051761,3522293312579108465,1288507518484603166,7125082765586228766,1382061816048436195,8878481013505831281,4465769115619637171,1238842888284094867,1265811872707318065,3183536831152513425,16587657669446100449,3737866620172984594,1265003596537388954,1246668009468249059,3689226425004773599,16527702546515887334,3796026384625005970,3941542950654395147,4013489791352419179,4975158952802461006,3689226424602199270,16311535550272710118,12928484539064071221,2356018342796688183,16293516303160001035,16078608306962285235,12879507544555072563,12748479693916987170,4340391431466958002,12643888883941976875,17489926725138583033,3102183184741888829,4890675086286144479,13816766441047585458,17920583439505886706,16081100401606865981,3110856131863245744,3737753557203299323,3137764490417473727,17673215519995715358,16106066299588666429,89504588173998403,6983033617739682322,13380364954575251083,14974411297494186456,815362407997089969,795777743574855621,12865529738946589365,13398454145796476412,13045614251606588604,12245533192327704752,16119577078956341803,4890675188211776066,4467082509015710684,16122065596825460724,17947934251642911986,10026488289107611405,18003343850876392415,4463561774479679245,4758272089157]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_19 : List (List Nat) := [[w15,w1,w4,w2,w3,w0,w5],[w94,w1,w4,w2,w3,w6,w0,w5],[w1,w72,w4,w2,w3,w6,w0,w5],[w1,w2,w3,w6,w0,w13,w5],[w1,w2,w3,w0,w13,w5],[w8,w1,w4,w2,w3,w6,w0,w5],[w8,w1,w4,w2,w3,w0,w5],[w8,w1,w2,w3,w6,w0,w5],[w8,w1,w2,w3,w0,w5],[w1,w4,w173,w2,w3,w6,w0,w5],[w1,w4,w2,w3,w6,w0,w43,w5],[w49,w1,w4,w2,w3,w6,w0,w5],[w135,w1,w4,w2,w3,w6,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_19 : LevelN true s30_T 8 s30_d_8_19 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 937 [4195748030189310442,12284596816135502410,6488456299909114731,16069404916267589818,13309512246665060514,10317175798483172312,4463878446396989373,17922278061803015073,17455381174747635469,13391999809865260171,18170720598308551128,12850245222085497522,3110803974799434424,2967294579042136762,16081099738118299275,16097340555881790275,17500754528254998355,3137754583202348541,3142821612973222070,17920401446116469564,4917353226249082173,12817915177747629023,17375188014883126204,9561755644338462509,2166989111832130178,5470549863947037483,4463824677112962891,4890737937618296580,3311926793956769277,11736248885038997428,16481750628147355153,13498378408961490608,2585043943514354622,12805059618816261813,16262232124918182116,16272980935512777211,16112740045761625594,1994828491668043201,9430490538219593486,1953187925636820473,7079082130323206367,16263027250292842299,4499625665522241010,3338257114691695073,1662333744646397473,2369088089258789643,16090195028803075569,4467363982381805891,1810751276880892533,1252548120627192398,16479377492947320305,4463597149123321266,10705497944423504373,13022075544373859219,1202867305815913655,1809408119368911646,17358201497315084590,16116181836880663597,5409132188676264866,5627548008734568721,9287750965068174879,16079505996895084830,15801756846317838435,2746951754516075698,18068198042374332913,15834390198167432221,16079044682380795723,4463159450454063171,16133070309730233109,1347881270242049874,17632365557920871089,5061469166511509261,2820343143346416514,10210984932040455135,15838893759209884491,1490995749068987211,7057529801931696913,8520240287576142097,5447186803394493945,4463654503503231249,17891543211411503296,4818797785156992781,6498127476383165951,13766932638590899743,17906943207213495480,10155862673491247933,2254915055454648395,17480227142039105814,2683574399557230496,13266025462373683755,3221166903720656563,2243684510504980155,3108082031278567923,13309740752449528799,2171493864070647285,12834849269901855531,7196518368795770366,3391793410548841971,13758742652055010803,3653311430673508536,14063670586202334175,16337876080656513202,5815566807429537601,795777889603822383,7196509033119396389,12883428684470828542,5815047562248003819,11597556230860263605,6043702281449238751,2573851424856967347,2604243868425260846,2473388730069414578,11601256007233919883,12786809087538224930,2499798145231403186,13527629325418001375,3737753679997182667,3164665543256488112,3365706106682495967,2534174790242742770,17920600461819502379,194256350705558241]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_20 : List (List Nat) := [[w10,w1,w4,w2,w3,w6,w0],[w10,w1,w132,w4,w2,w3,w0,w5],[w10,w59,w1,w4,w2,w3,w0,w5],[w59,w1,w4,w2,w3,w0,w5],[w10,w1,w90,w4,w2,w3,w0,w5],[w1,w90,w4,w2,w3,w0,w5],[w10,w1,w4,w2,w443,w3,w0,w5],[w10,w1,w4,w253,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_20 : LevelN true s30_T 8 s30_d_8_20 := levelStep_fast (nl := 599) (nx := s30_x_7) (decHints s30_P 580 [13500591784507347685,15199895817631610315,12661297846447787793,16126188568627100859,12993975246400958977,2081471271482105426,16128865746516947403,1869802336012861267,14680345131307807061,8349610203535245791,14680551417771348657,136530805651192757,3980607976723143344,6124984457918854757,2500260106578777029,16986096420151566865,12877210852964219568,6537737916673863856,2187259945898294318,8349491968799012109,18065436747777504597,2454784364888014877,1061495042527636395,13045533238539583967,18141026909787566258,17488239675446341661,6053364771916677181,12224924060585687854,8897892868100957092,13045609422569252794,16932303944949604512,18425327916547746291,17946751115297787437,17271539174744238992,16117163914625202865,2232566422964139009,134985897195200427,6013395487851474867,2674602808586826719,1518027859098422149,2401753075229260466,1202762142210312990,5900033318146083595,11065644817459126549,9562463519309339280,7651041071603846731,13021194684696990433,1663715813463930038,1202754743513952523,13279790725041363217,1742412698468319460,3595321570294654302,6139339651937477923,6147996310884266485,13523125692381113259,3121188836622445326,16094375379840207627,5927954430140568947,6147446453977373486,16078680213620961829,13487354361300460801,803060251983917582,613880301756939]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8 : List (List Nat) := ((((s30_d_8_0 ++ s30_d_8_1) ++ (s30_d_8_2 ++ (s30_d_8_3 ++ s30_d_8_4))) ++ ((s30_d_8_5 ++ s30_d_8_6) ++ (s30_d_8_7 ++ (s30_d_8_8 ++ s30_d_8_9)))) ++ (((s30_d_8_10 ++ s30_d_8_11) ++ (s30_d_8_12 ++ (s30_d_8_13 ++ s30_d_8_14))) ++ ((s30_d_8_15 ++ (s30_d_8_16 ++ s30_d_8_17)) ++ (s30_d_8_18 ++ (s30_d_8_19 ++ s30_d_8_20)))))
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s30_l_8_0 s30_l_8_1) (LevelN_append s30_l_8_2 (LevelN_append s30_l_8_3 s30_l_8_4))) (LevelN_append (LevelN_append s30_l_8_5 s30_l_8_6) (LevelN_append s30_l_8_7 (LevelN_append s30_l_8_8 s30_l_8_9)))) (LevelN_append (LevelN_append (LevelN_append s30_l_8_10 s30_l_8_11) (LevelN_append s30_l_8_12 (LevelN_append s30_l_8_13 s30_l_8_14))) (LevelN_append (LevelN_append s30_l_8_15 (LevelN_append s30_l_8_16 s30_l_8_17)) (LevelN_append s30_l_8_18 (LevelN_append s30_l_8_19 s30_l_8_20)))))
def s30_x_8 := toC16 s30_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_8 : 251 = s30_d_8.length := by decide +kernel
def s30_d_9_0 : List (List Nat) := [[w51,w1,w4,w2,w3,w0,w5],[w1,w4,w79,w2,w3,w0,w5],[w104,w1,w4,w2,w3,w0,w5],[w74,w1,w4,w2,w3,w0,w5],[w66,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w9,w3,w0,w5],[w20,w1,w4,w2,w3,w0,w5],[w80,w1,w4,w2,w3,w0,w5],[w7,w1,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w40,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_9_0 : LevelN true s30_T 9 s30_d_9_0 := levelStep_fast (nl := 251) (nx := s30_x_8) (decHints s30_P 913 [12702462355779356535,8906848457879058870,3454816628929207792,18011012219054716922,8576863537825100051,27054514399895559,75804320043827679,8753161177781476143,17337556872352264561,2157330978969251869,698163624101845872,281202035583627163,3996733768797847047,17828475179810338679,8121986256393959396,16221508463551870731,16102372054818041345,6864021401436583425,13220236972149664637,3593722409363404470,8083523110097876850,11650821040136783366,2159951965710192800,2167985569994414976,11171180935582953904,6925955716819589552,12716765326868492352,16929031175110945543,17550246320142332384,1103326963314393160,8176700122297955870,437181628693545073,4710502452483365678,5094103773634380852,4930152158957385652,7208926771522323556,6919129928986527238,11212557776134211078,13710004256398392192,17992050960237632352,4612816445323026981,16160026932693753902,504806697071570753,17541514983657834240,3478739476618039060,3697247709716656192,8865256358156448820,17293950241039149824,16143998045354197076,17807076755423234484,544714790156911716,556678028577172254,6859881354683135667,6946080255241827123,7133750189344425024,5045727508038027407,17743993349730927667,4576211510626828258,3761688987513887561,17992050947621165872,4901121938245033846,12990265770540037236,17601311352125343671,810846139912045720,5467440515045701876,4288473835908384286,698867518988501944,16088540310504369950,17845256366569007361,3774543586044010422,8017743681936384959,13238254146888100620,1889764166797241,10364736274295379450,38551299769278636,17296920851146350064,7894539709874305766,17941935237423494902,8502725411499143295,12690563876196841904,503106281674859135,721103272332165599,45031578295447707,11465603791069278174,8070574141141022033,43628870495095359,136849890121621088,7712326860615490350,17334387894734489520,792827580777481545,0]) s30_cfg s30_l_8 s30_n_8 rfl (by decide +kernel)
def s30_d_9_1 : List (List Nat) := [[w19,w1,w4,w2,w3,w0,w5],[w28,w1,w4,w2,w3,w0,w5],[w25,w1,w4,w2,w3,w0,w5],[w114,w1,w4,w2,w3,w0,w5],[w1,w24,w4,w2,w3,w0,w5],[w1,w4,w2,w75,w3,w0,w5],[w67,w1,w4,w2,w3,w0,w5],[w81,w1,w4,w2,w3,w0,w5],[w1,w14,w4,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w37,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_9_1 : LevelN true s30_T 9 s30_d_9_1 := levelStep_fast (nl := 251) (nx := s30_x_8) (decHints s30_P 893 [6340258321846453754,7229264622310520663,16112589757982045027,134835008077020161,800613742567405241,6962749200157896885,134827338980393056,17339041767710023593,13542495169705633435,621246182231686997,17942867623322705819,2157331728232240756,698269177218112400,506441674773929883,12683262463534338527,482020928347899574,17296919549771259376,16170731778739288349,18356470999146307169,1134691862904733625,16184580288754485680,11592460944478571761,12069586656912937279,16112589757526270820,134835008077020417,12583015531791431358,18017495510796793247,8026609734992793812,16149327777477099526,7005945087998495242,12757274950266231553,11227506829277590240,820129470514994672,2159951679827341342,7849897776854731728,12716765326868492352,2157224758112971527,458816508541275066,2162116373418871694,11168960108905306319,13381003862511345664,10686656946024760800,16551208309830731383,7619929559510413744,13003989186579243487,7740355680841217094,12989714982553580612,13219266087569591104,5552365596317260657,17416176009489485297,12761894415943594013,3755579666601801137,1957969740826109763,215737887114782222,4846789855468958835,8554441771322143041,8608263311105307103,12881106062219348849,4927785729550848481,1980237704895100788,10012403000451216235,8546457647565549875,1959843310272197735,8193207106834345571,12984800315144902427,3693421314559980593,17517614635062866715,8104083157870033693,8605099256047591287,8608268636869065595,8610796585896292831,12804266034994394891,1633670830315648433,1999113461178820382,18383572600008432430,10574978711896984605,9347313318199130000,16785216936123306463,1295335275206799775,4055809352050645199,1980343279486191673,12757313192369551211,1977563573072813856,8176174044565862263,2157708011424455537,2384856081531533329,80493165375774491,13970056221599838491,2196843884927906074,16076473236723838779,9133113097012228881,17863279501836665311,2157701096442129437,9133827076440070961,1287798712454819444,8896499854817586035,16245066457264797623,8180688712049]) s30_cfg s30_l_8 s30_n_8 rfl (by decide +kernel)
def s30_d_9_2 : List (List Nat) := [[w21,w1,w4,w2,w3,w0,w5],[w32,w1,w4,w2,w3,w0,w5],[w1,w29,w4,w2,w3,w0,w5],[w11,w1,w4,w2,w3,w0,w5],[w1,w4,w45,w2,w3,w0,w5],[w1,w4,w2,w3,w0,w50,w5],[w35,w1,w4,w2,w3,w0,w5],[w39,w1,w4,w2,w3,w0,w5],[w1,w4,w112,w2,w3,w0,w5],[w254,w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_9_2 : LevelN true s30_T 9 s30_d_9_2 := levelStep_fast (nl := 251) (nx := s30_x_8) (decHints s30_P 918 [15122816037015245305,10381324472763096560,1287896116247106436,12831282122485905332,4403941727270303414,13471623141628381963,16353537308119978463,1287778272500744632,14920719116281382898,8768393143641413529,7057529804950724382,1287778272500744631,2157701484924327298,1950538102485398817,8622129467537309515,5149641769557128967,16102457154610099895,2193658424979845137,16076473236991332155,14695983459237737745,16680521562601690751,4255368733120377265,12817786727372280287,17501302729612325601,2663904953706283283,13526018183468386367,13591716316139877553,1635286133696107744,1495721839827595643,8174327377289719569,13204003739359360795,17891424436261616561,5411952412895804701,8493989085105036219,8133696510706020471,8896781261037073271,16102465307128854199,5112625607883142113,1977394635298027839,863557116327583502,16192423760377198031,4255368870559330738,2164927528617435615,2158034248347364891,4630903537807526766,16082606827346846175,2776458677503653905,2181792679435125830,9491401651600602547,8883270774919652411,12973538207272233796,5395839424626024256,3870196660384428894,16275765778282034011,3687378700358393452,4748486374743809635,2158728086577624115,16101269665520415709,3768982868461813713,2158424008965611315,3658017200379479214,12932990899418739563,3672102883610074679,4841566460321062709,2242214151308832798,17428727454360596959,5166890441859866179,810846137954514612,3815752005256682996,9196664843822380100,6571284442507076963,4916668245497709403,6853906769523897780,6582914353612141028,3698113840859002291,2158195585061159683,8877574765401006975,806341366069506939,14065923894318931443,6853973077725164338,9218056981538676219,4842598982056096251,4847546515158418483,3601175317646066659,307477433213121311,17514036279329627636,2164944714673930525,17430184890740274244,799415415304661789,4934616671043630158,17601438563415911275,4470805871459036957,818348043644559156,17812074501572342622,3310148883781386013,4013687167779736336,3311046364350329707,3761427154235296560,12628621884799529667,16190758561816785682,810845034398364481,6462629929774]) s30_cfg s30_l_8 s30_n_8 rfl (by decide +kernel)
def s30_d_9_3 : List (List Nat) := [[w1,w4,w2,w3,w6,w0,w5],[w10,w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_9_3 : LevelN true s30_T 9 s30_d_9_3 := levelStep_fast (nl := 251) (nx := s30_x_8) (decHints s30_P 196 [8027932825723409455,13527988508316903159,16093037136661519868,16100419202482898178,935235012637165570,14635486985803734539,8163933179848104881,18159322595289858783,8210112689689579565,9210971384442372575,18139574480369748761,3314106028684726557,17591392141474395137,18366206763032850733,13596895839239761693,18210230011820489654,13623916345442427165,11483157938697532896,16096197053361761781,9308367683448690450,17533534993028551391,17374319699733819693,12691671289954007931,2030854901761881782,3168404817262351857,2160808350544018379,14924378434155093762,16076638780747013919,800091873105279937,18211359601691708190,12618511510237282845,13599657159310384651,16193923011490946555,2]) s30_cfg s30_l_8 s30_n_8 rfl (by decide +kernel)
def s30_d_9 : List (List Nat) := ((s30_d_9_0 ++ s30_d_9_1) ++ (s30_d_9_2 ++ s30_d_9_3))
theorem s30_l_9 : LevelN true s30_T 9 s30_d_9 := (LevelN_append (LevelN_append s30_l_9_0 s30_l_9_1) (LevelN_append s30_l_9_2 s30_l_9_3))
def s30_x_9 := toC16 s30_d_9
theorem s30_n_9 : 32 = s30_d_9.length := rfl
def s30_d_10 : List (List Nat) := [[w1,w4,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_10 : LevelN true s30_T 10 s30_d_10 := levelStep_fast (nl := 32) (nx := s30_x_9) (decHints s30_P 57 [17883743540599783199,7744902092102385651,5747424560181759758,12670298726698365118,16929751310048370173,428036300315620239,2734070964328033131,500093846839096719,12732079797996039787,1264]) s30_cfg s30_l_9 s30_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 11 := lowSearch s30_B s30_l_10 (by decide +kernel)

def T_raw : Nat := 6147477515578902536
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [12, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s30_T) (V := 13) (p0 := 3) (p1 := 7) (p2 := 23) (p3 := 55) (by decide +kernel) (by decide +kernel) s30_B (by change LowN true s30_R s30_T 11; exact s30_L) h hlt

end PEqualNP.Outside.V_meta_130678__k13

theorem PEqualNP.Outside.V_meta_130678__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147477515578902536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147477515578902536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130678__k13.upper, PEqualNP.Outside.V_meta_130678__k13.lower⟩
