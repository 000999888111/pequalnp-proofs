import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127862__k14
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
def rdK (raw : Bool) (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK raw tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK raw tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK raw tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r =>
        let v := Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z
        rdK raw tab n r ((bif raw then v else get16D tab (Nat.add 585 v)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK true tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK false tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def goG : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | n + 1, o :: i :: j :: bs, acc => goG n bs ((o, i, j) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])
def goC : Nat → List Nat → List (Nat × List (Nat × Nat × Nat)) → List (Nat × List (Nat × Nat × Nat))
  | 0, _, acc => acc.reverse
  | n + 1, x :: y :: g :: bs, acc => match goG g bs [] with | (l, r) => goC n r ((Nat.add (Nat.mul 16 x) y, l) :: acc)
  | _ + 1, _, acc => acc.reverse
def decC (n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) := goC n (unpack16 ws) []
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
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : (Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 && T.testBit p0 && !(T.testBit p1)) = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt2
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
theorem tooSmall_any {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [258]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 9404222468949967490
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_s_0 : SliceProp true s1_R s1_T (170,3,[1,2],true) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(170,3,[1,2],true)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,128]
def s1_QM : List Nat := [1,4,8,16,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_3 : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := decS s1_W 1 [8451]
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_3 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)
def s2_T : Nat := 7957419012188434030
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (240,3,[0,1],false) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(240,3,[0,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64]
def s2_QM : List Nat := [1,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_3 : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := decS s2_W 1 [8451]
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_3 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)
def s3_T : Nat := 7668058320836127338
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_s_0 : SliceProp true s3_R s3_T (204,3,[0,2],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(204,3,[0,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64]
def s3_QM : List Nat := [1,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_3 : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := decS s3_W 1 [8451]
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_3 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)
def s4_T : Nat := 7705213584706267886
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : SliceProp true s4_R s4_T (52428,4,[3,0,2],true) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
theorem s4_s_1 : SliceProp true s4_R s4_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s4_B s2_B s2_L (by decide +kernel)
theorem s4_s_2 : SliceProp true s4_R s4_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(52428,4,[3,0,2],true),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6,7,9,11,13,14],[0,4,8,10,12,15])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64,128,512,2048,8192,16384]
def s4_QM : List Nat := [1,16,256,1024,4096,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s4_P_5 : List (List Nat) := [[0,2,1]]
def s4_d_5 : List (List Nat) := decS s4_W 1 [205060]
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_5 5 [65824]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)
def s5_T : Nat := 10995706271387654296
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (240,3,[0,1],true) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(240,3,[0,1],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [1,2,4,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_3 : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_3 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)
def s6_T : Nat := 9764515936781633410
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : SliceProp true s6_R s6_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
theorem s6_s_1 : SliceProp true s6_R s6_T (255,4,[0,1,2],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
theorem s6_s_2 : SliceProp true s6_R s6_T (43520,3,[1,2],true) := mkSlice (w := 9) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(52428,4,[0,2,3],false),(255,4,[0,1,2],false),(43520,3,[1,2],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268566528]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,128,256,512,1024,32768]
def s6_QM : List Nat := [1,4,8,16,32,64,2048,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s6_P_5 : List (List Nat) := [[1,0,2]]
def s6_d_5 : List (List Nat) := decS s6_W 1 [205060]
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_5 4 [8208]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)
def s7_T : Nat := 4485090715960753726
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (85,3,[1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(85,3,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32]
def s7_QM : List Nat := [1,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s7_P_3 : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := decS s7_W 1 [8451]
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_3 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)
def s8_T : Nat := 4389950722111454444
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
theorem s8_s_1 : SliceProp true s8_R s8_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
theorem s8_s_2 : SliceProp true s8_R s8_T (43520,3,[1,2],false) := mkSlice (w := 9) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(43520,3,[1,2],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s8_QM : List Nat := [1,2,16,256,512,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P_5 : List (List Nat) := [[2,1,0]]
def s8_d_5 : List (List Nat) := decS s8_W 1 [205060]
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_5 6 [1052704]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)
def s9_T : Nat := 12442509728149187756
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128]
def s9_QM : List Nat := [1,2,16,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s9_P_2 : List (List Nat) := []
def s9_d_2 : List (List Nat) := decS s9_W 1 [8451]
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_2 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)
def s10_T : Nat := 3327647950551526958
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32]
def s10_QM : List Nat := [1,16,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s10_P_2 : List (List Nat) := []
def s10_d_2 : List (List Nat) := decS s10_W 1 [8451]
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_2 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)
def s11_T : Nat := 4385935219746535640
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,0,16)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : SliceProp true s11_R s11_T (1431655765,6,[2,4,1,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
theorem s11_s_1 : SliceProp true s11_R s11_T (4294901760,6,[3,2,1,0],true) := mkSlice (w := 16) s11_B s6_B s6_L (by decide +kernel)
theorem s11_s_2 : SliceProp true s11_R s11_T (4278255360,6,[0,2,1,4],false) := mkSlice (w := 8) s11_B s8_B s8_L (by decide +kernel)
theorem s11_s_3 : SliceProp true s11_R s11_T (983055,3,[1,4,0],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
theorem s11_s_4 : SliceProp true s11_R s11_T (858980352,3,[0,3,2],true) := mkSlice (w := 16) s11_B s10_B s10_L (by decide +kernel)
theorem s11_s_5 : SliceProp true s11_R s11_T (255,3,[1,2,0],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
theorem s11_s_6 : SliceProp true s11_R s11_T (1140868096,3,[2,4],false) := mkSlice (w := 10) s11_B s0_B s0_L (by decide +kernel)
theorem s11_s_7 : SliceProp true s11_R s11_T (2694840320,3,[1,3],false) := mkSlice (w := 21) s11_B s0_B s0_L (by decide +kernel)
theorem s11_s_8 : SliceProp true s11_R s11_T (1426063360,3,[1,2],false) := mkSlice (w := 24) s11_B s0_B s0_L (by decide +kernel)
theorem s11_s_9 : SliceProp true s11_R s11_T (2852126720,3,[1,2],false) := mkSlice (w := 25) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(1431655765,6,[2,4,1,3],false),(4294901760,6,[3,2,1,0],true),(4278255360,6,[0,2,1,4],false),(983055,3,[1,4,0],false),(858980352,3,[0,3,2],true),(255,3,[1,2,0],false),(1140868096,3,[2,4],false),(2694840320,3,[1,3],false),(1426063360,3,[1,2],false),(2852126720,3,[1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_9
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 10 [0x30020000090010,0x5008006004007]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,6,7,11,12,13,14,15,16,18,19,20,22,23,26,27,28,29],[0,1,2,5,8,9,10,17,21,24,25,30,31])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,64,128,2048,4096,8192,16384,32768,65536,262144,524288,1048576,4194304,8388608,67108864,134217728,268435456,536870912]
def s11_QM : List Nat := [1,2,4,32,256,512,1024,131072,2097152,16777216,33554432,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 10 10 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf000f000f000f000,0xcccc0000cccc0000,0xc0c0c0c0c0c0c0c0,0xccff0000ccff0000,0xf0f00000f0f0000,0x3300330033003300,0xff000000ff000000,0x2222222222222222,0x3030f0f03030f0f0,0xccc0ccc0ccc0ccc,0xfafafafafafafafa],[0xf300f300f300f300,0xc0c0c0c0c0c0c0c,0xffffaaaaffffaaaa,0xf0f00000f0f00000,0xfaaafaaafaaafaaa,0xffccffccffccffcc,0xcfcf0000cfcf0000,0xfffff0f0fffff0f0,0x3030303030303030,0xeeeeaaaaeeeeaaaa,0xcc00cc00cc00cc00,0xcccc8888cccc8888,0xaaa0aaa0aaa0aaa,0x2222aaaa2222aaaa,0x3322332233223322,0xeaeaeaeaeaeaeaea],[0x8888888888888888,0x5555000055550000,0xfcccfcccfcccfccc,0xf050f050f050f050,0xfff00000fff0000,0xc0c0ccccc0c0cccc,0xaa00aa00aa00aa,0xf000f000f000f00,0xf0000000f0000000,0x2a2a2a2a2a2a2a2a,0xff000000ff0000,0xffaaaaaaffaaaaaa,0xc0f0c0f0c0f0c0f0,0x3333000033330000,0x3f003f003f003f00,0xc0c00000c0c00000],[0x3300ff003300ff00,0xc000c000c000c000,0xfcfcf0f0fcfcf0f0,0x88aa88aa88aa88aa,0xfcfff0f0fcfff0f0,0x3f3f00003f3f0000,0xcccc0000cccc,0xf000f000f000f0,0xcc000000cc000000,0xccdd0000ccdd0000,0xdddd0000dddd0000,0xffaaffaaffaaffaa,0xf000f0f0f000f0f0,0x5050505050505050,0xff003300ff003300,0xc8c8c8c8c8c8c8c8],[0xff550000ff550000,0xbbaabbaabbaabbaa,0xaaaaaa00aaaaaa,0xf0f00000f0f0,0x3000f0f03000f0f0,0xf0f0a0a0f0f0a0a,0x8aa08aa08aa08aa,0xcc00cc00cc00cc,0xccccccc0ccccccc,0xff0f0000ff0f0000,0xf000ff00f000ff00,0xf0fff0f0f0fff0f0,0xeeeeeeeeeeeeeeee,0x8c8c8c8c8c8c8c8c,0xff00aa00ff00aa00,0x3c3c3c3c3c3c3c3c],[0xff00f000ff00f000,0xcccc0c0ccccc0c0c,0xaa00aa00aa00aa00,0xffff3300ffff3300,0xeeffaaaaeeffaaaa,0x7070707070707070,0xfcfcfcfcfcfcfcfc,0xff000000ff00,0xc0f00000c0f00000,0xc0ff0000c0ff0000,0xd5d50000d5d50000,0xcfcfcccccfcfcccc,0xc888c888c888c888,0xccccc0c0ccccc0c0,0xf030f030f030f030,0xf222f222f222f222],[0xf322f322f322f322,0xfaa0faa0faa0faa,0xf300ff00f300ff00,0xc8c0c8c0c8c0c8c,0xfbaafbaafbaafbaa,0x30f0f0f030f0f0f0,0xfff0aaa0fff0aaa,0xcceecceecceeccee,0xc0f000f0c0f000f0,0xf0c0f0c0f0c0f0c0,0xc0ccc0ccc0ccc0cc,0xcccc00cccccc00cc,0x5500550055005500,0x4444444444444444,0xf888f888f888f888,0xfff00f00fff00f0],[0x3333222233332222,0xf3f0f3f0f3f0f3f0,0xccffccccccffcccc,0xa0a0a0a0a0a0a0a,0xff00f000ff00f0,0x3030707030307070,0x3f0c3f0c3f0c3f0c,0xccffc0f0ccffc0f0,0xc000ccccc000cccc,0xfaaaaaaafaaaaaaa,0xccfcccfcccfcccfc,0xf500f500f500f500,0xffff3030ffff3030,0xc0c0f0f0c0c0f0f0,0xfc00f000fc00f000,0xccee00aaccee00aa],[0xcff00000cff0000,0x3fcc3fcc3fcc3fcc,0xafafaaaaafafaaaa,0x3232fafa3232fafa,0xc0eac0eac0eac0ea,0xcdcd0000cdcd0000,0xffff0a0affff0a0a,0xcfcfc0c0cfcfc0c0,0xcfff0000cfff0000,0xf0f0fcfcf0f0fcfc,0xd0d0d0d0d0d0d0d0,0xf5f50000f5f50000,0xaaaa0000aaaa,0xcc88cc88cc88cc88,0xff0cff0cff0cff0c,0xeaaaeaaaeaaaeaaa],[0x3000300030003000,0xffffccccffffcccc,0xfff0fff0fff0fff0,0xc8d8c8d8c8d8c8d8,0x2f2f22222f2f2222,0xcf000f00cf000f00,0xccff88aaccff88aa,0x3300ffcc3300ffcc,0x3222322232223222,0xfaf00000faf0000,0xff00aa00ff00aa,0x3300770033007700,0xeaeaaaaaeaeaaaaa,0xf3003300f3003300,0xff330000ff330000,0xc0ccccc0c0ccccc],[0xeeaaaaaaeeaaaaaa,0x3333cccc3333cccc,0xffccff00ffccff00,0xff00ff00ff00ff0,0xfffff000fffff000,0xcccc0ccccccc0ccc,0xff000f00ff000f00,0x3322222233222222,0xcc888888cc888888,0xdcdcdcdcdcdcdcdc,0xf0faf0faf0faf0fa,0x2a2aaaaa2a2aaaaa,0xffcc0000ffcc0000,0xc0c00000c0c0000,0xffffff00ffffff00,0xa0a0a0a0a0a0a0a0],[0xeff0aaa0eff0aaa,0x3200fafa3200fafa,0xc0d0c0d0c0d0c0d0,0x3f3f2a2a3f3f2a2a,0xf000fcccf000fccc,0xfaa0aaa0faa0aaa,0x7777000077770000,0xc0f00000c0f0000,0xf100f100f100f100,0xaf00af00af00af00,0x3322ffaa3322ffaa,0xfaf00aa0faf00aa,0xf0500000f0500000,0xc0ffc0c0c0ffc0c0,0xffffc0c0ffffc0c0,0xf3000000f3000000],[0x2aaa2aaa2aaa2aaa,0xfcc0fcc0fcc0fcc,0xfcf00cc0fcf00cc,0xcccccc00cccccc,0xd0d05050d0d05050,0xf030f0f0f030f0f0,0xf300f000f300f000,0xcfcccfcccfcccfcc,0xaaaaaaa0aaaaaaa,0xccc00cc0ccc00cc,0xfcccffccfcccffcc,0xccc0c0c0ccc0c0c,0x55ff000055ff0000,0xcc0ccc0ccc0ccc0c,0x3300000033000000,0xcc000000cc0000],[0xcc00cccccc00cccc,0xf3f3f0f0f3f3f0f0,0x5000500050005000,0xaaaa0000aaaa0000,0x3322772233227722,0x3020f0f03020f0f0,0x33ccffcc33ccffcc,0x30fff0f030fff0f0,0xfafaaaaafafaaaaa,0xd0d00000d0d00000,0xfa00fa00fa00fa00,0xdcdc5050dcdc5050,0xccee88aaccee88aa,0xc0c08080c0c08080,0xf7550000f7550000,0xff003000ff003000],[0x3f3f30303f3f3030,0xcf0f0000cf0f0000,0x33cc33cc33cc33cc,0xf0c0ffccf0c0ffcc,0x3f0f00003f0f0000,0x22aaaaaa22aaaaaa,0xaa22aaaaaa22aaaa,0xf0f0c0c0f0f0c0c,0xccfc00f0ccfc00f0,0xf5550000f5550000,0xffff0f00ffff0f0,0xfcccccccfccccccc,0xcccf0000cccf0000,0xc0ccccccc0cccccc,0xf8f8f8f8f8f8f8f8,0xffff2222ffff2222],[0x3232323232323232,0xff0aff0aff0aff0a,0xcc44cc44cc44cc44,0xcc008800cc008800,0x4040404040404040,0xffc0ffc0ffc0ffc0,0xf3f30000f3f30000,0xcf00cf00cf00cf00,0x30f030f030f030f0,0xf0f0f000f0f0f0,0x8888000088880000,0x4444000044440000,0xf0ff0000f0ff0000,0xf0000000f000,0xff0fff00ff0fff00,0xf0000000f000000],[0x3222fafa3222fafa,0xe0f0a0a0e0f0a0a,0x3faa3faa3faa3faa,0xdcff5050dcff5050,0xc0ea00aac0ea00aa,0xcf008f00cf008f00,0xc0ff80aac0ff80aa,0x3f0f2a0a3f0f2a0a,0xff150000ff150000,0x2e2e2a2a2e2e2a2a,0x3f2a2a2a3f2a2a2a,0xcff00f00cff00f0,0x8f8f88888f8f8888,0xc8eac8eac8eac8ea,0xefefaaaaefefaaaa,0xfcdcf050fcdcf050],[0xc8ccccc0c8ccccc,0xc0c0c4c4c0c0c4c4,0x3f00ff003f00ff00,0x3000f0003000f000,0xfcccf888fcccf888,0xd5d5c0c0d5d5c0c0,0xea00ea00ea00ea,0xff3f0000ff3f0000,0x8c888c888c888c88,0xff003f00ff003f00,0xcae0cae0cae0cae,0xf3ccf3ccf3ccf3cc,0xcfcf0c0ccfcf0c0c,0xfccffcc0fccffcc,0x4455000044550000,0x3f0f33003f0f3300],[0xccaa88aaccaa88aa,0x2e2eaaaa2e2eaaaa,0x3333f0f03333f0f0,0x3333ff003333ff00,0x2f2faaaa2f2faaaa,0xf2f2fafaf2f2fafa,0x3c3cf0f03c3cf0f0,0xfcccf0f0fcccf0f0,0x3033f0f03033f0f0,0xaa88aa00aa88aa,0xcaaacaaacaaacaaa,0x3ccc3ccc3ccc3ccc,0xaaaafaaaaaaafaaa,0xfccc0000fccc0000,0xcc0c0c0ccc0c0c0c,0x8f8f00008f8f0000],[0x7700770077007700,0xaeaeaeaeaeaeaeae,0xafaaafaaafaaafaa,0x2e2e2e2e2e2e2e2e,0xeee0eee0eee0eee,0xf2f2f2f2f2f2f2f2,0x2f2f00002f2f0000,0xdd00dd00dd00dd00,0x404040404040404,0xbb00bb00bb00bb00,0x5f5f00005f5f0000,0xcacacacacacacaca,0x3700370037003700,0x505000005050000,0xc4c40000c4c40000,0xcece0a0acece0a0a],[0x7300730073007300,0x8ccc8ccc8ccc8ccc,0xafaf0000afaf0000,0xc080c080c080c080,0x3f2a3f2a3f2a3f2a,0xcc880000cc880000,0xc040c040c040c040,0xcc440000cc440000,0xc0c8c0c8c0c8c0c8,0xffff00aaffff00aa,0xddccddccddccddcc,0xc0c0d0d0c0c0d0d0,0xf000a000f000a000,0xf0f0fafaf0f0fafa,0xf0f05050f0f05050,0xff005500ff005500],[0xf000faaaf000faaa,0xf5f5f0f0f5f5f0f0,0x8080808080808080,0xffff2a2affff2a2a,0xc000c000c000c0,0xf0f03030f0f03030,0xc0c00000c0c0,0xf0fcf0fcf0fcf0fc,0xf3c0f3c0f3c0f3c0,0xff00ffccff00ffcc,0xffff00f0ffff00f0,0xccccfcfcccccfcfc,0xc000c0c0c000c0c0,0x3030fcfc3030fcfc,0xcfc0cfc0cfc0cfc,0xfc00fc00fc00fc00],[0xaeaeaaaaaeaeaaaa,0xbaaabaaabaaabaaa,0xcf000000cf000000,0x3000ff003000ff00,0xcc00c000cc00c000,0xfaeafaeafaeafaea,0xf3f00000f3f0000,0xfcf00000fcf0000,0x1111000011110000,0x3330fff03330fff0,0xcc0c0000cc0c0000,0x5555505055555050,0xf0f0f000f0f0f00,0xfff0ccc0fff0ccc,0xff00cc00ff00cc00,0xf0003000f0003000],[0xffaabbaaffaabbaa,0xcc00ff00cc00ff00,0xa000a000a000a000,0xffff0aaaffff0aaa,0xf0f000f0f0f000f0,0x3330333033303330,0xffccccccffcccccc,0xf0f0fff0f0f0fff0,0xeeeeeaeaeeeeeaea,0x33003f0033003f00,0xffaafaaaffaafaaa,0x3300f3003300f300,0x3f0033003f003300,0x3030f0303030f030,0xc0ccc0c0c0ccc0c0,0xc000c000c000c00],[0x3030000030300000,0xc0ea80aac0ea80aa,0xd1d10000d1d10000,0xc0d50000c0d50000,0x3c0ff0f03c0ff0f0,0x2626262626262626,0xfb88fb88fb88fb88,0x3722372237223722,0x3030fafa3030fafa,0xdfdf5050dfdf5050,0xccdd8888ccdd8888,0xc0d00000c0d00000,0xc0e0cceec0e0ccee,0x3fbf00003fbf0000,0xc8c00000c8c0000,0xf3730000f3730000],[0xc040ccccc040cccc,0x30b0f0f030b0f0f0,0xc0c8ccccc0c8cccc,0x30baf0fa30baf0fa,0xc0eacceec0eaccee,0xdcc0dcc0dcc0dcc,0x3f0f3b0a3f0f3b0a,0xcfcf0a0acfcf0a0a,0x3f007f003f007f00,0x3000700030007000,0x30f070f030f070f0,0xc0f080f0c0f080f0,0xfffaaaa0fffaaaa,0x3131f0f03131f0f0,0x7575f0f07575f0f0,0x6a6a6a6a6a6a6a6a],[0x1515000015150000,0x3fc03fc03fc03fc0,0x3f00ffcc3f00ffcc,0x3f3fc0c03f3fc0c0,0x3f0cffcc3f0cffcc,0x3f3ff0f03f3ff0f0,0x3c3c00003c3c0000,0xc3c30000c3c30000,0xccffc0c0ccffc0c0,0xcaeacaeacaeacaea,0xcfffc0c0cfffc0c0,0xc0eaeaeac0eaeaea,0xf8faf8faf8faf8fa,0xffff08aaffff08aa,0x8aaaaaa08aaaaaa,0xf3c0ffccf3c0ffcc],[0xccff0c0cccff0c0c,0x3c3cfcfc3c3cfcfc,0x3f0cff0c3f0cff0c,0xcfffc0f0cfffc0f0,0xcfcff0f0cfcff0f0,0xef00aa00ef00aa00,0xefaaaaaaefaaaaaa,0x3cfc3cfc3cfc3cfc,0xfcccf0c0fcccf0c0,0xfcc00cc0fcc00cc,0x30fcf0fc30fcf0fc,0xbaa0baa0baa0baa,0xc0f0ccfcc0f0ccfc,0xccfff0f0ccfff0f0,0xee00aa00ee00aa00,0xf4f5f0f0f4f5f0f0],[0xc8aac8aac8aac8aa,0x3baa3baa3baa3baa,0x6666aaaa6666aaaa,0xeee0aaa0eee0aaa,0xf222faaaf222faaa,0x30fcf0f030fcf0f0,0x7575000075750000,0x33ccff0033ccff00,0x3030c0c03030c0c0,0x3222faaa3222faaa,0xceee0aaaceee0aaa,0xcceeaaaacceeaaaa,0xfffcccc0fffcccc,0x8aa0aaa08aa0aaa,0x5aaa5aaa5aaa5aaa,0xcddd0000cddd0000],[0xfccc0cccfccc0ccc,0xfccc0c0cfccc0c0c,0xffff0000ffff000,0xc00cc00cc00cc00c,0xfcc0ccc0fcc0ccc,0xfcccf0ccfcccf0cc,0x8aa88aa08aa88aa,0x80aa88aa80aa88aa,0xc0ffccccc0ffcccc,0xfcfcccc0fcfcccc,0xc0f0ccccc0f0cccc,0xccaaaaaaccaaaaaa,0xfaaaaaa0faaaaaa,0xf800f800f800f800,0x7000700070007000,0x8f008f008f008f00],[0x7070000070700000,0x6666666666666666,0x8f888f888f888f88,0xe000e000e000e000,0xef00ef00ef00ef00,0xefef0000efef0000,0xeeff0000eeff0000,0xf200f200f200f200,0xd000d000d000d000,0x2f002f002f002f00,0xd0d00000d0d0000,0xd8d8d8d8d8d8d8d8,0x2f222f222f222f22,0xfb00fb00fb00fb00,0x5a5a5a5a5a5a5a5a,0xc800c800c800c800],[0xc8c80000c8c80000,0x3737000037370000,0xc8fac8fac8fac8fa,0xc8c8fafac8c8fafa,0xc8ccc8ccc8ccc8cc,0xc8c8ccccc8c8cccc,0xcece0000cece0000,0xdcdc0000dcdc0000,0x8c008c008c008c00,0x8c8c00008c8c0000,0x7373000073730000,0x8c8ccccc8c8ccccc,0x7350735073507350,0x7373505073735050,0xe0c0e0c0e0c0e0c0,0xc8c0c8c0c8c0c8c0],[0x8c0c8c0c8c0c8c0c,0xffff3322ffff3322,0xc0c4c0c4c0c4c0c4,0xc0e0c0e0c0e0c0e0,0xccee0000ccee0000,0xf0500000f050000,0xd0c0d0c0d0c0d0c0,0x7030703070307030,0xc8c8c0c0c8c8c0c0,0x8c8c0c0c8c8c0c0c,0xcfcf8a8acfcf8a8a,0xf000f500f000f500,0x3300220033002200,0xc0c0e0e0c0c0e0e0,0xc0c04040c0c04040,0xc0c0c8c8c0c0c8c8],[0xf000fa00f000fa00,0xf0005000f0005000,0xc0c0eaeac0c0eaea,0xd0d0c0c0d0d0c0c0,0x7070303070703030,0xc4c4c0c0c4c4c0c0,0xf500f000f500f000,0xc0000000c0000000,0x3fff00003fff0000,0xaaeaaaeaaaeaaaea,0xaa2aaa2aaa2aaa2a,0xffff00c0ffff00c0,0xbfaabfaabfaabfaa,0x3f0000003f000000,0xaaaaeaeaaaaaeaea,0xaaaa2a2aaaaa2a2a],[0xff00ffc0ff00ffc0,0xc000ff00c000ff00,0x3f3f0c0c3f3f0c0c,0x3f303f303f303f30,0xc0c0c000c0c0c000,0x3f3f3f003f3f3f00,0xc0c0ffc0c0c0ffc0,0xc0c000c0c0c000c0,0xfc000000fc000000,0xabaaabaaabaaabaa,0xfcff0000fcff0000,0xa200a200a200a200,0xcff0c0c0cff0c0c,0x4545000045450000,0x3030ff303030ff30,0xc000f0f0c000f0f0],[0xcc000c00cc000c00,0xc000cc00c000cc00,0xa2a0a2a0a2a0a2a,0xf0c00000f0c00000,0xffeeaaaaffeeaaaa,0xf0300000f0300000,0xeafaeafaeafaeafa,0xffffc0f0ffffc0f0,0xbbaaaaaabbaaaaaa,0xc0f0f0f0c0f0f0f0,0x3300f3f03300f3f0,0x7070f0f07070f0f0,0xa2a2aaaaa2a2aaaa,0xff0cff00ff0cff00,0x8a8a0a0a8a8a0a0a,0xaaeeaaaaaaeeaaaa],[0xf0fcf0f0f0fcf0f0,0xfcccf000fcccf000,0xccc00000ccc0000,0xccc00000ccc00000,0xcfcc0f00cfcc0f00,0xc0cc0000c0cc0000,0xf000c000f000c000,0xf000f300f000f300,0xf000fc00f000fc00,0xc000f000c000f000,0x3f000f003f000f00,0xf333f000f333f000,0x3f330f003f330f00,0xaeeeaeeeaeeeaeee,0xf3330000f3330000,0x8aaa8aaa8aaa8aaa],[0xffff3000ffff3000,0xaaaa0aaaaaaa0aaa,0xccccfcccccccfccc,0xcfffcccccfffcccc,0xccfc0000ccfc0000,0xcfcc0000cfcc0000,0x3f3300003f330000,0xafaaaaaaafaaaaaa,0xc8c88888c8c88888,0xccfcccccccfccccc,0xcc0ccccccc0ccccc,0xc0cc00ccc0cc00cc,0xf0ff0f00f0ff0f0,0x22222a2a22222a2a,0xaa0aaa00aa0aaa,0x3300300033003000],[0x8c8c88888c8c8888,0x2a2a22222a2a2222,0xffc0ffccffc0ffcc,0xf0c0c0c0f0c0c0c0,0xf0303030f0303030,0xccc0c0c0ccc0c0c0,0xc0c0c0f0c0c0c0f0,0xc0c0c0ccc0c0c0cc,0xc0c0f0c0c0c0f0c0,0xc0c0ccc0c0c0ccc0,0xc0f0c0c0c0f0c0c0,0xe0e0e0e0e0e0e0e0,0xfefefefefefefefe,0xe0e0e0e0e0e0e0e,0x1010101010101010,0xee00ee00ee00ee00],[0x1100110011001100,0xeeee0000eeee0000,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0x4400440044004400,0xbbbb0000bbbb0000,0xecececececececec,0x4c4c4c4c4c4c4c4c,0x5f005f005f005f00,0x500050005000500,0xfafa0000fafa0000,0xcececececececece,0xc4c4c4c4c4c4c4c4,0x5050000050500000,0xeecceecceecceecc,0x44cc44cc44cc44cc],[0xfaf0faf0faf0faf0,0x50f050f050f050f0,0xf0a0f0a0f0a0f0a0,0xf0a0f0a0f0a0f0a,0xffaa0000ffaa0000,0x88cc88cc88cc88cc,0xf5f0f5f0f5f0f5f0,0xa0f0a0f0a0f0a0f0,0x5500000055000000,0xaaff0000aaff0000,0xeeeecccceeeecccc,0x4444cccc4444cccc,0xfafaf0f0fafaf0f0,0x5050f0f05050f0f0,0x5500ff005500ff00,0xf0f0a0a0f0f0a0a0],[0xcccceeeecccceeee,0xcccc4444cccc4444,0xddddccccddddcccc,0x8888cccc8888cccc,0xa0a0f0f0a0a0f0f0,0xaa00ff00aa00ff00,0x5454545454545454,0x300030003000300,0xfcfc0000fcfc0000,0x303000003030000,0xbabababababababa,0xeeaaeeaaeeaaeeaa,0xfcf0fcf0fcf0fcf0,0xcc000000cc00,0x33ff000033ff0000,0x5544554455445544],[0xf0c0f0c0f0c0f0c,0xaaeeaaeeaaeeaaee,0x5555444455554444,0xf0f0c0c0f0f0c0c0,0xaaaaeeeeaaaaeeee,0xbbbbaaaabbbbaaaa,0x5550555055505550,0xccc0ccc0ccc0ccc0,0xfff00000fff00000,0xaafaaafaaafaaafa,0xfcfcccccfcfccccc,0xf0000000f00000,0xf00ff000f00ff00,0x3333303033333030,0xaaaafafaaaaafafa,0xfff0f0f0fff0f0f0],[0x5555550055555500,0xcccccc00cccccc00,0x3333330033333300,0xf0f0f000f0f0f000,0xaaaaffaaaaaaffaa,0xccccffccccccffcc,0xaaffaaaaaaffaaaa]]
def s11_P_2 : List (List Nat) := []
def s11_d_2 : List (List Nat) := decS s11_W 1 [3157882579]
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_2 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := by decide +kernel
def s11_P_3 : List (List Nat) := [[10,8]]
def s11_d_3 : List (List Nat) := decS s11_W 9 [0x6961d5845886d394,0x83976d45b0dbc394,0x71d5a4d450ca4d30,0x1d50c450c5a7bd44,1356260525719]
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 1) (nx := s11_x_2) (decH s11_P_3 4 [1]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 9 = s11_d_3.length := by decide +kernel
def s11_P_4 : List (List Nat) := [[7,5,1,12,10,11,14,17,13]]
def s11_d_4 : List (List Nat) := decS s11_W 80 [0xd0181d5452d055a5,0x7a52bbf0d37a5452,0xa553d0837a5bb583,0x55837abc591d0837,0x5b90587a552d0583,0x6905839520886d39,0x6961d51956958394,0xc39520b0df0d3954,0x5208398bd520b0db,0xbf0d339505b0d839,0x83395bb5833952b,0xc39591d08339553d,0x839561d05835583b,0x51526349b4d5b905,0x546958b5a546971d,0x200ca4d446955a59,0xc5a7bd545a4d5a4,0x1d55a56950c5a420,0x1d5469519bd54697,0x69181d59546918b8,0x581386d50586c354,0x5abd813569583595,0x596d35200c2ab8d5,0x3550c35ac8d5471d,0x1daa1a1d571d050c,0xa6d542baa1a1d54b,0xc599201bbd57c201,0x90c4d1da52063d1c,0xd2ada54202a83e59,0xd35202a01d3540cb,0x5213c1dcc52901db,0x50582a3529013ebd,0xfad4d1350813d1d,0x6a15b521349d1d5,0xcd52093e10cd5fbd,0xaa173ddc5201a3e1,0xe4dba5013d8d0954,0x81354b90183d5013,0x3bc5081362d50b6d,0x3e5081376d55b0d1,0xb1f0d3b2d52bb13b,0x8132cd508132cd5b,0x5831d505831d35bb,0xe8d5b9058f4d5b90,0x401c6d595200a1]
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 9) (nx := s11_x_3) (decH s11_P_4 45 [0x5032833504254021,0xf800f610f00f621,0x7f00f0010f610701,0x80210f31800f7014,2416910607]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 80 = s11_d_4.length := by decide +kernel
def s11_P_5 : List (List Nat) := [[7,5,9,8,4,1,6,66,20,21,36,68,74]]
def s11_d_5_0 : List (List Nat) := decS s11_W 250 [0x3c0d09647913c0d5,0x5a52013d6d496216,0x642c52d05164057a,0x201c3e540517a81d,0xd37a64d3e7901364,0xd62bb0837a6208f0,0x837abc620837ae6,0x2d05319605837a52,0x3cd64b9057a19645,0x62637a4909620163,0x6d013a542b952d01,0x1c154f6d0135964f,0xc15201c13496200a,0x6201c193d52f8d01,0x6a1c176201c1ca3,0x901c135206a1c152,0x69083952b901c157,0x1939546905193962,0x964201a3d3964695,0x6961d0164206a3d3,0x9396426961d51642,0x6201639cc6992014,0x3cb3964202ac2d39,0x396471d790136206,0x20b0d839547908b3,0x83396208f0d3396,0x396208339e6d62bb,0x19605833952083bc,0xb90519396461d053,0x93d39620163b4d64,0xd526349390962016,0x42b961d0162063b4,0xce3e62009d13b4d6,0x5a54206c5a542016,0xa5420a4d5a546951,0xb646955a426900c5,0xc695159642c69518,0x14cd54695181d542,0xd64269aa1a1d6420,93685839273984435,0x3f3e64695135b642,0x31962086c3520d91,0x20c3d13a3d64056c,0xd13496205cdc3d15,0x1362081386d620c3,0x8135695813569058,0xa6469531959619d0,0xd3d205a44201a3d4,0x8340d520d9340d5,0xd913640107d35962,0xc520abd81362004e,0x542029d14a658134,0x5992065a599200c1,0x99200c5a54202a5a,99498535767303589,0xb8d69920117d5992,0x54202ab8d542012a,0xc13c8d620b0d0c1,0x1d05136050c13520,0x5a5964058b35a647,0x5a54596d35a54053,0xc24e35a620b0d0c,0x5a5200c35ac8d620,0x5471d0535a6050c3,0x5181d3a64055a3a,0xb381d6405139bd64,0x15401381d5964018,0x920a9e1d1642039d,0x34e36420e1d1cc69,0x6290e1d130964201,0x479aa13542aa13cb,0xa163096426cd0136,0x1309542aa1ca362a,0xd642aa1344e629aa,0xa1354e6479aa13a1,0x1d64264eaa13642a,0x9aa13a1d642aa63a,0x5d6426cdaa13642,0x42aa137cd62aa163,0x1305d542aa174e36,0x2017642baa1429aa,0xa367c2013496997c,0x57c206a1767c201c,0xc201384e67c79013,0x94e367c20137cd67,0x6994201b3d67c201,0x1a6dda6992016bda,0xd1664202a7da6420,0x6992063d15992063,0x16ccda69920149da,0xd2a542039d12a620,0x4202a49dda642039,0xcdda64202ac2dda6,0x64206a1b3d642018,0x1bbd3642901b3d3,0x309629013cbda642,0x642013a4e62063d1,0x16327d640c4d13da,0x7d52037d1327d620,0x64201b4e36290132,0x20101d3640513c4e,0xa35b64201dbd3699,0xd699290135b64202,0x9013a6d69920139c,0xd913520d92a3522,0xcc6992013c1d650d,0x99201f0d36201fb3,0x2a3b3642013ebd6,0x2a359929013b3642,0x8136992013bc6208,0x813520813cc69905,0x136405d4d13650d0,0x290d4d13520a9d4d,0xfa131964052a3196,0x4e6401319d1d6990,0x2901319cc642013d,0xa1615d5200a672d5,0xacc699201494a600,0x6206372d49620164,0x634915d6216349cc,0xd136992013acd601,0x20e4e134969920c4,0x1f1d36992513496,0xbcc69905137b6992,0x3620163d1d620137,0x202a3f4e642bcd01,0xd2a364202a305e64,0x20d92a3c2d6420cb,0xa315e64252a3c2d6,0xd64202a25e364202,0x52a325d62082a325,0xd1d642bcd02a3640,0x20fa1335e620fa13,0x13d1d5290513d1d6,0x6b362016345e6290,0x2016b8a0b620ccd1,0x38ac1d621738a496,0xbc629013b38a6201,0x201355e49620138a,0x38afc6201f1d38a6,0x1d176420165e5201,0x15206a11d15206a1,0x4206a101d6206ad9,0x5b1b6406a15bdcd6,0xd6426a160d5406a1,0xd206a1764206a1d2,72596243076859]
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 80) (nx := s11_x_4) (decH s11_P_5 408 [0xb00fa00f31a00f04,0xf50c00f101b00f,0x10ff00fe00fd00fc,0xfd00f210f110f00,0x230321210f110f01,0xf50850980310f50,0x103610f109305061,0x10f710f050101010,0xf710f0a10f910f58,0x10fc10fb10f05b10,0x10f810f05e10f05d,0x98120fa10f020ff,0x610f020ff10fc10f,0x220f131220f120f5,0x131520f190320f10,0x20f10720f5620f10,0x9a20f0920f5820f6,0x20f010920f720f11,0xf520f320fc20f19b,0xf0515d20fc20fd20,0x310f5010e20f1e20,0x405090e20f8f20f,0x30f040f20f5030f,90092949055009793,0x1010310101010101,0x121210131230f013,0x20f2190101320f02,0x103101010330f105,0xf10430f10101510,0x430f920f10101053,0x101a20f530f330f0,0xfc20f50b20f1013,0x10630f54501414d2,0x30f0410730f13043,0xf930f41020830f17,0xb30fa30f30303830,0x10d30fc30f3a30f0,0x350b30f40546930f,0xfe30f3f30f12e30f,0xf040f040f0201f30,0x340f47705140f140,0x5302913290134320,0x40f5132971529030,0xf61b30f010105133,0xe30f0540f1030540,0x710501d30f31031,0x640f41301313531,25615]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 : List (List Nat) := decS s11_W 250 [0x11d16b0b6206a815,0x8962011d1cb0b620,0xd10b75e62011d70b,0xd0b6479010b52011,0x642060d0b5420101,0x160b096420e3d10b,0xdd913647901dc520,0x83d5401385e520e3,0xd36ecd0135b54013,0x3fcd5b657d20101,0x3eb620101d3db642,0xe920101d3640101d,0x1395e6401383d5b6,0x35b500d0135b5420,0xb5e62013a5e543c1,0xcb52013c5e542013,0xc929013cb60dd013,0x360dd5e65c013cb5,0xd6421e5e360d6421,0x29013d2d640513d2,0xb8173620f5e81364,0x3d163642010cd52b,0x9a736420106e520e,0xd3642016e136e942,0xe542011cd5405147,0x479013d2d6420126,0x81389647901ab896,0xc6479011dddc6790,0x189dc6479aa189d,0x964791360d559d79,0xb1d7901642b1d015,0x364b1d7901ec64c9,0x901373d64c967d01,0x1ab542dd7901364c,88479420841805712,0x19c500d790135479,0x15964793c1354790,0x59d7901354b1d790,0xaa1dc5436e791dc5,0xdc546e7901dc5479,0x790159dc659d7901,0x73ddc5467d01dc54,0x177d5790d9135401,0x3495479014a54790,0x1364790156e54791,0x4266e01364c991d0,0x349896203ddd9136,0x89620d9360d52d91,0x2901ab8964c92349,0x6e81364213bc8964,0xc8962bb813896207,0x496058138962813b,0x4201396e6421386e,0xa6e136e920f3d136,0x79d669d0d9135420,0x35200ad91520d913,0x20d9141d365c0d91,0x9180d3670d0d9135,0xa3620b6ed913620d,0x352b20d91520d91c,0x2035dd9150c6ed91,0xb90d91520d6ed915,0x3e6e59620d935952,0x136e92089d136420,0x3c1d60581352bb08,0x964013d8d54c901,0xa91399d6c901fb3,0xb5136401399d0964,0x36429b02d1364c99,0x2f6e01364c953d01,0x134964c90c4d1364,0x9640513e4d64c95,0xc90163ba62013e4d,0x9015964c9b9018b6,0xa64b905187d64c9b,0x187d3a5405187d3,0x134dd64051383d64,0xdd6c90fa13ba6405,0x90fa1309640fa134,0xd0136c90a913ba6c,0x4010d1307e64c945,0x1d136290a9d13096,0x655d29b0136429b5,85988835878607229,0x9ec64013d8d7b642,0x52016397d60137b0,0x2bb0818c64513b8c,0x6405127e505818c5,0x2bb01ab640518c59,0xb081ab629081ab54,0x581ab5081fbab52b,0xab65d6429b01ab60,0x954201caab64201,0x2bb82d81362901ab,0xe2d813642bb13b36,0x13b352bb813b3620,0x13b62013b9ddb658,0x36429b13b364200a,0x204d13b36420137e,0x6200a8155c081354,0x204d0813629b0813,0xe905813605813db6,0x81309eb65813ac5,0x8141d362081365d6,0x180d3670d0813520,0xca362047e8136208,0x815010d81352081,0xc620b0d1f0d362b2,0x8138bd620b0d13b,0xb0d8136057e81352,0xddbc6267e0813605,0x362bb1f0d3520135,0xeb6bb58135bb0581,0xbb53d08136bb0813,0x813b2d653d08135,0xe6deb691d08135bb,0x5d8155813bc50813,0x835952b90815207,0xb905815b90581362,0x969a0583505813a5,0x6360583595058135,0x40b6d1319620e2d1,0x6dddb601319badb6,0xd596420177e52013,0x40531d3196420383,0x31d1964b90119596,0x4b90519f4d64b905,0x5383d596405187e5,0x962d6405e2d13640,0xd3645e2d13540131,0x90e2d135422dd012,0x7dd50131909a7d62,0x4a6429017dd54201,0xd5420197e5420149,0x200a14b49642018d,0x1491b6200ad91496,0xd64200a1c1d6200a,0xa185d54200a1f1,0x16b2d5200a19dd52,0xa165200a1add500a,0xdd64201a7e5220d0,0x201693d4a620163b,4590734185638]
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 80) (nx := s11_x_4) (decH s11_P_5 335 [0x2120210104606145,0x840f1404740f125,0x2102020101010101,0x940f401041020210,0x40f1421412101210,0x2320212140202129,72374339622928912,0x393603202020202,0xfb40f3b40f060139,0x239030c40f31c40,0x2424034020105202,0x2042320202043020,0x2d40f02020254320,0x120e40f2523e40f1,0x10f710f043232035,0xa10f45910f2f40f8,0xf2025050f2f40f07,0x50f150f41b10fc00,0x152c10fd00f350f2,0xd10fe00f0450f242,0xf5e10ff00f250f24,0x40ff10f010f24350,0x120f210f0204545f,0x750f650f20550f5,0x2030f40420420205,0xf12b40fd40f1214,0xf10650f1c40f055,0x5e40f14102401075,0x423394343434232,0x515101052850f121,75041]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 : List (List Nat) := decS s11_W 168 [0x494a6429bb7d14a6,0x29b01c14a642b7d1,0x8dd4a6201c1494a6,0x4a6491d014a54201,0xd91494a6e920149,0x1d4a6201494a0962,0x64201f1d4a64201c,0x2b7e0152016bdd4a,0xb01c9d64213ddd54,0xd9d642013c7e6429,0x429bc7d136429b01,0xd13495429b1f1d36,0x2d64213ddd496491,0x201d9d496016349b,0x85d496203dd16364,0xd6216349e9d62013,0x20d16349620163e8,0x495952013d7e4962,0xc1d642013e8d6423,0x54013e7e5495d013,0x6f1d31b64c7d137b,0x37b5401f1d31b601,0x7b500d0137b5e951,0x201385df7e643c13,0x42018e15420108e5,0x16362d6e929a0636,0xd1309620d5163520,0x152021d6ca3620f9,0x642edd013642028e,0x163fdd642edd3c13,0xba5220d163fdd620,0xed55c20d1345c013,86569749072318608,0x158e54d7d0148e52,0x15962b90ad015420,0x429ab9031d642b90,0x9015964299ab9016,0x642b9031d5964b97,80737425400221017,0x3d1542011ed542b9,0xd642b901fc62b90f,0x90592d1642b901f2,0x593a62b9068e154b,0x647901593a6401ea,0x1fc3a642901593a,0xa3a54201f2d3a642,0xa5401a5d3a52901b,0x4201ca3a6420d513,0x2032ed52901093a5,0xfa136429a03d0164,0xb5d299a0136e929a,89744643253207350,0x36429a0c5d36429a,0xd5d9a01364278e01,0x13ba6429a0f2d364,0x6e9299a5136299a0,0x29aa913642b9a051,87330472041723625,0xe9299a0136e924ed,0x8e0136429a080d36,0x3096429a0ca36428,0x42b299a016299a01,0x2ed5964b1d051596,0x59620f3d35954203,0x203d01596405e7d3,0x135964013a5d5964,0x9642b051596e9295,0xd51359640592d35,0xbafc642b20159642,0x8e5e92513fc62013,99731415558652217,0x3d01fc6422ad03d,0x9fc64201fcf7d642,0xba620131ad520130,0x20c5d3ba5201c5d3,0x1adba6423c1f2d36,0xa620180d3ba62013,0x53ad13520122d3b,0x362d5401a8e3a5d6,0x6d52951362d52901,0xd542901c6d54201c,0x640513b8e64051c6,89449902014783507,0xa3629013d1309642,0xd2013fc600d201c,0x373d5445d01d8e50,0x42021d308d645d01,0xd1ca364218d0ca36,0x364201cae8e62011,0x201ca9c620101dca,0xc1ca364201f8e364,0x362918d013096423,0x309e0964010d92d1,0xe362015ed3096201,0xc6420129e5420119,0x5420139e542b201f,0xb200c15420f5de5d,0xfc9c62b200ce5d52,0xd642014ad9c64201,0x3c13fc64793c1328,66]
theorem s11_l_5_2 : LevelN true s11_T 5 s11_d_5_2 := levelStep_fast (nl := 80) (nx := s11_x_4) (decH s11_P_5 149 [0x2121210126212101,0x21262612850f101,0x230312103235032,0x303212130210124,0x2030131021212021,0x20950f2310202040,0x3213520234343435,0x950f214123432131,0x3201214214120201,9024860463313426]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5 : List (List Nat) := ((s11_d_5_0 ++ s11_d_5_1) ++ s11_d_5_2)
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append (LevelN_append s11_l_5_0 s11_l_5_1) s11_l_5_2)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 668 = s11_d_5.length := by decide +kernel
def s11_P_6 : List (List Nat) := [[5,7,9,8,4,6,1,371,395,30,361,431,493,569,27,3],[64,91,99,158,170,205,314,374,393,423,556,13,31,40,41,49],[75,79,122,126,132,149,188,191,192,196,211,216,242,270,271,317],[318,319,322,355,359,370,380,387,396,429,432,433,435,440,442,496],[516,554,582,596,651,671]]
def s11_d_6_0 : List (List Nat) := decS s11_W 198 [0x2016c36425ad1736,0x9e0136425ad51364,0x64201340dc0d7424,0x201359e64201340d,0x1379e64201369e64,0x6420136edc0d7420,0x2173c0d6420136ed,0x3c0d74213c0d8964,0xa642513c0d642016,0xa913c0d64213c0de,0x7ed64213c0d09642,0xd620163d6d640513,0x420189e520a913d6,0x2c0517a64207a5a5,0x8ed7a64206a17a64,0x7a54790137a64201,0xa19620837a54208c,0x974200a17a640537,0x1637a097420137a4,0x7a4974200a67a620,0x3720637a09642063,0x252d01364252d051,0x17a642b90517a74,0x7a64201399e642b9,0x420133cd642019ed,0x206a1542030d16c6,0xd166d3d2030d154,0x542030d12a699203,0x420173aed74200a1,0x420173642013aed6,0xf6d0136420a9e136,0xb9e1354f6d013542,0x2018c520c9e13540,0x513bed720d9e1354,0x513642013bed6420,0x1642e9e013642ced,93755593837838669,0x30ae6420f9e13642,0xed742009d1364201,89488581908025661,0x13ea642514d13642,0x36405eed1364214d,0x6ad2051366ad2017,0x201c173799201c15,0xa91c136201c16364,0xc1736201c1309620,0xd136201c13896201,0x201c131ae6201c09,0x1c13ea62051c136,0x2ae16420139fed62,0x7426901739742690,0x16c3964269016c39,0x396426901a396420,0x2690163974269019,0x4b3964269063964,0x9642690513974269,0x269139ea64269513,0x12a3969920163964,0x913964202a395420,0x97420139cc69920a,0x206a13964206a173,0xcb39742016b33974,0x9642067339742013,0x9620833954790133,0x200a163974053193,0x3493974200a13964,0x9620163390974201,0x74200a3954200a63,0x634939742066b339,0x5137206339096420,0x74261d01364261d0,0xb90139642b905139,88211756634793538,0x9642013b4d642f8d,0x1ca3397420193d3,0x10fd3644ae013542,0x5ae5201631fd6405,0xc64269006d164201,0x4269015a642c2016,0x42c69515426905a5,0x2690e1d1642b9015,0x69aa1542690aa164,0xcda64269017da742,0x742690170b742016,0x90135b74269018b3,0xfd36426951737426,0xc62690d913642012,0x42016ae364206a16,0x33fd642016c33fd7,0xae642017ae364201,0x64201a6c36420138,0x42066c364206c319,0x516c374206c34b6,0xd1362690c3d13642,0xad620c3d135420c3,0x4269013b37420637,0x690813642019ae36,0x1319646905131972,0xa7419d0131964695,0x163a3d742690164,0x34fd642013a3d642,0x3a74201aae362016,0x2690135974269051,0x518b374269513a64,0x3642695135974269,0x4201cae364201bae,99030143826846006,0x163648ad0173642,0x13642c23d01548ad,0x6423d01736423d05,0x3d2c2015423d0163,0x205136d3d201736d,0x1736224d01636d3d,0x224d015fd36224d0]
theorem s11_l_6_0 : LevelN true s11_T 6 s11_d_6_0 := levelStep_fast (nl := 668) (nx := s11_x_5) (decH s11_P_6 1108 [0x1010160601051510,0x2121020460501010,0x1414020204040403,0xf51020a00f151545,0x5043413414341b00,0x2531241b00f34534,72379760352694051,0xf32a130e00f12a3,0x41051010f01601f0,0x50101021110fa00f,0x10f310f210f10101,0x610f310610f510f4,0xf010301810f710f,0x303b00f01910fc0,0x30313a10f013013,0xfe00f0593a10f03,0x6402593105910171,72923004448280818,0xf0530910f303016,0x306103016060101,0x1010101010160603,0xf12c10f010101045,0x610106016010d10,0x1010101010610101,0x4121210202040104,0x414302043040303,0x501510341230413,0x205103105301031,0xf03033a02309202,77140649765372418,0xf320f130323220f1,0x3010101032015420,0xf201010520f1012,0xf10120f323012302,0x2031620f23032220,0xf6105010f1603231,0x3161510161061200,0xf65a4a720f31616,0x31b20f63030315a2,0xf014a64c20f31010,0x636103035a161d20,0x36f20f351e20f53,0x5303030f05303105,0xf030f20f3035303,0x20601420f0160132,0x1016a016a0520510,72429293409542927,0xf720f430f101330f,0xf830f730f630f530,0xf930f3a30f169930,0x936013205a4ab30,0xf0e20f133a04060,0x1303050301d30fc3,0xe30f0136a0103030,0x3e30f030310f30f3,0xf101a30f0d20f79,0x2640279313079c2,99658866628440306,0xf3035020f3630103,0xf303f30fc30f0140,0x220f030d30f35120,0x4320101201606065,0xf10240f60106010,0x340f61016101034,0x640f6540f0440f6,0xf0940f1840f740f6,0x616a40f01740f440,0xf1461041617a614,0xae40f14d40f616c4,0x10128a1010160607,0x210101010108a10,81388055622124815,0x202012641216561,0x150f610616105616,0x56056505250f651,0x250f512101010106,0x2016350f0216101,0x10101550f02450f1,0x720f161616101010,0xf1650f621150f616,0xf01950f6850f750,0x6160101250f44a75,0x6a50f14165a1850f,0x26416950f204163,0x9b20f89010231589,0x6a20f01350f6018,94593279219335425,0x10108a840f160164,0x20606060a50f940f,0x1010101030101010,0x201031010103010,0xc50f102103010401,72340174164791312,0x3010101010102103,66064]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1 : List (List Nat) := decS s11_W 183 [0x5aa2d5224d05136,0x163742012fd73742,0x64206fd1364206fd,0x2006d63642006d73,0x13fae6420eae1364,0x64201340d7fd7420,0x20130be6420137fd,0x7340d6420131be64,0xd6420340df96420,0x20340d1964201a34,0x40d4b64206340d64,0xd642051340d74203,79384547931722639,0x132be6405107d364,0x34c620169fd36420,0xc6420133be620d91,0x745134c196208134,0x29d13642029d163,0x4be6420164c4a742,0x6420134c59742013,0x5134c59742514c3a,0x6be364205be13642,0x8d7420137be64201,0x2016338d64201733,0x1390d620a91338d6,0x64201ca390d74790,0x2015a62901390d09,0x20166994205a5994,0x2a542c2012a6992c,0x34d542b201542c20,0xd74201afd364205a,0x2013bfd6420173bf,0x735a642044d7364,0x44d364201cfd3642,0x642044dafd364206,0x196d3642044dcfd3,0xc1354200c136420,0x5135a6420635a620,0x6d35a64208c5a540,0x5a68be2035a54209,0xa5200c35a54200c3,0x642016317d740535,0x2c0513a64201317d,0x1359742c0518b374,0x364051381d642c05,0x9420e1d1642019be,0xbbe1364201abe369,0x97420a9e1d137420,0xe1d136420e1d130,0xfd364201dfd36429,0x420a919ad374201e,0xd173642019ad3097,0xd364201ffd364216,0x216d16364216d1ff,0xa1d6420aa13a1d74,0x89642aa173642013,0x6420aa163742aa13,0xaa1305d742037d13,0xa1364201305d6420,0x3642aa1309642a9a,0x2aa1dfd364290aa1,0xa163642aa13a1d64,0x5d642aa37d13642a,0x6429aa13542aa130,0x997c201500e20173,0xc20163647c201737,85733852788101991,0x138967c2017367c2,0x367c201efd367c20,0x2013cbe67c2037d1,0x6da69942017da77c,0xa542012ada699201,0x9920a91da64202ad,0xd01da54201ccda6,0x3d364201b3d73745,0x74206a17da74201b,0x13cbda742016b3da,0xdd64290173da7420,0x7479013da6420131,0x63d13642063d163,0x9da74201349da742,0x74201327d6201630,0x1309da64201ca3da,0xbe13642b01da5290,0xbe640510e136420d,0x405132d3a642013e,0xfbe364051332d597,0x8a6420130ce64201,0x699420135b720163,0x20149d36992016b3,0x2a73642013a6d64,0x17374207372d642,0xd6450d0173699229,0x9920d91364017315,0x2a3f964201ce136,0xfb36450d013f9642,0x364201aad3699201,0x20a911a374202a1a,0x1a3642011a3cc799,0x9942013b37450d01,0x20d4d13699208136,0x5131974202a31964,0x79920a9131979940,0x90131964201319cc,0x166450d013196992,0x79920164a699200a,41104270153]
theorem s11_l_6_1 : LevelN true s11_T 6 s11_d_6_1 := levelStep_fast (nl := 668) (nx := s11_x_5) (decH s11_P_6 1279 [72341014886555664,90089653722427651,0x4164601016010101,0x402020126412165,0xf6464046d50f0404,0x3546054050564e50,0x6264612646041021,81100278569431617,0x42060f0d50f10143,0xf4e50f1416416161,0xf6410260f4612160,0x1990101990461260,0x50f1015125129960,0x601461641014616f,0x436314103234651,91820311062905443,0xf01560f0101460f,0x30860f760f30366,0x30560fa60f960f1,0xf3010660f10b60f1,0x451010103030c60,94858170974929153,0x536020301010101,0x1051030101510101,0x201460f30104010,0x1e60f0210d60f102,0x101560f01010f60f,0x2a1f60f010070f10,0x270f1170f440f010,0xf101010101010130,0x101760f010130370,0x570f640f470f1010,0xf12a0770f1670f0,0xf770f370f0170f87,0x60f301301740f970,0x103010a60f303109,0xb70f840f109a970f,0xf1070f0c70f170f,0x69109ad70f270f94,0xfc70fa40f9af00f0,0xa313131010101d70,0x2141040080ff70fa,0xf162314023614120,0x32180f1016102f70,0x40280f343631280f,0x1202314023654510,72340512393138213,0x40f1010101030101,0x41641515051514c,0xba1014141380f041,0x251404580f261010,0x46304512301680f3,0x434040640235120,0xf64680f303780f1,0xf03404041306388,0x980f041414164188,0xb80fbaa80f14141,0xfd80f141c40fc80f,0xb80ff80f43616e80,0x4361090f310d80f1,0x1b80f3434190f143,0xf64090f3643290f,0xf3e80f14490f339,0xca1610ca50151039,0x21690f023620232,0x3790f10620320236,0x3210ca1890f63032,0x1023990f20101012,0x362321a90f023610,0x90f1036203b90f12,0xfa9cad90f30323c,0x2a0f1a0f140a0ff9,0xa0f4a0f313a0fa93,0xf3100a0f1031aa5,0xf70f38a0f07a0f6a,0x39a0f0080f3030a9,0x9101b9340434a0f0,0xf1202d90fd40f10b,0xf1890f0404b9ba0,0xf025a91020402ca,0x104ba0fda0f10238,0x10101010101da0f0,0x6360101990f01ba0,0x412a0f361611a0f,0xf0404fa0fea0f314,0x1b0f3a0f0b0f1690,0x515316680f0ea0f2,0xf3b0f31b0f02b0f6,0x61790f780f054b0,0x3880f0280f33b0f,0x5b0f310103490f03,0x6010103101010130,0x26b0f3603601060,83792619549719311,0x140ab0f505a90515,0xf90f050512015045,0x510a0f0535bb0f05,0xf3510101508b0f1,73276076288839579,0xf010101da0101051,72427098933829040,0x1601db0f010401da,0x3614361ea31eb0f5,0xea30515305310536,0xf1c0f04fa5320431,0x10b316143c0f12c0,0x7c0f346c0f5c0ffa,0xc0f1540416318c0f,0xc0f013bc0f6ac0f9,0xf0cc0f6510b61012,0xc91cc0f39c0f16c0,0x93ac0ffa036ec0f2,0xf7c0f3621fc0f0c,0x13bc0f6103c0f10d,0x38c0f20430d0fc96,0x6061d0f505160341,0xd0f31511b0532d0f,0x6d0f5d0f51b01014,32015]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_2 : List (List Nat) := decS s11_W 216 [0x1637b7992013496,0x72d59920137b6992,0xcc69920516372063,0x2a6016315d520163,0x2012a3c2d74200a1,0xa325d742013c2d64,0x374201325d642012,0x64200a2a5420512a,0x2a3c2d64202a49d3,0x5d64202aaad36420,0x642052a364202a32,0x20e372d6420120e3,0xa1374205372d6420,0x69920fa13699205f,0x513d1d742030e13,0x513642013d1d642,0xd36450d051369929,0x64202ce13642018c,0x2b50d015229013cc,0x3ce6450d01aad364,0xd030e136450d013,0x5ce3642014ce3645,0x13642016ce364201,0x64207ce1364240e5,0x250e51364208ce13,0x19ce36460e051364,0x13642070e5137420,0x6420ace13642070e,0x201cce3642013bce,0xce0135280e016364,0xa0b7420ccd17374d,0x20176b38a7420178,0x16738a72016b38a6,0x38a622901738a720,0xa7201fb38a620d91,0x208138a642013b38,0xa168a6290138a196,0xa49720168a4a6200,0x620138a496201638,0x5c0138a520138a7b,0xa138a6420138a597,0x38a62905138a620f,0x20122d38a620180d,0x6a190e6420170b6,0x10b64206a170b742,0x74206a18b374206a,0x6a17f964206a135b,0xa18b64206a1f9642,0x6b64206a15b64206,0x64206a1cb64206a1,0x206a17742d0d6a17,0xb74206a17dcd74c9,0x4206a1764206a171,0x6a11964206a11a6,0x6a14b64206a16642,0x173642056a16420,0x3642011d1737a0e2,0x201bad0b62011d17,0xcb0b742016b30b74,0x7a0e20170b642013,0xd170b642011d170b,0x89642070b8962011,0x642018b0b642010b,0x2016b0b642015b0b,0xd070b64201cb0b64,0xb6420170b09742d0,0xa6420510b6420160,0x420a910b642010be,0x4d0173642010b096,0x35b8974790173645,0x8974273f98964201,0x5427901364c92073,0x733d201736479013,0x20d91736420d9173,0x3f909742013cbf97,0x9135420d91364217,0x77d642064d17620d,0xb364207359642017,0x4018b35b64cad018,0xd18b642064d18b37,0x7d642064d1542064,0x4208b359642018b7,0x420135b642013596,90017447001640502,0xb31964c9018b3642,0x64cad2013cb74018,0x20171de6420170de,0x48d73642018b364,0x17364251d173642,0xe6ecd2017362de2,0x20101d73740135bb,0xb1b757d420135b74,0x2013de35b7401735,0x2d36420112d35b74,0xde642013b3642011,0x6420101d36420134,87185526491292507,0x135b6420135bdb74,0x35b740135beb6405,0x64290135b6e94201,0x2035d17640135b1b,0x1734964201726d64,0x3cb657d2016b3642,0x542035d16b62016b,0x16b326d742035d1,0x349642016b26d642,0xcd6420134964216b,0x3742013cb6420139,0x92016b364c92016b,0x175de62016b3096e,0x6b36420176de6420,0x73642080d7364201,0x647de0173642c0e1,0x13cbd0e640dd0173,0x143d364201ca3620,0x3cb742018de36420,0xb620163cb64c9201,0x2013cbeb72013cbd,0x3cbac620a913cb64,0xe0d6229013cb6201,0x42017360d72013cb,0x17360d64201360d6,0x7360d6421360d542,0x3d2d7420360d5420,270359]
theorem s11_l_6_2 : LevelN true s11_T 6 s11_d_6_2 := levelStep_fast (nl := 668) (nx := s11_x_5) (decH s11_P_6 1403 [0xf01ad0f09d0f2b50,0x161bd0f053a0fe20,0xf31215cd0f2b1615,0x51d0f101ed0fdd0,0xfbd0f2b501015d0f,0x10101fd0f3151dd0,0xf4a0ff20f4d0f03,0x502d0f1ed0fea6d,0xf01060360317d0f,0x3213040414040503,0xe0f501032414365,0x60cc0f3151521402,0xe0f15057a0f05350,0xf03e0f12e0f50501,0xf058a0f030fda4e0,0x5356e0f0536365e0,0xe0f657e0f02e0f36,0x5303039e0f6530b8,0xf35e0f02e0fae0f,0x101015104510109e,0x6be0f03030101010,0x5123ce0f0c935303,0xe0f3be0f03030431,0xf303be0f035150d,0x1303ee0f60fd0fec,0x5120360ee0fde0f3,0x2129a0f05150201,0xea30101043151203,0x3013436030300d0f,0x5120364138c0f204,0x1010545105103431,72340172838076752,0x1010105101020104,0x3030305043010130,0x13030313213fe0f0,0xf11f0f303010f0f0,0x2020123b1f0f00f0,0x2101033b01010320,0xf0f2363120120123,0x21314f0f62303013,0xf23135f0f216323,0x160109232163204f,0x6f0f23a032310360,0x21637f0f2123b020,0x238f0f2032036063,73799358720913456,0xf049f0f014545101,0x101bf0f010101af0,0x4051401210101010,0x154150401cf0f010,0xf0f451df0f0b9410,0x40514054305ff0fe,0x9101f515001f1505,0xfef0f1201f04041b,0x50415ff0f1404301,0x1f61047a6101646,0x605056030364614,0x5104061046151501,0xfaf0f12020510501,0xf0f0101032015bf0,0x201f0f5101204519,0x1f03505051510101,0xbf0faf0f1601f350,0x1801f3501f1701f5,0x1015104701f0701f,0x545164101510901f,0x1f501414a01f0414,0x401601f505145450,0x1f0b01f141045041,0x61d01f51404304c0,0x304043434130341,94860421553652561,0x21404540901f501,0x1025124b01054141,0xf0f4152020104045,0x10120454105b401c,0x5101041014021020,0x45011f4545451454,0x216052151012451,0x2150514154505451,0x5452512102014121,0x11f1515452401502,0x412545151025151,0x5102045451010451,91502887012745556,0x5211f41516410451,0xf211f541011f414,0x402311f31a01fdf,0xff0f1414102311f,0x41202101052411f1,0xf210142401012021,0x1f511f24202016b0,0x811f141521711f61,0x1f0212911f54111f,0x41424548a2416151,0x711f0611f41a11f2,0x2459b0f204142102,0x4041010121b11f41,0x543b54541454510,0x604105450c11f54,0x5254045452502502,0x4010102450140402,0xf5162020245ab0f2,0x201202e11f540d11,0x2010451040451040,0x5050504540340401,0x1f50403404045104,0x120f11f4c11f54f1,0x21f0125451025402,0x121f20546a525020,0x1f54042041420256,0x21f5da0f21202e1,0x1010101010106454,0x15151001f5101010,0xb01f401321f5221f,0x51101f0104140]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_3 : List (List Nat) := decS s11_W 213 [0x905173742013d2d6,0x17374c929017374c,0x642e0e1736436d20,0x642017ab6420178c,0xd20173642f0e013,0x208173642081737a,0x420174a64200a176,0x1673097429b1736,0x4d1736420139de62,0x1736401e01736420,0x73a642b9017645c0,0x3ba7429a07364201,0xb7e9425173742017,0x42013ade64051731,0xe20173642013d736,0x1736400d20173711,0x364201379d600d20,0x40173b2d6470d017,0xe3d173742021e736,0x176420e3d136420,0xde36420179c642b2,0x3642013cde64201b,0x4201ede364201dde,0x147d36420147d737,0x1736420131e36420,0x1e7423c17364220d,0x4201341e64201634,0x1351e642051351e7,87330900933829664,0x3542010ee542961e,0x454d79013621ee01,0x189dc7454d01636,0x897420189dc64279,86017643489234963,0x8964790189dc6479,0x2b1d7901647913f9,0x7901dc642b1d0154,0x1a36427901359742,0xc64c979013647901,0x479013196479013e,0x79013eb647905136,0x1373d64267d01364,0x31b6429790136420,0x54790132ee647901,0x79013dc64b1d7901,0x9013f9647901dc54,0x13596479018b3647,0x34b6479016364790,0x647967d013647901,0x20171e547901373d,0x1d01354291d01364,0x1374c9201346d749,0xdad016364c92dad0,0x60d89620d9138962,0x96420360df964213,0x901a389620d93f98,0x89742f0e0138974c,0xc905138974c92063,0x389742002d138974,0x6d20138974c92901,0x89642051d1389743,89277635999636755,0xb38974201ab89642,0x9642081389742013,0x4051319897208138,0x4a89642901319897,0x8974213498964201,0x2051893a7420137b,87985402971503204,0x6422901899c700d2,0x20133ee64201899c,0x181e5423c138964,0x3d135420f3d13642,0xd6e94201374d720f,0x2091e13642901374,0xead137405ead1364,0x633d20d9136e9420,0xd013f96469d013f9,0x9733d20513633d69,0x13f9097e920d913f,0x3db620d9163620d9,0x6420d91349720d91,0xa9d913642013a1e,0x913ac6e920d91362,0x913620d91309620d,0x620d913e0d62290d,0x9134ee6205cdd913,0x349620d916b3620d,0x620d991e13620d91,0x5d913620d913a1e,0xa16f9720d913ea62,0xf974200a1f964200,0x163f9097e920163,0x901f9645c013f962,0x9ba74203f959642b,0xe942513f9742013f,0xd13f97e92a913f96,0x420141d3f97420e3,0xd3f97470d013f96,0x742080d3f9642018,0xca3f974201379df9,0xee642b201f964201,0x42064d11a6420135,0x1a12d364201a3596,0xd13542089d136420,0x7e942013fad72089,0xfb319642013fad09,0x2081354208136401,0x2901319640513196,0xa37b642075d11a64,0x1542075d1fb64011,0x4201fbc9d642075d,0x1fb37b642013c1d6,0x1fb36420137b640,0x3096e9201fb364c9,0xa364201fb36201fb,0x45c011a3642022d1,88274652351622710,0x30974c90a911a374,0x4200a11a64c9011a,79436702640314935,0x2011a309db74204d,0x1b1e3642b9011a6,0xee36470d011a3642,270359]
theorem s11_l_6_3 : LevelN true s11_T 6 s11_d_6_3 := levelStep_fast (nl := 668) (nx := s11_x_5) (decH s11_P_6 1368 [0x16521f421f120251,0x1f6521f51615421f,0x1051502323010102,0x412321417a414040,0x451014204041041,0x401f414023230165,0x721f412621f4141,0x1510102121821f05,0x1f0921f12050505,0x401015101050514d,0x410404121f504043,0x414120401a21f410,0x12c21f1b21f42141,0xd21f1b21f4230230,0x404510141414010,0x11f4101641202321,0x45040512014123a,0x1515051015045434,0x5b212921f04c01f0,0x4101e21f04040401,0x45104120401f21f,0x301f050401404012,0x5415104d21f12021,0x1f41016410101010,72340172842279089,72340173911818497,0x1410101051030101,0x1031f54140104b20,0xf01331f231f131f0,0x31f101014531f431,0xf40731f121010156,0x241010601931f831,0x202145212731f101,90389894240870177,0x31f540102b31fd95,0x17b2046b101931fc,0x120151208b202412,0x451201201041f010,0xb31f0201205120d9,0x1210141f20320202,0x4b12129b01012045,0x14b0341f831f2020,0x10101441f01ba010,0x41f010641f4541f0,0x2941f1404841f27,0x1041b41fa41f2042,0x41f51020541c41f0,0x40410125152330fd,0xf50214941f341f51,0x252f41f42020e41,0xa41f20051f20202,0x9b02051202d94512,0x6020b31fb41f202,0x151f5045151f2512,0x12d9251f151f1602,0x2351f04150205020,0x51451f010c41f101,0x551f01040631f101,0x515415140551f101,0x15415651f2351041,0x23232154d934104,0xf1410031f1515141,0x4751f1412326b131,0xf241851f02321230,0x1f147b231f123951,0xf0421fc51fb51fa5,0x510751f23521fc51,0x5d51f0510e41f201,0xf5651f451f0f41f2,0xb201412101023e51,72673603782508808,72411576673575203,0xf240210109b20101,0xf3014f51f2124f51,0x412041314061ff51,0x4214021214241021,0x1161f01010101210,0x61f04141161f0104,0x61f145b504010411,0x1210140201ab2102,0x14120130461f1010,0x561f50420202014,0xb10101661f024051,0x4202021910861f4b,0x1016414141a61f21,0x2010b61f10101da0,0x4540121c61f20101,0x42451f4040bb4010,0xf214141241d61f20,0x421421f61f21e61,0x1f01ab0101501204,0x1461f01040151492,0x71f41e61f0101014,0x32012515f61f2410,0x45b0404040145202,0x4661f040401561f0,0x901261f040404bb0,0x64101a61f0104151,0x71f2405145145164,0x171f014171f21241,0x212545123205142,74050781541769508,0x6413204324121724,0x265643254152164,0xb0f1404503045436,0x532124471f53f0fe,0x471f536414125452,0x6132543e965571f1,0x54325436e9434212,0x5771f12514120434,0x871f515771f1871f,0x41210210261026e9,0x4313204354361626,67]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_4 : List (List Nat) := decS s11_W 203 [0xb2011a642018ee36,0x34974c929b013742,0x420163e4d74c9201,0x905163742013e4d6,0x309742002d16374c,0x64c9b90516c92016,0x90518b374c90513a,0x35964c905135974c,0x374051387d64c901,0xc90fa1364c905fa1,0x13ba64c90513ba74,0x974c90a951374c90,0x36d051364c905130,0xe01542c1e002d164,0x642002d19ee642c1,0x2d13d1e7420aee13,0x9742013d1e64200,0x9002d13642002d13,0x1374c9201365d742,0xa9130974c90a9fa,0x974c9201ca37c92,75738092325113107,0x36420a9d130974c9,0x929013096420a9d1,0xe201536d2013096c,0x9642051d135974be,0x51d16374051d131,0x3e1e7420cee13642,0x42013e1e642051d1,0x1319642051d13097,0x9655d201636455d0,0x91319ec755d20130,0xc740131909ec740a,86868871480017214,0x9ec740137bec642,0x20a91309ec720163,0x397d64201397d097,0x8c542013b8c64201,0xc5420818c6a0d201,0x9640518c19620818,0x420168c6429018c1,0x540518c5420518c6,0x282d01ab64018ceb,0x201ab542013bab64,0x81ab542081ab6a0d,0xab1964051ab19620,0xab642016ab642901,0xb64201abea642051,0x4201ab096420a91a,0x401ab1b542901ab5,0xd081364282d08137,0x136482d513196282,0xd42013b374282d5,0x13b37a0d2013b36a,0x319620813b364208,0x420dee13b374513b,0x2013b374201f0d36,0x642013b3b9d7eee4,0x20163b3742013b9d,0x13b3642013b3db74,0x3b374213b3ea6425,0x42013b3097e94201,0x13b31b6429013b36,0x10fe364201fee540,0x81364051358d6420,0xa0d29013196a0d20,0x51319645c013196,0x36a0d5c013196a0d,0x2bb013197a0d2051,0x13196e9208131974,0x962bb08131972908,0x605813196081fb31,0x3720813db6208163,0x420813bc742bb081,0x6405813642013bc6,0x620a9813640813eb,0x620813ac6e920813,0x6229081362081309,0xb0d813620813e0d,0x1f0d36208135dd62,0x3e6d62bb08136208,0xfb3620813bc62081,0x8136208137b62081,0x813eb5058135205,0x200a119620813ea6,0x63197429b0131974,0x4204d013197e9201,0x909db74051319db7,0x9642b90119620131,0xb905131974203195,0x1193a64b90511964,0x959749a053196405,0x6401319596405131,0xfa1319640531959,0x513197401319ba64,0xac6e94513196e940,0x400d013196451319,0x1909eb700d013195,0xd742012d31964013,0x2d13197420131965,0x197420e2d136420e,0x29013196420141d3,0x1fe6470d013196e9,0x420180d319742013,0x136dd64d5d013196,0x1964201ca3197420,0x9013190964010d13,0x90119642b2011962,0xd642901199c642b2,0x13190bd6401319a7,0x319642022d319640,0x4a643c13195403c1,0x64201632fe742016,0x31bd4974200a11bd,0xa64200a164a74201,0x4200a16b64200a14,0xa14964200a16497,0x17b64200a1fb6420,9018290125152266]
theorem s11_l_6_4 : LevelN true s11_T 6 s11_d_6_4 := levelStep_fast (nl := 668) (nx := s11_x_5) (decH s11_P_6 1556 [0x71f1431341545101,0xf30db1b71f0a71f9,0x4e71f651f1014d71,0x71f1514041516130,0x1f971f5161081f3f,0x101613181ff71fe7,0xfe913201a71f4db0,0x6481f12eb281f081,0x16303681f581f160,0x2151eb05781f281f,0x81f1269051501515,0xf361616681f581f4,0xf9a81f32536f9881,0x181f2f9352f93628,0x3213038230fbfb3,73010965210206243,0x3623230103436234,0xb352d81f14343134,0x325082325028180f,0x3210f81f3230e81f,0x123134382e9f81f8,0x2162141030323202,0x50232541091f420,0x2323235023432343,0x2512191f36234143,0x1f2771f323232353,0x401091f02871f129,0xf513401391f191f0,0xf591f3134571f491,0x532320591f120691,0x2141691f291f350,0x212402101791f412,0x40991f14891f2126,0x4121991f20791f40,0x1602101641620432,75314283769098256,0x123214236b410101,0x3212124c91f21314,0xf91f4e91f21d91f2,0x10a1f26b4100a1f1,0x1413d91f23412412,81945783996398242,0x42a1f12341213421,0x32323233a1f12323,0x14a1f3751f144a1f,0x45a1f12321230403,0x412412141017b423,0x2142120214120202,0x4142146a1f232103,0x9a1f4148a1f1420a,0x14219a1f214791f1,0x14014242401fa210,0x1f4aa1f240101010,0xc014ca1f20301ba,0x2121aa1f041ea1f4,0x4061f14240212121,0x4140414f0f3c0f41,0x4010212021010141,0x2121240213412172,0x2920436413232923,0x241217240101413,0xc91f020164129343,0x136412cb03016a1f,0x212942d91f1240a3,0xa1f0e91f891f4241,0xf91f120a4318a1f5,0xf991f14121421292,0x121219a1f47b20a1,0x121202142c2311c2,0x4213c0293142b1f3,0x4040130123101312,0x32851f45f0f5c0f1,0x23c12126c0f1620,0x1215b1f244b1f212,0xb1f1216106b1f340,0x34b1f414c3402027,0xbb1f45c1319b1f32,0x2cb1f121615b1f43,0xf24203db1f212321,0x41414131eb1f36b1,0xb1f10b616430f141,0x12c1f1c1f640c1ff,0x21644c1f23163c1f,0x530f210f21615c1f,0xc1f42427b1f1fb1f,0x1f06161630f310f6,0xc1f421314ca51f72,0x9c1f8c1f7c1f2426,0x162cc1f1bc1fac1f,0xfdc1f21cb2cb1f12,0x1ec1f2420730f410,0x830f510fcb45c136,0x1f42b51f5c1f0c1f,0x412414310d1f21fc,0x12d1f211d1f21241,0xc1f930f610f12142,0x45d1f14d1f3d1f23,0x12260f41850f750f,0x8d1f7d1f6d1f123c,0x48c1f7c1f2c51f14,0x1ec1f9c1f471fc1f,0xa1f01aa610121742,0x1a1f0626161c202b,0xd1f3622c0301ca1f,0xf0c01ea1f0301249,0xc02ad1ff71f122b1,0xcd1f2081f3bd1f3,0xd1f202dd1f610436,0x2d1f241ed1f64161,0x61b30f810f3d1f01,0xf4d1f2040261fd1f,0xf16212e1f1e1f0e1,0x2415d1f28b4123e1,0xb91f781f21216d1f,0x1f151210e1f7d1f5,0x8d1f214e1f412411,0x45c923202324a50f,0x4bd1f23232125242,0x66e1f5e1f44b1f06,0x6132323237e1f623,0x32123412365b1f23,0x18e1f46b1f06e1f2,0x367b1f2a1f02d11f,0x139d1f5342120a35,0x7e1f5e1f310a3510,0x4345164c39e1f64,0x1f204364349e1f34,0xc30431404313239b,0x1010143232043255,0x1f024cd1f2024010,0x232025cb1f251f3a,0x212624523db1f240,0x41ae1f432044a1f3,0x4343eb1f2be1f310,0x234313432ce1f320,0x4ae1f314571f1343,0x2141043243434145,0x251390230232123,0xf39103ee1f012102,0x1093020131020c00,0x50202fe1f051010,0x1f1f021206c39202,0xf0232f1f026c05ab,0x24f1f026265623f1,0x56c216026261561c,1]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_5 : List (List Nat) := decS s11_W 207 [0xa2a664200a14b6,0xf1e684d200a16642,0x6e9200a166200a16,0xd200a166200a1609,0xa166200a161b656,0xd163742050a16420,0x742012bd4a6420b7,0x13494a742016b34a,0x4a7201634a097420,0xb7d164a742cdd016,0xb4a6201c164a6420,0x6429b0164a742016,92964628368916810,0x94a642016494a742,0xa64201fb4a642014,0xe920164a642017b4,0x20514a620164a096,0xa914a642014aea64,0xd16642014a096420,0x974201626d642035,0x429b16b364201634,0x9b0137429b01fb37,0x429b01368d7495d2,0x1634b7429b0137b7,0x1b729b16309629b0,0x6429b513629b0163,0x201671e64253d013,0x6ca36420163fe64,0x163644fe0163642,0x9742134946d6491d,0xd9163497e9201634,0x8d7495d201349720,0x1634b49742013496,0x3497420134b49720,0x1634909784d2016,0x1634972163490962,0x720163491b756d20,0xd3497420135fe49,0x3642013acd642018,0xe92013496420c4d1,0x21349ea642513496,0x34909642a9134964,0x91b7421349096201,0x642075d166420134,0x163c1d742016c9d,0x6fe6495d01fb3642,0x3642016d9d642016,0x427fe1636420678d,0x7d1636420c7d1637,0xd3740137b68d642c,0x1637beb742016f1,0x7b1b6e9201637b74,0x6420122d37b70163,0x405137b64201f1d3,0x20137b640137beb6,0x137b620137b096e9,0x63640137b1b64290,0x52016385d6288d01,0x20163e9d6201385d,0x420163a642b90166,88381373848355126,0x63596429a063642,0x5163720163ba642,0x631b6e9251636e92,0x2e74201afe36051,0x74201302e6420163,0xf9d136420f9d163,0x1636420112e3642,0x362016309eb700d2,0x4201cfe36420bfe1,0x2163ea623bd01636,0x6322e620163096e9,0xb2d5201639dd6201,0xd3642021d6360163,0x21d163097201693,0xa30972021d630962,0x66206ca30962016c,0xd6420169c642b201,0x2016332e620163ad,0x20d163642092d636,0xc16364203c163742,0x1635220d01636423,0x2e7420dfe136220d,0x4201342e64205134,0xefe136452e05136,0x2e136420ffe13642,0x5136472e20154206,0x1b525c01309645c0,0xd5472e5c0155c013,0x45c01fb3645c010e,85732519733027126,0xd136420b6d51375c,0x620513badb7420b6,0x5131bdb62013badb,86894550191430480,0x1364288d51364d7d,0x364d7d013542d7d0,85850925566066703,0xd3ea6425143d3642,0x642a9143d3642143,0x182e3642143d309,0x4b642200f0136429,0x642034b59642b901,0xca34b642013300f,0x513a642b2014b642,0x3a742b90192e6420,0x42b9013a642b9051,87142080631114551,0x364205131d3742b9,0x42b9018b6420131d,0xab9016429ab90517,0x59642b9051597429,0x42b90174d642b901,0x1f4d742b905131d7,0x642b90fa1642b905,0x29b9051642b901ba,86085487928875876,0x1642b901f4d642b9,0x6a2e20513642b905,0x198d3a620ad0513,66]
theorem s11_l_6_5 : LevelN true s11_T 6 s11_d_6_5 := levelStep_fast (nl := 668) (nx := s11_x_5) (decH s11_P_6 1471 [0x1606505603605020,0x1601092105f1f510,0xf606506f1f560360,0x1020202601ab27f1,0xf0611c20108f1f20,0x1621262f1f2169f1,0x1f20261512605020,0xe1f01204010206af,88387562479030334,0x301cf1f2bf1f1b1,0x992023158902df1f,0x921251ff1fef1f0,0x502313102f002f23,0x1f01339202523952,81351766626075119,0x302f2105fe1f202f,0xf1fdf1f089123020,0xf07c21251102f1bf,0x236602f7c251502,0x12802f021252702f,0x2f132537c530232,0x21602f2303212129,0x202301212121a02f,72341277471998723,72709879898440962,0x2f0252b02f020239,0x2f012123d02f2c0,0x2012f0191f4f02fe,0x202c202020322c10,0x20120202971f5021,0x30252010b71f431,0x2510302502050251,0x252112f420302f50,0x20112f25b02f212f,0x1f1f0312f257c010,0x2f0d02f21212502f,0x512f5106c5051441,0x602f045712f612f0,0x20e30fa10f202502,0xf1f12912f4812f20,0x2025bba12f014022,0x2102422b12402123,0x2d71f4309d0f0b0f,0xf02414045010454,0x254e71fb12f252bd,0xe11f402020240206,0x404c12f102025040,0x2f2360502010212,0x702f3f1f2302514c,0xe12fd12f2324d12f,0xfe02f23625103025,0x5103023253625412,0x4142f02f4202162,0x12f214f02f236232,0xf23f12f41e12f25f,0xf4012f201802f4f1,0xf212124361612022,0xfcd0f0101513022,0x26122f42404017f,0x242452dd0f623724,0x414322f3414222f,0x212623222f453134,0x43232041591f4340,0x51122f21422f412,0xf0515f1f51051015,0x512f150522f1612,0x622f6201712f0101,0x214023722f210101,0x2101010121020123,0xf124125021205120,0xb12f425051212822,0xf242320212120252,0x922f5822f430181,0x2132323222f23621,0x36212012128c0217,0xf612041641410104,0x4023625214023b22,0x2f922f2021322f21,0x2024201202041b2,0x2623210201010202,0x6036010342020101,0x7f1f12036f1f501,0xfcf1f01021312f05,0x201a160301016d30,0x21a01a19120201a,0x3d22f23020130202,0x38f1f51012321402,0x2010362132021210,0x62041404e22f2160,0x321422f214f22f23,72954319573483778,0x132f0209f1f108c1,72621648620095681,0x2043151230431512,0x2f20151230303030,90955050745213987,0xf64043030413332f,0x3151230304143432,0x32f030234232f204,0xad1f32150304324,0x31232f302532f302,0x32f310160101bd1f,0x32f0103010202013,0x1215451021025126,0x3252506212121212,0x2150102020214504,0x1242101023025124,0x2610101206732f04,72340172846608176,0xfd1f51210101501,0x91281f2149460601,97110250384192612,90143627018178593,0x2f42020c32f1eb79,0xf4120e1febe32fd3,0x159142f20042ff32,0x1e1fd32fa32f2610,0x32f1202640279101,0x2346242f122e1fe,0xb32f202626342f12,0x60442f6060620346,0xf016106106103621,0x201464912061542,0x832f210103130101,0x61732f6121213]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_6 : List (List Nat) := decS s11_W 216 [0xd0513a642aa513a6,0x3a6a2e20513a6423,0x42018b3a620ad051,0x1593a642051593a7,0xa3a64051ea3a6420,0xa6420fa13a64201e,0x94d0513a64201ba3,0x13a1b64290513a64,0x93a6420a913a6405,0x1b5429013a542010,0x74205138fd74013a,0x564d164201398d59,0x35974205177d6420,0xa7429a08b3642051,0x9a0fa13749a0513e,0xbd7b5d429a013742,0x9a013ba7429a0134,0x3ac7e9429a513742,0x4299a05137429a51,0x9a0137429a0a9137,0x97429a013ac7e942,0x24ed0136429a0130,0x5135974299a01364,0x97420374d5964790,89691111631699621,0xa597420fa1359742,0x94d051359742013b,0x59ac7e9425135974,0x7429051359742513,0xf359740513591b,0x742500f013642014,0x1309597420a91359,0x1e64229013597420,0x42051600f6420518,0xf3d136700f205136,0x1364205112d37205,0x64203d0516405e7d,0x20513fc742051f7d,0x13ba6b5d20fa1364,0xa16e925fa13620fa,0x64203d0154203d0f,0xd0fa137420fa1f7d,0xc6420fa13fc7422a,0x3642013ba642013f,0x20fa13096e920fa1,0xd05136b5d2905136,0xf6420513ed6470,0x4205900f36420518,0x5c5d3642051c5d37,0xe5136420fa136420,0xbd64d5d0513642b2,0x2051f2d372013ba4,0x513ba62513baac64,0x7420a00f13ba7290,0x1f2d364201f2d3ba,0xba64203c13ba7420,0x642010d136423c13,88852385592054714,0xbae0d6229013ba62,0x5d640513c2e62013,0x364013a5d540513a,0x205141d37e92a951,0x362d642051362d74,0x2d6e929051364201,0x37e9295135425136,0x2051ca374205180d,0xb205162905130964,0x290516420519c642,0x519c642b051542b,0x2d374d2e05136429,0x642e2e5136420512,0x40592d1364290513,0x203ad136420d5135,0xb00f136203ad1354,0x97420a913d137420,89248888373104944,0x97420a9148d37429,0x20a9136420148d30,0xe3600d201309600d,0xd20fa13600d20112,0x9eb64201ca3eb700,0xd642b01eb5290130,0x20c00f13642013fc,0x12d3742013d00f64,0x64201e00f5422901,0x93bd013642014ad3,0xf364201ea9c622,0x6420a9126d64201f,0x445d01354245d013,0xa9137420a91f7d6,0x7420a913fc7422ad,0x10f37420a9010f13,0x42a93c136420a911,85733603150991158,0x19c62013310f5229,0x420a992d137420a9,0x141d6420a9178d37,0xf6420f2e15420f2e,0xd303e7420141d410,0x54201303e6420141,0x13e70d015413e201,0x1e36470d01510f54,0xd013610f6470d01b,0x6420180d323e7470,0x180d30964201323e,0x10f62d5d01309620,0x2021d1ca37420137,0x9742010d21d1374,0x1d130972021dd913,0x45bd201ca3722902,0xb309742010d1ca37,0x2901ca3097201ca6,0xa374201ca3810f72,0xca333e74910f201c,0xa374201333e64201,0x201ca31b7422901c,0x30975bd290130964,85727330133183745,0x13729010d1309642,0xd1308d74218d010d,0x364201308d642010,0x10d131b6429010d1,74700957708568128,0x622901099c62b229,0x3090bd6201309a7d,0x9720122d3096201,0x178d309742092d13,0x5d36423c13096420,0x5d5420f5d354201f,0xd642b201fb64203e,0x2b20fa1642b20158,4583269031268]
theorem s11_l_6_6 : LevelN true s11_T 6 s11_d_6_6 := levelStep_fast (nl := 668) (nx := s11_x_5) (decH s11_P_6 1401 [0x3016124210343416,0x21213832f2303031,0x2149212121042f21,0x142028b742f1419c,0x2120409a842f9c12,0x3942f1230412109c,0x32323a42f1232434,0xc42f410b42f3232,0x42f2323842f12303,0x23163d42f021234b,0x2f3023e42f103040,0x102131f42f3404f4,0x1026151f50f49212,0x1214901242101206,0x52f2121242052f12,0x2f102023252f5211,0x752f652f552fac35,0x2321015952f852f,0xb52f023252f2a52f,0xac2c52f1b32f0321,81545484508804399,0xe52f822fb21fd52f,0x62f1dbf52fd52f31,0x52f262f10162fac0,0x462f32310362f148,0x62f1f52f23021020,0x32f1462f062f3245,0x2f762f2662f742fc,0x962f169862f24105,0x1a62f03752f5109c,0x2f41402151203102,0xf231231c62f203b6,0x2f10c62f5d62f842,0x5250510152f62fe6,0x1032512032025052,0x42101201021072f0,0x62f21142f2120103,0x962f10512104218,0x46a62f152f201069,0x242f231242102030,0x502272f172f5942f,0x3f9172f43372f043,0x2f32023252f272f2,0x346672f572f23247,0x2f2343772f123602,0x2f672f2310352157,0x515404101172f77,0x120872f52548f0f5,0x2f34340504023235,0x4352f38872f43097,0x53034125ac203023,0x201020103432552f,0x62325652f2121230,0xf20432652f53a72f,0x4304315123034b72,0x342312852f301423,0xf34b72fa72f372f2,0x5952f2101a42f342,0x2f23262323472f23,0xf2102152a52f46b4,0x5054051012020c72,0x32323c72f1234352,0xf4fb042043151232,0x32343e72f972fd72,0x82f0464f72f2432,0x62f140c42f401041,0x2d52f30182f140b,0x52f212db53010323,0x403515042403025e,0x3282f60922f6e1f3,0x3030282f3404062f,0xb52f236382f23232,0xf212123382f6c62f,0x31e42f0e72f35162,0x40f42f2065362f21,0x3203232072f1462f,0x323562f24210482f,0x2f4323034582f020,0x303682f030d62fc5,0x160782f316234231,0x36f72f51212882f5,0x2f442f1234013032,0x2d42f031721012e6,0x210201018c0f62f1,0xf10231402082f140,0x434a82f320c10982,0x20515103102a82f3,0x23bc102030431023,0x1322f21402360323,0x12043c82f1236232,0x282f041bc982f50c,0x201060603034a82f,0x1206021232102010,0x562120343230202,0x1201204023606065,0x5d82f02045d81f25,0x204023e82f02d81f,0x23201020872f2051,0x210202120234310,0x202040234340432,0x34c6031013606031,0x4303030245312435,0x9b1f204302343640,0x231243655c301323,0x6560504320340643,0x3232f82f1191a060,0xbc20212123210192,0x32bc0195092f2313,0xf51292f025192f02,0x2452040101202392,0x5592f21212492f0,0x2f1023232021692f,0x2f203792f0231009,0x231035792f4065f8,0x3130250515404101,0x32130892f323404,0x40232023023492f1,0xe1f30343992f4323,0x43043a92f4972f0a,0x5102892fb92f120,0x3102303692f10202,0x4323143016036010,0x2143eb1f2c92f343,0x2e92f02323d92f1,4174728139523]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_7 : List (List Nat) := decS s11_W 26 [0x201e5d642b20f5d5,0xb9c642b20e5d542b,0xc6420fa19c64201f,0xa10f13642016bd9,0x3fc7420b10f13642,0x4201c10f36422901,93119238022491446,0x364201d10f364229,0x1f10f364201e10f,0xe6420122d343e742,0x201020f364201343,0x53e364201120f364,0x74220d153e364201,0x1328d64203c1328d,0x8d6423c131e36420,0x423cfa136423c132]
theorem s11_l_6_7 : LevelN true s11_T 6 s11_d_6_7 := levelStep_fast (nl := 668) (nx := s11_x_5) (decH s11_P_6 167 [0x10a2f0101030cc30,0x92f2101a2fcc3cc0,0x3432a2f12304143c,0x6043a2f12e92f032,0x1014340435450231,0x2304302a2fd92f4,0x3a2f0a92f5343534,0x5045101045141212,0x210404014040510,0x1010101010101012,0x1f41416415051514,0x29b4a2f1414120b1,0x20435a2f12361420,35]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6 : List (List Nat) := (((((((s11_d_6_0 ++ s11_d_6_1) ++ s11_d_6_2) ++ s11_d_6_3) ++ s11_d_6_4) ++ s11_d_6_5) ++ s11_d_6_6) ++ s11_d_6_7)
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_6_0 s11_l_6_1) s11_l_6_2) s11_l_6_3) s11_l_6_4) s11_l_6_5) s11_l_6_6) s11_l_6_7)
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 1462 = s11_d_6.length := by decide +kernel
def s11_P_7 : List (List Nat) := [[5,7,8,9,4,1,6,0,3,2,61,542,583,805,1312,512],[535,538,580,789,1304,11,15,54,58,67,149,258,359,514,515,521],[522,533,534,553,554,575,577,589,590,790,791,792,793,801,1145,1302],[1324,1350,1387,87,199,513,520,677,678,745,752,852,877,931,941,1306],[1362,96,116,156,185,339,361,373,414,446,450,461,465,467,468,481],[527,532,537,569,574,578,579,662,698,734,735,739,800,802,803,804],[836,928,929,981,1011,1015,1016,1031,1057,1204,1206,1207,1226,1252,1294,1303],[1407]]
def s11_d_7_0 : List (List Nat) := decS s11_W 67 [0x5ad01364201342d6,0x37ed642013c0d642,0x7a642013d6d64201,0x42c2017a642030d1,0x137a8974201737a7,0xa1964201a37a6420,0xa64201637a742037,0x742037a4b6420637,87730751147414394,0xa097420a9137a742,0x2030d142d6420137,0x1a2d64269030d164,0x9942030d1642030d,0xd173742030d134d6,0x642030d163742030,0x20f0136420220f13,0xf642013420f6423,0x20620f1364201352,0xf13642013720f64,0x3742013f1e642082,0x2030d136420530d1,0x14d13642ced01364,87048399678039072,0xc1354201c1366ad2,0x396420142d396201,0x7994201396426901,86580593265046329,0x193964201a339642,0x3964201633974203,0x9742034b39642063,0x201339ea74205133,0x39097420a9133974,0x3642013bad642013,0x2013fed642920f01,0xb20f64201a20f364,0xd642010fd3642013,0x201c20f36420132b,0x2dda642c20142d64,0x742017342d742014,17718195245]
theorem s11_l_7_0 : LevelN true s11_T 7 s11_d_7_0 := levelStep_fast (nl := 1462) (nx := s11_x_6) (decH s11_P_7 804 [0x9a00f00900901501,0x901d00fc00f01c,0xf41010f4d9e00f1,0x9410f310f2210f11,0x710f1610f0510f40,0xa10f910f810f410,0xf120010f1092b10f,0x10620210f2102c10,0x10f10f1e10fd10f2,0x120f2020f1201010,0x10f41a00f010c961,0x6106161220f60615,0x10161320f010d960,0x6101610f0106420f,0x620f2520f1218101,0xf272710f0107720f,0x920f0621820f6d10,0x20f27a20f2161061,0x21d20f212c20f06b,72355901544997105,0x10f281810f41c00f,0xf120f130f030f1c,72674355670286962,0x12910f410201330f,0x10f42210f0202020,0x20210620e10f202a,0xf02020261020430f,0x20d20fa20f202b10,0xe905530f00901081,0x5020101730f01505,72428101858984719,72341006308282113,0x50102102830f0101,0x30f010119e901017,0x30f081901050101e,0x7140f580101040ff,0xa5050e30f15240f0,0x7f901440f075010,0x5101015010501501,0x640f540f0e30f310,0x9010501010101081,0xf0901840f740f011,0x101401194940f940,0x40f41b40f410a40f,0xf4f40fe40f0d40fc,0x20b40f120150f050,0x50f710350f09250f,0xf027550f20927014,0xf20d40f21ab21650,0x2ab550f09950f850,0xf2c50fb50fa50f1,0xcf10f1f50fe50fd5,0x5160f940f0950128,0x460f360f10260f09,0x760f660f560f18c0,0xfa60f960f10860f,0x6550f2525c60f0b6,0xff60fe60fd60f210,0xf0140101170f070,0xf270fa50f650f135,0x70f09c106260f370,0xc0c30f10670f1015,0xf0101010770f1018,0x8212560f10101b50,0x10970f660f870f21,0xfa70fab272a40f0,0xf09cd60f2760f1b7,0x70f21010670f1c70,0x60ff70fe70f2720d,0x80f212180f0080f8,0xf380f1960f21272,0xf41740f01b40f448,0xf450f250f281050,0xfa60f680f580f1e5,0x1020202970f12b60,0x2150f4102010780f,0x20202c60f0f50f20,0xf0850f202d40f020,0xf20219c070f02880,0x80f101a80f010980,0xf20950f2020202b,0x505d9e9020280fd7,0x508cc80f58c90101,0x5010a51501010101,0x50150502f95d80f1,0x10105151010a5101,0x7502101016101010,274792705]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_1 : List (List Nat) := decS s11_W 69 [0x20f13642051342d7,0xc642013e20f6420d,0x42013f20f6420134,0x90166d6420131fd6,0x6d742017366d7426,0x2051366d74201636,0x2690164269014c64,0x1737426901da642c,0x74269013f9742690,0x2016c364269016c3,0x7ad642690137ad74,0x74269011a3742013,0x6901637426901319,0x513742690134b742,0xea64269513642690,0x64219d0136426913,0x30f013642013030f,0xf136420134fd6421,0x4201330f36420230,0x48ad013542690136,0x23d01354223d0136,0x24d0136d3d201354,0x4ca2d6224d013542,0xd742c201a2d64201,0x163a2d7420173a2,0x34c7420513a2d742,0x42006d13642006d1,0x340d64201340d4c7,0xd364201398d64201,0x42013430f6420107,0x1734c742019fd36,0x34c7420134cf9742,0x420134c19742011a,0x134c4b74201634c7,0x34c64205134c7420,0x13642134cea64251,0x2013630f6420530f,0x830f642730f01364,0xd64201332d642013,0x2017390d74201338,72573019588980]
theorem s11_l_7_1 : LevelN true s11_T 7 s11_d_7_1 := levelStep_fast (nl := 1462) (nx := s11_x_6) (decH s11_P_7 908 [72576629427208449,72340172838076673,0x202101201505d901,0xf80f009020e80f20,0x1010101010101009,0xe80f072010101040,72347955318817025,0x90f0505058090f04,0x490f50390f290f51,0x890f790f690f1a50,0xf051a90f510990f,0xac1990f260f009b9,0x140e90f10610d90f,0x101f90f010100910,0x60f010101010a0f0,0x5105105360f0093,0x10460f1e91a0f015,0x190f50460f1530f0,0xf12a0f610196a90f,0xf605a0f64a0f3a0,0xa0f68a0f7a0f106a,0x91501ba0faa0f9,0x151051ca0f01c951,0xea0fda0f17191010,0x560f109150fa0f10,0xf51512a0f510ac5,0x1510b0f01091517a,0xf12b0f51011b0f5,0xf3b0f18a0f51566,0x96b0f515b0f54b,0x5a0f5305860f760f,0x19a0f0618b0f7b0f,75370925169549552,97215455196548945,0x9bb0fa60f501aa0f,0xe90fcb0f1ac50500,0x1013b0f510ba0f10,0x509db0fb60f50850,0xf5fb0f1eb0f490f,0x41ac60f50805014b,0x585b0f5152a0f40,0xa0f05050c0f01505,0xbc5051c0f0150515,72832685337280848,0x10103c0f10191091,0xf09501c90509010,0x109208105c0f104c,0xf0920bb10186c0f,0xbb109c0f108c0f6c,0xbc0fac0f730f0920,0x13c0f0201cc0f710,0x10ec0f09201dc0f0,0xf02010d0f010fc0f,0x6c0f201010101f80,0xf2d0f101d0f1ac0f,0xf08c0f4c0f10f90,0xd0f1010101ec0fbc,0xc0f2013c0f64d0f3,0x2021dc0f079c0f5,0xfcc0fbb281510101,0x1090f010101010d0,0xd0f090f15050d910,74257652390482165,0xf010101505050101,0xf9d0f18d0f609e00,0x10cd0f60bd0f6ad0,0xd0fed0f10dd0f650,0xf2e0f1e0f60e0ff,0x5054e0f011a5013e,0x5e0f104501518d0f,0xf5057e0f016e0f5,0x940508e0f50501bd,0x4dd0f605d0f1010,0x910109014040094,0xed0f1019e0f01041,0xf1418d0f4150410,0xae0f415415e0f5fd,0x41be0f5104109151,0xe0f5ce0f4150e0f1,0x6d0f10bd0f6ee0fd,0xf8e0f07501e0f60,0xf0f01051015009fe,0x15102e0f10101010,0x946e0f5841803e0f,0x5451041f0f14050,0xf53f0f142f0f585,0x151504f0f15050ce,0xf515015f0f051515,0x15012015104516f0,0xf8f0f2107f0f2052,0x7f0f0415415419f0,0x4105014130401541,282578966868737]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_2 : List (List Nat) := decS s11_W 66 [0x1390d742016390d7,0x74201390dea74205,0x90d097420a91390d,0x642901390d642013,0x42c2016401390d1b,0x173742c20134d699,0x35420144d3642c20,0xa5420135a642044d,0x3642c20163742035,0x420930f13642c051,0xf2013642013a30f6,0xd36420e1d1364b30,0x54216d013642019a,0x5420aa1364216d13,0x3600e2013542aa13,0xda67c2013547c201,0x7420173da7994201,0x163da74201389da,0x9da7420a913da742,0x6429013da6420130,88999926868020755,0x30f642d30f013642,0x42013f30f642013e,0x7332d74201040f36,0xd742016332d74201,0x51332d642051332,0xf136401332deb64,0x642013240f642014,0x13440f642340f013,0x8a642013540f6420,0x7420173a8d742013,0x513a8d7420163a8d,0x3f97994201737420,0x9942011a37994201,0x2016369942013197,0x202a3542012a3699,0x372d54201372d64,0xa913699420513742,39200]
theorem s11_l_7_2 : LevelN true s11_T 7 s11_d_7_2 := levelStep_fast (nl := 1462) (nx := s11_x_6) (decH s11_P_7 977 [0x328f0f575015151,0x3150545405132314,0x5352415013151524,0x2504039f0f20502,0xf5030535232bf0f1,0x1cf0f24042752cf0,0xff0fef0fdf0f2015,0x12012a20101f001f,0x1f0410101020301f,0xf701f1601f501f40,0x1f10401f1010801,74874478521348361,0x810c01f10b01f201,0x1f17d01f100a120,0xf0f290f020ff01fe,0x11f10011f10801fd,0x311f0020f211f101,0xf611f511f411f01,0x8301fef0f21d0f39,0x310ff0f20250711f,0x1f911f811f901f1,81330265238016506,0x1b11f490f009a11f,0x1f8711f111f0c11f,0x8080101401f1a0d1,0xa08010808e11f010,0x90f1091201901f22,81611251142038006,0xf1421f321f2221f1,0x2721f10621f10521,0x1a21f01921f0821f,0x21f10b21f0908080,0x790f790f0920810c,0x1fd21f1521f4890f,0x1f1031f01f21f4e2,0xf331f0231f481013,0x8631f02531f08431,0xf1831f890f09731f,0xf2b31f812a31f931,0x10e31f098d31fc31,0x41ff31f2092787,0x1f21141f21621f21,0x1f09341f2241f023,0x2641f541f1441ff3,0xff11f841f2741f81,0x1fa41f210941ff31,0x1fe41fd41fc41fb4,0x521f6151f051f1f4,0x1f01f21f41921f01,0x5251f441f041f1e3,0x1f0cc10941f990f1,0x1651f0551f10145,95735581289414913,72340199965786373,99676678962827761,0xf57a31f131f2c21f,0x51f0cca41f252141,0xf221f21b51f2101a,0x531f02231f020721,0xccd41f2025241f2,0x321f202c51f02021,0x341f5631f020821f,0xb51f20202d51f102,0x1f731f421fe51f20,0x10551ff51f2527d3,0x61f20061f21e51f2,0x20920121261f2011,72622751917019649,0x404010410101012,0x310201730212101,72480914621399297,0xf13361f009bb161f,0x5015010101010461,0x5661f01501561f01,0x3a2020210120150,0x1010101010101012,0x101031023a501010,0xf062603012085050,0xf60dc6861f161941,0xfc61f60b61f60a61,0x1f61f04e61f0d61,0x101171f01016071f,0x1371f010101271f0,0x210621251471f010,0xf1771f612671f6ec,0x1a71f971f242871,0x1c71f2101b71f012,0xf1e71f212d71f512,0x1f181f242081ff71,0x81f1481f01381f28,0xd60f2830f126095,0xdc673aa41fff0f2,0x881f1ec6781f681f,0x1fa81f717106981f,0x1d81f71c81f701b8,0xf020e60f1f9e81f0,0x1f20f60fe60f2930,0xf81f0a61f6b41f00,0x1f191f1671f6091f,0x1f371f10c61f6729,0x201391f7e71f1277,0x101f20f60f2491f0,0x91f691f0591fc41f,81110500192624423,0x710d61f1717a91f1,0x1f71b91f0171a81f,0x62020250c91f20a8,0x391fb81ff71f2161,0xcd91f0c91f21991f,0x1a1f0a1ff91f23f,0xf083a1f2a1f20202,0x1f2871fdcd41f070,1032200]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_3 : List (List Nat) := decS s11_W 73 [89164079515627830,0xd013699229013642,0x15d5450d01354250,0x36420740f1364013,0x240e01364201840f,0xe013642050e1364,0x4d742017334d7426,0x20940f1364205133,0xe013642013a40f64,0xf642013b40f64280,0x201738a742013c40,0xa38a7420138af974,0x7420138a19742011,0x201638a64201638a,0x138a4b720138adb6,0x38a64205138a7420,0xa620138aac620a91,88011565238387000,0xa173742017390e72,0xa1764206a1364206,0x730b74206a154206,0x10b5420170b64201,0x897420173bad7420,0x9642073896420173,0x6420173f97420138,0x742013f9642173f9,0x42018b36420178b3,0x73b0e74cad201737,0x5b64201735b74201,0x36420176b3742013,0x57d420173742016b,0x173cb7420173d0e7,0x173742013cb6420,0x3642d0d173642d0d,0x42011a73742d0d07,0x173ec74c9201737,0x1673742017319742,0xdb784d4201737420,0x74201734b7420173,0x94d2017374205173,0x173ea7420173eb74,1056]
theorem s11_l_7_3 : LevelN true s11_T 7 s11_d_7_3 := levelStep_fast (nl := 1462) (nx := s11_x_6) (decH s11_P_7 1347 [0x1f91f042401a61f0,0xf075a1f024a1f010,0x181f2971fe41f170,0x1f209256a1fc81f0,0xa1ffc281fec210e6,0x404f41f2a286a1f2,0xf381f2a71f12671f,0xf2020203a1f20f91,0x471f0f61ff41f7a1,0x2aa1f79a1f28a1f,0x71d81f71071f0182,0x1f109171710ba1f1,0x900907171710ca,0xfa1fea1f01da1f01,75187907967196929,0x1f200b1f10911b1f,0x10ca1f603b1f602b,0xf45b1f4b1f101610,0x1f581b1fea1f00b1,0x1f2120101201012b,0x67b1f2020209206b,0x209b1f218b1f0210,0x202020908ab1f20,0x2bb1f02104502512,0x2cb1f0410610240,0xb1f1000ddb1f3131,72340173375676175,0x2151010101011c1f,0x53110d2103232321,0x4c1f3033c1f01252,0x25c1f53131232321,0x7203030725020201,0x9b1f02120109ab23,0x207c1f16c1f021bc,0xc1f8c1f000d32021,0x310fb1fac1f10d39,0x2025020bc1f23a01,0x202150120213a30,0xcc1f132503020202,0x90ec1f20220d3232,0xfc1f20d032300d00,0x10d2100c1f285202,0xd1fec1f20d5c1f,0x6510f4030d12052,0x2d1f40464612d1f4,0xf04270f0650d40d0,0x10606d1f5d1f1251,0x95370f220f014010,0x50d30d40d050501c,0x59d1f8d1f7d1f409,0xd1f60bd1fad1f454,0xf7d1f4dd1f270f0c,0x404fd1f040646ed1,0x60d370f1a0f0e1f0,0xe1f3e1f52e1f8d1f,0x101506e1f505e1f4,0xe1f8e1f17e1f0140,0x90f1ae1f650d40d9,0xf0be1f10cb1f614b,0x960d50d40d101ce1,0xee1fde1f614b90fe,0x1f411f1f0f1ffe1f,0x24264f1f3f1f412f,0x10f1f66f1f15f1f6,0x130d091647f1f646,0x1f9f1f128f1f1f1f,0x160d0cf1f2bf1faf,0x104ae1f6041dd0f6,0x60ef1f40df1f1010,0x9410ff1f16101f1f,0x690f1f0819046cb6,72340556315367684,0x4602f502f1402f01,0x6941702f04018d1f,0x16697d1f18191db6,0x2f4010107a6a1719,0x9d1f5d1fc02f41b0,0x4641d02f612f1f41,5331963108778031,0x309312f1212f112f,0x318a80d63614ac10,0x1812f6030799a70d,0x4154136468990d16,0x1b12f29a41e02f41,0x6d12fc12f1041414,0x122f6022f4f12f29,0x6322f4161541222f,0x1f4422f046101014,0xff1f3f1f41ad1f6d,0x46413522f322f70d,0x1031030722f1622f,0x2970dba403aa822f,0xf1c22f30303b22f,0xfff1f143861f14d9,0x2f4f22f13e22fd22,0xf332f3232f132f03,0x632f41532f401432,0x1f4f1fbe1fbd1f60,0xd832f646732f40db,0x32fb32fa32f014a0,0xc039c06009d32f1c,0x3179cab0d400ddcc,0xd404daa0d042f31,0x260399d0d04636c,0xa60832f6522f2606,0x642f542f0104060d,0xa42f942f4842f396,0x4c42f6040240b42f,0xcd1f606140160601,0xb12f702f5f1fce1f,0x6013460c42fa0d63,0x2f3fa6013ea61301,0x39a0df42f6131b2,0x702f06451f03570f,0x3252f6152f3052f6,0x2f3552f452f352f0,0x2f852f1010752f65,0x10dd1f1010101095,0x16f1f016b52fa52f,0xe1f4104d52fc52f0,0x6d22f41604129412,0x16cb15ed1f146141,0xf2c0df52fe52f90d,0x2f1014062fcb1052,0x2961aa610262f16,0x156161022f41362f,0x462f1616e22f1616,0x762f041662f4562f,0x413e1f4962f862f1,0xf601414132318941,0x1a62f608f1f614e1,0x739fb1f670fb62f6,0x62f0152f67631310,0xd62f60141732f46c,0x601060e62f616101,0x1942ff62f03960ea,0x610260172f40072f,73748999236952817,0x61615e1f6061401,0x409f1f416e1f4016,0x40e90f372f41272f,0x41430032f4841829,0x62f41d02f46472f,0x10772f672f4572f0,0x41ba410410872f40,0x72f04f12f972f129,0x410154c72fb72f1a,0x1014141352f0132f,0x4040af1f404610]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_4 : List (List Nat) := decS s11_W 75 [0x4201737420a91737,0x73097420173ac7e9,0x7374229017374201,0x20173e0d756d4201,0x3d40f64201731b74,0x9642d0d138964201,0xd0d0163742d0d03f,87330707395917634,0x642013e40f64261e,0x13050f642f40f013,0x364229d0d0137420,0x36420173642018ed,0x4201363e642d0d01,0x13896454d2013897,0x897454d0135454d0,0x4790138964279013,0x6479013542790136,0x2dad01364201346d,0xf989642013f98974,0x8974203f98964213,0xc9201389742011a3,0x198974201389ec74,0x9742016389742013,0x20513897420134b8,0x138974201389eb74,0x642013891b742290,87623810187088115,0x373e6420ead13642,0x633d42013f974201,0x3d2013533d2013f9,0x13f96420d913f973,0x9135420d913620d9,0x9db7420163f9720d,0x7420513f9742013f,0xa913f9742013f9ea,0xac7e942013f97420,0x2013f909742013f9,0x9e0d74229013f974,0x420250f13642013f,0xf013642011a8b37,0x642011a363e74235,79430464854638509,0x11afb37420131964,0x450f74201fb36420,69210531]
theorem s11_l_7_4 : LevelN true s11_T 7 s11_d_7_4 := levelStep_fast (nl := 1462) (nx := s11_x_6) (decH s11_P_7 1207 [0x4041403940bf1f40,0x6026040104452f0,0xd72f60d0d6232f26,0xf01e72f040672f60,0x2f082f3960fa4f72,0x4552f6040240484,0x1f041061282f182f,0xb9904323dbcf1f7f,0xf4042415404d62fd,0x61f551f482f41382,0x22f424279400c1fe,0x41652f342332f42b,0xf61610101162f461,72340196493231490,0x2404882f60782f4,0x2f982f104752f604,0xf41c82f01b82f6a8,0x2f10150e1f141d82,0x772f101303432f62,0x1010801015015010,0x101f82fe82f01018,0xf092f10101701010,0x1010181081010192,0x9492f392f10292f,0x1010701592f07101,0x10101010101292f0,0x102392f120292f30,94663680127463440,72339700594939405,0x1da60399a412941,0x4aaa010101040461,0x104a10e0d101015a,72340558845964784,0x20810792f10df1f2,0x92f892f0e0d10140,0xb92fa92f61616019,0x2fc92f08e0def1f0,72351794911704793,0x90a2f1f92fe92f,0x94040751f10af0f1,0x3a2f2a2f8a1a2f12,0xfb4108303eb4a2f,0xa2f308a2f307a2f4,0x420fba2f10aa2f9,0xea2fda2fca2f770f,0x1b2f0b2fef1ffa2f,0x2f3b2feb2b2f3a2f,0x6b2f5b2f7a2ffb4b,0xf8b2f08ea0097b2f,0xb2f613903f0d69b2,0x2f1018a2f0cb2f3b,72444670165128341,0xb2f101016901db2f,0x2f010d92f69b52fe,0x610c2f0169d52ffb,0x6162a2f36129610,0xa2fa92fcb1c2f161,0xb2f2f0d662f2c2f3,0x4c2f3c2f1c2fcb1b,0x107c2f6c2f105c2f,0x9c2f8c2f101018a6,0xc2f6164a2f161616,0x23ebb92f14f52f1a,0x101cc2f0bc2f1013,0x2ffc2f14ec2fdc2f,0x30792f103960700d,0x1d2f6cb2f0703b2f,0xf063d2f162d2f060,0xf3010e62f61063c2,0xfb308014010104b2,72446158973489904,0x2f010101fc2f4c2f,0xa2f1016d2f010119,0x208a2f302040107,0x18d2f7d2f0aa2f3,0x10100d2f6c2f1616,0x1ad2f0101019d2f0,0x15101010ba2f3010,0x17ba109bd2f10150,0x11d301d4dd2fcd2f,0x41e2f100e2f10291,0x10107a6afa132e2f,0x2f0101016a0121d0,0x10107a21d402f14e,0xe2f710402f205e2f,0x121d0502f1017016,0x18e2f7e2f4140410,0x2f40c2f602f1721d,0x171f0101018e2f7e,0xc31502f0171c1f31,0xbe2f03931ae2f010,0x131ce2f310e2f3ca,0x31cfe2fee2fde2f0,0xf3f2f12f2f311f2f,0xe2f0c9e0f0a0f4f2,0xe2f5f2fdb2f602fa,0xf8f2f7f2f6f2f1ce,0x10c317160af2f9f2,72409716112736047,0xf82f10ef2fdf2f1,0x2f01010ff2f10101,0x2f182941810101ae,0xf419f2f316e2f01e,0x3f04101103f41003,0x41872f41303f420,0x94014041af2f0104,0x3f040404de2f0403,0x7e2f02e2f201d640,0x2f06282f503fee2f,0x403f0303f1603fdf,75615617984511748,0xf04040903f803f41,0x1d72fa03f0404fe2,0x2f0323db0410b03f,0x121414ef2fdb1c8e,0xf2f3121211d0e2f4,0xf40414141c03f411,0x12f2f01041410d03,0x1e03f31501815014,0x1416d22f4f03f603,0x13f2961010101689,0x17291614132a2f40,0x13f313f4213f113f,0x90a1363a9891814,0x3232b1b0b17ba101,0x6b13f421a13f313b,0x13fc13f514131a94,0x5151212509e13f1d,0xf13f403079410dec,0x6a941d161414b31d,0xf49613161d351d24,71749345429027]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_5 : List (List Nat) := decS s11_W 68 [79435600548417782,0x3db7420161a374c9,0x7420511a3742011a,0xa911a3742011a3ea,0xac7e942011a37420,0x2011a309742011a3,0x3e0d74229011a374,0x42013650f642011a,0xc9051364c9201637,0x3750f642002d1364,0x974c920a91374201,0xc92901364c920130,0x850f36436d201364,87329815282467329,0x3642051d13642e0e,0x401319ec6455d201,0xa913ec7420163ec7,0x1964201309ec7420,0xc542018c3642018c,0xb54201ab19642018,0x4282d0131974201a,0x13b31974282d0136,0x358d642013b36420,0x6a0d420131974201,0xd20135a0d201319,0x813196420813197a,0x7208135420813620,86023278308713241,0x1319642051319742,0x9ea7401319eb6405,0x420a913197420131,0x319ac7e942013197,0x9742013190974201,0x2901319642290131,0x91b64201319e0d74,0x74201631bd740131,0x4200a1364200a163,0x74200a154200a166,0x420164a64201634a]
theorem s11_l_7_5 : LevelN true s11_T 7 s11_d_7_5 := levelStep_fast (nl := 1462) (nx := s11_x_6) (decH s11_P_7 1455 [0x90d132349823f101,0x2a23f1c2f41d923f,0x214931c23f31b23f,0x3f314d23f6173103,0x14e23f49612361b1,0x1f23f612106723f2,0x14141012931033f3,0x313431f03f3132b,0x10413013f1312931,0x2871f31520203483,0x23f4613413030793,0x1d626313f062343a,0x324362162133f625,0x24333f62121233f2,0x33f3031303153424,0xd3413f0320203614,0xf234f23fb23f3061,0x412123b124941533,0x10414623f6149612,0xd633fc0d25015014,0xf833f41d16733ff0,0x33fa33f123c2f933,0xd33f51721c33f20b,0x33f20851515e33f1,0x62f143f043f190df,0xf812a33f82b4c2f0,0xf543f271d343f243,0x3f843f2743f08643,0x3f1b43fa43f51894,0xc2f11945151509c4,0x812b33f5c2f14105,0x48f43fe43f2d43f4,0x8190108153f053f2,0x253f1c0d20801080,0x2371d353f232a23f,0x24743f22c020d43f,0x53f2553f1f0d2c20,0x53f853f2020753f6,0x43f2c33f3b23f2c9,0x53fa53f22c0053f8,0x41d26c2f1162f20b,0x53fa53f153f71d3b,0x2737c2f1262f209c,0x3f20d43f943f2121,0x49102912120120b5,0x801aa362f032310,0x3f12945151515108,0x2f8c2f1022f48ad5,0xf4812f53fe53f89c,0xf248263f163f2063,0x2149463f21616363,0xf1663f20063f563f,0x2763f463fe53f923,0x72f53f049617863f,0x1a63f963f62563f5,0x232c63f626b63f16,0xf21616240063f420,0xf63fe63f3c3c763,0x6663f202363f0232,0x13cc63f863f3c261,0xf1173f5073f10109,0x3f353473f373f273,0x101508150520f157,0x10462f50211f520f,0x3f873f773f10673f,0x2b73fa73f0a15097,0x73fe73fd73f1c73f,0x1562f091083f323f,0x3f283f12183fbc2f,0xf683f583f2483f38,0xf10ba4a73f101783,0x31eba83f4983f883,0xab83f01190101432,0x4b73f073f1015a4,0xfe83fd83fc83f141,0x93f413231894f83,0x140b0f10410193f1,0xcc2f11943c1fb71f,0x93f293f9a4129410,0x2f14593f493f0403,0xf893f4793f693fcc,0x1c93fb93fa93f993,0xf10109e93fd93f14,0x12032381d1b0bf93,0x31310b91d31c83f0,0x73f14c312a3f3232,0x1b91dd83f10c73f1,0x2f2015a3f3234a3f,0x73f17016a3f71076,0x3e83f883f12d73f2,0x131a9347a3f3191d,0xf373f19a3f38a3f4,0xf83f983f1791de73,0x2ca3f1ba3f4aa3f3,0xc71f215151515121,0x2f1862f2174c1f31,0x93f31ea3f215c3dc,0x1b3f0b3f030fa3f2,0x3f12b3f314b31493,0x6b3f5b3f24b3f33b,0x19b3f318b3f7b3f3,0xbb3fab3f870f620f,0x2fea3f5cbe0f2b0f,0x3fdb3fcb3fec2f96,0x3f1c3f0c3ffb3feb,0x3f5c3f4c3f3c3f2c,0x373693f012183f67,0x47c3f3216c3f315c,0x3f12138c3f131a93,82407385510912915,0xf121ea3f2101793f,0x83f773f1bc3f2ac3,0x893fb83f29414a32,0x1cc3f312c3f6a3f3,0xf0473f13138dc3f3,0xfbeb38f73f101873,0x3f4010a83f89405a,0x3fca3f4a3f381d09,0xf970f720f13c3f2b,0x3b0f40d3ffc3fec3,0x3f71f1ce0f414b0f,0xf3d3f2d3f1d3f189,0x3ac3f13fc2f144d3,0x48d3f7d3f6d3fa1d,0xbd3fad3f2b139d3f,0x244c3f3b3f10973f,0xdd3f13109a31cd3f,0x993f40383f102b3,0x3483f2303415c3f3,0x4b3f30293f403031,0x3f4ed3f1081f3152,0xf001d253431a1d76,0x1215b3f8a3f26a93,0xf8c3f260e3ffd3f2,0x3248d3f27d3f11e3,0x4e3f4213e3f2e3f2,0x26e3f5145e3f1212,0x29d3f4246b3f2404,0x3f13151307e3f303,0x83f2309e3f31328e,0x327b3f303b93f035,0x3f34cd3fbc3f863f,0x8b3f3249321425ae,0x3f121342121be3f2,0xf11d4683f2083f57,0x322a3fa93274cc93,0xfce3f51512129a3f,0xd2f145c1f281fde3,0x4a1d323ee3f2a930,0x31ae3f32e3f2fe3f,0x4253b40f3f13124b,0xf3f1f3f1419b3f30,0x32317d93f783f3b2,0xd10f24f3f010b1d1,0x3616f3f0325f3f3,0x20f6d1dc1d05f3f3,0xf481f5e70fa70f0b,0x50102070615016c1,0xf70fb70f820f5017,0x1dc1d50502070750,0xaf3f09f3f309d1db,0xfdf3f35cf3f3bf3f,0x70f0004f6ff3fef3,0xf0353bf2f06e70fa,0x4f481f50ef3f3104,0x4f5404f304f05320,0xf491fe81f604f50,0xfcf2f0a62ff70fb7,0xff3fe1d6c3f5c23,0x904f0120150804f5,0xa04f3d1dc1dab272,0x81f2fe0f6b0f1212,0x1c04f0b04f7c1f5,0x9e1dd1dc1dd04f21,0x81f2f04fe04f121f,0x4f214f114f3014f5,0x4f614f514f414f31,0x31216161814f3171,86027229528912433]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_6 : List (List Nat) := decS s11_W 69 [0x201632bd742014a5,0xb01637420166b374,0x346d7429b0136429,0x9642016349742016,0x742016fb37420134,0x16368d7495d20163,0x37b64201637b7420,0x4b64201634b74201,0x636420134b620163,0x374205163784d201,0x20163eb7494d2016,0xa91637420163ea74,0x63097e9201636420,0x1637201630964201,0xb756d20163642290,0x6201631b64201631,0x420513742013950f,0x9d6420a50f13684d,0x64252e013642013e,0x42016364201b50f3,0xc0e1364204d0136,0x5c0136401e013542,0x134bdb645c013542,0x9db6420513db720,0xf3620131bdb62013,0x88d0134b74201c50,0xd34b74288d013642,0x6420143d36420143,0x205134b7420182e3,0x134b7420134bea74,0x7420134b097420a9,0x51392e742290134b,87330605201847328,0x901542b9051642b9,0x13a64205133a742b,0x398d742013a54205,0x37420518b3742051,0x7429a0136429a051,1107628889]
theorem s11_l_7_6 : LevelN true s11_T 7 s11_d_7_6 := levelStep_fast (nl := 1462) (nx := s11_x_6) (decH s11_P_7 1480 [0x12b1d1d2f1b62f09,0x14f2d14fc14fb14f,0xa04f601302e1d0e,0x24f31f14f30363,0x80f114fb04f9f3f6,0x24f06152ff1d3030,0x4f214f0363b0d432,0x24fcaf1d224f0331,0x24f624f524f424f3,0x3824f03724f01067,0x7c62f924f010701,0xc3f963f633fd23f1,0xc24f01b24fa24f07,0x24f30e24f396d24f,0x414f60cb2f034ff,0x3610101363134f03,0x3f0c3334f7234f31,0xfc04fbf3faf3f06f,0xf180fc20f614f514,0xf030b0d438c1f681,0x634f534f434f4134,0xf3634f0834f6734f,0xfb34fa34f934f234,0x4f1401d34f014c34,0x141f34f39b0d47e3,0xfbe2f144f01044f4,0x4c70f920f7a6a6f2,0x2f49c1f781fa51f0,0xa63f733f42d2f073,0x44f244f4734f0f1d,0x4f544f144f0444f3,0x1844f301744f0464,0x14f61cf3f35944f3,0x4f613a44f0323627,0x3253631db44f3432,0x4b31b44f434f424f,0xc44f173132013131,0xf44f0e44f496d44f,0xf32563f154f054f5,0x36254f31534f524,0x355c373354f03612,0x3881f2814f31df3f,0x6254f31d34624f32,0x51654f554f454f31,0x4030f34f47754f12,0x1c3f3214931d854f,0xf981f51512121b0b,0x63fb13f3d2f14ac1,0x4f2a54f4954f323b,0x4f131d54fc54f3b5,0x301ff3f316010e5,0xf54f17136371734f,0x1634f724f37ef3f,0x60104f171017fa1,0x64f164f064f1834f,0x302b14f31804f302,0xb81f05464f31364f,0x34f664f564f79303,0xf383244f43a24f0f,0xf864f36764f31954,0xf30964f373131a33,0x31020c64fb64fa64,76390762467386609,0x4f6174f074f17201,0x14042374f5723127,0x474f2010a54f454f,0x61674f30574f301,0xf430c14f3774f073,0x303874f010303344,0x4f4301303930d14f,0xf02305b303010344,0xf7202026914f2304,0x144f234f0d0d6a74,0x4f7b54f554f251d6,0x178c3f26df2f06b7,0x5b874f02b64fa64f,0x139306a30c74f717,0x14f303e24f60d74f,0x4f037303644f030e,0xf99317a0c1c3bce7,0x4f184f101084ff74,0x4f404f031013728,0x70fd20fa20fa14fd,0xf0993b51f03280fd,0x3544fa34f934f824,0xef2f0d62fc54f61d,0x25474f0c63fc33f3,0x12493403484f384f,0x3232323212d54f32,0xf1b34f030504f131,0xf149310b3684f584,0x84f5884f0e44f784,0x4f31744f032a84f9,0xf1b5c173231321e5,0x24f32604fc84fb84,0x50c64f654f1c34f9,0x4fd84f1301010151,0x1908094f10f84fe8,79095575891345665,0xd84f1264f01194f,0xe1d02020120094f2,0xa720212009b1d1f9,0xb31493caf1d03933,0xf015b70131710614,0x9c3f2e23f1eaf62,0x24942f013901294f,0xf201070701394f04,0x209494f278710072,0x4f4c2723f1249404,0xf2694f70594f2039,0x7994f894f2020794,0x94fff2f0172fbc1f,0xc94f702b94f74c2a,72463800853428559,0x394f4e94fd94f03,0xac3f216162594f58,0x202010a4ff94f021,0x1c94f694f5b01a4f,0x2120bc3f2f23f020,0x1a4f12a4f01794f,0xf54f01fa61015071,0xf01190103a4f1036,0x86a4f5a4f4a4ff54,72340400825045008,0xf417a4f410119601,0x4f46101da60398a4,0x4ca4f0ba4faa4f9a,0xf3231049107a4f10,0x7a4f31ea4f31da4,0x3881d19a4f414a4f,0x13210b4f31fa4f31,0xa4f4103101b4f303,0xf43039301303013a,0xda3073030303ba4,0xa4f03032b4f60101,0x4932140130305b3c,0x231213b4f2da4f32,0x15b4f320502d1323,0xb4f3580f0030f343,0x4f05050522d12d05,0x3f510ab4f9b4f18b,0xf130f085010501ec,0xb4f4501bb4f05680,0xc4ffb4feb4fdb4fc,0x3c4f02c4f401c4f0,0x2d530fc3f3d33f53,0x4c4f300922d02d1,0x305035050505c4f3,0x3f0272f7c4f6c4f,0x3f5033f9c4f8c4f0,0x532d0fa4f364fcc,0xc4fbc4fbb2081515,0xf1dc4f422d12d1c,0xa11f22f0f4db0fbb,0x22d12d120201361f,0x4f4db0fbb0f1a32d,0xf0d4ffc4fa11f2ec,0xd4f3d4f12d4f31d4,0x30d3fe33f4d2f144,0x27d4f6d4f5d4f312,0x25d4f39d4f18d4f3,0x1372f09bd4fad4f3,0xd4f02d12464f5d2f,0x4fed4fdd4f2cd4f6,0x6e0f50e4f132d0fd,0x35451e4f130dc4f3,0x8b4f3e4f312e4f30,0x1feb0f2d4f41cb4f,0xe4f31032f3142db1,0x4f1343f33f80d465,0x3f1415e4f3eb4fdb,0xe4f6e4f8a42d131d,93138504254022903,0x18ce4fbe4f6e4f1,0x8764f472fde4f103,0xf0f4ffe4fee4f101,0x3103f4f102f4f1f4,0xfb34f4f8043f401,0x4f0c4ffb4f9b4f13,0xffb0f1e4f4d4f3d,0x180d36461fc11f3f,0xd3f2d3f043f5f4f4,0x68f4f7f4f6f4f134,0xf4f6f4f1af4f9f4f,0xef4fdf4fcf4fb]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_7 : List (List Nat) := decS s11_W 67 [0x51374d742013596,0x13ea6420513ea742,0xfa13742013ea6405,0x5137420fa1364205,0x4205134bd7b5d420,0x2013ba6420513ba7,0xa95137494d051364,0x5136e94205137420,0xac6420513ac7e942,0x3742051309742513,0x7429051364229051,0x5131b6420513e0d,0x50f3642013d50f64,0x3642013c2e64201e,73763169831547393,0x48d3642013d13642,0x2013542051364201,87046192920486174,0xeb74013eaeb600d2,0x201309eb7420a913,0x19ed36429013eb64,0x36420e7d13ea7420,77357147542841297,0x36bd6420112d3642,0xea6423bd01364201,0x74213eaac6e94213,0xf8d01364229013ea,87329855937132354,0x74201365d642160f,0x9fa137420a91373e,0x420a913260f7420a,0x91309642013360f6,0xa91364201309620a,0xb742290a9137e920,0x201322e6420a9131,0x3460f6420141d364,0x136e922901364201,0xd5470d01354270d0,4199346]
theorem s11_l_7_7 : LevelN true s11_T 7 s11_d_7_7 := levelStep_fast (nl := 1462) (nx := s11_x_6) (decH s11_P_7 1204 [0x12980d61060ff4f1,0x2f143f1068d53f06,0x664f65a4a2b2f1a,0x1f0fcb0f1005f606,0x103f161d02fcc1f6,0xdc3f3d3f143ff03f,0xf4f142d0b4f864f6,0xf1305f205f6105f7,0x2f893f294505f405,0xc4f31705f605f31e,0x5f1034315f4f311,0x837f4f1306d4f308,0x45d4f08905f08014,0x8aa010806f4f6e4f,0x5f31a05f30101010,0x57d4f324c4f30b0,0xf7e4f3c05f13d91f,0xd05f34302343f8f4,0xf020202f05f3452d,0x2009215f2115f015,0x15f1315f79320dfc,0xd371d240413515f4,0x2d246b52d30230a1,0x303238e4f620b936,0x2026b30d05f3030,0x5fb15f086c915f32,0xf15fe15f4d15f1c1,0xe4f620225f125f59,0x310324325f304239,0x4f303830832425f1,0xfae4f3058d4f325c,0x52d32f94f543f9f4,0x625f525f3430325f,0xf131725f664f3201,0x25fa25f02925f825,0x2025952d7b3208b,0x643f23203f0572f2,0x230a4f0964f6d3f3,0xff25f3e25f2d25f0,0xf0af4f149d4f0035,0x4f30335f235f8135,0x3f30105fee4f30cd,0x832d25f30205974,0xf01dfe4f62435f04,0x64f7d3f2303f0672,0x35f62d24021535fa,0x35f202435f0735f6,0x2bf4fbe4f32586c8,0x5ff05f20b64f8d3f,0x80b35f128a35f93,0x40f4f62225f58594,0x82020e25f2404240,0x9d3f2cf4fce4f325,0x302c35f10525f20,0x5f1f4f30dd4f303,0x5f3030b9320843f2,0x5f13f35fe35f25d3,0x25f3202594232330,0x4f0202028324242f,0x5050ed4fad4f26c,0x1f0245f2145f045f,0xf3f4fde4f4ec1f2a,0x1d3345f24011ddf4,0x30915f3076c32308,0xa35f2835f020625f,0x7b30445f108d35f3,0x208b125f545f5940,0x324035f30421613,0x18b8845f080745f8,0x50fd4fbd4f17c4f0,0xf310772fef4f1350,72673531444268132,75827755011350549,0x45f945f171910101,0x1d64f2020135f10a,0xba972f1212015150,0x45f2c45f10b45f10,0x274f1810291e45fd,0x55f2f45f18f12f10,0x500902d11a32d010,0x1048a42d12930850,0x86b3059301032b8,0x8710a72f20188b32,0x74fad3f210b72f27,0x155f05921374f212,0x6d2f1c72f51517c2,0x455f812355fbd3f8,0x2010808335f087c2,0x5f205940f45fc45f,0x35f0204014210415,0x107c20055fd45f27,0x474fcd3f2020555f,0x5f278be45f655f20,0xf655f5021240475,73470473012203571,72343505815538337,0x5f10955f1019101,0x313805f01010109,0x196010101010103,0x674f69a822f12961,0xdd3f013f10a55f60,0x55f01b55f01805f6,0x3237bd55f01009c,0x9080774f3231674f,0x874f2802e55f015,0x8b59320b55f10202,0x42123f55f2e55f02,0x1065f05880f03242,0x44f4130165f30505,0x3901019904452f04,0xf253f6365f265f08,0xde2f0ba4f3940ed3,0xf565f30465f30303,0x2d25f32353f30665,0x59865f765f4b9030,0x1042103155f0965f,0x49907032359a65f0,0x37b02ea01b903c2c,0x24403fd0d9b05b32,0x5f2435fc65f62d04,0xb0202594232303d6,0x30f65fe65f232029,0x2321032965f03059,0x20a74f202020250,0x9275f2175f075f,0xf61603f019620202,0xf067475f375f2133,0x2535f71e3f26603,0x2717101717191012,0x5f62d2e3f251d404,0x9575f289ba35f83,0xf233f212133f4042,0xf2020206c20283e3,0x703f0e72f775f675,0x82026c7975f2875f,0xc74f71f72f01]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_8 : List (List Nat) := decS s11_W 49 [0x21e1364201560f36,0x9136420180d36420,0xac642d5d0136420a,0x7420193d36201309,0x21d13642021d1309,0xa364201ca3097420,0x45bd20130974201c,0xd13642010d13097,0x9642290130974201,85742173238657328,0x2013642013091b72,0x201542b22901642b,0x19c54229019c642b,0x136422901fb37420,0x742013a7d64d2e20,0xfa137422901358d,0xd64660f201364229,0x290136bd7420130b,0xf3642013760f642,0x42013960f6420186,0x1332e6420a60f136,0x1364201b60f36420,0x420122d36420c60f,0xb2e13642e2e0136,0xd60f364229013642,0xd3642092d1364201,0x54220d0136420178,0x54203c1364220d13,4340755]
theorem s11_l_7_8 : LevelN true s11_T 7 s11_d_7_8 := levelStep_fast (nl := 1462) (nx := s11_x_6) (decH s11_P_7 791 [0x7082f12020202520,0x202020271710fa1,0xcae34f0396fc1f72,0x67b75fa75f2333f6,0xf26903f803f0842f,0xc75f702b35f75e3,0x4042015903230139,0xf20596e3f212333f,0xc75fc65f0d75f225,0x75f5a80f0424d75f,0x72d050e74f50501e,0xff74f0085f1ea72d,0x85f01c185f323084,0x7a6a1019d74f1012,0x85f72d0172d01010,0xf099585f323485f3,0x5f016685f284f184,0x1fbf0fb80f060178,0x433f61b03f0196d5,0x6a85f985f161885f,0x553f6b03f0da6039,0xc35f2b4fe24f8e3f,0x5f1c85fb85f555f0,0xd85f3032327b3038,0x30302485f085f07c,0xb930653ff85fe85f,0x202020202095f30,0x295f1195f433f302,0xf3753f240413395f,0x6b305930208309e3,0xf10595f495f32040,0x20495f3259320b85,0x302023032323695f,0x287c32685f285f05,0x202095f32d85fb93,0x1fcf0f895f795f20,0xf23995f261d404e5,0x4a95f2b9ae3f4a53,0x29bb95f0655fd35f,0xfc95f3026b324230,0xf109b2e95f030d95,0x202032595f32c85,0x10a5ff95f20f51f2,0x22a5f4042721a5f0,0x5f204a5fce3f3a5f,0x3f0382f209795f04,0xf5a5fbe3f2533fc0,0xf384f8a5f7a5f6a5,0x755f145fe35f3b4,0xd2f142af51f7a1f2,0xaa5fde3f219a5f27,0x2f09895f245fba5f,0x35f12484f8d2f148,0xf2695f5d65ff55ff,0x21d54f3149a5f2a5,0xca5f345f2121421,0x5161627da5f20492,0xda4f4942995fee3f,0x5f254213a5f8b3f2,0x2323ea5f13aa5f4a,0xa5f203242f25f304,0x590b5f212720201f,0x2a95ffe3f540428,0x55f0495f5941b5f1,0x1320242323ba5f2e,0x7171710582f12120,0xf071717172b5f101,0xb5f0108080101582,0x1202808684f01083,0x7104b5f171012020,0xd1f720212010171,0x966b5f5b5f0882f6,0x623f10674b754f14,0xb95f701445f70f3f,0xb545f042417b5f01,0x159042401882f017,0x4042092a2125f070,0x29b8b50593b21249,0x8b5f784f1010801,0x2e65f745f101b0b1,0x491810b82f1c95f,0xf0d95f2f65fe44f1,0x8b84f019b5f01c82,0xab5f2018080845f,0x812a4f0c84f884f1,0xf45151010180845f,0x82f4cb5fbb5f1b82,0x84f1f3f81ad2f01d,0x86ba25f05948109,0xf51512e95f02965f,0x84f2f3f8eb5f1db5,0xb25f2fb5f812a]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7 : List (List Nat) := ((((((((s11_d_7_0 ++ s11_d_7_1) ++ s11_d_7_2) ++ s11_d_7_3) ++ s11_d_7_4) ++ s11_d_7_5) ++ s11_d_7_6) ++ s11_d_7_7) ++ s11_d_7_8)
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_7_0 s11_l_7_1) s11_l_7_2) s11_l_7_3) s11_l_7_4) s11_l_7_5) s11_l_7_6) s11_l_7_7) s11_l_7_8)
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 603 = s11_d_7.length := by decide +kernel
def s11_P_8 : List (List Nat) := [[5,7,3,0,2,8,1,28,87,252,253,255,256,294,295,355],[441,442,499,500,552]]
def s11_d_8 : List (List Nat) := decS s11_W 40 [0x2030d136420137a6,86744200884992356,0x901364201366d642,0x34c642013a2d6426,0x1364201390d64201,0x2d642013da642c20,0x642013a8d6420133,0x4201334d69942013,0x64201736420138a6,0x4201389642d0d013,0x42011a3642013f96,0x42013ec64c920136,0x6420163642013196,0x42013db684d42013,0x64205136420134b6,0x42013eb6494d2013,0x420a913642013ea6,0x42013ac6e9420136,0x4229013642013096,89523771869888822,283487876674]
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 603) (nx := s11_x_7) (decH s11_P_8 1532 [0xf42c00fb00fa00f4,0x10ff00fe00f43d00,0xf310f210f1110f0,0x710f15610f510f41,0x10f5a10f910f810f,0x10f7a00f70f00f4b,0xf4020ff10f6e10fd,0x320f010220f10120,0x20f1620f520f420f,0x303920f820f02127,0xc20f460b20fa20f1,0xf3f20f42e20fd20f,0x330f230f130f4030,0x30f1630f530f430f,0x30fa30f930f830f7,0xfe30fd30fc30f15b,0x4c20f71040f5f30,0x440f340f240f140f,0x40f640f62021540f,0x30f4714840f13037,0xb40fa40f940f603,0xf460d40f10c40f1,0x150f42050ff40fe4,0x10450f350f250f43,0xf0450650f10550f,0xf86350f40430f4d1,0xa50f950f850f8050,0x20fd50fc50fb50f0,0x60ff50fe50f340f4,0xf4360f260f160f60,0xf6660f06560f460,0x3960f860f026276,0xfc60fb60f4a60f63,0x70ff60f4e60f2d60,0xf370f270f4170f30,0x670f570f470fe10,0xf8050870f10770f1,0xfa70f970f140fd60,0x70f64c70fb70f620,0x303f70fe70f6202d,0x70f48040404080f0,0x6380f280f0180f64,0x780f680f580f480f,0xfa80f46980f0880f,0x3e80fd80fc80fb80,0x190f1090f42f80f4,0xf490f390f15290f,0xf890f790f690f559,0x70f850f0940f1010,0x90f990f0e80f2415,0xfd90f2c90f1b90fa,0xf2100a0ff90fe90,0x4a0f203a0f2a0f1a,0xf7a0f6a0f5a0f423,0xa0f32aa0f9a0f8a0,0xfa40fda0fca0f4b,0xb0f1fa0fea0f4295,0xb0f52b0f2151b0f0,0xf5b0f540f124b0f3,0x7b0fd70f06b0f820,0x39b0f048b0f860f,0xb0f0242410ab0f13,0xeb0fdb0f10cb0f1b,0xf1c0f0c0f450fb0f,0xc0f4c0f423c0f2c0,0x107c0f106c0f4035,0x530f5f10f0508c0f,0x5c0f34ea0f990f50,0xf5bc0fac0f09c0f,0xffc0fec0fdc0f3cc,0xd0f052d0f1d0f0d0,0xf6d0f5d0f4d0f33,0xd0f49d0f328d0f7d,0xf32dd0fcd0fbd0fa,0xd0f3a90f020f4ed0,0x740f03010e0f310f,0x2e0f5a20f01e0f5,0x4e0fa60f3e0ff70f,0x5045e0f520259b0f,0xf7e0f06e0f343450,0xbe0fae0f9e0f58e0,0xe0f0ee0fde0fce0f,0xf2f0f1f0f50f0ff,0xf6f0f5f0f4f0f43f,0xfaf0f9f0f8f0f7f0,0xf120f110f140fbf0,0xfa50f450fb40f630,0xfb90f090f180f670,0xf9c0f6c0fbb0ffa0,0x9ef0f19096e0ffd0,0xf301f201f101f392,0x701f601f501f2401,0x1f3a01f901f801f,0x1fe01fd01fc01fb,0x11f39291909011ff,0x11f411f311f211f1,0x11f811f711f611f5,0x11fc11fb11fa11f9,0x21f021ff11fe11fd,0x401421f321f221f1,0xe01f0521f14420f0,0x1f59149011ff01f,0x49ef0f010821f591,0xf0212a21f101921f,0xfd21f0303c21fb21,0x4340ff21f0401e21,0xf131f490031f1909,0x531f2431f331f231,0x1f831f731f631f20,0xfb31f0303a31f093,0x90b0f190f730f210,0x31fd31fc31f49190,0x41f141f041ff31fe,0x41f541f441f341f2,0x941f141841f741f6,0x3929131f5914620f,0xb41f1212a41f031f,0x41f3e41fd41fc41f,0xf251f151f051f31f,0xac0f280fb50f1351,0x1fc31f5939297e0f,0x1f551f451fe31fd3,0x1f951f851f751f65,0x14d51fc51fb51fa5,0xf310f540f14e51f,0xfbc0f380f060f83,0x61f1301ff51f28e,0x1f69261f231f161f,0x1761f3661f561f46,0x961ff31f111f861f,0xc61fb61fa61f6912,0x71ff61fe61fd61f,0x4616371f271f171f,0xf041f1211f5471f2,0xf215571f461f2961,0x5971f871f771f671,0xf23c71fb71f2a71f,0x81ff71fe71f24d71,0x1311f6161181f230,0x215381f281f2141f,0x681f141581f5481f,0x981f820f881f781f,0xfb81fa41f12a81f4,0x9e81fd81fb21fc81,0x91f091ff81fe71f6,0x491f391f31291f31,0x30f410f1691f591f,0xe0fcc0f480f160f9,0x281f269241f411f9,0x91f991f891f1791f,0x91fd91fc91fb91fa,0xa1f1a1f0a1ff91fe,0x1f45a1f4a1f3a1f2,0x1f9a1f8a1f7a1f6a,0xfda1fca1fba1faa,0xf220f610f510f74,0xf550fc40fb30fa3,0xf290f580f770f26,0xf37c0fcb0f1b0f0a,0xfea1fbe0fae0fdc0,0xf1b1f0b1ffa1f901,0xf4b1f3b1f2b1fa31,0x7b1f6b1f25b1f661,0x511fbb1f89798b1f,0xa61f451f341f821f,0xb1f3791f381f571f,0xb1feb1fdb1f8979c,0xc1f2c1f1c1f0c1ff,0xc1f6c1f5c1f4c1f3,0x1f9c1f345018c1f7,0xc1fbb1fcb1f31061,0xdc1fcc1f3bc1f01a,0xd1ffc1f34ec1f32,0x1f3d1f32d1f21d1f,0x711fce0f3505054d,0xf3891f5b61f551f0,0x1f7d1f3056d1f5d1,0x134a20f9d1f1418d,0xd21fbd1fad1fc41f,0x1212f81fdd1fcd1f,0x710ffc1f8979ed1f,0xe0f3680f360fc30f,0xf38979441f1811fd,0x1e1f0e1f1fd1f5d1,0xf810f13e1f2e1f3,0xf44e1fd40fd30fb2,0xf8e1f7e1f6e1f5e1,0xfce1fbe1fae1f9e1,0xf560f460f650fd70,0x2390f880f780f870,0x8c0feb0fdb0f1a0f,0xde1fee0f0e0f2d0f,0xf1ffe1fee1f301f,0x911fa41f2f1f1f1f,0xc61f651f541f921f,0xdb1fa91f991f671f,0xa999fd1f6d1fac1f,0x8f1f7f1f6f1f5f1f,0x1f2bf1faf1f9f1f3,0x1fef1fdf1fa999cf,0x2f202f102f002fff,99131213238775600,0x2f1a11f0702f241,0xf1f210eb1f902f28,0x2f23a02f205f1fc,0x3e02fd02fc02f24b,0x161112f012f2f02f,0x641f1b11f5fb0f26,0x212f215fb1fb91f2,0x402512f412f5312f,0xf231f04860f612f0,0xf912fb21f812f712,0x12f0e02fa9992a12,0x30f910fc12f0303b,0xf02490f980f660fe,0xc91f2d61f751fc11,0x2f2a9990e1f00c1f,0x2f12fe12fd12f021,0x4022f04f30f0a10f,0xd0f2b0f590ff70f0,0x22f901f122ffe0f3,0x11fc41f422f322f2,0x81f971fe61f851fd,0x2f31e1f1c1fd91f4,0x22f0622f207f1f52,0xf312fdf1f922fb97,0x5c22fb22fb903a22,0xf0e11fd22f345050,0xc1f3e91f5f61f951,0xf1fef1ff22fe22f2,0x922f3a22fd12f05f,0x2f32232f132f032f,0x632f532f34432f33,0x350505832f32732f,0x71fa51f0f11f0f0f,0x5102f002f3f91f50,0x32f040932f3e12f0,0xfb32fa31f04a60fa,0x3e32fd32fd21fc32,0x42f202f32fb12f0,0xfb10f732fb90142f,0xf021f3b0f690f040,0xf581fa71f171fb51,0xf7d1f4c1f3c1f0a1,0x2f3b9412f202f2e1,0x2f442f342f242f93,0x642f546565656554,0x42f942f4842f742f,0xf4b0f790f9b0f5a,0x1fe21f121f1f0f6d,0x2f661fb42fc51f74,0x1ff81fe42fd42fc4,0x1f2a1f1a1fb71f27,0x2f7f1ff42f3e1f5c,0x2fb12f252f152f05,0x2ff12f512f402f30,0x23342f242f032fb2,0x221f352f2450123,0x32552f452f6c1f31,0x852f3232752f652f,0x2fb52fa52f952f34,0x2f0f350505d52fc5,0x1f5371fd51f0321f,0x32442f305502f33a,0xf062ff52f24e52f2,0xf462f362f262f162,0x21f52890f6161d52,0xf7c1f4a1f2841f14,0x2f602f218d1f58c1,13510047170]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_x_8 := toC16 s11_d_8
theorem s11_n_8 : 40 = s11_d_8.length := by decide +kernel
def s11_P_9 : List (List Nat) := [[10,11,12,13,14,15,16,17,18]]
def s11_d_9 : List (List Nat) := decS s11_W 1 [4325685]
theorem s11_l_9 : LevelN true s11_T 9 s11_d_9 := levelStep_fast (nl := 40) (nx := s11_x_8) (decH s11_P_9 40 [0x10f310f876543210,0x10f710f610f510f4,0x10fb10fa10f910f8,0x20ff10fe10fd10fc,0x20f320f220f120f0,0x20f720f620f520f4,0x20fb20fa20f920f8,0x30ff20fe20fd20fc,78064]) s11_cfg s11_l_8 s11_n_8 rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 10 := lowSearch s11_B s11_l_9 (by decide +kernel)
def s12_T : Nat := 3234759790876175588
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s12_B s10_B s10_L (by decide +kernel)
theorem s12_s_1 : SliceProp true s12_R s12_T (255,3,[2,1,0],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
theorem s12_s_2 : SliceProp true s12_R s12_T (34952,3,[2,3],false) := mkSlice (w := 3) s12_B s0_B s0_L (by decide +kernel)
theorem s12_s_3 : SliceProp true s12_R s12_T (43520,3,[1,2],false) := mkSlice (w := 9) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(61680,3,[0,1,3],false),(255,3,[2,1,0],false),(34952,3,[2,3],false),(43520,3,[1,2],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [1100317065216]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,5,6,7,10,11,13],[0,1,3,4,8,9,12,14,15])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,32,64,128,1024,2048,8192]
def s12_QM : List Nat := [1,2,8,16,256,512,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcc00cc00cc00cc00,0x22aa22aa22aa22aa,0x30f030f030f030f0,0x2a2a2a2a2a2a2a2a,0xc0c0c0c0c0c0c0c0,0xcc44cc44cc44cc44,0xfcf0fcf0fcf0fcf0,0xccc0ccc0ccc0ccc,0xa0aaa0aaa0aaa0aa,0xc0ccc0ccc0ccc0cc,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a],[0xc0c0c0c0c0c0c0c,0xcc00cc00cc00cc,0xf000f000f000f000,0xf000f000f000f00]]
def s12_P_3 : List (List Nat) := [[1]]
def s12_d_3 : List (List Nat) := decS s12_W 2 [95898604628]
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_3 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_P_4 : List (List Nat) := [[1,2,3,5,4,0]]
def s12_d_4 : List (List Nat) := decS s12_W 10 [0x2015420174201875,91004465718498149,0x4201329501436519,35272743059769]
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decH s12_P_4 17 [0x512033214012010,2]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 10 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[1,2,3,0,4,5,6,7,8]]
def s12_d_5 : List (List Nat) := decS s12_W 9 [0x3520136952013595,91006582658506776,0x9135013894014342,137768817161]
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 10) (nx := s12_x_4) (decH s12_P_5 77 [72903131634270467,0x212030302120354,0x1802121073216203,0x2101010a00f900f2,0xc00f1202312b00f0,20968362741506]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 9 = s12_d_5.length := by decide +kernel
def s12_P_6 : List (List Nat) := [[1,2,4,5,6,7,8,9,10]]
def s12_d_6 : List (List Nat) := decS s12_W 1 [131380]
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 9) (nx := s12_x_5) (decH s12_P_6 15 [0xb00f081765041320,786673]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)
def s13_T : Nat := 3182967604875373612
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (170,3,[1,2],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(170,3,[1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32]
def s13_QM : List Nat := [1,2,16,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s13_P_3 : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := decS s13_W 1 [8451]
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)
def s14_T : Nat := 3237574583593610478
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_s_0 : SliceProp true s14_R s14_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s14_B s1_B s1_L (by decide +kernel)
theorem s14_s_1 : SliceProp true s14_R s14_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s14_B s13_B s13_L (by decide +kernel)
theorem s14_s_2 : SliceProp true s14_R s14_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s14_B s10_B s10_L (by decide +kernel)
def s14_Z : List SliceD := [(43690,4,[3,1,2],true),(65280,4,[0,1,2],false),(61680,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [72639235689087008]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6,7,10,11,13],[0,4,8,9,12,14,15])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,1024,2048,8192]
def s14_QM : List Nat := [1,16,256,512,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0x2a2a2a2a2a2a2a2a,0xcf00cf00cf00cf00,0x2222222222222222,0xc0c0c0c0c0c0c0c0,0x3030303030303030]]
def s14_P_3 : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 2 [90248974404]
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := by decide +kernel
def s14_P_4 : List (List Nat) := [[2,3,4,1,5]]
def s14_d_4 : List (List Nat) := decS s14_W 3 [0x1038521073521064,2]
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decH s14_P_4 6 [4399120]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := by decide +kernel
def s14_P_5 : List (List Nat) := [[2,4,5,0,6,1]]
def s14_d_5 : List (List Nat) := decS s14_W 1 [135220]
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decH s14_P_5 6 [5517840]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)
def s15_T : Nat := 1076639801894043186
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : SliceProp true s15_R s15_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
theorem s15_s_1 : SliceProp true s15_R s15_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
theorem s15_s_2 : SliceProp true s15_R s15_T (2863311530,6,[4,2,3,1],true) := mkSlice (w := 1) s15_B s6_B s6_L (by decide +kernel)
theorem s15_s_3 : SliceProp true s15_R s15_T (2694881440,4,[3,4,1],true) := mkSlice (w := 5) s15_B s5_B s5_L (by decide +kernel)
theorem s15_s_4 : SliceProp true s15_R s15_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s15_B s10_B s10_L (by decide +kernel)
theorem s15_s_5 : SliceProp true s15_R s15_T (11141290,3,[1,4,2],true) := mkSlice (w := 1) s15_B s10_B s10_L (by decide +kernel)
theorem s15_s_6 : SliceProp true s15_R s15_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
theorem s15_s_7 : SliceProp true s15_R s15_T (572653568,3,[2,3],false) := mkSlice (w := 17) s15_B s0_B s0_L (by decide +kernel)
theorem s15_s_8 : SliceProp true s15_R s15_T (1145307136,3,[2,3],false) := mkSlice (w := 18) s15_B s0_B s0_L (by decide +kernel)
theorem s15_s_9 : SliceProp true s15_R s15_T (2290614272,3,[2,3],false) := mkSlice (w := 19) s15_B s0_B s0_L (by decide +kernel)
theorem s15_s_10 : SliceProp true s15_R s15_T (1077952576,3,[3,4],false) := mkSlice (w := 6) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(1431655765,7,[1,2,3,4],false),(858993459,6,[0,2,3,4],false),(2863311530,6,[4,2,3,1],true),(2694881440,4,[3,4,1],true),(855651072,3,[0,2,4],false),(11141290,3,[1,4,2],true),(3855,3,[3,0,1],false),(572653568,3,[2,3],false),(1145307136,3,[2,3],false),(2290614272,3,[2,3],false),(1077952576,3,[3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 32 [72066390667886592,0x5032310032010031,0x1002121002101100,0x430210200090210,0x3221220043221020,0x3102002131100304,0x3200422310200421,0x41232020031032,0x2001021104123232,0x402210210402210,0x232320040231020,0x2132100600700404,656434]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,4,5,9,10,11,12,13,14,15,20,21,22,23,25,26,27],[0,2,3,6,7,8,16,17,18,19,24,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,16,32,512,1024,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s15_QM : List Nat := [1,4,8,64,128,256,65536,131072,262144,524288,16777216,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 32 32 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f00000f0f00000,0xeeeeeeeeeeeeeeee,0xff000000ff0000,0xfafafafafafafafa,0xf000f000f000f000,0xff000000ff000000,0xffffff00ffffff00,0xf000f000f000f0,0xfff0ff00fff0ff00,0xff00cc00ff00cc,0xf00ff000f00ff00],[0xf0f0f000f0f0f0,0xe0e0e0e0e0e0e0e,0xf0ff0000f0ff0000,0xfcfcccccfcfccccc,0xfff0fff0fff0fff0,0xff000000ff00,0xf000f000f000f00,0xee00eeeeee00eeee,0xfa00fafafa00fafa,0xfff00000fff0000,0xff0f0000ff0f0000,0xe0eeeee0e0eeeee,0xf000f0f0f000f0f0,0xfafaaaaafafaaaaa,0xc0ccccc0c0ccccc,0xffccffccffccffcc],[0xffffccccffffcccc,0xf0f00000f0f0000,0xff00cc00ff00cc00,0xfcccfcccfcccfccc,0xf0f00000f0f0,0xccffccccccffcccc,0xee00ee22ee00ee22,0xeff0e0e0eff0e0e,0xee0e0e0eee0e0e0e,0xeee0e0e0eee0e0e,0xeee0eee0eee0eee,0xee0eee0eee0eee0e,0xff00ff00ff00ff0,0xfff0f000fff0f00,0xf0fff000f0fff0,0xc00cccc0c00cccc],[0xf0fff000f0fff00,0xffff0000ffff00,0x3232323232323232,0xfc00fc00fc00fc00,0xfc00fc00fc00fc,0xff30ff30ff30ff30,0xcf00cf00cf00cf00,0xfaaafaaafaaafaaa,0xccc0ccc0ccc0ccc,0xf0000000f0000000,0xfff00000fff00000,0xaafaaafaaafaaafa,0xf0000000f00000,0xffff0f00ffff0f00,0xff00f000ff00f000,0xff00f000ff00f0],[0xff00fff0ff00fff0,0xff000f00ff000f00,0xff0fff00ff0fff00,0xf000ff00f000ff00,0xf0f0f000f0f0f000,0xf0f000f0f0f000f0,0xaaffaaaaaaffaaaa,0xcc00cccccc00cccc,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0x3300330033003300,0x3333000033330000,0xfffff0f0fffff0f0]]
def s15_P_4 : List (List Nat) := [[29,31,28]]
def s15_d_4 : List (List Nat) := decS s15_W 7 [0x52038979521da594,0xa35015e9352013ea,0xf953420130b5201f,0]
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_4 4 [513]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 7 = s15_d_4.length := by decide +kernel
def s15_P_5 : List (List Nat) := [[28,31,29,7,3,27,33,35,38]]
def s15_d_5 : List (List Nat) := decS s15_W 31 [0x8962165942016595,0xb520138976201913,0xb35201630a620131,0x32a621a016362012,0x5637620132a52015,0x1e9352016379601,0x49081362013a6362,0x853696249085362,0xb520f91350853752,0x5b6201344b620343,0xb529099134620134,0x624904a136099146,0xa9146962490a914,0x5347b62014695a62,0x348b529013479601,1]
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 7) (nx := s15_x_4) (decH s15_P_5 69 [0xf610101020f0105,0x15151810f1313022,0xf0174104910f1015,0x2520f3071046420,0x3082024028021201,275686232305]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 31 = s15_d_5.length := by decide +kernel
def s15_P_6 : List (List Nat) := [[28,31,29,7,27,3,11,8,42]]
def s15_d_6 : List (List Nat) := decS s15_W 74 [0x957a2016526a0165,0x3962010963620138,0x1636201563620163,0x139b520163762019,0x8133962081093620,0x5208535208153620,0x762019813620838a,0xbb620ab134620813,0x3462cb0134620134,0x345209a1346201db,0x45952013459629a1,0x94620eb10936213,0x4fb620aa14520aa1,0x4620093439620109,0x46201340a62010c3,0x9201093472b90093,0x34c972b901913472,0x39621c013462b901,0x46201343c620132c,0x72034d939621a013,0x4c013452013439c9,0x7099134520991346,0x134d9772920134d9,0xa91546204a153620,95800869212210464,0x9013462490153472,0x3469620153469724,0x5347629015346201,0x1346c6205c134601,0x8c134627c0134620,0xc0134601347ba620,0x134796201ac34629,0x1913460191347620,0xcc346201bc346290,0x3dc7601347c96201,0x1ca45201ca476201,0x13a346201ec47620,32]
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 31) (nx := s15_x_5) (decH s15_P_6 591 [0xf1120f020f01501,0x20f0220f1610f161,0x341420f31713713,0x43620f14131520f,72340448793948687,0x10134301920f820f,0x3b20f13220f05085,0xd20f14c20f040140,0x210101048320f054,0xf1212123900f1210,0x20f2501212121a00,0xf25062012121213e,0x501130f01030ff20,0x2230f0212012032,0x131f00f620130f25,0x1012515151516153,0x1010101020f01410,0x12102062101120f0,0x317513230121632,0xc00f34123232710f,0x2320201212c00f02,0xf520f302410d00f3,0x3050330f43132d00,0x14040124530f430f,0x4204141204212424,0xe00f2e00f720f242,0x31330f3401242010,0x1f00f10135530f34,0xf00f12630f302102,0x630f03630f2730f1,0x620010f1430f342,0x5616202013830f21,0x512515a30f930f20,0xb30f42020910f050,0xff20f110f830f202,0xfe20f4102324930,0x210f310402142411,86328222615012111,0x210f3210f3130321,0x210c30f305050232,0xf202310f80212121,0x4250101013205130,0x5232303023212501,0xf02120212021502,0x10fb20f201201041,0x35020240d30f2324,0x5050e30f434d30f,0x2032312505040141,0x2042065042e30f40,0xf051624254205620,0xfd20f02020425a10,0x2302012510f02510,36]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 74 = s15_d_6.length := by decide +kernel
def s15_P_7 : List (List Nat) := [[31,28,29,3,2,27,1,11,0,7,9,10,60,4,96,6]]
def s15_d_7 : List (List Nat) := decS s15_W 20 [0x1346208135201635,0x3462013400d620fc,0x462013410d626a01,0x62013420d67a2013,0x62b9013462010934,0x620134d962013439,0x630d201346201534,0x6201348a620134ba,0x6292013462019134,9028396562592969]
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 74) (nx := s15_x_6) (decH s15_P_7 362 [0xf220f4120f020f68,0xf01520f420f0320,0x101820f40720f162,0xfb20fa20f0920f87,0xf7e20f4d20f01c20,0x30f303608040f20,0x330f230f0804130f,0x71031060020f707,0x30f30310120f7036,74081752816365812,0x94830f320f291031,0xa30f930f012920f2,0xf00906b30f800f,0xf2019392800f0208,0xf30f0e30f2121d30,0x30f0209040f20392,0xf0240f5140f019f,81509288301363508,0x121540f202939215,0xa20f420f19640f2,0x40f52740f0392505,0xfa40f0940f102908,0x40fc40f09740fb40,0xf494e40f520f49d,0x50ff40f01c20fb2,0x10310130306150f1,0xf350f250fd30f210,0x2020550f450f540,74116920882696705,0x1491814950f850f1,0x30102023b50fa50f,0x49e50fd50f0c50f,0x620f500f2121d20f,0x313131312131e20f,0x40f20f50f20d30f2,0x2160f16959212091,0xf1c40f5040f3159,0x169160f10260f65,0x40f0931500f360f1,0x4560f1460f3840f2,0x60f1760f660f3169,0x1960f2020540f268,0x20f720f69500f592,0x2d40f5231512131f,0x460f159c50f750f]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 20 = s15_d_7.length := by decide +kernel
def s15_P_8 : List (List Nat) := [[0,32,33,1,34,35,36,37,38]]
def s15_d_8 : List (List Nat) := decS s15_W 1 [2102085]
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 20) (nx := s15_x_7) (decH s15_P_8 22 [0x20f720f876543210,0x20fb20fa20f920f8,0x30ff20fe20fd20fc,898241691463920]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)
def s16_T : Nat := 1880844493789993498
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_s_0 : SliceProp true s16_R s16_T (51,3,[0,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(51,3,[0,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16]
def s16_QM : List Nat := [1,4,32,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s16_P_3 : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := decS s16_W 1 [8451]
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_3 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)
def s17_T : Nat := 2170205185142300190
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (85,3,[1,2],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(85,3,[1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16]
def s17_QM : List Nat := [1,32,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 15 4 4 16 4369 65535 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s17_P_3 : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := decS s17_W 1 [8451]
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_3 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)
def s18_T : Nat := 551699372617238440
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_s_0 : SliceProp true s18_R s18_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s18_B s16_B s16_L (by decide +kernel)
theorem s18_s_1 : SliceProp true s18_R s18_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s18_B s17_B s17_L (by decide +kernel)
theorem s18_s_2 : SliceProp true s18_R s18_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(3855,4,[3,0,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,128,256,512,1024]
def s18_QM : List Nat := [1,2,4,16,64,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_5 : List (List Nat) := [[2,1,0]]
def s18_d_5 : List (List Nat) := decS s18_W 1 [205060]
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_5 4 [513]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)
def s19_T : Nat := 1943895850660535034
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_s_0 : SliceProp true s19_R s19_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(13107,4,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s19_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P_4 : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := decS s19_W 1 [205060]
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_4 1 [0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)
def s20_T : Nat := 9836574630347966594
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_s_0 : SliceProp true s20_R s20_T (43690,4,[2,3,1],true) := mkSlice (w := 1) s20_B s17_B s17_L (by decide +kernel)
def s20_Z : List SliceD := [(43690,4,[2,3,1],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,7,11,15],[0,2,3,4,5,6,8,9,10,12,13,14])
set_option maxRecDepth 100000 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,128,2048,32768]
def s20_QM : List Nat := [1,4,8,16,32,64,256,512,1024,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P_4 : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := decS s20_W 1 [205060]
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_4 1 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)
def s21_T : Nat := 551972060090924970
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,17,21),(3,0,8),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_s_0 : SliceProp true s21_R s21_T (858993459,6,[0,3,2,4],false) := mkSlice (w := 0) s21_B s14_B s14_L (by decide +kernel)
theorem s21_s_1 : SliceProp true s21_R s21_T (252645135,6,[3,0,1,4],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
theorem s21_s_2 : SliceProp true s21_R s21_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s21_B s18_B s18_L (by decide +kernel)
theorem s21_s_3 : SliceProp true s21_R s21_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s21_B s19_B s19_L (by decide +kernel)
theorem s21_s_4 : SliceProp true s21_R s21_T (2863311530,5,[4,3,1,2],true) := mkSlice (w := 1) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(858993459,6,[0,3,2,4],false),(252645135,6,[3,0,1,4],false),(4294901760,6,[0,1,2,3],false),(3435973836,5,[0,2,3,4],false),(2863311530,5,[4,3,1,2],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := decC 12 [0x30212110020010,0x2010011004010212,0x3021201031103001,1057024]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,19,21,23,24,25,26],[0,2,4,6,16,17,18,20,22,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,16777216,33554432,67108864]
def s21_QM : List Nat := [1,4,16,64,65536,131072,262144,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 12 12 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xaa00aa00aa00aa,0xaa00aa00aa00aa00,0x2222222222222222]]
def s21_P_5 : List (List Nat) := [[11]]
def s21_d_5 : List (List Nat) := decS s21_W 1 [34616918]
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_5 1 [0]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 1 = s21_d_5.length := by decide +kernel
def s21_P_6 : List (List Nat) := [[5,12,11,8,9,2,3,4,6]]
def s21_d_6 : List (List Nat) := decS s21_W 3 [0x4562103466210475,8451]
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 1) (nx := s21_x_5) (decH s21_P_6 32 [0xf08262017507652,0x3a00f1700f81070,73942476390644]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 3 = s21_d_6.length := by decide +kernel
def s21_P_7 : List (List Nat) := [[0,1,11,12,13,5,14]]
def s21_d_7 : List (List Nat) := decS s21_W 1 [2163525]
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 3) (nx := s21_x_6) (decH s21_P_7 12 [17669518868530]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)
def s22_T : Nat := 790657540407491288
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,5,21)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_s_0 : SliceProp true s22_R s22_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s22_B s12_B s12_L (by decide +kernel)
def s22_Z : List SliceD := [(858993459,7,[0,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,6,7,9,11,12,13,14,15,19,20,21,22,23,25,27],[0,1,2,5,8,10,16,17,18,24,26,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,64,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def s22_QM : List Nat := [1,2,4,32,256,1024,65536,131072,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s22_P_7 : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := decS s22_W 1 [4399365]
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_7 1 [0]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)
def s23_T : Nat := 574780672900204538
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_s_0 : SliceProp true s23_R s23_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s23_B s7_B s7_L (by decide +kernel)
theorem s23_s_1 : SliceProp true s23_R s23_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
theorem s23_s_2 : SliceProp true s23_R s23_T (17476,3,[2,3],false) := mkSlice (w := 2) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(13107,4,[0,2,3],false),(3855,4,[0,3,1],false),(17476,3,[2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s23_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s23_P_5 : List (List Nat) := [[2,1,0]]
def s23_d_5 : List (List Nat) := decS s23_W 1 [205060]
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_5 6 [1056784]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)
def s24_T : Nat := 283168147373949934
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_s_0 : SliceProp true s24_R s24_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
def s24_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64,128,256,512]
def s24_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P_4 : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := decS s24_W 1 [205060]
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_4 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)
def s25_T : Nat := 1076376735147101936
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_s_0 : SliceProp true s25_R s25_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
def s25_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,32,64,128,512,1024,2048]
def s25_QM : List Nat := [1,2,4,8,256,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P_4 : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := decS s25_W 1 [205060]
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_4 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)
def s26_T : Nat := 790393795055717112
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_s_0 : SliceProp true s26_R s26_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s26_B s7_B s7_L (by decide +kernel)
def s26_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,16,32,64,128,512,2048]
def s26_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P_4 : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := decS s26_W 1 [205060]
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_4 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)
def s27_T : Nat := 17995569377046240
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_s_0 : SliceProp true s27_R s27_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
theorem s27_s_1 : SliceProp true s27_R s27_T (16711935,6,[0,4,2,1],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
theorem s27_s_2 : SliceProp true s27_R s27_T (2863311530,6,[2,1,3,4],false) := mkSlice (w := 1) s27_B s23_B s23_L (by decide +kernel)
theorem s27_s_3 : SliceProp true s27_R s27_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s27_B s24_B s24_L (by decide +kernel)
theorem s27_s_4 : SliceProp true s27_R s27_T (252645135,5,[0,1,4,3],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
theorem s27_s_5 : SliceProp true s27_R s27_T (858993459,5,[0,2,4,3],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
theorem s27_s_6 : SliceProp true s27_R s27_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) s27_B s17_B s17_L (by decide +kernel)
def s27_Z : List SliceD := [(1431655765,6,[1,2,3,4],false),(16711935,6,[0,4,2,1],false),(2863311530,6,[2,1,3,4],false),(4042322160,5,[0,1,3,4],false),(252645135,5,[0,1,4,3],false),(858993459,5,[0,2,4,3],false),(1145324612,4,[2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := decC 7 [4506899236126720,24581]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[5,6,7,9,10,11,13,14,15,16,17,18,19,20,21],[0,1,2,3,4,8,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [32,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152]
def s27_QM : List Nat := [1,2,4,8,16,256,4096,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 7 7 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s27_P_7 : List (List Nat) := [[2,3,4,1,0,5,6]]
def s27_d_7 : List (List Nat) := decS s27_W 1 [4399365]
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_7 18 [72732028995388227,33]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)
def s28_T : Nat := 3381691970726276846
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_s_0 : SliceProp true s28_R s28_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s28_B s10_B s10_L (by decide +kernel)
def s28_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 100000 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s28_QM : List Nat := [1,16,256,4096,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P_3 : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := decS s28_W 1 [205060]
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_3 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)
def stop_T : Nat := 6871507303613112564
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10),(4,3,19),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,10,[3,5,2,0,1],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,9,[1,3,2,4,0],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[1,5,4,2,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,8,[3,5,2,4,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,8,[3,1,5,4,2],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (858993459,7,[3,2,4,0],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (225176545447116,6,[0,2,5,3],true) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (187647121205930,6,[3,2,5,1],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (3435973836,6,[0,2,4,3],true) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (12249977906276641280,6,[5,1,4,2],false) := mkSlice (w := 9) stop_B s23_B s23_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (47851476196393130,6,[1,5,4,2],false) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (16711935,6,[1,2,4,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (17294086455919964160,6,[5,1,4,0],false) := mkSlice (w := 12) stop_B s23_B s23_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (3689348813882916864,4,[3,2,0,4],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (187647121162240,4,[3,1,2],false) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (47851476185251840,4,[1,4,2],false) := mkSlice (w := 33) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (52428,3,[3,0,2],true) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (286331153,3,[4,2,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (84215045,3,[4,1,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (71776119061217280,3,[1,2,0],false) := mkSlice (w := 48) stop_B s10_B s10_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (211106232582144,3,[0,5],false) := mkSlice (w := 14) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (8913032,3,[2,4],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (570434048,3,[2,4],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (2281736192,3,[2,4],false) := mkSlice (w := 11) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_24 : SliceProp true stop_R stop_T (3221274624,3,[0,4],false) := mkSlice (w := 14) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_25 : SliceProp true stop_R stop_T (805318656,3,[0,4],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_26 : SliceProp true stop_R stop_T (584115552392,3,[2,5],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,10,[3,5,2,0,1],false),(4294967295,9,[1,3,2,4,0],false),(71777214294589695,8,[1,5,4,2,0],false),(3689348814741910323,8,[3,5,2,4,0],false),(12297829382473034410,8,[3,1,5,4,2],false),(858993459,7,[3,2,4,0],false),(225176545447116,6,[0,2,5,3],true),(187647121205930,6,[3,2,5,1],false),(3435973836,6,[0,2,4,3],true),(12249977906276641280,6,[5,1,4,2],false),(47851476196393130,6,[1,5,4,2],false),(16711935,6,[1,2,4,0],false),(17294086455919964160,6,[5,1,4,0],false),(3689348813882916864,4,[3,2,0,4],false),(187647121162240,4,[3,1,2],false),(47851476185251840,4,[1,4,2],false),(52428,3,[3,0,2],true),(286331153,3,[4,2,3],false),(84215045,3,[4,1,3],false),(71776119061217280,3,[1,2,0],false),(211106232582144,3,[0,5],false),(8913032,3,[2,4],false),(570434048,3,[2,4],false),(2281736192,3,[2,4],false),(3221274624,3,[0,4],false),(805318656,3,[0,4],false),(584115552392,3,[2,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 606 [0x430100432100000,0x2310043310043110,0x1003211003201003,0x301100300100303,0x31110030210001,0x4211004221003131,0x1100400100423100,0x40210040310040,0x2001004131004111,0x1110201100203100,9307366468157473,0x1021001011002131,0x421200521430200,0x4332020032210053,0x2000205324222005,0x501430200522430,0x4032020050243020,0x3202003204322005,0x2200323430200430,0x43042120043032,0x2014302004304012,0x431200203430200,0x3120052343120052,0x2005134312005034,0x521432200522432,0x1143220050143220,0x4232004323132005,0x3200432403200432,0x214332000b043221,0x4332005224332005,0x200433320200501,0x54132020032332,0x2004201104213202,0x502320200542320,86133543239098400,0x3202005033202005,0x3200513320200511,0x52231320053221,0x3003202003213202,0x1320200320303200,0x2010031332020031,0x4222004203202004,0x3200423320200320,0x40032020042232,0x4033202004013202,0x1320200402320200,0x2020041332020041,0x2002013202002003,0x202320200203320,0x42211021132020,0x1013202002133202,0x423110102320200,0x1332120050332120,0x2012005013232005,0x2200511323200532,0x32330020032332,0x4213232003133232,0x3413200201423210,0x320020132320032,0x2132004211103232,0x2200102323200323,0x54232220054132,0x5113222005013222,0x3322200322303200,0x2220032242020031,0x2005213002004233,0x511300200522300,0x2330020042030020,0x3002002113002004,0x2200401301200213,9028094807703872,0x5203012002023012,0x3301200523301200,0x2130320041111051,0x4131105223032005,0x1302200511303200,0x220054230220054,0x2005223022005213,0x302420200511302,0x240120042330220,0x3112003022012003,0x1200523311200520,0x54131320050331,0x5233132005213132,0x3313200501313200,0x1320050231320050,0x2004223132004213,0x200313200401313,0x331320020131320,0x1022002023132002,0x200532420200313,0x42142020050142,0x5334212004014202,0x3421200421213200,0x1320051320121050,0x1105134212005412,0x3200532423200201,0x42242320050142,0x5114222005014222,0x2213200422403200,9012912635117634,0x2005224002005214,0x520401200530401,81401245229908256,0x4012001014012004,0x1110513401200102,0x320053240320010,0x2005224032005214,0x521402200532402,0x1140220052240220,0x4132001014022005,0x3200521413200532,0x50141320052241,0x2034132002014132,0x3102200202413200,9012912098246721,0x2002012002005112,0x203201200530201,81084585040024352,0x1012001022012001,0x3200513201200521,0x1051120320053220,0x2005221012002131,0x203213200203202,0x3220220053120220,0x2022005412022005,0x3200511202200542,4523399963607585,0x2112132005302112,0x2213200503211200,0x1320050121320054,0x2005301012005022,0x523101200520101,0x4110220053210220,0x1022005421022005,0x50522102200521,0x2030061350143030,0x4303223006014303,0x602430320300601,0x3030060243032330,0x5403203006413204,0x601320430300501,0x3030054050232030,0x4214303006023204,0x401320300040320,9028228538892355,0x3121503204302033,0x1210623401430300,0x3020143030052310,0x6115433203000806,0x300621432320300,0x2043230063242332,0x3204323133006423,0x300651432213300,86134643053835058,0x4335023203004335,0x300611323320300,0x2032330032350232,0x3133203233006113,0x300613320323300,0x4032030060154032,0x5405413203006025,0x300540421320300,90637211653112114,0x5115413203000115,0x300513541320300,0x4132030063054132,0x6325433203003135,0x300622543320300,0x4332030060154332,0x5435423203006025,0x2420210511420210,0x51154332030051,0x3203005135433203,0x201420210313543,86134641678098465,0x5425023203005425,0x300642320422300,0x32030050050132,0x5025013203003135,0x300511501320300,0x2031330051350132,0x6013201023006013,0x300613501320300,0x2132030031150132,0x6013204223005014,0x3300601320413300,0x332030060132021,0x5035023203006322,0x3300513503320300,0x232030060332031,0x6425023203006415,0x3300611502320300,0x2031330060232030,0x5022013203006023,0x1300203502320300,0x232030060232010,0x6225023203006325,0x300511502320300,0x232030051350232,0x3115023203003215,0x300602320420300,0x232030042350232,0x2135023203002115,0x300302120300120,0x2132030051131332,0x6113204223005114,0x1300511201320300,0x1332030061132040,0x6415133203006325,0x300642513320300,0x1332030060151332,0x6133203033006025,0x2300513421320300,86134643039084610,0x6133202033005132,0x300630213401300,0x2030002165332132,0x3013203006133213,0x300301320200201,0x1132030061130332,0x6413133203006533,0x3300621313320300,0x2031330052232031,0x4213203133005023,0x3300320422313300,0x2031330040132031,0x2033203133002013,0x2300202320313300,0x2032030031332010,0x6534213203004214,0x3300421320213300,0x32030032042221,0x6224003203006214,0x300650401320300,86134643106251058,0x6134013203006304,0x1320402300102120,0x65240232030065,0x3203006324023203,0x2402320300621402,0x65141332030062,0x3203006524133203,0x2413320300621413,9028227971612770,0x3203003202011023,0x2202320300641202,0x65321132030064,0x2133003205412133,72394057484207426,0x65310132030065,0x3203006513201023,0x2102320300652102,0x64110232030063,0x3203006421023203,0x2102320300621102,0x62231332330062,0x1023006224133233,0x2213323300201323,0x65132310230064,0x3233006421023233,0x3301401300622102,0x230010141121061,0x3012013006133014,0x632202301300613,0x230064120230130,0x5133013006133012,0x642513301300622,0x230062051130330,0x5223023006405223,0x201522302300642,0x2330042052230230,0x3024013006223024,0x611302201300611,0x2330030240142030,0x4013023006513024,0x623101412310623,0x1130030240121330,0x5203113006015203,0x653421313300602,0x1330063042131330,0x4013133006514223,0x620401313300653,0x1330062340131330,0x2013133006532013,0x201102313300630,0x2030065120331330,0x5304213006534214,0x601530421300602,0x2130063042121330,0x4233000606135304,0x521400300632422,0x63252240030063,0x1023006325234013,0x3401213300623401,0x63052140330065,0x4133006305214023,0x2522413300630521,0x65320120030063,0x2013006112032013,0x2102201300642213,0x65210220130062,0x2033006425132013,0x1202101300642213,0x64221320230064,0x1013005025422133,0x521102300632523,0x63252210230063,0x4007536014303204,0x400430501421320,0x1015075342143032,0x7534014303204003,0x14335023204000a0,0x2231332332040072,0x7533015023204007,0x323642502320400,0x32362250232040,0x4007025133233204,0x400540501421320,0x2040076342154032,0x3204007534015403,0x3320400701543511,0x1332040051360154,0x5433203007015433,0x1542543320400612,0x164232042240076,0x7635015003204006,0x2502501320400071,86132451800514676,0x7421025013204007,0x511313501320400,0x8174251350132040,0x7625135013204000,0x713601320313400,0x74221350132040,0x4007426135013204,0x300732203502320,0x204000c050230132,0x3134007133015023,0x400051602201320,0x1340061164150232,0x3204007416023203,0x2320400511313502,0x232040073221350,0x5023204007425135,0x1502320400753321,0x231332040075331,0x2135023204007615,0x13203134000e0742,0x2042231340061142,0x6113203134007113,0x653301320300201,0x61032030130007,0x3204006133013203,0x3320400722613301,0x1332040076342131,0x1023134007634013,0x3313320400201320,0x232031340076120,0x6521023204007611,0x33014014000d0732,0x40132124074261,0x2107133015412024,0x34014000a1533411,0x1330240071130252,0x4013134007634012,0x3401313400722653,0x3042121340073262,0x6305214134007026,0x330402310250702,0x3032050062250242,0x5000908227536014,0x1873421540501320,0x2031042131025000,0x4223102505315014,0x653101420310041,0x135113205002011e,0x2013204008734213,0x320301400753301,81085822526423393,0x6133013204007133,0x3301510320400751,0x4261330132040071,0x7133011003204007,0x1101533411310061,81085822794739977,0x5133015008517133,0x320500863201320,0x2050081330120151,0x5008427133012013,0x742751613301320,0x516133013205000f,0x1015334114107227,0x3301201320600763,86137942160462193,0x6009732017516133,0x3201742613301320,151]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,4,5,6,7,13,15,18,19,20,22,24,25,26,27,28,30,34,35,36,37,38,40,41,42,43,44,45,46,50,51,52,54,56,57,58,59,60,62],[0,1,3,8,9,10,11,12,14,16,17,21,23,29,31,32,33,39,47,48,49,53,55,61,63])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,16,32,64,128,8192,32768,262144,524288,1048576,4194304,16777216,33554432,67108864,134217728,268435456,1073741824,17179869184,34359738368,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,1125899906842624,2251799813685248,4503599627370496,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,8,256,512,1024,2048,4096,16384,65536,131072,2097152,8388608,536870912,2147483648,4294967296,8589934592,549755813888,140737488355328,281474976710656,562949953421312,9007199254740992,36028797018963968,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 606 606 33554431 39 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xffff0000ffff0000,0xffffffff00000000,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a0,0x5f005f005f005f00,2863311530,0xffa0ffa0ffa0ffa0,0xfff0fff0fff0fff0,0xffaa0000ffaa,0xffffffffa0a0a0a0,0x3030303030303030,0xfcfcfcfcfcfcfcfc,4042322160],[2694881440,0xa0f0a0f0a0f0a0f0,0x8888888888888888,0xa0a0a0a0a0a0a0a,0xdfccdfccdfccdfcc,0xffccffccffccffcc,0xccccccccfcfcfcfc,4289396650,65450,0x2222222222222222,0xcccccccc0c0c0c0c,0xa8a8a8a8a8a8a8a8,0xc0c0c0c0c0c0c0c0,4278255360,0x2020202020202020,0xf000f000f000f0],[3435973836,0xecececececececec,0x4c4c4c4c4c4c4c4c,0x8080808080808080,0x5f4c5f4c5f4c5f4c,0xffaaffaaffaaffaa,0xffffffffcccccccc,0x3300330033003300,0xf000f000f000f00,0xc0c0c0c0c0c0c0c,0xa0aaa0aaa0aaa0aa,0x5050505050505050,0xfffffffff0f0f0f0,0xcccccccccccc0044,0x5c5c5c5c5c5c5c5c,0x5500550055005500],[0xcfcccfcccfcccfcc,0xccccccccffccffcc,0xf0f0f0f050505050,0xaa00aa00aa00aa00,0xaa00aa00aa00aa,0x8a8a8a8a8a8a8a8a,0xffffffff20202020,0xd0d0d0d0d0d0d0d0,0xccccccccecececec,0xffffffffaaaaaaaa,0x5f0a5f0a5f0a5f0a,0xcccccccc4c4c4c4c,0xf000f000f000f000,0xffffdfccffff0000,4291624908,0xaaaaaaaa0a0a0a0a],[0xf5f0f5f0f5f0f5f0,0x3330333033303330,0xff00ff005f005f00,0xff20ff20ff20ff20,0x5700570057005700,0xffffffffff00ff00,0xff00ff00ffa0ffa0,0xfafafafafafafafa,0xf0c0f0c0f0c0f0c,0x2a2a2a2a2a2a2a2a,0xcc00cc00cc00cc,0xf0f0f0f0a0a0a0a0,0xdf00df00df00df00,0xffffffff0a0a0a0a,0xffffffff00f000f0,0x6c6c6c6c6c6c6c6c],[0x5454545454545454,0xffaa00000000,0xa0a0a0a0a0a0ffaa,0x5f085f085f085f08,0x7c7c7c7c7c7c7c7c,0xccfcccfcccfcccfc,0x80cc80cc80cc80cc,0xffffffff5f005f00,4288741280,0x5a5a5a5a5a5a5a5a,0xf0f0f0f0fafafafa,0xff00ff00ffaaffaa,4293984240,0xafaaafaaafaaafaa,0xdcdcdcdcdcdcdcdc,0xddccddccddccddcc],[0xfff0fff0fff00050,0xdf88df88df88df88,0xff00ff00ff000000,0xf0a00000f0a0,1594515210,0xff88ff88ff88ff88,0xffffffff30303030,168430090,0xa000a000a000a000,0xa000a000a000a0,0xffffdfdfffff0000,0xf0f0f0f0f0f00050,56221121917730,0x8a888a888a888a88,0x88888888aa88aa88,0xffffffff22222222],[0x4c0c4c0c4c0c4c0c,0xf0f0f0f030303030,0x88888888a8a8a8a8,0x7070707070707070,0xaaaaaaaaa0a0a0a0,0xffccffccffcc0044,0xdfccdfcc00000000,0xfcfcfcfc54545454,0xffccffcc55445544,0x4c4c4c4c5f4c5f4c,0xcccccccc00cc00cc,0x80c080c080c080c0,0xecfcecfcecfcecfc,0x2030203020302030,0xffffffffa0f0a0f0,2700124400],[0xcc00cc00cc00cc00,0xcccccccceeeeeeee,0xf0f0f0f000f000f0,0xff00ff00fff0fff0,15728880,0x7474747474747474,0xffa0ffa05f005f00,0xd0c0d0c0d0c0d0c0,0xffffffff5f0a5f0a,0xf0f0f0f000500050,4287168392,0xf2f2f2f2f2f2f2f2,0xf4f4f4f4f4f4f4f4,0xdf80df80df80df80,0xaa0aaa0aaa0aaa0a,2695536810],[3754745804,0xaa88aa88aa88aa88,4210752250,2861083272,0xccccccccfffcfffc,0xffffffff55005500,0xcececececececece,0xaaa0aaa0aaa0aaa0,572662306,0x4444444444444444,11141290,0x30f030f030f030f0,0xc0f0c0f0c0f0c0f0,0x3333333330303030,0xaaaaaaaafafafafa,1347440720],[4026593280,0xff00ff000f000f00,0xffffdfccffff5f00,56221121970090,0x2c2c2c2c2c2c2c2c,0xcccccccc004c004c,0x5f0a00005f0a,0xeccceccceccceccc,0xa2a2a2a2a2a2a2a2,0xdfdfdfdf00000000,0xffffffffa000a000,0xccccccccffecffec,0xffffffff00a000a0,0xa080a080a080a080,0xcccccccceecceecc,0xa0a0a0a0ffa0ffa0],[0x80808080a080a080,0xa0a2a0a2a0a2a0a2,0xa0a8a0a8a0a8a0a8,0xa0a0a0a0a8a8a8a8,0x7700770077007700,0xf0fcf0fcf0fcf0fc,0x3320332033203320,0xffffffff00aa00aa,2852170240,0xff00ff0055005500,4244438268,808464432,0xb0b0b0b0b0b0b0b0,0xaaaaaaaa22222222,0x3a3a3a3a3a3a3a3a,0xffa8ffa8ffa8ffa8],[0xff30ff30ff30ff30,0xeeeeeeeeeeeeeeee,0x5f5f5f4c5f5f0000,0xffa0ffa0ffa0a0a0,0xffffffffffffa0a0,35330401020586,0xa0a0a0a0a0a00000,0xffccffccffccff44,0xffaaffaa5f0a5f0a,0xffffccccffff0044,0x6c3c6c3c6c3c6c3c,0x7720772077207720,0xe4e4e4e4e4e4e4e4,0x7f207f207f207f20,2324335242,0x5fa05fa05fa05fa0],[2852825610,0x5f5f5f5f0a0a0a0a,1515870810,0xa0a0a0a020202020,0xffccffcc5f4c5f4c,0xffffffff5a5a5a5a,0xfff0fff0f5f0f5f0,0xf000f0a0f0a0f0,0xf000f0aafaaafa,0xf000f00afaaafaa,0x4c4c4c4c5c5c5c5c,0x4444444454545454,0xa0a0a0aaa0aaa0a,0xcc880000cc88,0xccccccccffeeffee,0xcccccccc00440044],[0xccccccccccccffee,0xffffffff20302030,0xccccccccecfcecfc,0xcccccccc4c0c4c0c,0x7530753075307530,0xffccffcc0f0c0f0c,0xf0f0f0f05a5a5a5a,0xff00ff00ff00ff0,0x88cc88cc88cc88cc,0xcccccccc5c5c5c5c,0xc0c0c0c0f0c0f0c,0xf8f8f8f8f8f8f8f8,0xfcccfcccfcccfccc,0xcc80cc80cc80cc80,0x3333333320202020,0xacacacacacacacac],[0xbabababababababa,0xeca0eca0eca0eca0,0x20a020a020a020a0,0x22aa22aa22aa22aa,0xfcf0fcf0fcf0fcf0,0xa0eca0eca0eca0ec,0xa020a020a020a020,0xf030f030f030f030,0xb3a0b3a0b3a0b3a0,0x80a080a080a080a0,0x88aa88aa88aa88aa,0xf3f0f3f0f3f0f3f0,0xffffffff33003300,0xf0f0f0f0fcfcfcfc,0xc0ccc0ccc0ccc0cc,0xffffffff0f000f00],[0x3333333333003300,0xa0a0a0a000a000a0,0xaaaaaaaa00aa00aa,0xf0f0f0f0fff0fff0,0xff0aff0aff0aff0a,0xffffffff50505050,0xeecceecceecceecc,0x50f050f050f050f0,0xf0a0f0a0f0a0f0a0,0xf0a0f0a0f0a0f0a,4037079200,4126209520,0xf0f0f0f0a0a0a0a,0xfff0fff0ffa0ffa0,0xc0c0c0c0e0e0e0e0,2829625512],[0xf0c0f0c0f0c0f0c0,0x3c3c3c3c3c3c3c3c,0xffffffffa8a8a8a8,0xaaaaaaaaa8a8a8a8,4039176384,0xcccccccc000c000c,0xccccccccccfcccfc,0xa0a0a0a0a0aaa0aa,0xc0c0c0c0f0c0f0c0,0xff22ff22ff22ff22,0xffa0df80ffa05f00,0x5f007f225f00ffaa,0xdfccdfccdfcc5544,0xa0a08080a0a00000,3750289288,0xffffffffffff2020],[0x7c3c7c3c7c3c7c3c,0x2c3c2c3c2c3c2c3c,0x6464646464646464,0x5f005f00ffaaffaa,0xdfc0dfc0dfc0dfc0,0x5f0c5f0c5f0c5f0c,0xffccffcca080a080,0xfafafafa5a5a5a5a,0xffffffff5f4c5f4c,1598840652,0x8c8c8c8cacacacac,0xdcdcdcdc5c5c5c5c,0xff00ff00ff00ffaa,0xccccccccfcecfcec,0xcccccccc0c4c0c4c,0xddccddcc0d0c0d0c],[0xccccccccfdfcfdfc,0xcccccccc080c080c,0x88cc88cca8fca8fc,0xddccddcc5d0c5d0c,0xff00ff0055aa55aa,0x300030a0b0a0b0,0xf7f0f7f0f7f0f7f0,0xff00ff0057005700,9570297932062882,0x5f005f0057005700,0xffffffff20222022,0xaaaaaaaa5a5a5a5a,0xccccccccacacacac,0xcccccccc0cfc0cfc,0xccccccccfc0cfc0c,0xff88ff88ffa8ffa8],[0x7700770057005700,0xff00ff000ff00ff0,0xa2a2a2a2a0a2a0a2,0x7770777077707770,0x88f888f888f888f8,0x8f888f888f888f88,0xffffffffe0e0e0e0,3772834016,0xffffffff0e0e0e0e,0xeeeeeeeee0e0e0e0,0xeeeeeeee0e0e0e0e,4076008178,0xffffffffd0d0d0d0,3503345872,4280483618,0xffffffff00220022],[0xf0f0f0f0d0d0d0d0,0x2e2e2e2e2e2e2e2e,0xddd0ddd0ddd0ddd0,0x22f222f222f222f2,0x2f222f222f222f22,0xddddddddd0d0d0d0,0x22222222f2f2f2f2,0x22222222ff22ff22,0xff80ff80ff80ff80,0x7f007f007f007f00,0xffffffffecececec,3974950124,538976288,0xccecccecccecccec,0xa0a0a0a0ecececec,0x5f5f5f5f50505050],[0xa0a0a0a0a000a000,0x5f5f5f5f5f005f00,0xcacacacacacacaca,4278910730,0xffffffff000a000a,0xce0ace0ace0ace0a,0x3b0a3b0a3b0a3b0a,0xa0a0a0aff0aff0a,0xe0c0e0c0e0c0e0c0,4210096880,0xffffffff50f050f0,0x3f2a3f2a3f2a3f2a,0xcf8acf8acf8acf8a,0xc0d0c0d0c0d0c0d0,0xffffffff0f0a0f0a,0xffaaffaa0f0a0f0a],[3431517320,857879330,0xc0e0c0e0c0e0c0e0,4042977530,0xf0f0f0f000a000a0,0xd0c0d0c0d0c0d0c,0xc4c0c4c0c4c0c4c0,0x3130313031303130,0xd5c0d5c0d5c0d5c0,0xa8fca8fca8fca8fc,0x5d0c5d0c5d0c5d0c,0xaaffaaffa0f0a0f0,0x55005500f5f0f5f0,0xfcfcfcfca8a8a8a8,0xcfcfcfcf8a8a8a8a,0xc0c0c0c0d0d0d0d0],[0xfcfcfcfcecececec,0x3030303020202020,0xf000f005f005f00,0xc0c0c0c0e0e0e0e,0x30303030babababa,0x33003300bbaabbaa,2292877482,2862656160,0xfff0fff055505550,0x3f303f303f303f30,0xcfc0cfc0cfc0cfc0,0xa800a800a800a800,0xaaa8aaa8aaa8aaa8,0xfffc0000fffc,4294770684,0xffffffff00fc00fc],[0xfcfcfcfc00fc00fc,0xffffffff8a8a8a8a,4281401136,0xffffffff00300030,0xaaaaaaaa8a8a8a8a,0x30fc30fc30fc30fc,0x30303030ff30ff30,0xa8a0a8a0a8a0a8a0,0x8a0a8a0a8a0a8a0a,0xffffffff0f0c0f0c,0xa2a0a2a0a2a0a2a0,4092654576,0x2a0a2a0a2a0a2a0a,0xffffffffc0f0c0f0,3237003504,0xccffccffc0f0c0f0],[0x33003300f3f0f3f0,0x50505050d0d0d0d0,0xa0a0a0a8a8a8a8a,0xa888a888a888a888,0x888a888a888a888a,0xfff0fff000f000f0,0xaaaaaaaa000a000a,0x88a888a888a888a8,0xaaaaaaaa00a000a0,0x8088808880888088,0x2022202220222022,0x2222222220202020,0x888888888a8a8a8a,0xccccccccdcdcdcdc,0xcc00cc00fc00fc00,0xcc00cc00fc00fc],[0xccccccccfcccfccc,0x8888888888aa88aa,0xc0c0c0c0c0f0c0f0,0xa0a0a0a0aaa0aaa0,0xe0e0e0e0e0e0e0e0,0xe0e0e0e0e0e0e0e,0xee00ee00ee00ee,4008636142,0x202020202020202,9570295239278626,0xdd00dd00dd00dd00,0xff44ff44ff44ff44,0x3232323232323232,0xfa00fa00fa00fa,0xc4c4c4c4c4c4c4c4,0xa000a000a000a],[0x8c8c8c8c8c8c8c8c,0xff50ff50ff50ff50,0xfaf0faf0faf0faf0,0xffffffffaa00aa00,0x3322332233223322,0xcceecceecceeccee,0xf0faf0faf0faf0fa,0xf050f050f050f050,0x3333333322222222,0xff00ff00aa00aa,0xffc0ffc0ffc0ffc0,0xfffcfffcfffcfffc,0xfc00fc00fc00fc,0xfffffffffcfcfcfc,0xff0cff0cff0cff0c,0x30003000300030],[0xcf00cf00cf00cf00,0xffccffcc00000000,0xffffffffffccffcc,0xaa22aa22aa22aa22,0xff00ff00ffccffcc,0xaaa0aaa0aaa0aaa,0xfffffffff000f000,0xccc0ccc0ccc0ccc0,0xfffffffffff0fff0,0xcc0ccc0ccc0ccc0c,0x5555555550505050,0xff00ff00f000f0,0xaaaaaaaaaa00aa00,0xf0f0f0f0f000f000,0xf0f0f0f0f000f00]]
def stop_P_4 : List (List Nat) := [[534,524,603,604,605,591,564]]
def stop_d_4 : List (List Nat) := decS stop_W 9 [0x9397d595d4c23ba5,0x54c1dd2b93595d2b,0x23dd6754c2b962dd,0x295194b90d62954c,0x1d4b629471d490d6,0xa7d24b62957]
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_4 8 [1698890256]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 9 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[524,591,534,593,600,564,602,594,582]]
def stop_d_5 : List (List Nat) := decS stop_W 27 [0xd65b510b9896a0d6,0xb7d12dac24361081,0x6ba764c52b96c7d6,0x7fc64c23ba754c23,0x95d4c2b93664c236,0x97d764c2b934dd76,0xc2b967c7d64c2b93,0x6295119490d62964,0x9490d629f96171d4,0xf951946d7d29f961,0x1d4629f95194b629,0x6296524b90d62967,0xd24b6295522d490d,0xf95a7d24629f9691,0xd24b3295c2d2332d,0xa1d571d24b3295c2,0xd24b3a5d591d24b3,0xe7d23a5df9591]
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 9) (nx := stop_x_4) (decH stop_P_5 94 [0x52f20e52f2010235,0xb32f062f20f52f7e,0x2262f162f0f52f20,0x62f442f04284352f,0x552f504352f462f3,0x52f562f141362f84,0x2f562f14462f1516,0x2f4022f752f28045,0x2f53662f53952f36,0x442f136150206766,0x623442f562f3131,5639]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 27 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[524,564,534,580,600,591,544,593,373,582,594,576,628]]
def stop_d_6 : List (List Nat) := decS stop_W 98 [0x3a0d6102b936a0d7,0x6102b96a0d6102b9,0x1d48966104896a0d,0x1d65024675dd6108,0xb61029975b610598,0x56c3d5b61069975,0x6700d6102b961c61,0x7610092360d61059,0x936b0d6102360d,0x3b0d761036b0d761,0xd61056b0d70d6102,0x1056cb5b610237b5,0x2360d612dac24366,0x612d230d436610ac,0x2360d610230d360d,0x6dd12d524367db05,0xc36b7d12d52435a7,0x9d3d24373900922,0xd363900921a36390,0x12b96295390092c5,0xc52b936602b96e95,0x80d61246729d5d74,0x7246729f96246729,0x36ba77102642dba7,0x102e3d3ba7702d2d,0x367fc702d2d3ba76,0xc74c2b9367602d2d,0x1946296391019461,0x1d63901946e96391,0x5e2d2467101946b,0x24673905e2d46639,0x19f7d466390f2d5,0x97961019461c7971,0x1946e9796119462,0x9466f3d1019461c7,0x19461cb1d7f3d101,0x8c29510461c8c610,0x9d5d60468ce95146,0x19462980d5119462,0x629f951194629f96,0x9701946e9b1d6194,0x2d46296152490d62,0x752490d629f97152,0x29f965246d7d29f9,0x522d4629f96524b6,0x6b1d691d24629f96,0xf2d2464a60504d4,0x2d03d70246ba4a87,0xc92332df95105265,0x329f961c2d243296,0xc2d24329f96c924b,0xc923e95c2d243295,0xf96171d24329608d,0x24329f961924b329,0xf9527b32980d571d,0x24b332df9627b329,0xdf96524b3a1df965,0x43a1df96522d43a1,0x9691d24b329591d2,0xb329f96524b3a5df,0xd61052318d6e7d24,0x53898dd61053897d,17950968436240]
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 27) (nx := stop_x_5) (decH stop_P_6 477 [0xf320e52f37101502,0x8080d32f0c32fe52,0x52f102301312f081,0x1f01515f52f1010f,0xf85271352013435f,0x1010121828252f32,0x2029062f82501815,0x202919820b32f328,0x282919820142f328,0x342f19062f242f28,0x542f31302309009,0x2919292602f542f,0x273010310162f202,0x2f570131313412f4,0x462f0362f1212026,0xf362f262f20562f2,0x862f202762f19662,0x90209040209462f,0x2f2b21f090402090,0x5009250090420274,0x2090092504042092,0x5150515015400904,0x3842f0403842f150,0x942f962f40230301,0x210a42fa62f3450,0xd62f3c62fb62f404,0x904313a42fe62f,0x6962f1046b42f04,0xb42f072ff62f0404,0x6c42f606b62f1046,0x2f160f62f6c62f40,0xfd62f74767d42f17,0x434360822f606072,0x2f13e42f06172f16,0x2f20202060601327,0xf0750232372f0205,0x7052f53914503a52,0x4313372f13934175,0x4020032f03931313,0x7572f545035a62f0,0x309572f74d62f75,0x606340310e62f309,0x9731906672f19070,0xf6319672f1193601,0x93917172f672f772,0x39541872f76772f1,0x181818175872f73]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 98 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[524,534,564,591,373,544,580,600,593,299,501,531,571,518,499,582],[581,574,496,509,498,515,594,540,586,553,617,517,633,652,659,549],[555,559]]
def stop_d_7_0 : List (List Nat) := decS stop_W 120 [0x36a0d70528b314d6,0xd610243a0d61024,0x1d28b314d610246a,0x28d610243628d70c,0x610281d436710243,0x242a67710281d43,0x42a6bc710242a761,0x9710528a69dd7102,0x8a69977100928a69,0x961052e5d6997102,0x52b9699710095969,0x997710c926997710,0x10469976a7101946,0x81d46610281d4677,0x977102b969977102,0x592699771048969,0x6995b71059699761,0xb7105596c3d61052,0x56995b6105596995,0x69961052699ba710,0x10522ac3d6105c0d,0x4d4367710523b5d6,0xb367102eb4377102,0x1058aeb36710559e,0x52468710eb43677,0xa710243f5d7762d,0x2370a0b7102379a,0x8d46771034d46761,0x9740d05246871023,0xd10246771059b46a,0xc773940d05246740,0x102b967a97102461,0x67a971026d0d7a97,0xd102467a9810489,0x46a971046749a97e,0x710243700d7109c2,0x6700d7105593600d,0xd710559600d61024,0x928a3aa710523660,0xd71028a3aa77100,0x52360d610528a36,0x48d71052e5d3aa71,0x95936aa7102436,0x936aa81024348d61,0x10c9236aa781052b,0xd436710244d43678,0x102b936aa7810244,0xb93aa7105936aa77,0x7710c923aa771052,0x244d43610244d43,0x3aa7710241baa771,0x7104389aa77102b9,0x236b0d7105923aa7,0xd61055936b0d7105,0x596aa70d710536b0,0xa7105236aaba8105,0x528a6cb710523aab,0xb5d71028a3a37710,0x105eb46cb7105236,0x46cb710230d46cb7,0xb610246cb77db052,0x30deb4367105596c,0x4367db05eb436710,0xac206d4367db0ac2,0x243710ac239a5a70,0x10ac2437973910ac,0x30d436710ac24687,0x206d30d4367db02,0x468710230d39a5a7,0xb05239a5a710230d,0x246870cdb052467d,0x36db00924367db05,0xdb0243677db00924,0x524658d7db024376,0xa712d524365a7db0,4304550309]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 98) (nx := stop_x_6) (decH stop_P_7 893 [0x92094139e52f2960,0x3929993999894099,0x398939998929f52f,0x62f29062f3909929,0x992939998939991,0x9028231241231416,0x6061612019123903,0x2091021212412091,0x1094960915921241,0x8496142420920168,0x208101f1f81f1f23,0x8239212802624980,0x1323231231231302,0x6103902423134914,0x62f062290390262f,0x16462f0622903963,0x62f2823912010128,0x2424102424124132,0x2f28462f2124562f,0xb9562f243b932166,0x12128762f2b93b93,0x3b9313212123762f,0xf398901b93b9662f,0xf84f1f83239894f1,0x60621212328914f1,0x2436306404606201,0x954023143209160,0x1021243212012313,0x29396f1f23919616,0x606190091906f1f,0x1f0097f1f1050095,0x190504707009707f,0x1f198192919862f0,0x6862f1908f1f178f,0xf109196106190190,0x29199f1f119079f1,0xf1f01904af1fc32f,0xf1f190241041207a,0x5961231bf1f1904b,0x4039062948202042,0x2f0409601a631a63,0x59c904c9b62f24a6,0x916061a62f09c93,0x61592092312b62f,0x612459c920130096,0x3141602409c95920,0x1f1c62f802312412,0x281cf1f3449134cf,0x9033910490131010,0x6106203901039493,0xf21a414913916490,0x6023024932124d62,0x1491249390282832,81108913635745824,0x1023123149281239,0x2f24848231e62f24,0x959a98a90184a9e6,0xf62f25918302801a,0x8a98f62f15932121,0x284a9d62f2c62f31,0x62f8120a959259a9,0x833931839310232f,0x2ef1f3ef1f38ef1f,0x40464072f0161409,0x26140926064072f6,0x2810161240926209,0x9092128172f24209,0x4961430914612324,0x9272f20242360202,0x4ff1f01286372f0,0xf0410002f4002f13,0x2421039602020102,0x3906572f09472f20,0x2596672f09704102,0x9490620504105009,0x8172124120916060,0x72f03a21f0850095,0x590202f772f472f2,0x1410042f872f4149,0x686390a62f090]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 130 [0x60d5a7102379a5a7,0x7102375a0b710523,0x365b5a7105235b5a,0xa7105236ba5a8105,0x9369a49710523ba5,0x781052b9369a8100,0xb93679a8102436ba,0x97104389679a8102,0x52b939a7103679a4,0xb79a710243ba7710,0x8102b9379a710241,0x8979a7102438979a,0x97102379a4971043,0x9243710536b0d4,0xd716d052468716d1,0x24368d610243668,0x6d0d710092b93671,0xd100924368100923,0xb9361009246788e0,0x7100923d0d610092,0x924787e0d1009243,0x8739009524688100,0x246f0d870092464a,0xd367100928b36705,0x5226d3671009213,0x4687390092437971,0x92436f0d8390092,0x7a73900924387390,0x924369739009243,0x739009243f0d7390,0x922c36710092fb36,0x71009d3d24368100,0x92fb3610092fb379,0x36100922c3797100,0xd3d243798100922c,0x71009d3d24371009,0x2d9367009246f0d8,0x67100921a3671009,0x2c5d3671009226d3,0xd36100928b361009,0x10092d9361009213,0x9226d36100921a36,0x67710092c5d36100,0x524678d7102454d,0x664d736d05246871,0x102b93610d710524,0x936ba805243674d7,0x71052b93ba71052b,0xa2b9661052b9642d,0xd3671052b968710c,0x2b93674d7052b9d2,0x4368cc102b936705,0x10194367e0d10192,0x67e9712467296e0d,0x678802467e961024,0x7101946787101924,0x24346d77104676a8,0x75c7102484d67710,0x710246764d702436,0x642d77102b936d0d,0x8102b93a36781024,0x6774d7102b93670b,0x8e0d102b93670243,0x93ba77102b936ba7,0x7102b9642d77102b,0x9e3d3678102b9678,0x7102b9367fc8102b,0x6774d702b9d2d367,0x81026d0d78702b93,0x6772d8104389670b,0x7104896787104389,0x246c67739024678,0x2c3677102fb36771,0x2c376102fb376102,0x1d610246701d7102,0x10246794d7102470,0x6add771024688d77,0x7102bdd436781024,0x43675b810593a367,0x75b71024375b7102,0x102436cdd7810436,0x21a3677102d93677,69484115472]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 98) (nx := stop_x_6) (decH stop_P_7 1067 [0x6092391238b62f09,0x2672f59572f372f,0x613682390681072f,0x241032172f459320,0x1790680107938321,0x2f43180c62f82020,0x2939030410391040,0x3129140101391391,0x132412481d62f394,0x1239123916023236,0x3910212812821229,0x3231432391231212,0x212124e62f821231,0x4169012128128459,0x9194092a20942951,0x191702a2303292a0,0x6491906202a2906,0x309303702f209606,0x971719301071702f,0x69010702f836064,0xf301937070143731,0x9530303190190802,0x2360630620370501,0x230902f00930902f,0x31fa72f43a095020,0x4974a02f09690696,0x343073094a02f194,0xf069090306937404,0x7c72f069531f4b72,0x60949062069531f0,0x3093433a4b02f709,0x691830a72f10b02f,0x2f833a6939340649,0x2f0d02f1a72f30b0,0xe02f3030d02f0d0,0x449062037e02f019,0x930b72f4f02f7360,0x7360630620f02f00,0xf00930c72f09012f,0x3649902f0363012,0x1929012f0363f02f,0x430112f09891909,0x2064915041050435,0x301020249052020,0x9061016130791081,0x262498020816027,0x2f0d72f606862f19,0x71910710710106e7,0xf202010249790790,0x6202010249610f72,0x3710407161061010,0x82f212f26931069,0x282f72182f02296,0x808192919d72f019,0x718070710129071,0x190412f129070717,0xf2808192919e72f0,0x1071193029229412,0x370191512f310738,0x1209137413141437,83634494306783890,0x170910414091202,0x212012391092191,0x1029102420928101,0x2f10202010214010,0xf101712f10101771,0x382f139103901712,0x2f1239123910482f,0x10128102682f1258,0x101010282382f120,0x17170191812f107,0x82f80801010582f1,0x12682f482f102107,0x2021782f882f2120,0x7091317171712020,0x1341414312914291,0x7471912f09717414,0x707009a12f470471,0x9409732124120910,0x21470974397b12fd,0x8429397b12f39717,0x94e928041904e919,0x2906194e9480429e,0x19019074104041e9,0x1801d12f024d12f0,0x907070197071e12f,0x1a41412910139043,0x1294294012921242,0x313212320562f123,0x29390231662f2091,0x212412410391391,0x974397f12fd94097,24253552]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 126 [0x5246c671021a376,0x4367390522c36739,0x7390522c3639059b,0x9243798390529b43,0x391052401d739055,0x698d7390524694d7,0x391052461c810524,0x46297391019ca467,0x73905246e9739152,0x11d4687105246b1d,0x8839059b46873905,0x5594687390559246,0x6883905464987390,0x19524688390c9524,0xa873901954687390,0x5594366983905466,0xd739105243ba8390,0x82d43673905243a8,0x37390521a3673905,0x5282d43710ddd524,0x6c67390521a36390,0x109c246c671059b4,0x2fb36710dc2fb367,0x71052fb692d7109c,0xc22c36710dc22c36,0x797105edd2467109,0xf7d524671052401d,0x7971052461c79810,0x246297971019ca46,0x436805246e979715,0x5243ba79810b8d52,0x2fb3610dc2fb3610,0xc3610dc22c36109c,0x10b8d52437109c22,0x2401d7c8d1052467,0x52401d98d7c8d105,0x67f3d1052461c810,0x461cb1d8f3d10524,0xa7105461c4971052,0x19461c6102461ce,0x649e961546492961,0xae961246ea296054,0x9510ca468c60246e,0x5101946e96119462,0x24629d5d701946e9,0x9f9752462980d615,0x7524629f96152462,0xd46e9605246e9b1d,0x70cd1d0524670504,0x56d6871059b46e1d,0x7021d2464a871052,0x46e8d8710d8d5468,0x466105e2d2467105,0x105246a4d7105e2d,0x46ba8810f2d52467,0x870c92464a871052,0x192464a87052465c,0x64a860524631d870,0x87105246f8d70194,0x524609d750d05246,0x6d68710527b68710,0x7105365b49705246,0x542a5b610542a65b,0xa4a810536ba49710,0x105243ba8102436b,0x7105243ba0ed8fdd,0x65ca4d710243ba4a,0x670528b365c70524,0xd93619d81052b4d3,0x71052d9319d71052,0x9629d71052d9692d,0x710524639d71052d,0x43603d810524376d,0xd710524303d71052,0x8b3676d810524652,0x810528b376d71052,0x303d710528b3603d,0x528b652d710528b,0x22ed36105231ed61,0xd61c9232949d6105,7669492018]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 98) (nx := stop_x_6) (decH stop_P_7 952 [0x505054397f12f397,0x45309745953a7409,0x5055935951575951,0x2f982f0504505040,0xb82fa82f69070198,0x82f0507056904a70,0x5705b82f070505a,0x14109151454a0507,0x9e82f143d82f595,0x14141122f1591091,0x31541f82f559222f,0x3322f71973737319,0x3791075909471434,0x7409515485595010,0x401535950405b72f,0x50545059517405d9,0x514905407050450,0x5921241249096097,0x3573092595459201,0x9743957309530934,0x5195048050340470,0x1805705092f05070,0x1092f73192f05190,0xa292f69071192f69,0x92f0705195018055,0xa070505195018052,0x5490513131871035,0x5101308357395852,0x50504504041705d9,0xf0701019492f0750,0x3692f0719057592,0x2908629180612919,0x3842f29303676190,0x304a692f592f492f,0x9192f982f0842f19,0x192842f2906792f2,0x290192029180290,0x9086010290862928,0x2f202792f3036202,0xa92f771f2992f089,0x3d92fc92f6b92f06,0xf29292fa82f01930,0x82f0f910f94a0892,0x3f9e92f05af95ab,0x422f6992f29f9193,0xf66a6422f05066a6,0x82f016060a92f082,0x80622ff92f5b92f1,0x56722f51950a2f05,0x1a2f5c92f0507050,0xa2f4a2f3a2f62a2f,0xf282f6266a6722f5,0x56a2f05019505d92,0x822f6a2fe92f070,0x15141290822f1019,0x1710504105009504,0x1814170190710710,0xa10d82f10171434,0x82f10a13010a00a0,0xf0135009505100ae,0x22f1a22f7a2f1f82,0x7a2f108a2f49518a,0x18510208a2f13202,0x901907a301050505,0x3705019530307a01,0x37a231931937a389,0x1050343c22f04140,0x1071071010707107,0x2f01901d22f49719,0x912172f4593103d2,0x1231324931292122,0x9122912913212323,0xf803039010212122,0x90510130130518a2,0x180202302391017,0x230202361050505,0x416023234104602,0x201201020595402,0x360230e22f04305,0x4167902323079181,0x8a0108a136240920,0x799a2f108a16020,0xf32010167906128a,0x20186825351629a2,697072]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 86 [0x29f97c92432980d6,0xc924329f961c9243,0xd3e960c9259d3e96,0x43ea2980d60c9269,0x8c296243ea29f962,0xd602438ce961243,0x24329f9719243298,0x2961924329f96119,0x5027b43e96127b43,0x1027b3e96127b329,0xfa2980d6027b3e95,0x296243fa29f96243,0x6052d93e96152d93,0x521a3e961521a329,0x1df97524332df960,0x5243a1df9615243a,0x4b329615279d3296,0x9615222d43297152,0xb329f975279d329f,0x97524b329f965244,0x329f965222d4329f,0x91d24329f963ed24,0xed3e9608d5243e96,0x360525ed3e960524,0x1057cd93610526ed,0x7c7ed361057c1a36,0x3d71057c8ed36105,0x38923d7105233d32,0x533d3a389710559,0x43d789d052438971,0x8943d0b71052372d,0x10538972d4971053,0x363d753d10192437,0x194389697101924,0x89753d1019438971,0x2a9d3897105299d3,0x61019438963d7105,0x52d9389710542a89,0x389610521a389710,0xd71051a3896105d9,0x4389610533d38923,0x538972d43d789d05,0x389610599d389610,0x4d10243fc7105a9d,0x436b710c923b9d6c,0x6105239ed610c9d2,0x5220d4371052aed3,0x7db05220d437d1d0,0x5d9d4361052d9d43,0x4361021d256d3610,0x105243ced710bed2,0x486d870f2d2434a6,0x870243fc4a871052,0x2b92abc610243e9d,0xbc61022af9dbc610,283038762]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 98) (nx := stop_x_6) (decH stop_P_7 454 [0x20ba2f278102320,0x2f6ca2f206052f03,0x20626aa2f2ea2fda,0x2f032f0101032f06,0x16892f01670620fa,0x9b92f030360992f6,0x92f069030b2f6784,0xb1f2b2f1b2f6703c,0x26201d92f6132f64,0x2914b2f723b2f029,0x19232f0170107101,0xb2f673b2f0176229,0x2f1332f030505604,0x6560658aa2f0105b,0xa8b2f7b2f6b2f650,0x7050a2f05853066,0x85332f3252506265,0x587ca2f826835b2f,0xf6b2fab2f59b2f72,0x5051b2f7bb2f83a2,0x654a2f657b2f6056,0xb2f279b2f2567567,0xf3109b1f0265a2f8,0x6536503030560fa2,0x2f836123cb2f1353,0x2023eb2f013232db,0xb2f682cb2f305249,0x32412db2f323241e,0x6903496906916930,0x92496934f30f6941,0x6913495143573524,0x2492022912496941,0x3573512495035735,0x212492323fb2f145,0x35124924032fb2f3,0x1212532f30315357,0x573524917803632f,0x5050514502495241,0x2f14732f13051051,0x32f0418027a2f173,0x1741412803102108,9729726873735698]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 29 [0x89bc610242a89bc7,0x10242abc6971042a,0x386d7710eed242a6,0x76105243fed71024,0x24a6d0fd6102496d,0x41d650d0521a3610,0x10521a41d61052d9,0x2d91b61fd05241b6,0xd93610521a1b6105,0x3610dc21a3610dc2,0x109c21a36109c2d9,0xd90ad37105242fd6,0xd3610520ad361052,0x610524fd3610523f,0x6fd2d93610525fd3,0x2436102d937fd610,0x52352d1ad7108fd,17946709196145]
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 98) (nx := stop_x_6) (decH stop_P_7 105 [0x9121229212122910,0x92121932f0104023,0x9513092120120912,0x32f129122917142d,0x907076261536503a,0x5050505739525054,0x1505172060505253,412860030992]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 491 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[524,534,591,564,544,531,501,373,499,593,580,600,299,518,574,571],[472,278,309,63,310,594,258,324,314,381,391,298,323,340,355,274],[289,322,341,397,266,279,296,315,317,321,336,354,386,444,270,337],[345,351,380,269,267,316,318,344,795,383,409,411,425,443,470,653],[295,308,325,582,331,326,793,342,350,356,384,387,401,419,426,563],[445,260,652,265,297,703,735,740,319,754,758,765,330,333,346,347],[353,862,363,367,372,549,551,396,402,416,420,1033,455,468,481,493],[262,615,616,625,268,271,643,644,305,646,647,287,656,659,661,664],[666,294,696,327,328,811,812,818,857,859,861,359,361,364,365,368],[369,933,940,943,945,947,389,390,400,418,423,433,440,1034,1039,447],[478]]
def stop_d_8_0 : List (List Nat) := decS stop_W 48 [0x23a2d71052ad4367,0x1052436a2d810559,0xa2da97105436a2d7,0x10c9523a2d710543,0x1d243670524314d6,0x42b610c1d246610c,0xc1d24314d610c1d2,0x6da97102436b6d70,0x1052432a6810243b,0xa399710528a36998,0x1009243699810528,0x3699781009243997,0x9981024399771024,0x5923699810524ab6,0xa671055936997105,0x10528a6997105242,0x6997105246f1d998,0x1052469978100924,0x5926997102469977,0x6997105596996105,0x101954699710c952,0x4d399710546996a7,0x10559399a971052d,0x2992b7105251d996,0x1055923c3d710559,0x970d71055922a997,0x52399fc71055929,0xafd71053ad239971,0x524e4d997105243,0xd3997105243bfd71,0x105243cfd71052c0]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 609 [0x3091383131352109,0x3093498173809108,0x3134981091531381,0x3109136093130931,0x451301f85d9e52f1,0xd062ff52f5985d9,0x59880d5880d59588,0x55980d5880d162f5,0xd9262f1501f56a59,0x96565d9351301f80,0xd872d6096872d380,0x701f09609672d872,0x5213490701f09609,0x4927371831371361,0x3132181383837613,0x7ba362f254952052,0xa249ba2092ba3249,0x92ba462f259092b,0x91096562f1ba0949,0x7613691737171516,0x13516916662f3713,0x9350959231369369,0x1832132095932390,0x1309361093092738,0x8313613492091383,0xf518e21f92d82d51,0x2f8e21f58e21f962,0x2f3b62f018801fa6,0x1949030918801fc6,0x935091051801f830,0x30939369128d62f3,0x9ba095095097309,0xf09ba0969092b62f,0x109f62f1090bae62,0x91091369509135b7,0xfa2d0969072f0930,0x472f69372f313272,0x7a2d09169572f109,0x69592d82d693672f,0xf69b2d3c62f69b2d,0x9b2d7b2d872f772,0x72f096a972f091ab,0xa72f8ab09ab09ab7,0x916ac72fb72f1ab,0x15918ab872f3e62f,0x91c2d09ab831359,0x95909c2dd72f072f,0x4959249c2d09c2d0,0x2592011f3a2d2492,0x2f495b2011f2011f,0xf272f249249592e7,0x30915091111f2111,0x796a631309609809,0x9309381817903019,0x309f72f1a72f0910,0x1830916183f72f09,0x910960931309309,0x11f095909311f090,0x910936091311f093,0x959310913609630,0x2511f09490924959,0x3590930920913609,0x96163091e72f091,210605478197]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 50 [0x7b3997105241b997,0xd7dfd10524371052,0xd1052437105243ef,0xe437105200e437ff,0x3610ac2436105210,0x105235a0b7db0524,0xd4367105235a10d7,0x810524320e710524,0x5eb43671052eb436,0xeb37105eb43a9710,0x52eb30b7105251d,0x2eb37105592eb371,0x1052eb310d710c95,0x4340e730e1052437,0x3610524350e71052,0xd1052436860e0524,0x243762d052438762,0xd052434a73b62d05,0xf4d8105270e43762,0x5243f5d681052436,0xa810528a360a810,0x924360a81052369a,0xa810092430a7100,0x1024370a71024367,0xa798391052430a8,0x1052460a88105243,0x360a7105592360a8,0x1052360a0b810559,0xe0a71055930aa97,0x105230afc7105238,0xe437105c6d230a7,73504800690472233]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 453 [0x5093091091350916,0x8894043109109136,0x419404840804040,0x30ca795795940408,0x9082f0790301989,0x1938360119019819,0x811f2811f182f212,0x82f1970120404082,0x192d2d0607202022,0x2f2f2de2d2190190,0xf2d262f2d2f2d58,0x2791901921906202,0x82f0d2d19819019,0x619019019219019,0x4080892192190192,0x795795930406040,0x29140803d4108412,0x4894042403d1d94,0x92190192301891,0x3d37219030320425,0x9272911f258911f1,0x7e2d195080911f23,0x3928282191371302,0xa11f882f37272120,0x92500920a11f2727,0x9194907272193201,0x169113d711949194,0x9171013582f182f7,0x2f353713713882f3,0x98401313982f128,0x9840140141202401,0x3d2020203927173,0xd2d0180b11f01739,0x3618303030302736,0x492103131349201,0x19720982f1970728,0x192021913610601,0x9019590190905919,0x1901959190136011,26351945]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 55 [0x41b0a7105243b0e7,0xa81052c0e4371052,0x43d0e7105243b2d0,0x66105243e0e71052,0x5238d46710534d4,0x5d7100924605d71,0x52d4d4368102467,0x7a9840d105243681,0x8102437a97102436,0x3a979839105243a9,0x8105246a98810524,0x5246710543649a9,0xa98102467a9740d1,0x246a979839105246,0xd81054649a97105,0x524600d710524360,0x1e710f0e2436710,0x528a36aa8102436,0x1daa810528a3aa71,0x92436aa8105243f,0xaa791009243aa710,0x2436aa781052436,0x3aa77105243aa781,0x710559236aa81024,0x5236aa81055936aa,0x810528a365a810c9,0x28a437100928a436,0x771028a436781009,0x10528a4381028a43,0xa6810528a4379839,0x528a46810528a42,0x36810528a46880c1,0x28a3649810528a3a,0x3681058a36497105,0x243621e811e10524,287147078938885]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 816 [0x9013501619119516,0x4208419841901921,0x1f02c11f08240191,0x2f568308901306c1,0x1968d11f58d11fa8,0xf09509190198b82f,0xe11f09e11f609e11,0x23d6a82f569b82f6,0x23d6923d36960969,0x9134909009023d69,0x9070190350130910,0x4084090d42904042,0x397a3396577a3396,0x5690156567a397a6,0x97a503565612957a,0x1090140780180403,0x7087040740394640,0xd7321f06321f06c,0x3090610932321f09,9568512561393712,0x5633d5021f06f82f,0x192f06e82f57a569,0x92f67a43d5292f09,0xa501953d577a6394,0x706f82f7221f047,0xf0706c709087221f,0x7421f087421f692,0x53d090091910421f,0x1972019201819019,0x951963d01920792f,0x1973d0992f192801,0x1f5958521f656598,0xd3809656521f5852,0xd883d883d6096883,0x7277c81b92f39083,0x787cd92f37c92f0,0xf92fe92f807c287c,0x1903208378187c81,0xa2f135090527c830,0xf249720309369120,0x9272c92f39a0d1a2,0xd2a2f097272a0d6,0xd092a0d3a2f092a,0x912151024a2f090a,0x2f76a2f2695a2f10,0x9172698a2f70927a,0x69d92f39bb3992f3,0xb9a2f717bb739bb3,0x9521232aa2f1090b,0x20969ba2f2109136,0x91da2fca2f69313,0x2f71269fa2fea2f1,0x3769bb3792f6930b,0xf0910bb7bb1b2f69,0xa1b2f370927da2b2,0xa09da09da097097d,0xb2f3b2f73d63d81d,0x2f32a2f212098da4,0x8da3095b2f18da9a,0xb0d26210da831321,0x2f6b2fba2f5a2f20,0x92b0d209202b0d7b,0x19593d18b0d2b0d0,0x19130349872a0e2d,0x62f4919320c92f39,0x539493949009495b,0x9019495491901949,0x13691d92f3911901,0x17339301682dc62f,0x351619b2f92d3135,0x21f082a801813131,0x498039c21f08408c,0xd21f0801839d21f1,0x1818349808d21f0,0x8083390393038303,0x9039108183913083,0x87f21f0f21f1813,0xf0191079b2f19702,0x73893d1819801ab2,0x3498030191303498,0x1981830834903131,0x910414904182a084,7178174280074243]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 57 [0x36cb8105246cb5a8,0xa8105246cb710524,0x24365a8105eb4365,0x5a810ac2436710ac,0x30d436710230d436,0x68db0524365a8102,0xb0524367db105243,0x65a8105243631e8d,0x2369a5a805206d43,0x5a8105239a5a7105,0x92435a710092436,0x75a710243675a810,0x391052435a810243,0x465a81052435a798,0x1052465a880c1052,0x365a7105592365a8,0x1052365a0b810559,0xa10d810c952365a8,0x243f1d9a81052365,0xa7100924369a8105,0x243679a910092439,0x9a810243679a8105,0x1024379a71052437,0x9a4971052369a498,0x1052e5d436810536,0x6f1d816d10524368,0x9243f1d71009243,0x678105246f1d8810,0x1009243771009243,0x2438391009524369,0x9524367993910095,0x8810095243798100,0x2473d36810095246,0x810092436ea81009,0x4364a81052436d6d,0x1052436f0d810092,0x9243739100924368,0x1009243679839100]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 1150 [0x2f3bb2f0993d3951,0x34909030db2f09cb,0x3490917372109191,0x31f095173091371,0x31feb2f09193d09,0xdbb2f39031fc0d09,0x1c2f20c2f3250e2,0x3602009191723492,0x4c2f393c2f2c2f0,0x31f6165202191303,0x590916c2f5c2f702,0x357c2f59231f595,0x195cb2f1697231f5,0xf399c2f8c2f00c2f,0x6906971913030ac2,0x6691290331f65050,0x3010bc2f6331f60,0x19db2f18331f0196,0x39088c2f2c2f1c2f,0x41491913030cc2f,0x96ec2fdc2f41784,0xd2ffc2f01808040,0x81840ca2d2f1d2f3,0x3d2fdc2f7ca40101,0x9ca03019490301,0x303490ca4605022a,0xc2f192ca02a00930,0xd2f303734989c2f3,0x878c7209b92f394,0x6d2f375d2f070818,0xf7d2f88c288c078c,0xcac2f4c2f3209f92,0x191378080cc2f88,0xf07a2f1920098c83,0x1935d2f39099fc2,0xda2f194919490749,0x1a2f11949990d2f0,0xf13582f7eb2f1697,0x36d2f391710b91d2,0xf1282f3a2f371371,0xf013138d2f1a92d2,0x1f07840731f295c2,0x39831f149808773,0x1f0840831f296c2f,0xdc2f836059023983,0x3910098130173909,0xf0931fbc2f7c2f02,0x9931f017398ec2,0x39d2f07f9036d2d,0xf9136c0d1830303,0xab2f031313ad2f49,0xf197078192094901,0x3602091901978d2,0x10cd2fbd2f3490ea,0x8360209010319130,0x6912132190303490,0x2597252092031323,0x6926925d2f3909cb,0xdd2f0939202092cb,0x92cb259092cb2cb,0x2f09151051cb09cb,0x6915d0d1210912ed,0x9269fa669517639,0x969391e2f20e2f39,0xa1093969fa36d2f3,0x52fa7fa2e2f769f,0x323e2f1093695212,0xe0d6931320932091,0x9fa669113d691691,0x2696e2f5e2f10916,0x1882f698e2f7e2f3,0x9fa69fa9e2f69309,0x7097282b2f09fa6,0x7db9e2f370970918,0x2f8db8db09db0109,0x81309109124b2fae,0x2e2f3dd2f2109849,0xf39db838db3097db,0xd62f1302050500a2,0xf173930350303065,0xce2f417141414be2,0xde2f562390417106,0x3960739f0d339f0d,0xf0dee2f56206f0d2,0x51f0d501962be2f6,0x41fb91239173910,0x65729139178ce2f1,0x60b590f2f26fe2f0,0x5092900b20201f2f,0xb61569101d60b656,0x63f2f0650b129510,0x925f2f60b594f2f2,0x901511d60b596560,0x70b129510b560356,0x4760627f2f029029,0x8a062906708a0246,0x6202908a1992999,0x1629067202029716,0x202903a03a0293a,0xf111d01d072e9202,0xf2f099e9020207f2,0x2009e99f2f099e98,0x194953920202193,0x9301925095920219,0x6202190190192601,0x1913010320352509,0xbf2faf2f02026063,0xf2f29c209c309c25,0x58cf2f0591999c08,0x9f2f420429204052,0x21d79978a2939402,0x39059ef2f78a0709,0xc27398a060ff2f72,0x103f998a0003f99a,0x98a2203f998a0202,0x21d998a0629303f9,0x3f72503f403f390,0x921d73a29393ab96,63924475032473]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 50 [0x924671009243797,0x8710092436880c10,0x9243a3681009246,0x6498100959436710,0x94364971009243,0x6d81009244ad3681,0x92436810092436d,0x8100924367a8da10,0x36f0d81009243669,0x92473d37100924,0x434a71009243ea71,0x7105243f0d710092,0x9243a3710092438,0xad37100924349710,0x9243d6d71009244,0x37a7da1009243710,0x1009243697100924,0x54d671009243f0d7,0x105241e436810524,0x702d836d10524368,0x10243702d7102436,0xd7983910524302d8,0x24602d8810524302,0xb6736d1052437105,0x1052b94368105241,0x236d0d71052b9367,0x77e0d10524368105,0x102467bb710ca246,0x43a3679105246788,0xd810c92436781052,0x9243678102436710,0x76a8101943677101,1057846]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 903 [0x903f2803f703f009,0x3ac03fb9b03fa03f,0xa03a0ac2729921d7,0x99a3d6393a03a03,0xa3d59092a3d49049,0x9959992a3d590597,0x3f7e9139e925390,0x999e92592e92720,0x23959e9202027092,0xef2f99e911db901d,0xe90e9020e9490490,0x7202027e9d03f99,0x1949039272021969,0x9b3d322a2f491950,0x3d49b3d4959e62f4,0x9095972090b3d49b,0x9019574901930901,0xdd2f490949590971,0x41f49941f49941f3,0x219690692020099,0x219501949539202,0x2019320192509592,0x219319019501920,0x202190920939202,0xd1031d4950092092,0x31d03920103f3931,0xcf03fe03f0707299,0xbc020203f7bc290b,0xf013f02026099bc0,0xf2f0cc290cc25113,0xcc0d03f2cc2303ff,0x1901921949190192,0x9c029c0313f213f2,0x2099240429580792,0x90192e92e92992e9,0x1901921904919491,0x9219219019491949,0x3f0299031d0231d0,0xf2bc0ac0bc513f41,0x95cc02cc0713f613,0x55987c41f813f593,0x19495dc59c41f59,0x10913202009c41f5,0x9219035030305909,0xc26a13f420404042,0x3813f39de2f6540d,0x673941d33965741d,0x90159ee2f6541d39,0x1d50196129541d56,0x72902174c9099024,0x9e41f67201670729,0x82298029e41f9903,0xf41fe9013920dc2,0x2f41f039078a13f,0x681290eb56090094,0x2f0eb5035fb6eb65,0x23e2fed2faa2f4a,0x6096f62f1349505,0x36150c13f3010301,0xa2f4a2f191d13f08,0x2ffe2f6f13fe13fa,0xf606023f12901b3f,0xf61010223f61b123,0x196423f323f03c13,0x2f60981b523f61b0,0x86b609686b4f2f0f,0xf2f1f2f106b686b6,0x623ffb1641014145,0x6123f0604614723f,0x212f33d60900965,0xf212f50356915029,0x212fa23f923f5823,0x351f339656565656,0x109fb10351f50357,0x28223f1229151529,0x1d01d16164a15b71,0x3f17d3dc3d129071,0x201012916164ad2,87843441745072658,0xde23f37ba2f15a2f,0xf23f10072f1e0dd0,0x3f1b913515135136,0x1513515651515303,0x930169136939c13f,0x623f9a7595653136,0x565092909a320206,0x9a3569152c3d69a6,0x599a129519a12951,0xa32125723f69a596,0x3d599a59a2d12919,0x91813f7659a5913d,0x567ec2075657ec56,0xec75753576]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 55 [0x2436781043676a7,0x367810241b677cc1,0x8102b93677102b94,0x6d0d77102436d0d7,0x7710243896781023,0xd102436781043896,0x43773910243678e0,0x7102436779839102,0xec2467710243779,0x4367880c10246771,0xa367810246787102,0x7105924367810243,0x243670b810594367,0x7497102436749810,0x8da1024367810436,0x24367810243677a,0x78710243676983b1,0x7710243a37710243,0x1024370b71059243,0x1024377102437497,0x243771024377a7da,0x7981024376973b10,0x524379739052436,0x46839105ec246839,0x5246bb83910ca52,0x6873905243688391,0x105246e1d8390524,0x6839105592436939,0x5436498391055943,0x3910c95243693910,0x65ad8390524367a8,0x1019524369105243,0x6a83910195436839,0x5243669839105436,912]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 1154 [0xec21256591596596,0xc13d23f6ec6272f7,0x1751f1015523f15e,0x751f5151751f1015,0x5e2f391ea2f75656,0xf6eb656691291eb3,0xd30eb7eb13517133,0xe2ffa2f18a2f01e3,0xf1e0dd0d3696e2f0,0x33f1306333f16572,0xf1b91351713533f4,0x23f3f2ffe2f63633,0xf192f733f61be3d1,0x933f833f3fa2f8a2,0xb192f6a33f12911b,0x1d33f3c33fb33f61,0x1b12911bf33fe33f,0x1766915169e3d121,0x3966913691693935,0xf2fe3d6313691693,0x696691691694f2f0,0x12916b292f613691,0x916b043f66b292f6,0x7e2f376595656b12,0xd7677b369175677b,0x597b77b143f37643,0x2f1e2f30b2f743d6,0x3f3743d612917b8e,0x43f67b6672f77b24,0x3f5f2f1f2f17b133,0x1f492f723f623f73,0x251f492f12912925,0x91251f175133f161,0x9751dc9739299972,0x576443f72976929b,0x51d169172951d739,0x29b951d1296929b9,0x43f391992951d1b9,0x29761d1743f643f5,0x29761dc973929997,0x9297293929739b97,0x943f6929843f1299,0xd161d169172961d1,0x43f6090760b92961,0x356907c51fb43fa,0x96c51fc43f5c51f5,0xd43f6b9d51f33965,0x567d51f669136917,0x717129b96b91d51f,0x71293c93391594a1,0x33fe43f1291614a1,0x5751769169157b91,0x33f19911d01d64a1,0x343f7d3dc3d043fb,0x443fb94a1396b94a,0xf704a74a14a16917,0x7697269433f71f43,0x967fc3699b2f3916,0x717fc369fc7992f3,0xf1b2f37015fc053f,0x2d15772f1253f153,0x1313513053f51368,0x2f1353f9a2f35153,0x9515453f31313687,0x569533f5698b3753,0x98b38d2f3969143f,0x18b78b5698b10396,87797305223583510,0x1353d719e2f37171,0x2e2f53d349163137,0x169169339103131,0x1291293516916913,0x9101291315176169,0x512939101293c933,0x2971719c97090729,0x629061f757157297,0x697553f1543f7671,0x97090729571d653f,0x7297297a972971dc,0xb914a15129172971,0x92f691692b1294a1,0x1969569fc369377,0xa31351351692d1fc,0x95a698b513d69155,0xb5698b56935982f6,0x9169313135136918,0x9031291315129136,0x5156901929a9290c,0x90753f129061f129,0x71d02971d853f692,0x3d39b929a92971d0,0x297395404d7a53ff,0x3f8429392978421d,0x429781d84814d4c5,0x90063f40f53f7429,0x40263f2904163f2,0xf40563f463f4363f,0x3907067290297663,0x95404d7847297290,0x42973984003f2973,0x783987740f729396,0x46400d29863f763f,0xf29ef2f7f2f74398,0x7a63f963f800d443,0x3900d29c63f8b63f,0xd29f63fe63fd63f7,0x8700d7646700d700,0x1d10274076f82f40,0x73f170963f48088,0xf391418391392848,0x1561f18f98101a63,0xf101b63f71391839,0x829173f071027661,0x81012ea10c63f470,0xf7398273f3942474,0x3f2939139ca4373,0x9183929392904841,0x3013034980ca0190,0x62292d63f0290290,0x363f229229204648,0x62922920e63f224d,0xf63f7272722924d2,0x8f3d484729729202,0x203f29780754473f,0x48297073f40784]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 59 [0x5592438390524387,0x8391052434983910,0x2437a73910c95243,0x391052435ad83905,0x436a839101952438,0x3905243697391052,0x36c68105246c6798,0x98105246c6710524,0x2fb43681052fb367,0x67981052fb367105,0x10522c36710522c3,0xb43681059b436798,0x981059b436710529,0xdc2436710dc24367,0x367109c243679810,0x5ec246798109c24,0xb79810ca52467981,0x592436799105246b,0x9810559436798105,0x2436799105436497,0x195243679910c95,0xa798101954367981,0x5246c7971054366,0x37971052fb437981,0x971052fb361052fb,0x29b4379810522c37,0x7971059b43797105,0x710dc243610dc243,0x9243798109c24379,0x8105243497981055,0x24379810c9524379,0x1052436a79810195,0x2401d610524601d7,0x68810524694d7105,0x1052461c710524ab,0x246ea710ca546497,0x2961019ca46610ca,4594064145076806]
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 976 [0x2124740f4814d484,0x9801418142942941,0x1f028408561f108f,83387634289856854,0x10102ea2027661f1,0xf0573f290298861f,0x984794673f829861,0x2408040784042942,0x298024d062902920,0x904c902924d02980,0x73f8472972920212,0x7090574840404847,0xf3d4973f290873f,0x2907040404042907,0xd040429042953904,0xf3d034d543f04034,0xa73f2918034d034d,0x74703f297394b73f,0x980839449407392a,0x383010306181834,0x3803f403f0182a19,0xf12aa61f843f643f,0x2aa61f401018c73,0x9a61f03019490301,0xe73fd73f2922a840,0x84903f29739a53f4,0x3f2298094239297,0xd943f743f29a03f5,0x92092c53fa53f891,0x1d891d2927891d40,0x125721873f791d89,0x74139141243904d4,0x71810114d70a1241,0x10a10a10a171716c,0xa10a04d10a120a6c,0x2942d73fa73f3900,0x7399974299973946,0x44d6565200944940,0x59944d5955909299,0x973f39144d501949,0x39452941e73fb73f,0x29739b9742999297,0x6916976692f72939,0x2f6691b954d65656,0x4d6136917b954d69,0xf73f4109054d675,0x40109040083f7464,0x3f0283f290183f46,0x9067583f483f438,0x7290297e61f36701,0xd102710280290390,0x1d14928107480881,0xd18139141839139a,0x14764d14981018a1,0x83f2412064d17139,0x1470829783f07106,0x9249020290162048,0x83f229202974d162,0x72490167229274d3,0x72972717229271f6,0x4040414984040454,0x404983f883f2918,0x4790301989302a14,0xf4b83fa83f292798,0x114d412104298c53,0xf24883f041451414,0x1959404046294a83,0x3f694983f1444d50,0x29416917452941b8,0x418181da1d102804,0x149808a1d0a1d090,0x2064d0109c90764d,0x9371fc83f0290291,0x2920298371f10902,0x29074d2902974d16,0xc907271f67201670,0x5b09009290780294,0x9163fd83f7b1d5,0xb1db43fa43f5609,0x1d50190083ff53f7,0xfe83f0b1d509009b,0xf163f0b1d5019f83,0xf0671fc43f010671,0x712915971671f063,0x9159212127239172,0x2f33d55b50900912,0xf293f193f093f042,0x22f33d5609009663,0xf393f5283f263f04,0x9422f593f5019493,0x3f350393f3090500,0x3f6050093793f069,0x993f0893f1901949,0x771f6593f520219,0x19a93f5383f363f,0x3fc93f5b93f771f5,0x19e93f871f771fd9,0xa3f19f93f05c1d5,0x823f56090091a3f,0x93f693f5483f463f,0xd1d663f0b93f508,0x3f563f0d1d923f01,56334303064]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 53 [0x5246bb8805246e96,0x9bb7e6d105246710,0x10524688d7105464,0x594670c105592468,0xc1052464980c105,0x3d43680c10546497,0x810511d436710528,0x3d46881052468e1d,0x1052468f4d810528,0xd468710511d24688,0x710529b468810511,0x2468f6d81059b468,0xd81021d524688105,0x7d24688105246815,0x8710559246881050,0x524649881055946,0x5246881054649871,0x88105246ea8810c9,0x1952468810523c46,0x66a8810195468710,0x88105466a8710524,0x52464a87105246fa,0x365b8105593a3670,0x971052435b710524,0x5943669810559364,0xb8105243617d8105,0x54365b7105594365,0x2a6710559435b710,0x5594670d7105594,0xad37105246ad3681,0x1d10524368105246,0x6498105243627d8d,0x5436496983b10543,4596198373890064]
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 902 [0x1d3a3f52a3f0583f,0x5d1da23f5609009d,0xd93f519993f793f,0x1010391271310106,0x6060290390760610,0x91910971f060971f,0x60a71f063030900,0x27a71f0a71fd43f,0x8136183013083801,0xf830713830134921,0x13073017091614a3,0x3209801301349816,0x2411903501913081,0x90d4010279b19b1,0x91081040394084d7,0xf0b71f1010213903,0x1003d42020278b71,0x7479b10704039429,0xb1241019b09b09b0,0x84d010919b763f19,0xa10a10a17172871,0x63f10a12810a84d1,0x72786a3f102700a8,0x1010417173915942,0x4010229081229129,0x905b06029047a3f0,0x4101064101017122,0x8029102910914039,0xa3f278a3f1012912,83705915096112921,0x102710caa3f18108,0xc00c00c0918963f,0x4921810cba3f1091,0x910c18a63f10c1,0xd010d01710d07107,0x149818110d109110,74592027232112909,0x1012181fda3f94d1,0x101091c63fea3f07,0x81f0b3f08181fa4d,0x209022910100911,72785540144038402,0x202029010120717,0x20d63f1c3d23b202,0xf0803bb4d03b03b0,0xd23b25920923b2b3,0xc4d23be63f23b1d3,0xd072020dc4b3f23b,0xd020d02785b3f020,0x23f25b220d209220,0xb3f120df63f220dd,0x87b3f02291010fb6,0x2961029101481f02,92342034177086897,0x4d8b3f6d4d67a3f1,0x1010d4d8f2f6202d,0xd4dc4db4d636a4d,0xd63d8e4d053f5218,0xe4d58e4d58e4d573,0x9d2f272021a52625,0x5972f21a253f153f,0xa21a21a9b3f521a2,0x1a526a1a526a6251,0x51c0d3811a521a52,0x1f08101313139b3f,0x1418073f10200988,0x61828881f090881f,0x4041041490408f90,0xb72f134920138215,0x231329b3f132ab3f,0x1a353fad2f252626,0xa321a21a21ac72f2,0xab3f498321bb3f36,0x109381356183bb3f,0x3131313525b2f138,0x8321830180834980,0x5138351835185313,0x94a3f4108414903,0x9019f90961264080,0x1910710718403034,0x1707109703010780,0x9173096181981f07,211394169136]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 48 [0xcb49710547ad6497,0x710c953649710546,0xad4368105364910d,0x810528ad43710528,0x439ad710524369ad,0x67105246aad71052,0x243625d8105bad43,0x6d810543625d7105,0x524346d710524364,0x3ba71052436ba810,0x81052484d6710524,0x4365c810c924364a,0xd680524365c71052,0x5243cad7105243ca,0xad71052436dad810,0x5c6d4367105243d,0xad368105ead43671,0x10524fad3710524f,0x30bd710524360bd8,0x71052461bd710524,0x435d3681052bd436,0x68105435d3671052,0x2436ea83bd105243,0x810524351e68cc10,0x347d681052436a8d,0x81054bd436710524,0x2d4367105282d436,0x80524364a7a81058,0x543669810524368c,0x8101924364a81019,0x4368c7105243631d,261]
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 736 [0xd109313130910109,0xb3f35313091309c0,0x313135493149351c,0x639606081960139,0x9190195049190195,0x6019649019650100,0x6194919650491939,0xf656819019606019,0x6a81f49a81f49a81,0x197601964901909,0x49b81f6490949619,0x759390b81f49b81f,0xe1de23f37539e1d6,0x2009e1d239590739,0x9147470e1d6e23f5,0xf6e13f25e1d50355,0x40aa56d0d5926b2,0x2fbd2f07b2f26b2f,0x73f0aae0dd0d52cd,0x59d72f0959783f1,0x515ea3f59aa59559,0x5aa5542faa69cb3f,0x206f13f025aadb3f,0x3f0aa56e0d597b2f,0x515595591fb3f4eb,0x5542f0542f0aa569,0x3f52025aa0c3f5aa,0x5955955987e81ff2,0x81f503594d59e81f,0x3fdb3f309381010e,0x438013a4d03080c,0x4120415060694d14,0x40ea0b3f05941040,0xea2c3f0591c3f140,0xd033f52009f81f15,0xf81f595598f81ff4,0x6159398183518535,0x3615185313830183,0x5393615910351351,0x1803513615313713,0x5980938135918359,0x209230d62031313,0x30d25260930d2092,0x930d2509230d262,0x39f1d65212030d26,0x92f1d239272f1d62,0x6096f1d092f1d650,0x391f09391f609609,0x491f252491f62620,0x902196267491f262,0x1f62619019019720,0x4120591f2591f259,0x1930502400941020,0xf149091910191010,0x3910691f1508691,0x791f60502009691f,0x273f7791f1490ca0,0x2841208791f03910,0xf152109403910420,0x891f1891f161891,0x10091673f71c1498,0x1498091c01c01c07,0x8501c11c373f11c,0x1096202023032032,0x3101913010320195,0x290290302024902,0x30626060290a91f2,0xc02c03b4d22c202c,0x40583c3f0591042,82193665117667986,54029233099553]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 48 [0xd436810194364a7,0x50d105243681052c,0xd43671054366a698,0x710527b4368105c0,0x525bd36710527b36,0x1e86bd1052436810,0x243645d810524366,0x681052d936698105,0x52d93671052d943,0xa36710521a366981,0x105243671e810521,0x67bd8105243681e8,0x524366d68105243,0x68bd810524366d71,0x1052438bd7105243,0x8b4368105249bd67,0x36710528b3671052,0x5abd4367105213d,0x4367105293d43681,0x10524357d710593d,0xc2d9371052491e37,0xa7105ec21a37105e,0x243a1e710bbd243e,0x988b1e1052437105,0x5242b740d05243a,0x9840d052438740d1,0x9b43a9710529b43a,0x971054357da97105,0x2c1e4371054357d4,0xe71054325da97105,0x435d3a97105243d1,261]
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 648 [0xd22c22c325625962,0x9109132020092cc4,0x2190303523230590,0x265b3f4204040429,0x3024902604020dc,0x3212029722902907,0x9009321359e72f1,0x1060906091349090,0x9009191035035030,0x56091290c91f6560,0x50357b3f6c91f656,0x91f656809c91f656,0x10d91f58d91f658d,0x5154fb0641040410,0x7171e91f1207e91f,0x8038096128e91f51,0x804041f930130349,0x940429042907040,0x3010306181830280,0x15c3f4c3ff919038,0x3f553f3413fe03f0,0xc3f6c3f1f9f91f75,0x49038f9f91f40107,0x40428f91f03f919,0x40429042907040f9,0xf29513ff03f02980,0xf473f802d853f653,0xd020802d40202773,0x61591002d802d002,0x91711a1f15391a1f,0x105d1b95151a1f13,0x59105d10105d1510,0x3203096202005d1,0x50606240d6203013,0xd08b3f240d2040d0,0x2140d0240d050240,0x2d62012d65018c3f,0x12d650212d039201,0x605a1f6060612d02,0xf9c3f2720095a1f0,0x6cc3f1683bc3fac3,0x1950350ea0301030,0xd3ffc3fec3fdc3f,0x6ea6a1f213faf2f6,76181218435013951,0x6a1f601962c3fea3,0x6815d313fbf2f680,98340413781400928,0x1f28a1f28a1f6262,0x28c3f0623c60608a,0x26203c03c023c607,0x1921923c23c23c6,0x419103030919119,0x2040219019202402,0x4090d39040402040,0x90d454040404071,0xc7050d0407429404,0xc150d050d050d016,0x92092050d150d046,0x9491901901963131,0x9206192019219490,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 47 [0x8ca9710582d43a97,0x101943a94a710543,0x93a97105c0d43a97,0x710521a3a971052d,0x28b3a97105243e1e,0x97105213d3a97105,0x51d3a3710593d43a,0x7105251d30b71052,0x1d36973b105251d3,0xcbd0524369710525,0x2a2b7105242b00d7,0x710524cb2b710524,0x2d932b7105246c2b,0xa3710521a32b7105,0x52f1e4371052dbd3,0x243710524302e710,0x5243ebd69812e105,0x3ab710524ab2a710,0x10521a3ab71052d9,0x3a329710524322e7,0x3705243a3e971524,0xfbd43497105232e4,0x9710543490cd7105,0x24349e9715243492,0x43e971c924329605,0x960c9243e9610c92,0x243eae971243ea2,0x442e370243eae961,0x97da152432971052,0x243297a7da05243e,21]
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 374 [0x1910920ba1f10910,0x910ca1f20206203,0x190191019f91903,0x2da1f04020da1f08,0x1960ea1f020ea1f0,0xf060fa1f06019060,0x901920b1f2020fa1,0xa894041907921921,0x4045429140404296,0x1190192821924040,0x1793513513518179,0x4040404309309109,0x413013f92d3f1d90,0x424202428283d3f2,0x7927901959190192,0x9a94a94242404080,0x20294c9229070324,0x3490351351549290,0x4229242029212931,0x5021902019229070,0x5196051921905060,0x1319015303019109,0x605305693f016053,0x3f4d3f305793f193,0xd3f7d3f36d3f055d,0x52f0052f06525598,0xb1f2020125d08150,0xf9d3f125d02b1f02,0x25d65355925d5ad3,0xcd3f293bd3f01935,72780010019508305,0x93f650563b1f0129,0x1954021901952199,18795741586]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 47 [0x2438c705243e97a7,0xe9711924329610ca,0x19243e961019243,0xa27b43710ca241b6,0xa29610ca27b3610c,0x610243fae971243f,0x52431cd70243fae9,0xd93752e105243710,0x10ca521a3710ca52,0x3296971062e52437,0xd705243e96971524,0x32932d7152432949,0x61524329a1d71524,0x4329f9752432980d,0xd437524329f96152,0x5243e972e7105204,0x82e705259d43e970,0x2469d3e9705243e9,0xe9705243e91cd705,0x52492e3705204d43,0x37a7105243a2e710,0x52b2e437e6d0524,0xa3bb71052d93bb71,0x105261d3a3710521,0x3d437105261d30b7,0x5261de3d371052e,0xd37105261d3c2e71,0x261d36973b105261,0x4971057c43a37105,0x57c436971057c43,1]
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 419 [0x1090204046050250,0xd3f0dd3f191a93f0,0xe3f19fd3f019593e,0x3f52b93f5591e3f0,0xc93f024b1f0250dd,0xf5594b1f024b1f02,0x196519ed3f559d93,0xe3f30191015b1f50,0xb1f50196533e3f02,0x1f6e3f5e3f54e3f6,0x8e3f2937e3f0536b,0x2901564e3f2e3f51,0x1f0129015e3f0290,0x193566e3f3e3f57b,0x404042950807904,0xf4d99e3f47940104,0xbe3f47f0f4020ae3,0xe3f0454040ce3f48,0xe3f04504605be3f9,0x92040404605ce3fa,0x3014d3f091926250,0x9519c1d5d3fde3f0,0x94fe3fee3f194061,0xf93fc1d0c1d60d41,0xe3ffd3fbd3f6d3f0,0x4041f3f240f3f047,0xdee3f4046452f3f,0x60d297d3f00a3f46,0x60d460d290e3f194,0x3f4f3f3f3f3460d4,0xf7f3f296f3f1945f,0x3ffe3fde3fc1d8f3,0x1e3fcd3f8d3f191a,0x235d0535d6018e3f,0xd3f1930204046050,72509626487150873,0x3f099f3f9b1f0605,0x605bf3faf3f040ad,0x13a3f0135d040404,0x17901920935d605,0xb1f6523052040104,0x219301949ab1f0a,0x1901922902029029,0x9019792190792192,0x1907921921901921,0x192404cf3f089404,0xfdf3f04191191190,4214515]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 46 [0x4d2e371052432cd7,0x1057c43e2e71057c,0xc437a7da1057c437,0x81057c432cd71057,0x438981052438923d,0x2438943d8105233d,0x71052438972d8105,0x5243898101924389,0x853d105243753d10,0x363d71052438963d,0x105243a389810524,0x94389710543a3897,0x9810543890b71055,0x4389497105243894,0xa8da105243898105,0x1943896105243897,0x96983b1054389710,0x543896971052438,0x3897105438923d71,0x5438943d710533d4,0x897105438972d710,0x438963d753d10543,0x7a7da10543897105,0xd10c924371054389,0x437c4d10192437c4,0xc923a36b71052f2e,0xa6b710524303e710,0x10524313e7105242,0x36b497105243b9d7,0x8102436bfc710c92,1153505127273]
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 627 [0x90192404a9807904,0x4040921911911911,0x2120404004fff3f0,0x24c2b104f274c625,0x704c24c372204f09,0x4f016151302104f0,0x2123034932160330,0x4970a9404f036050,0x90349604f013504f,0x5a504f2724b5a121,0x24b0924b704f724b,0xd804f770d620254b,0x270d501949525922,0x4f29720770d45d5,0x42472122904a9748,0x404a94a94b04f297,0x4a9429804f0424a9,0xd04f24c04f0404a9,0x7422d2972024a954,0x904e04f2972174a9,0x2922d04046291847,0x960512192b202024,0x4f212b2190192501,0xeb1f2592eb1f2b30,0x5d1352204f1eb1f2,0x604f265d23131365,0x26065d265d265d5a,0x4951349090360521,0x3704f49359126303,0x2120421232023031,0x9259404024124121,0x9e04fb04f270d624,0x29520770d59270d5,0xf04a942915242914,0x297046051114f014,0x4f14a940445d0404,0x24295924314f2421,0x921429a9445d2920,0xc24c2b414f24c625,0x3655d13492414f14,0x514f136159123131,0xf24b2313614f49a9,0x2174b24b24b5a614,0xa942914a94b04f29,0x24714f1414291424,0x292124a95924814f,0x421232429a94e04f,0x914f212414124121,0x21c1f120c1f10c1f,0x90192b0621c1f22d,0xf522c1f2522c1f21,0x93513615616152c1,0x51355d5158179354,0x523c1f5a52623549,0x951613c1f523c1f,0x615a14f3a14f0913,0xc1f5955a59351313,0xf04c1f515914f594,0x214c1f55c1f05c1,0x6c1f10902903b14f,36243714]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 50 [0x36b698102436b8c7,0x1052423e37101924,0xd936b710524333e7,0xa710521a36b71052,0x9220d4380c105242,0x71055920d4371055,0xd05243710543e243,0x98105253e4370cd1,0xd43497105220d434,0x10543493cd710520,0x20d4381052463e37,0x20d4383e810573e2,0x104cd220d4371052,0xd4393e7104cd2436,0x5283d4379810220,0x3e88105245cd3881,0x5245cd37105243a,0xc243871052fb3871,0x3798109c2438710d,0x11d4379710511d24,0x710529b43e1d8105,0x56d3871059b43e1d,0x1021d243f6d71052,0x43ea7021d2434a87,0x7d24315d71021d2,0xd8810d8d52438810,0x52436cd7105243e8,0x2a87105e2d243710,0x7105243b3e710524,0x243a4d710524358d,0x38810f2d52437105,0x5243fc8810527cd4,0x5c870c92434a8710,21059]
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 566 [0x24922d2923132132,0x229ac0ac45d7ac1,0xa980790450194a94,0xdf3f0c14f1790404,0xf243491214f014f3,0xf114f2ef3f028d14,0x1301831842924314,0x303030213808618,0x8918313492138163,0x14a3f31361513281,0x93091091893e14f4,0x490181e14f832630,0x1303134981630303,0x3080981790197923,0x6059023030283021,0x9303490181f14f83,0xd6232d4904902025,0x32d599932d599932,0x697659632d501959,0xb98c1f1369171691,0x1209208c1fb98c1f,0x1717131009840404,0x3108010f22f07040,0x22f1014c90801391,0x417901989190980f,0x942044929412a410,0x41b9414141429429,0x817410024f720429,0x414124f24040401,0x4040184d704024f1,0x224f10414124f140,0x1224f229416a3f46,0x924297a3f142324f,0x41324f2119619101,0x8a3f012913102910,0x2912910c90461801,0x4c94127131717101,0x188912919a3f7129,0x3faa3f1294184615,0xc1f19c1f041015ba,0x1ac1f108899c1f19,0x1f091ac1f1ac1f18,0x4091bc1f091091bc,0x2959104189409109,0xf10da3f1294194d4,0xcc1f524f1cc1f424,0x1713010401cc1f59,0x904010dc1f070407,0x624f101ec1f5a10,0xc1f724f1202014c9,0x4f32a4d3524f159e,0x414f4d104d915972,4262719]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 48 [0x43d3e7105243c3e7,0x7101923c43881052,0x3e52437105243e3e,0xa8710524e4d8710f,0x524331d870192434,0x378d7105243f8d70,0x850d052438710524,0x4309d710243fa6a8,0x8710524364d71052,0x10527b387105241b,0x300d7105592300d7,0x7105238cd610c952,0xc0d3a3710524304e,0x8105243a41d71052,0x43a1b7105243a31b,0x37105214e4371052,0x59243bc710527b3a,0x2a7105242a70d710,0x67d24361067d243,0x52437102432abc71,0x1052432a6989cd10,0xa24e71059242abc7,0x1067d242a6105242,0x42abc6105242abc7,0xd79cd105242a7102,0x242a697105242a6c,0x697105242a4a7105,0x55923cb71052470d,0x344e61052434e610,0x4370524354e61524,105779282]
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 490 [0x9229091092914091,0x1713020409109460,0x827922901824f070,0x1f29014242959204,0x259fc1f1fc1f1fc,0xd1f20d1f2820d1f2,0xc4db4d621d1f2590,0x3f424292591d1f32,0xb3f12d1f1061422b,0x24122d1f12d1f124,0x25b3f59424242dc4,0x24f1271301229429,0x41041a9291029c98,0x1290c9036b3f1291,0x291a92941fb46104,0x9070318129129510,0xb3f1291365102912,0x19812961490c9037,0x20192190373d63d0,0x1f50190900919019,0x31913513d1f5d93d,0x1202190192190192,0x930303090092369,0x549190190932b090,0x32b0900919019019,0x6142d11901901909,0x1351517931351351,0x6153513513615616,0x1f50195953513513,0x3135962f1356155d,0x182843283891831,0xc05c05c29105c081,0x42d1531351351615,0xf501913542d53513,0x1355d515817915d1,0xa24f924f15313515,0xf13d24fc24fb24f5,0x5142d13569135962,0x91301831842de24f,0x1817d1ff24f15188,0x8890187d1f17d1f,0x88915c05ce24f05c,0x1404296a89430130,0x9593091c0d091309,0x1195979890597957,1030]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 47 [0x24acd6105243acd7,0x37052434a17d7105,0x238cd49710574e24,0x43710523cb0b7105,0xc9523cb784e1052,0x34a710523cb10d71,0x524394e71077d24,0x243697a4e0524361,0xd1d052434a7d1d05,0xc4e497105243b4e7,0x1052441d49710523,0xb2d498105241b497,0x105243d4e7105243,0x43f4e7105243e4e7,0x10524384d6981052,0x4386d7105243bcd7,0xa705e10524371052,0xc9d5243710243fc4,0xa4d7052435c69710,0x528b35c6052435c,0x396d7052435cbcd7,0xe71052496d610524,0x524325e710524315,0x243710524335e710,0x10524355e745e105,0x4375e7105265e437,0x7da1052441d71052,0x24385e7da105241b,0xd70524347d4a7105,0x524a6d6105243a6,1]
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 379 [0x1579583843458451,0x9030360360209103,0x900919030790900,0x1099d1f093099d1f,0x9310910936091409,0x9301089313093094,0x479579593040608,0x910918910404d94,0x1191193019141094,0x9094124190119119,0x1306119019119101,0x549ad1f654930890,0x949ad1f549ad1f6,0xbd1f094909490949,0x171410703210129,0x9404080894029017,0x470cd1f6034f5200,0x59cd1f5955909147,0x804cd1f5035624f,0xf030098905a05a04,0xb14f009dd1f09724,0x5d0908075d134f01,0x429d94575d575d07,0xd159104d91891040,0xf7989411c3f414f4,0x40d9089419302c3,0xf535135836158094,0xe1f252fd1f583234,0x920e1f520e1f2520,0x9219201924040808,0x9019240409808921,0x1192290229040821,0x4923424080892919,0xd5152d5852d61580,0x52d5852d334f5852]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 48 [0x34a7a710524395e7,0x524331d7a701924,0x1d7a750d052437a7,0x105241b7a7105244,0x43e9d6105243a5e7,0xa3710523cd937102,0x243e4d69810523c1,0x437105243b5e7105,0x1952d93750d10192,0xd4371019521a3710,0x19c5e24371019293,0xd37101952b4d3710,0x5243d5e7101952cc,0x361052b4d331d710,0x2ccd331d71052b4d,0x710524354d698105,0x243f5e7105243e5e,0x9750d10243fa7105,0x52dcd3650d052436,0x36a71052d936a710,0x52441d69710521a,0x16e7105241b06e71,0x5241b64d7105241b,0x42d7105241b69710,0x527b342d7105243,0x27b3610527b36971,0xa71052d93fa7cc10,0x3b2d45d810521a3f,0x5243b2d26e810524,0x369710524336e710,0x521a36973b052d9,17948588021563]
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 392 [0x2e1f091091091091,0x942049502f4d249,0x9009140409402520,0x9531351365129012,0x19824f603e1f5600,0x4029301913e1f50,0x3249020229029029,0x922972027242070,0x494e1f0230910936,0xf05e1f0219019019,0xf06e1f625e1f05e1,0x927e1f07e1f026e1,0x1f08e1f021901901,0x804204028e1f08e,0x301989303c3f1404,0x2490214040792790,0x5909229027240703,0x2904040231309361,0x454434f040290290,0x9491949795795940,0xf028434f09e1f021,0x404634f534f049e1,0x6503091091365091,0x10291301a9734f03,0x1290703fb1291365,0x2903934f834f029,0x9109135096029029,0x9310910913650930,0x29029030411f0892,0x589651ae1f589290,0x79834f534f16ae1f,0xf634f29319119d90,0x9be1f080411f0934,0x9409040948402902,0x9401980841909401,0x19d9403091093091,0x40429889404d9404]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 44 [0x24369710dc243697,0x81052455d797109c,0xd937971052d94379,0x3710521a37971052,0x1a55d371052d955d,0x7105246e36971052,0x9365d7105246c65d,0x10521a365d71052d,0x1a36c71052d936c7,0x10524392d6981052,0x2d9371052d9375d7,0x52d93b3d710a3d5,0xd69810585d2d9371,0x24392d71052d9392,0xd71052d9392d7105,0xd956e371052d9329,0x71052d9366e71052,0x521a3710521a375d,0x10521a3b3d710a3d,0xe369710585d21a37,0xa3d24375d7105276,0x3d71052dcd369710,0x24386e71085d243b,0xcd71052496e37105,0x10524ecd6105243e,0x4fcd3710524352d7,0x710528b352d71052,0xb31ad710528bfcd3,0x7105243a6e710528,4381225885]
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 491) (nx := stop_x_7) (decH stop_P_8 365 [0x4f1404b34fa34f04,0x9410429d34f694c3,0x2804040e34f4a942,0x1044ff34f4040410,0x840404c34fa34f29,0x4d34fb34f292144f,0x20404010408773f,0xe34f404296a89404,0x4f2413f9144f1040,0x404040424242804,0x904081018140404,0x404244f040174291,0x344f492919291949,90117085427484953,0x9401742910140801,0x9313813813615187,0x6c3f1544f444f30f,0x3f13f91d90313813,0x19119301914347c,0x902902404344f043,0x434f40244f22902,0x8940290ce1f0294,0x89404644f040408,0x92404644f040408,0x1190195230910936,0x62d5162d5162d615,0x62d5a919162da951,0xcc3f135109c3f179,0x9891919c3f031323,0x136d910ec3f17901,0xec3f031744f31d3f,0x844f191190190191,0xf2521907903744f0,0xee1f52ee1f252ee1,0x2fe1f8c3f2fe1f62,65055]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 900 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[524,531,534,501,499,472,591,258,574,544,580,564,278,593,600,270],[63,38,71,373,518,75,274,73,184,70,27,34,106,88,36,102],[85,78,203,233,309,354,98,44,77,80,90,99,230,37,55,69],[299,144,400,238,247,40,65,68,719,72,83,103,120,145,153,163],[64,42,76,310,92,96,111,114,148,152,165,186,204,228,244,619],[629,685,67,720,721,726,74,852,82,84,1018,89,93,94,105,108],[128,130,159,172,187,199,200,215,224,226,232,79,248,257,48,49],[54,663,664,684,43,693,59,743,801,802,903,904,955,960,961,965],[966,967,968,969,87,314,1029,91,97,100,126,129,132,134,135,137],[220,156,157,158,162,168,169,170,173,174,179,1346,181,185,188,193],[197,213,217,231,236,239,250]]
def stop_d_9_0 : List (List Nat) := decS stop_W 36 [0x43a2d71052ad2437,0x3610c1d524371052,0x10243b6d610c1d24,0x2469971052436998,0xb710524399a98105,0x243ab99810524992,0x9710524399bb8105,0xc952399710559239,0x99810523c4399810,0x243996a810195243,0x3710524399fa8105,0x5243c6e71052b6e4,0xe6e7105243d6e710,0x105287d438105243,0xa7105287d436983b,0x24d2430a81052435,0x6e710524d2437105,0x52eb430a8105243f,0x430a81052eb43710,0xdd52437100dd52,0x430a810524307e71,0x2d1052437105217e,0x360a8105243f4d76,66852]
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 850 [0x291312a12ae52f12,0x1252120f17120f17,0x121232f52f74b232,0x2162f062f7720f32,0x62ff52f729262f49,0x2720f2297720f493,0x462f717cb7cb1781,0x62f81662f562f7cb,0xb862f7cb7cb17cb7,0x20fa62f3962f789c,0xa60d4920f7920f79,0x2f4e52f146945a42,0x62f34562f8162f06,0x2d62fc62f4494ea9,0xf072f29f62fe62f6,0xf6949694694ea172,0x2f372f4ea6949272,0xea4294ea29624847,0xa4662f14142a70d4,0x2f49772f69672f4e,0x72f4eaa72f972f87,0xfe72f49d72fc72fb,0xb4940ea4ea4eaf72,0x2f49449a94491204,0x1496949d20f49408,0x20fa62f491262f49,0xf182f4969496949d,0x282fd969d9692d20,0x9762f8d912669469,0x49d98382fd9e20fd,0x383e20f22949e20f,0x6262428229382626,0x829229629272f229,0x3849629493232383,0xf52f752949249229,0x72f372f7f20f482f,0x182f492c72fb72f4,0x682f323582f382f2,0x82849f20f4972969,0x362f75f20f229229,0x82fd72f8752d3893,0x23252d8752d752d7,0x2f24922931493121,0x6849629492949488,0x49662d982f684689,0x986b969a82f6e72f,0x2f6862d662d662d4,0x230f494c82f648b8,0x2f496230f8968496,0xd82f23230f49b9f7,0x94f82fe82f269243,0x4924922931492294,0x5050504504694292,0x92f04330f3833919,0xf019019804192f0,0x2f1430f140516933,0x8430f10195169429,0x10513131530f1313,0x83391192f397530f,0x772d072d076972d3,0x9392f09009772d03,0x192f070390903013,0x9009009492f039,0x5592f155b54b5209,0x905a57692f395893,0x502901992d82d392,0x190705056195b056,0x830f6317992f1650,0x830f139195140516,0x152a1830fa92f140,0x510d965139291395,0xd965019570561950,0x92fb92f367010d96,0x2f690465b6d92f0c,0xa2f5030f92f10e9,0x2a2f1a2f195f92f0,0xf0405b3010103039,0x5b01901944a2f3a2,0x9029085802293502,0x140930f105135182,0x2f395158930f5a2f,0x85253012515876a,0x709207a2f2290195,0x19a2f39a30f08a2f,0xaa2f39a30f14a2f0,0x2f51545a30f39301,0x197290a2d75351ba,0x410780d65a050290,0x92f610992f165a03,0xa2f04b2d383c92fb,0xf605ea2f0604a2d7,0x291b2f0b2f027fa2,0x2fa90b2d3b2f2b2f,0x2d690690694c2d4b,0xb2f7b2f206b2f69b,0x90196029829b2f08,732418]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 35 [0xab0a81052430aa98,0x52430abb8105243,0x230a71052430a881,0x7105230a0b710559,0x30a10d710c95230a,0x810523c430a81052,0x30a6a8101952430a,0x1052430afa810524,0xa6983b1052430a8,0xc1052430a8105243,0x24371052430a4a8c,0x710534d43610534d,0x5437d361052437d3,0x5d71027e5243710,0x1052436a98105246,0x2436aa8105246a97,0x43710528a4368105,0x10524365a810528a,0x36f1d810524369a8,0x7100952436810524,0x95243710092436,0x43602d8100924361,4178]
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 988 [0x9705069050107010,0x690d92f19106901,0x626238319ab2f069,0x9622960282822938,0x219303038382922,0xd272397192022938,0xf2d2d6262d2d20c2,0x2d2d2d66b2f278a2,0xf7b2f75690a2f57d,0x72295352ab2f08b2,0x573bb2f750583919,0x7c30ff92f82d0780,0x190196c30f609b2f,0x569581a2f57c30f0,0xf835395805cb2f87,0x30f82a2f92d04db2,72951707310594173,0xb92901970521931,0x806eb2f198508908,0x8fb2f0819019019,0x190b919b91970565,0xc2f26925030c2f03,0x9192293102197051,0x3913979a2f01942,0x9063c2f019092c2f,0xd054a2f4c2f03901,0xf040e30f073902c2,0x92e30f0090090e30,0xf031908027908391,0x2290703925035c2,0x692903902aa2f729,0x177c17691696c2f1,0x7c176c2f697c177c,0x37db3837697c77c7,0x383769db7db7db38,0x37317313db7db7db,0x2f17c2f4240f7131,0x8c2f493490d4146c,0x490d383490d9c2f3,0xb134ac2f190d490d,0x1349049a94bc2f1e,0xc2fa90ebdc2fcc2f,0xd690eb169049fbe,0xeb141eb1019b0d1a,0xd2f169490492d2f1,0xc0d15d2f4d2f0eb3,0x2f7d2f45a4eb1019,0x49d2f1162f062f8d,0xfbd2f44948cad2f3,0xfed2f6dd2fa96cd2,0xf2e2f1e2f0e2ffd2,0x48c649649648c3e2,0x96a96e2f5e2f4e2f,0xfbd2f408c48c48c4,0xf8e2f0245e2d0cd2,0x6bbe2fae2f299e2,0xfc62f4de2fce2f7b,0xe2f60d24ea2f2672,0x6b290202410370de,0xf0e2d5a0f2ffe2f2,0xb3f2f2f2f29021f2,0x12690a21f0a21f06,0x46b301010303240a,0x19b9045f2f4f2f0,0x52a52ad62f56b029,0x93956f2f392906b4,0x290193951535156,0xd9f2f8f2f7f2f245,0x92fb92faf2f06be2,0xf010cf2f1bf2f03c,0xff2f045aef2f3df2,0x303f203f103f003f,0xf403f45e2d040994,0xf29703f603f02503,0xa03fa905a903f803,0x95a290202424b03f,0x3fe03f2d03fc03fa,0x13f113f29013f0f0,0x46b45a029019b902,0xc34146940a180d43,0x7b6503f403f44940,0x13f513f413f6313f,0x40c913f813f713f6,0x3f40c6496496fa2f,0xc4964940cb13fa1,0x9384c13f310c40c4,0xd2fa914d13f3d0de,0x13fe13f3313f7b2d,0xd313772f2592d0df,0xd322912a9023f3d0,0x13f16049d0d3a9d0,0xf6c9303df2df13fe,0x9623f523f423f323,0x1723f8c981818184,0x23f14923f1823fb9,0xf1ba0c918181019a,0xf1c9c23f140c9b23,0xf9e2f8e2ffd2fed2,0x8513f413f703f603,0xd23fbac903de9f2d,0xe62f033ff23fe23f,0x1818c2f0b2f8872f,0x3f233f133f8bac98,0xf633f533f1433f33,0xfbac9933f833f733,0xf1bac9181b33fa33,0x18c9d33f1bac9c33,0x91019514f33fe33f,0x3f140c9043f1ba0c,0x1c91b2f8f62fc914,0xf1343f243f8bac98,0xfbac9643f543f443,0x43f1bac91843f743,0x3f83c9a43f1bac99,0x3f19cc9134c43fb4,0xf43fe43f160494d4,0x496153f053fa909c,0x19b91253f89c818,2497]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 32 [0x24367810524302d7,0x2437610243677105,0x2437391052436810,0x7105243679839105,0x5ec246710524379,0x52467105243ab681,0xb71052436bb810ca,0xc1052467105246b,0x524687105243688,0x24368105243a3681,0xb810559436710559,0x5243649810524360,0x3d36810543649710,0x10c9524368105247,0x36ea8105243610d8,0x8da1052436810524,0x23c436810524367a,0x3671019524368105,0x10524366a8101954]
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 1512 [0x84353f19cc914158,0xf553fe0d319c1019,0x3e936938753f4653,0xf22e2f0e2f14853f,0x3f03df2d3813f613,0x972f2592e9f43fe4,0x3f3e9a53f953f313,0x3fd53f3212c53fb5,0x3f063ff53f3229e5,0x3e925912e9263f16,0xc903df2de9ac363f,0x63f563f463f953f3,0x63ff53f863f763f6,0xb63f3e9a63f963f0,0x2fdc2f3d2fcc2fac,0x3fbe2fae2f3e2f1e,0x93913f713f903f80,0xfe63fd63fc63face,0x2b2f3a72f072ff63,0x3d2fcc2f073f9c2f,0x73f273f173f3ace9,0x73f673f573f473f3,0x73face9973f873f7,0x73fc73face9b73fa,0xe93b2f3172f89e9d,0x3fe73f379e9dc2f3,0xe9283f183f083ff7,0x3f79e9483f383f79,0x2f4d2fa9e9683f58,0x594a03fce2f7b4ec,0xe23f423fd23f323f,0xd63fc63f59053fa9,0x947b423d13d99fa,0xa83f594d2fa9983f,0xd83fc83f99fab83f,0x93ff83f4e83f109,0x9fa59293f4193fa9,0xfa944f2f094393f9,0x9793f693f593f493,0x9fa4309893f99fa5,0x909fa1a930910935,0xf59994b2f09413d9,0xf4109993f9909ec2,0x9fa59c93fb93fa93,0x95e93f45094d93f9,0xa3f99fa0a3ff93f5,0x309109359fa43091,0x2a3f0923d99fa159,0xf5a3f7b44a3f3a3f,0x48a3f203f7a3f6a3,0x3fba3faa3fa99a3f,0x9ea3f1da3f593ca,0x98a0b3f3fa3f591,0x7b4fb5d2fa99913d,0xf523f594b03fde2f,0x53fa9033f623ff23,0xd998af63fe63f591,0x91b3f0947b423d13,0xa3b3f2b3f595d2fa,0x3fa95b3f4b3f4998,0x3fa948a597b3f46b,0xa98a59ab3f9b3f8b,0x3f43a33d098a998a,0xf4509eb3f5db3fcb,0x93096a53d43d7fb3,0xf591093c3f12c3f5,0x49923d098a8934c3,0x3d409fb5999c2d09,0x3d5948a5983d73d6,0x498a998a998aa3d9,0x3f1bc3fac3f69490,0x41b3f983f0150f07,0xfcc3f1150f10191,0x592f0d3862618315,0x383f0d8383438312,0x6dc3f3f0d31272f8,0x9f0d3a9f0d322962,0xc3f189953f134904,0xf12b3fa83f0871fe,0xd3f1019140d3ffc3,0x3f3d3f12d3f871f1,0x3131313131871f4d,0x1c31604931311c31,0x301c693130492590,0x9e0d11c102915d3f,0x490496d3f11c1418,0xb3fb83f01ca53f13,0xe2f41c10197d3f13,0x173f3133f83c03ff,0x9d3f48d3f699901d,0x1d38cd3fbd3fad3f,0xd1699901d3836940,0x99699901d1699901,0x9094a2ddd3f24109,0xfba3f2109ed3f129,0x626a0d697a383ca3,0xf273f2243f233f62,0x4993fc83f997ae73,0xd3fdc3fa0d6b2f69,0xa2627a26266947a5,0xd3f997a23997aa97,0xe3f991e3f0e3f41f,0x3f4e3ffd3f13e3f2,0x3f8e3f7e3f6e3f5e,0x9d03f0f2f4697a9e,0x53f333f723f023f6,0x83f997a373fb53f2,0x3fce3fbe3fae3f4d,0xf3f47afe3fee3fde,0xf3f3f3f2f3f1f3f0,0xf3f997a997a5f3f4,0x4505a069069407a6,0x3f0caa966f2f1f2f,0xca473fc53f343f43,0xd2f469034b3df73f,0x4a4b3d606068d2f7,0x4147f3f14b3d3014,0xe2f49b3d41901960,0xf8f3f1245e03f074,0x3f40a083f573f9f3,0x72f63d4b3fa93ff8,0x60d2147b2f2b72f3,0x9d3f20a1691370d1,0xa11d127f3f14ae3f,0x20a1c3d0c3d00a14,0x10acf3f140abf3f1,0xfdf3f4f03f25e2f4,0xf29533f12ff3fef3,0x2f5b3f093f40a673,0x4f248b2f2c72f47,0xa291269104f3230,0x2911d4abe3fad3f2,0x298282c3d2c3d20a,0x3304f204f10a2292,0x3f40421d10a180d4,0xd183f773f1682d01,0xd1421d1619b2f421,0x697a95a021d1421,0xf49306934925a043,0x4a30130419f2f8f2,0xf2f0494d3d404f04,0xf633f027a13f4052,0x4a283f873f29443,0xd0242473db93fa9,0xbd3fa94a2902c0db,0x29101411d124ce3f,0x4f604f024a29b92,0x2697804f24a02927,0xda04f2323904f243,0xdb0d22982820a11,0x92b13f43f2f241bc,0x3f44a973f29733fb,0x3ffc3f29426b3f19,0x4fde3fcd3f24a7d,0xf404a229229c04fb,0x3014ff04fe04fd04,0x36934e3de33f823f,0x14f14e3d3034114f,0x434e3d414f314f32,0x76e2f49e3d30193,0x4f189d53f165113f,0xbc814f714f614f51,0x83d7b3fc93f293f2,0x9914f81818d72f48,0x4b04f121ee3f8bc6,0x81b31f0b31f0bc31,0xf19941bca14f1bc1,0x4fd14f1bcc14fb14,0xf14818024ff14fe1,0x13f40431d224f124,0x8431d89e53f892d2,0x31d14c04f1431d81,0x4f424f324f331d14,0x131724f369624f52,0x41da24f924f3824f,0xf923f360494b24f3,0xd3f303459041df33,0x1432020fe3f341d0,0xdc24f341d0193029,0x9743fa33f0244941,0x2f4f50f383fa73f2,0x9020245203f054f,0x141960a2d434f50f,0x4f50f4301429d3d4,0x43439e24f439d24f,0x4f134f4034f1f24f,0x33f024494cc34123,0xcc483fb73f2843fb,0xc090202d93f393f4,0xc334f4cc0cc0604c,0x90f3d3131349049c,0xf3f3f3d313134925,0x313f3d3810291310,0x389f53f16049f3d1,0xd8b3ff93f593f6da,0x3f8da81818184993,0x1019434f14b9161f,0x34f1da534f16da18,0xb961da734f140da6,0x693f6da389063f86,0x8da1d3f8e72f9b3f,0xf8da86da834f2f3f,0x3f869313691da934,0x4b34f12b14a34fb4,0xa902b89163f16049,0x82b818496a3d0a3f,0x62b18019b9163f3f,45888753]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 35 [0x2436fa81054366a7,0x6983b10524368105,0xc105243681052436,0x43a3810524364a8c,0x5ec243498105ec2,0xc243810524337e71,0x5ec2437a8da105e,0x47e7105ec2436981,0x10524394d7105243,0xd4371052d4d43a98,0x52457e3a981052d4,0x67e710bbd5243710,0xd105243a98105243,0xe1d740d105243740,0x105242ba97105243,0x3a988105243aba98,0x105243a3a9810524,0x349a981055943a97,0x81054349a9710524,0xeaa981052473d3a9,0xa105243a98105243,0x3a97105243a97a8d,0x10543a96a7101954]
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 858 [0x3f86b961d34f8698,0x72fab3f793f62b26,0x82b862b4f3f82b8f,0x4f34fe34fe0d3693,0x4144f104d181044f,0x9259004d31349049,0x915f3f304d313134,0x159404904d313102,0xf199560f583fc73f,0x560f15914046a244,0x44f1419604f13199,0x309991990560f143,0x3f3a3f0309693099,0x644f544f444f044a,85713868953025853,0x3fc33f05940412c3,0x992c683fd73f5994,0x590094041a3f893f,0x704fbf3f0992c090,0x4142cc34f534f02c,0x89363f160492c02c,0x4f179944f299860f,0x1899860f818479a4,0xb44f8419c24f1213,0xd44fc44f3860f141,0xf054f369f44fe44f,0x4f13354f4254f154,0x6151d654f554f345,0x9951d043fb23f360,0x206f3f99351d3034,0x3334f99293a14f20,0x1d43051d934f634f,0x190190754f196065,0x191b0202854f192,0x6939531340156929,0x9202502901951515,0x1040629105010401,0x9590902009639010,0x9593aa54f954f00,0x1b60f13138090090,0x69b60f101931313,0xd3134013c4050504,0x61d061d0cc3f6961,0xf161d030361d1010,0x2490490491940ac2,0xf5190191b0101019,0x39290ac2f354b082,0x9019395135145151,0x9049191015040502,0x9010191b01019604,0x1019514b54f18161,0x8d60fc54f140d60f,0x164d54f1e60f1415,0x2fbc2f0e60f10198,0x4f0090090401dc2d,0x2f090490dcfb03e5,0xa09f54f5902d2fbc,0x40dc0309909064f3,0x3a13a10dc0504050,0x151991dc130130dc,0x91090493a14a0f14,0xbc3f6914a0f10190,0x169f54f1070f1d91,0x131381070f101969,0x18032591170f3862,0x10291318383170f8,0x923a99fb093a170f,0x64f2012fba949204,0x9a0d69ec303264f1,0xfe54f3aec2626269,0xec202030a0d69064,0x40ec033aec0ec060,0xb019649049854f19,0x171410a119010191,0xb229131ab2f182f2,0x470f0470f0370f11,0x30194a754f0370f1,0x192c0db0d019490,0xd464f364f190191,0x3201940404ac0db,0x9229122922910123,0x91931564f0301b02,79101499075014708,0x193b54f03031764f,0x9019030864f19130,0x1920401050101941,0x1040390101949049,0x570f964f49103049,0x70f009020570f040,0x1019a64f81691815,0xf81670fb64f1670f,0x770f10198181c64]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 34 [0xa94a8105243a9698,0x105251d437105243,0x52377e6105251d36,0x24371087e5243710,0x105242bbb7cbd105,0x43a32b8105242b87,0x8105592432b81052,0x32b4981052432b0b,0xda1052432b810524,0x432b81052432b7a8,0x52432b6983b1052,0xe24371052dbd4371,0x7105243ebd710597,0x243ab88a7e105243,0xb8105243a3ab8105,0x43ab0b810559243a,0x8105243ab4981052,0x3ab7a8da105243ab,0x3b105243ab810524,0x43a38105243ab698,0xca524349810ca52,0x43ea710c9ca24371,68770]
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 790 [0xe64fd64f03fb03c0,0x90970f0990970f,0x313f64f03970f009,0xf274f01174f074f0,0x64f030a70f030a70,0x569282f5692a70fb,0x39583474f374f569,0x29019395835155b,0x474f5e92f282f695,0x4f39b70f38339583,0xf39383b70f674f57,0xf7c70f383697b70,0x102931303c70f7c7,0x9d70f1313d70f313,0x5242524214d26266,0x9909774f6a14d262,0xd123123236a14d12,0xf101931831313814,0x9d92d92693c2f70,0x9996971d28210912,0xa71d26271d262646,0x5b63671d236a71d6,0x24d6464374f6d936,0xd62624d60874f636,0x2725224d61961624,0x21382f2304f290a1,0x229122912293974f,0x681d161619f3f629,0xd616d981d164474f,0x723281d1681d1681,0x52296a74f2323252,0x229122902294a272,0x93252d9294242529,0x962629d92d92902d,0x62632d93d9392d90,0x2020924242390092,0x9574f0095909209,0x9109492990910974,0x6a09109121619610,0xb74f093093099909,0x959d74f609c74f2,0x95999097409674f0,0x9590094927774f0,0x8e74f58091090090,0x801939581f74f395,0x40380f1019514085,0xd894858380f084f1,0x34db91684184f834,0x834d8284f1634d86,0x80f79879580f2626,0x927983580f798795,0x2626259229382125,0x52f092dc3f828626,0x4f64ca80ca659092,0x44d62644d60ca4e7,0x821321244d619616,0x291229123384f229,0x61654d1631861292,0x23254d1654d1654d,0x9027252296232528,0x792960292291229b,0x2322962629247950,0x2602626262632428,0x592590252f009626,0x816179880f091420,0x880f795912161959,0xf259798609860359,0x64d59584f6590484,0x4d284f5905942059,0x9795964d064d0596,0x4f19140301606795,0x4784f1944d01068,0xf29150301219884f,0xa84f012fc3f02984,0x70c84f29529b84f,0x80f314181829d84f,0xf1712b1f02b1f0a,0xf094ff84f1e84fa8,0x93400d3f31013a80,0xf3194fb80f301902,0xb80f394f294]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 38 [0xa52438105243b7e7,0x10ca52437a8da10c,0x243fa71019ca2437,0xd71052fbd43710ca,0xa52436981052430c,0x43e971524329610c,0xe43705243e961052,0x105d7e24371052c7,0x524371052e7e437,0x8810524315d7e6d1,0x243a3bb8105243bb,0xb810524349bb8105,0x43bb7a8da105243b,0x7105243bb6981052,0x5261d36105261d43,0xc243710523f9d610,0x38971057c4361057,0x4371054389610524,0x5243a36b8c4d1052,0xb8105592436b810,0x2436b4981052436b,0x6b810c92436b7105,0x2436b7a8da105243,283202684678405]
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 831 [0x6939531494f51569,0x9020502901951515,0x4694f04c594f0950,0x1040301009105010,0x974d090200939010,0xf18894f094c794f0,0x1c91019994f181d3,0x94fb94f1a94fc80f,0x4fe94fd94f3c80fc,0x4fd80f10193131f9,0x9d80f2a4f1a4f10a,0xc91019a84f151406,0xe80f3a4f140e80f1,0xf1f80f1415169169,0x19b84f16916944a4,0xa4f5a4f009f80f10,0x7a4f0913a4f03016,0x4c8a4f09f9090590,0x4faa4f522f9a4f09,0x2f313522f1ca4fba,0x4fea4f522fda4f33,0x84f1784f2d3f69fa,0x332f194f3e84f13c,0xa4fa94f1794f594f,0x6913138a4f1332f0,0xf013a4f040505040,0xf03d3f698b3130b4,0xf694f4c8b294ff84,0xc08b1a4fb94f0894,0xb4c3138b19a4f014,0xf3b4f2b4f1b4f698,0xb3136b4f15b4f4b4,0xd84f1884f4d3f698,0x4f18b394f3094f13,0x7b4f53538b2a4fc9,0x3893135301939531,0xf140290f10295140,0xf1019313290f8b4,0x6d3f3390f131339,0x90f053409b4ffc29,0x158590f313ab4f05,0xf1019091236a0f14,0x29382059279fc6a0,0x3f32326262626592,0x13016590a900925d,85587703518749076,0x927d3f0219219b93,0x1920301030101961,0xb96049610303010,73623437271429634,0x9cb4fbb4f0591303,0x5905905905905902,0x9eb4fdb4f5690590,0x93958951fb4f3958,0x1c4f50c4f6958901,0xc4f79690f8939589,0x89697690f893c4f2,0x4f169790f897790f,0xd10195145c4f4c,0x4f14000d6c4f1790,0x9c4f18c4f6900d7c,0x1bc4fac4f7900d89,0x900d89cc4f17900d,0xffc4f5ec4f4dc4f6,0x4f795c1d4f8940d4,0x695d4f4d4f3d4f2d,0x8d4f17d4f6d4f691,0x5c89bd4fad4f9d4f,0x1d4f89dd4fcd4f79,0xe4ffd4f1795ced4f,0xe4f695c89791e4f0,0xf895e4f4e4f3e4f2,0x97e4f6e4f795ced4,0xf8e4f795c8969896,0xe4f2626695c899e4,0x4f7942579a90f89a,0xf5d4f79179a90fbe,0x4cace4f6ca6caa90,0xd4f64c4f064db4f6,0xf368626b90f7d4f6,0xf619cade4f616b90,0x328d4f1217252b90,0x9123fe4f2ee4f291,0xf4f6129229328122,0xeb4f684d36816310,0xd61684d69d4f1614,0x251f4f23284d1684,0xf027252293282623,0x912bd4fad4f295c4,0x4d8748292292f4fb,0xf4f21de4f6ae4f89,0x3f4f879279294d32,0x25294d84f4f1294d,0xe4fcd4f29ac4f024,0x9626296247950798,0x3282626324239230,0x4f2bc4f024239009,0x86590926099e4fdd,0xbe4f8a4ded4f1d4f,0x4d36a4d5f4f8b916,0xa4d86f4f16a]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 33 [0x6b6983b1052436b8,0xc105592438105243,0xf7e70c1052434980,0x105220d437105243,0x4308e71052433cd7,0x7105283d43881052,0x438f4d8105283d43,0x8810524387981052,0x11d243710511d243,0x881052438e1d8105,0x529b43710529b43,0x43881052438f6d81,0x21d524371021d52,0x4388105243815d81,0x5592438810507d2,0x2438810524349881,0x8105243ea8810c95,0x952438810523c438,0xa881052436a88101,0x52434a87105243f,0xe5243710524300d7,4120]
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 840 [0xf109174092c4f009,0x7f4f591790959fd4,0x3097909121609591,0x4f20935d4f8f4f09,0x9798609af4f6099f,0xc4f00974093c4f00,0x59091e4f0e4f596,0x9596f4f009594f4f,0x4fad3f9d3f209790,0x4f229639729723bf,0xef4f229120df4fcf,0xff4f229622912339,0xfbd3f005f2393397,0x205f105f2297cd3,0x405f515692305f29,0x2901978756939538,0x5605f45505f46950,0x5f105fdf4fcf4f4,0x5f705f83491d382,0x3839991d89905f38,0x16991d9991d9991d,0x1693a0a0f1415169,0xf13a1019305f169,0x9313fc313131380a,0x243971a0f5903101,0x260e3f2b4d20a05f,0x2b4d2b4dc05fb05f,0x739290dd3f757b4d,0x97515351d05f3975,0xa2f0962624502901,0x21e3f09200972398,0x5f2093a091095909,0x15ff05f5927609e0,0x5f594a05f993f090,0x990953d43d215f11,0x959095909262609,0x6c26a21215f115f2,0x926923c3e3f2e3f2,0xed3f126c26c26c00,0x1019514066c1323c,0x999096c13c6c13c,0x20064f0959620999,0x9415f315f5910949,0x20959090090fd3f0,0x415f315f53d43d21,0x5e3f4e3f2692420b,0xa12420b20b20b259,0x4f164f2ca3fba3f6,0x2626524252420b26,0x212329953d43d20b,0xb6a0b2626a0b321,0x627515f2fc2120b2,0x615f209209280962,0x592590926e3f093,0x67e3f210d38615f2,0xd715f6210d59259,0x4815f18125969231,0x310d4c110d101951,0x30926267910d1691,0x3f09915f59120092,0x312592592590928e,0xf9e3f27a0f915f59,0xf27a0f26b15fa15,0x272392593623237a,0xd15f239c15f2063d,0xe15fbe3fae3f2c4d,0xd2c4d2c4d0727269,0x239025ff15f239c4,0xf2d4d262d4d2073d,0xd4d2d4d27de3fce3,0xf289282083d27239,0xe3f2e4d225f28125,0x6e4d425f325f626e,0x4d625f27e4d525f2,0x5939825f725f23e,0x26262592293815f2,0x60252f029fe3f626,0xf205931212325932,0xf2ba0f260f3f2ba0,0x93d67959ba0f925,0xb25f68a25f689686,0xc25f2f3f1f3f6a1d,0x6a1d6a1d2925f669,0x1de25f61aa1dd25f,0xa3d61035ff25f68a,0x135f6f4d626f4d60,0x4d235f4f3f3f3f67,0x9435f335f23f4d6f,0xf269205d31205927,0x3f205d267635f535,0x93205d205d235f5f,0x920972736936925,0x3fa0f3fa0f3715f2,0x3293525f26266f3f,72344600832889439,0xf70b0f301010305b,0xb0f874f608d2f7d2,0x19019835f735f70,0x1b0f71b0f1780b0f,110839]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 37 [0x523a371055923a37,0x810523c43a3810c9,0x3a36a810195243a3,0x105243a3fa810524,0x432a7105592432a8,0xa610559242a71052,0x55924370d8105242,0xd6105592470d710,0x1055923497105247,0x5243710559243698,0x710524338e71028e,0x24317d748e105243,0xd7105592434a8105,0x58e52437105243f5,0x349810523490b710,0x243cb498105247ad,0x3498105243cb7105,0x77d524371077d524,0x349810524368e710,0xd1052437105278e4,0x349710524327d7d1,0x5234910d710c952,0x349810523c434981,0x5243496a81019524,16]
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 739 [0x172b0f7f3f1735f7,0x2b0f172b0f935f17,0x71715dde4f1835f7,0x4915d1715d1715d1,72903325063891488,0x35f1961901910193,0x890161901901910a,0x989016194b35f041,0x5fd35f0c35f61901,0x49194045ff35fe3,0x190190194929ca49,0x45f2913210a12572,0xd29004f125582f21,0xd454522912291225,0x5f345f1323216960,0x5f242a893545f244,0x170d60d454c15f64,0xfe4f291384f974f2,0x2914e15fbf4f242a,0x52a229745f122a12,0xf16925d004f1582f,0x1395139513929845,0x945f974f170d4545,0xf42ac45fb45fa45f,0x2a1451451e45fd45,0x2a055f142af45f14,0x2f2292a20a121725,0x29125d2104f12568,0xf1682f5229122912,0x395139292a25d104,0x951351d969513951,0xb0f155f1394b0f13,0x57255f54b0f13134,0x263d05122911d17,0x5fbf3f04935d0739,0x35d155f009f45f74,0x9355f835d035d490,0x55f5c93951395186,0xf130585555f39744,0x6b0f5184655f16b0,0x26b0f17b0f07b0f0,0x6913855f1755f091,0x7f9393c15f395139,0x20cf3f3945d39130,0xf745d101045d0709,0x291307039245d955,0xd29023055f2a55f,0x29955f0729303902,0x1d361363616980d7,0x1d17b1d616180d7b,0x755d718b1d6b1d7b,0x55f155d755d755d1,0x5f4904982d0935fb,0x17db0f17db0f04c5,0xf49229494b25db0f,0x32949291b0272904,0xb02422949255f525,0x425492a04f492291,0x2327214912449325,0x5fd55f2424b32121,0x499f2f8f2f252402,0x55f255f492a74f29,0x94b4929f55fe55fc,0x51229305024b2294,0x513051829029191,0x40eb0f065f1eb0f1,0xf395158eb0f165f1,0x5250301251587265,0x20404f2292019501,0x25f39339ff4f09,0xf39fb0f365f7fb0f,0xf535fb0f39301465,0xd3d7535154f9565,0x51e55f5029019729,0x92f4fb04f1758951,0x92d2665f15395122,0xc04f170c0f14f55f,72903333430366761,0x5f19b91901912293,79096186863139315,0x901b919705b93017,420188568]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 38 [0x4349810524349fa8,0x5243496983b1052,0x94a8cc1052434981,0x5243aad71052434,0x325d7105bad24371,0x710524384d710524,0x5243fc710527cd43,0x43710c9524369810,0xc92434a7cc10c92,0x24370c988e524371,0xc952435c798e105,0x52435c61052435c7,0xd2437105243a8e70,0x71052ead437105c6,0x2bd24371052431bd,0x4371052435d37105,0x105243ea83bd1052,0xea7105243ea6983b,0x10523c438cc10243,0x6a8da101952438da,0x5243fa8da105243,0x43710524347d7da1,0x5282d4371054bd2,0x437a810b8e524371,1069628]
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 727 [0x705865f765fa35f2,0x4900902919219219,0x2965f0604f19719,0x5d07390273d07019,0x7365f065d4900906,0x901265d065d704f0,0x3019012790139198,0x29070392503a65f0,0x2465f7293065f02,0xc0f31014f3729039,0xf3019730114f372,0xc0f3b65f214f172c,0x4f03c0f173c0f173,0x4c0f897c65f49301,0xf3664f0414f314f7,0xc0f89019897174c0,0x5d8781614f854214,0x5d914f85125f8427,0xd65f1275d1229167,0x13614f14904975d8,0x513140325f806c0f,0xe65f1406c0f13919,0x14189f65f1816c0f,0x782f494075f1c1d,0x80c1d3f4f149cb2f,0x411f0c1d151425f,0xc1d175f1c1d1411f,0x1e65f07390283d0,0x5f4f4f049d1d275f,0x1d0d1d490d1d09d6,0x173918d1d375f07d,0x4074898899c0f739,0x7290a14f3971ac0f,0xc0f175f39739525f,0x739718ac0f39739a,0xa395139859a39571,0x5f39515171857399,0x391e65f398939312,0x7870920b14f399a7,0x5f0179a0730d625f,0x75f9a79b0179a137,0x1675f30d575f3984,0x1c14f8579a719b39,0x4f879a15175179a8,0xdc0f1787dc0f8102,0x124f1db2f7dc0f87,0x17296913875f775f,0xf17ec0f17ec0f17,0x29224f131024f2ec,0x8343fc0f17fc0f17,0xf3420d0f731624f3,0x4929349724f35825,0x24f160d0f3490d0f,0x5161d0f8913975f8,0x1401d0f139195140,0x4f61d0f89189a75f,0x4f924f63b75f6362,0x15462d0f6864f0a2,0x75fc75f0402d0f89,0x901989058950504d,0x790920b24f22d0f8,0x91793d0f0825f393,0x91959793d0fd75f7,0x3019590e75f5917,0x59739593d75ff75f,0x9059490490590590,0xd0f20c24f2791395,0x9234d0f019732324,0x196029047910791,0x196191050104019,0x85f201964010501,0x479507919405185f,0x285f391397229192,0x920f24f785d3391,0x5d385f785d085d07,0x3585f485f034f128,0xd0f139176d0f2691,0x3685f23396d0f176,0x1d2964f0234f134f,0xe1d07e1d3391397e,0x18d0f178e1d0e1d7,0x28d0f49a398d0f39,0x202590493010103,4806914]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 39 [0x6a7a8101952437a8,0x5243fa7a8105243,0x3c8e7052434a7a71,0x71053ad243710524,0x923c437d8e105243,0xd710523c43698101,0x524e8e38105243e4,0x7101952438c81019,0x192436a71052438c,0x4371019524369810,0x192434a7cc10192,0x331d8f8e10524371,0x524331d71019524,0x436a810524354d71,0x52c0d4371052c0d,0x6a81052409e36a81,0x105243750d105243,0x6a7105243b3d750d,0x52436a69810243fa,0x431b71052441d610,0xb437105241b61052,0xd3610527b3610527,0x6bd105243710525b,0x43fa7105243fa698,0xb105243b2d8cc102,3]
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 825 [0xd0695d3901010406,0x85f01a95d785f095,0x49610403901095d8,0x4985f0ad0f06ad0f,0x2104039079ad0f06,0x39b85fa85f259049,0x70599b202bd0f040,0xb274d9b385f79a9b,0x7290334f274d9b79,0x13131374d9b785f0,0xf1019313131dd0f,0x2293c85f1882f5dd,0x912513951395891,0xed0f179179193179,0x5f30fd0f18130493,0x189189d85f101992,0x3f85fe85f059fd0f,0x9059059059301791,0x8461059010105900,0xf846f1d8c9816985,0x25f8f1d81a82fa25,0xf16f1d16f1db916c,0x191019506f1d8095,0x91061940b9190190,79199301385853185,0x834f434f39530154,0x95f4f994f29a64f0,0xf18539501951513,0x1e0f1019295f81e,0x189495f395f0693d,0xf6f4f534f002d790,0x2d002d002d09095,0xa11a1019391802d0,0xf595f898893e0f11,0x934f634f6140d695,0xd25f1a40d6b64f0,0xd3785f1a40d39039,0x4019840d1a40d040,0x795f081a05e0f151,0x13b063b4011a895f,0x5f08a25f63b103b0,0x50b95f5a95f0499,0x13b301791a74c95f,0xe25f1a0960734f6,0xb10103b0885f1a3b,0x8138584613b1a103,0x16b43f035f846a5d,0xd95f16a5d16a5db9,0x194919619408a5d8,0x34f3e95fc82f5190,0x5f3929c64f0d34fa,0x93951351893951b3,0x1961910156502901,77355685043606672,0xa0960b34f612d064,0x35f63f95f6135fa,0x5040985faa12d03,0xa12d0a5f295f0504,0xa1aa10590791a5fa,0xf17412a5f5812da,0xf1ae0f10198aa1ae,0x490a5f1be0f13d85,0x19235f30be0f130,0xf06a3d079aabe0f1,0x90b5d89014a5f3a5,0x71a5f0b5dd95f05,0x35f69b5d0b5dc34f,0x5f79de0f89765f1c,0x5f179de0f1a85f08,0x16935343de0f895a,0xe82f435f342ab893,0x2abd94f31e0d1c2f,0x32291d35f535f379,0xf36a5fab325912ab,0xab89d94f31e0d7a5,0x865f1e35f8a5f379,0x89b85f185f79ab89,0x2f5ab899a5f179ab,0xf20e34f3aa5f53f8,0x951045f392989e94,0x5019395895143958,0x4f31f34f3ba5f539,0x5f635f379c5d89f9,0x179c5d1395895104,0xc5dda5f89c5dca5f,0xf0f170f0f31044f7,0x920144f20f0f8970,0x91f0f03435f23790,0x179101f0f794057,0x5f0591a011f0f797,0x9059059179fa5fea,0x7ca5f09a5f5a5f5,0xa5f3979590592f0f,0x193123f0f12791d,0x309109040933f0f1,0xb5f1419091091094,594064]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := decS stop_W 33 [0x4319e8105243b2d7,0x10524345d83b1052,0x369710524345d73b,0x10524329e73b0524,0xd369810524369798,0x2436965d81052455,0xc71052436c698105,0x52d9436981052436,0x94371052d9369710,0x7d81052d9361052d,0x21a3697105243692,0x975d810521a36105,0x3d52436981052436,0x3d810a3d5243710a,0xd24369810524369b,0x710524339e710585,0x249e4371052437bd,0xbd710524359e7105,0x10528b4371052439,0x5213d3610528b36,0x3d437105abd24371,66857]
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 900) (nx := stop_x_8) (decH stop_P_9 722 [0x93099941b5f50941,0x2f0949950d309135,0x9950d0915919943c,0xd1450d5914965f14,0x200950d9950d9950,0x9109109492990914,0x9490900910912160,0x1901020b5f01971,0x4f75301572b5f535,0x290197173929034,0xf074b5f3b5f0095,0x5f0f11909109075f,0x10198aa6f0f14158,0x5b5f0093096f0faa,0x5f6b5f596a097409,0xf33d8b5f1a3f097b,0x959bb5f4ab5f9b5,0x38b5f0999090090,0x9009db5fcb5f03a,0x9eb5f00999090090,0x3774f09599909740,0x5f6090c5f2fb5f09,0x96a09009009591c,0xf2c5f0fb5f33d093,0x3d090090090093c5,0xa104040505040993,0x493a22d301010303,0x4f5904a3f3a3f090,0xd022d022d03a09b7,0x397029b5f022d022,0x94c5f49049f907,0x5f09f90f90f94909,0x72c5f0c5fcb5fab,0x8c5f7c5f6c5f5c5f,0x909c5f20d3b5f0f9,0xf90f9009590444f0,0x5757f90f93b5f20d,0x5739290544f3ac5f,0x197515307575757,0x644fcc5fbc5f5029,0x484fc74fd64f954f,0xdf99f4fbb4f5a4f,0x85f39ec5f5dc5f72,0xdf9ea5f3a5f395fe,0x4f90094f920df920,0x900959739365f090,0xc5f1c5fdb5fbb5f0,0xd5ffc5f04f97f903,0x4b5f7bb2d5f1d5f0,0x5f7bb0709590744f,0xa54f844f7bb0bb4b,0x6a4f584fd74fe64f,0xff85f7bbaf4fcb4f,0xbb7bbfa5f4a5f495,0x9aa073d5f0091bb7,0xffc5f5c5f0091095,0x6c5f0590900934d5,0x5932d3014d5f0d5f,0x195140805932d590,0x32d1a32d1a32d10,0xf09079075d5f0093,0xf5911d5f7c5f01a5,0xf8c5f059090096d5,0x5906d5f597912d5,0x8791795909f0f059,0x679879d5d8179479,0x5d5d79d5d79d5d21,0xf758d5f7917d5f58,0x5791971739290b44,0x195179bf0f131792,0xf79179bf0f79710,0x5ad5f9d5f16931bf,0x2cf0f1279cf0f141,0x35343cf0f7917919,0x54f3fcdf0f31f44f,0xf0f30df0f0290fc0,0x90154f3bd5f5357d,0xf3930d5895757392,0x901949a395751cd5,0xf074f254f3dd5f58,0x9fd5f5ed5f30def0,0xdef0f89575f30d58,0x4f3354f7ef0f8930,0x897ff0f897ff0f17,0xf30e5f454f16ff0f,0xf11a101951406001,0x3f44f6001f11a001,0xf0654f554f31e5f6,0x5040504642d6274,0x9aa42d595f89042d,0x42d89aa42d595f8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 390 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[258,531,38,270,501,472,574,11,63,5,6,8,16,19,25,26],[1,15,35,10,14,17,20,28,30,2,71,7,106,9,86,21],[23,24,27,29,31,32,3,278,4,664,665,12,13,862,18,22],[937,233,967]]
def stop_d_10 : List (List Nat) := decS stop_W 32 [0x287d437105243997,0x5d71052430a7105,0x3710524367105243,0x105243a97105ec24,0x5243ab71052432b7,0x43bb710ca5243710,0x4371052436b71052,0x37105243870c1052,0x105592437105243a,0x52434971052430b7,0x24371052473d3710,0x710524310d710c95,0xa1052437105243ea,0x23c4371052437a7d,0x36a7101952437105,0x37105243fa710524,0x1052436973b10524,0x52434a7cc1052437,16]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 390) (nx := stop_x_9) (decH stop_P_10 1434 [0x62ff52fe52f0790,0x2f0300a262f2162f,0xf662f562f3462f36,0x2f962f00a862f762,0x2fd62fc62fb62fa6,0x3793030a00a00ae6,0x72ff62f305645050,0x4272f30da172f320,0x4da472f372f0da46,0x672f572f530da046,0xa72f972f872f772f,0x2fd72f5c72fb72f2,0x82ff72fea0792e7,0x382f282f3182f030,0x2f50582f3079482f,0xf0882f505782f068,0x82fb82fa82f05982,0xf82fe82f079d82fc,0xf0379192f092f079,0xf592f492f392f292,0x40792f3030fa2692,0x91b0bfa0fa0fa46,0x92fc92fb92f0a92f,0xf2f92f3e92f572fd,0xf3a2f2a2f1a2f0a2,0xf7a2f6a2f5a2f4a2,0xfaa2f9a2f1a198a2,0x3462f362fca2fba2,0x1b0bda2f792f182f,0x1b2f0b2ffa2fea2f,0xb2f3b2f2b2f31a19,0xb2f7b2f6b2f5b2f4,0xb2fbb2fab2f9b2f8,0xb2f1a19eb2fdb2fc,0xc2f2c2f1c2f0c2ff,0xa196c2f5c2f4c2f3,0xc2f1a198c2f7c2f1,0xbc2fda2f319ac2f9,0xa414dc2f303cc2f1,0x91fc2fec2f870f2,0xf320d2f1870f2a13,0x142a2d2f3032a1d2,0x3d2f01191b0b2a14,0x1305d2f872f14d2f,0xf010927d2f6d2f12,0x2f3aad2f19d2f8d2,0xfbd2f1b0b282f356,0x2fdd2f33a0931cd2,0xf1e2f0e2ffd2f1ed,0xf4e2f3a093e2f2e2,0x3a097e2f6e2f15e2,0x99e2f13a098e2f1,0x93ce2f0be2fae2f3,0x30ee2f3992de2f31,0xf399fe2fbd2f662f,0xf3f2f2f2f1f2f0f2,0x5f2f660f994644f2,0xf2f660f994646f2f,0x99660f464998f2f7,0xfaf2f209f2f22924,0x4762f0cf2f24abf2,0x4a23cd2fea2f382f,0x3fff2fef2fdf2f48,0x3f203f84a2103f00,0xa2503f403f84a230,0x3f1603f32fa2f34,0xf303903f4803f147,0x3fb03f190fa9a03,0xf3f03fe03fd03f1c,0x29113f1190fa9013,0x213fa93a91414a93,84042356463235955,0xa2f104d72f1513f4,0x293713f7d2f613f5,0x2f04913f1813f401,0x11b2f0b2f482f486,0xf4490f29232fe2f4,0x9414c13f1b13fa13,0x291e13fd13f490f2,0x9141429f13f1490f,0x2223f0123f023f32,0x623f523f423f323f,0xf823f3230723f32b,0xc23f2b23fa23f923,0xf23f2e23fd23f82b,0xf32b2133f033f82b,0x46333f233f0372b2,0xf373b464433f303b,0x33f32473b633f533,0x3f933f833f0373b7,0x3fca2fb33f082fa3,0x3fad2fe33fd33fc3,0xf243f2143f043ff3,0x9543f913f443f343,0x4b2f3b2f582f303b,0xa13fdf2f0f2fdd2f,0x43f743f643f037b9,0xb43fa43f0b9943f8,0x3f7b97b9d43fc43f,0xf5b2ff43f030b9e4,0xfef2f1f2fed2fbc2,0x8905a823fb13f603,0x53f153f05a2053f0,0x53f553f453f353f2,0xf5962f05a05a05a6,0xd2f17b2f6b2f0682,0x53f853f753f2f2ff,0x3b53f872f13a53f9,0x23f1ff2fd53fc53f,0x153f643f233f0399,0xb0f0395104b894b5,0xf53f103910ab0f0a,0xea0392163f063f12,0x63f10390363f263f,0x63f039563f030394,0x2f18b2f782f0c926,0x63f0c9a23f003f3f,0x2f5c90c90c910c97,0x63f963f353863f57,0x63fb63f250394b5a,0xea0892e63fd63f5c,0xf9b2f050073ff63f,0xf1e2f0e2fcc2fab2,0xfc13f703f103f4f2,0xb5743f333f089b23,0x273f0173f5763f04,0x3f573f473f373f05,0x89873f773f08967,0x73f03089a73f973f,0x73f05b2e2f4bb2fb,0x205b20205b2d73fc,0xb2f6882f5a62f05b,0x3e73fc23f803f61c,0x843f604936d72f1,0x920120173f51253f,0xf73f1cc0f0cc0f04,0x1049083fd63f063f,0x3f2283f10490183f,0x83fea7483f049138,0x490883f783f683f5,0x9b83fa83f983f030,0xd961db2f982f0d94,0xd90d910d92273f0,0xd83f249c83f232d9,0xf4540f83f26ae83f,0x406a2903f3e2feb2,0x6a2052025050943f,0x293f26a193f093f8,0xf4e2fec2ffb2f06a,0xfd13fb03f203f5f2,0x393f082f0306bd23,0xf06b693f593f493f,0x2583f06b073f263,0x93f893f793f0306b,0xc2f0c2f07a2a93f9,0x3f303f6f2f5e2ff,0xb93f07ae23fe13fc,0xa07ae93fd93fc93f,0x82f4b62f7af93f07,0xa411c2f30a3f432a,0xf2401a3f2a43f488,0x393f88a2373f1353,0x2a3f28a25921b93f,0xa24a3f188a3a3f20,0x2f2c2fb82f6c62f8,0xf23fd03f66e2f13c,0x9a69367d2f135a3f,0x12473f1453fb43f6,0x7a3f0063f106a3f2,0xc93f493f9a698a3f,0xf19a6927b123a3f1,0x2ba3f12697b59aa3,0x3fda3f19a691ca3f,0x65a2f1699afa3fea,0xb3f1b3f00b3f6313,0x97b1203b3fd63f12,0x3f15b3f4b3f01596,0xc2fc82f6d62f8b6b,0x68b5967e2f15c2f4,0x212573f1553fc43f,0xb121d93f593f8b59,0x98b3f18b5927b3f7,0x3f29b3f325912125,0xf0db3fcb3fbb3fab,0xfb3f2e926921eb3,0xf416c2fd82f4e62f,0x653fd43f48e92e03,0x93f693f8e92673f1,0xe90c3f18e97b3f2e,0xe82f372f0e91c3f2,0x33f403f7f2f17c2f,0xf1313c3f2c3f7aa0,0x10773f1034c3fad2,0xc3f0263f10aa093f,0x217aa9b7aa16c3f5,0x9b7aa8c3f12da3f1,0xc3f3ac3fca2f9c3f,0x3fec3f0dc3fcc3fb,0x3f2d3f1d3f0d3ffc,0xf25d3f4d3f3d3f07,0xf6b3f8d3f7d3f6d3,0x82f472f09b7f99d3,0xf2f8e2f0d2f8c2ff,0x33ff13f113f503f8,0x83f873ff53f07f91,0xaa3f4a3f0f9193f1,0x7f99b7f90c3f8b3f,0xba619c2f092f60f9,0x1036913f13ad3f67,0xa293f2283f10973f,0x3f1bd3f80583f10b,0x3fcd3f17ba1c3fba,0xa727badd3f6b3fda,0xe3ffd3fed3f232b,0xca3e3f2e3f21e3f0,0x9e2fac2f192f4072,0xa73f463f0e43f7ca,0xa3f2f93f7ca383f2,3396500652]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 32 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[0,11,606,607,608,609,610,611,612]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [17114166]
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 32) (nx := stop_x_10) (decH stop_P_11 41 [0xf662f562f8765432,0x62f10962f862f762,0x62fd62fc62fb62fa,0x72f172f072ff62fe,0xf572f472f10372f2,0x972f872f772f672,0xfc72f10b72fa72f1,3442]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 11575236770096439051
def wit : Circuit := ⟨[⟨.and, [0,2]⟩, ⟨.or, [6,4]⟩, ⟨.or, [0,3]⟩, ⟨.or, [1,2]⟩, ⟨.and, [1,5]⟩, ⟨.or, [10,4]⟩, ⟨.and, [6,11]⟩, ⟨.or, [9,3]⟩, ⟨.not, [13]⟩, ⟨.or, [12,14]⟩, ⟨.or, [7,5]⟩, ⟨.not, [16]⟩, ⟨.and, [8,17]⟩, ⟨.or, [18,15]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127862__k14

theorem PEqualNP.Outside.V_meta_127862__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11575236770096439051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11575236770096439051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127862__k14.upper, PEqualNP.Outside.V_meta_127862__k14.lower⟩
