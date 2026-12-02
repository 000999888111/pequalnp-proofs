import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127832__k14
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 4957412933946328268
def w3 : Nat := 9838263505978427528
def w4 : Nat := 12249977906276641280
def w5 : Nat := 17361641481138401520
def w6 : Nat := 13889313184910721216
def w7 : Nat := 3038287259199220266
def w8 : Nat := 18374966859414961920
def w9 : Nat := 9799982325021313024
def w10 : Nat := 9259542123273814144
def w11 : Nat := 47851476196393130
def w12 : Nat := 868082074056920076
def w13 : Nat := 17940362863843014904
def w14 : Nat := 8608349214746279936
def w15 : Nat := 17940089119807373312
def w16 : Nat := 18446462603027742720
def w17 : Nat := 506373483220369408
def w18 : Nat := 17365019232399323388
def w19 : Nat := 18389041707765399552
def w20 : Nat := 2459565876494606882
def w21 : Nat := 12297641735351828480
def w22 : Nat := 14699973487531969536
def w23 : Nat := 57421771435671756
def w24 : Nat := 14757170082422194176
def w25 : Nat := 18374686483949813760
def w26 : Nat := 71776119077928960
def w27 : Nat := 14468034567615334600
def w28 : Nat := 18422818335611355050
def w29 : Nat := 18014673391583296000
def w30 : Nat := 1080880403494997760
def w31 : Nat := 70369817935872250
def w32 : Nat := 9857404096456984780
def w33 : Nat := 14754017507706719424
def w34 : Nat := 18085043209519168250
def w35 : Nat := 18445336677350834170
def w36 : Nat := 360293467831665920
def w37 : Nat := 6124988953138320640
def w38 : Nat := 1083695196212432650
def w39 : Nat := 17721934948970067440
def w40 : Nat := 6147507294877799760
def w41 : Nat := 18442521884633399280
def w42 : Nat := 12658122850304700330
def w43 : Nat := 15987159432502824140
def w44 : Nat := 9838338564826909900
def w45 : Nat := 17216961135462248174
def w46 : Nat := 4919131752989213764
def w47 : Nat := 6148820867675914240
def w48 : Nat := 3689292520605548544
def w49 : Nat := 18229723555195321596
def w50 : Nat := 1084258154755919628
def w51 : Nat := 13522827173100698538
def w52 : Nat := 18432388630850633676
def w53 : Nat := 3674993371882992384
def w54 : Nat := 6148909172203540560
def w55 : Nat := 12659524727630441130
def w56 : Nat := 18084767257870336000
def w57 : Nat := 275951648832250
def w58 : Nat := 361695345157406720
def w59 : Nat := 18446727516610621680
def w60 : Nat := 1085086035472220160
def w61 : Nat := 18446738554676574970
def w62 : Nat := 1085097073538173450
def w63 : Nat := 17723336826295808240
def w64 : Nat := 5787213827046133840
def w65 : Nat := 18446650250148948650
def w66 : Nat := 2497847057451721386
def w67 : Nat := 18226345803934399728
def w68 : Nat := 12288259087233755784
def w69 : Nat := 1085350949055099120
def w70 : Nat := 18432388579311026112
def w71 : Nat := 17361376567555522560
def w72 : Nat := 264913582878960
def w73 : Nat := 18442240478376099840
def w74 : Nat := 281406257299440
def w75 : Nat := 18446463633819894000
def w76 : Nat := 18378908608601456640
def w77 : Nat := 67555025218437360
def w78 : Nat := 868294004923223244
def w79 : Nat := 18442520853841248000
def w80 : Nat := 14757382013288497344
def w81 : Nat := 71777149870080240
def w82 : Nat := 18374967890207113200
def w83 : Nat := 18379188984066604800
def w84 : Nat := 18446742978492890880
def w85 : Nat := 868082074056133632
def w86 : Nat := 18229723555178806272
def w87 : Nat := 18446650250148904960
def w88 : Nat := 289360691352308748
def w89 : Nat := 3617008641903833136
def w90 : Nat := 18422818335611354880
def w91 : Nat := 18446744069414584320
def w92 : Nat := 14468034567615332544
def w93 : Nat := 18085043209519165680
def w94 : Nat := 18085043209350738160
def w95 : Nat := 18374403900821273600
def w96 : Nat := 12297829379609722880
def w97 : Nat := 71777214277877760
def w98 : Nat := 6076574518398483708
def w99 : Nat := 12297829382472990720
def w100 : Nat := 7379823546570794602
def w101 : Nat := 7378697629488277162
def w102 : Nat := 14757395258954271744
def w103 : Nat := 18374403900871474428
def w104 : Nat := 17940362863826761728
def w105 : Nat := 17216961135457791658
def w106 : Nat := 18229723555194535152
def w107 : Nat := 1085102592570167040
def w108 : Nat := 17651002172490708212
def w109 : Nat := 18394107449893519172
def w110 : Nat := 13527612320708082432
def w111 : Nat := 7416978810440935150
def w112 : Nat := 2461817710668554794
def w113 : Nat := 2459565876503519914
def w114 : Nat := 14719114078010526788
def w115 : Nat := 14429753386658220096
def w116 : Nat := 3655289822860948154
def w117 : Nat := 17364456273855836410
def w118 : Nat := 18398892597261168720
def w119 : Nat := 14701099404618943492
def w120 : Nat := 17363893315312349432
def w121 : Nat := 14468034567602227200
def w122 : Nat := 18085043209502784000
def w123 : Nat := 3617009500897293050
def w124 : Nat := 289580593677913092
def w125 : Nat := 3617008641916941050
def w126 : Nat := 289360691352358092
def w127 : Nat := 14465782733441386688
def w128 : Nat := 18446744072782661824
def w129 : Nat := 281105609588650
def w130 : Nat := 18158790778715962368
def w131 : Nat := 14766965554206919918
def w132 : Nat := 18446744070840669440
def w133 : Nat := 18227471721021373684
def w134 : Nat := 865830239882972164
def w135 : Nat := 12297829383618359022
def w136 : Nat := 18182435037542415444
def w137 : Nat := 70932776479359228
def w138 : Nat := 14754013109660207296
def w139 : Nat := 3526374558375359226
def w140 : Nat := 18446744073692839680
def w141 : Nat := 18302908165815073792
def w142 : Nat := 18374403900837788924
def w143 : Nat := 289360691487050764
def w144 : Nat := 6075448604140567792
def w145 : Nat := 14754017507639609536
def w146 : Nat := 18398892597507587840
def w147 : Nat := 4919281285425318912
def w148 : Nat := 18446463698244403200
def w149 : Nat := 280006097960618
def w150 : Nat := 17508573660988502778
def w151 : Nat := 1085102592519834624
def w152 : Nat := 18446466996779286528
def w153 : Nat := 6148914691236495360
def w154 : Nat := 2868816638
def w155 : Nat := 6076759236351949908
def w156 : Nat := 9838263505969514496
def w157 : Nat := 12153149036785870848
def w158 : Nat := 281470681743360
def w159 : Nat := 6076574521217055828
def w160 : Nat := 6124988953138364160
def w161 : Nat := 262413911912106
def w162 : Nat := 6075448601311466576
def w163 : Nat := 18446519773337419776
def w164 : Nat := 9836011671804479616
def w165 : Nat := 17215835218375274218
def w166 : Nat := 262688789819114
def w167 : Nat := 4918005835902239808
def w168 : Nat := 18446744070559646784
def w169 : Nat := 868293180087389184
def w170 : Nat := 14468034533255596224
def w171 : Nat := 14468034567614810304
def w172 : Nat := 17940362863842490608
def w173 : Nat := 17506321826815079162
def w174 : Nat := 4919131752984757248
def w175 : Nat := 12153149036796356768
def w176 : Nat := 11719107999768945322
def w177 : Nat := 14468034567615596748
def w178 : Nat := 12321755120565616640
def w179 : Nat := 17216961135462239436
def w180 : Nat := 4919131752989248716
def w181 : Nat := 5787213827046174960
def w182 : Nat := 17651002172490710268
def w183 : Nat := 14754017507706716352
def w184 : Nat := 8574984534393648896
def w185 : Nat := 18446744073456906480
def w186 : Nat := 17870556004450629632
def w187 : Nat := 69806859392385272
def w188 : Nat := 4278255360
def w189 : Nat := 17938111029669066992
def w190 : Nat := 18413248040372076424
def w191 : Nat := 14738254668489084040
def w192 : Nat := 17866052336102733808
def w193 : Nat := 7378697629483820646
def w194 : Nat := 8584554829632927522
def w195 : Nat := 15963252459116748168
def w196 : Nat := 12321755117702348800
def w197 : Nat := 8608480566299468322
def w198 : Nat := 15987178195783288968
def w199 : Nat := 17197820544983690922
def w200 : Nat := 12316969972951591662
def w201 : Nat := 17216961134316923562
def w202 : Nat := 8606510212828919664
def w203 : Nat := 8608480567613223024
def w204 : Nat := 10344644715727063176
def w205 : Nat := 18413248038375557256
def w206 : Nat := 8608480567723325184
def w207 : Nat := 9871759539308103816
def w208 : Nat := 4966983229185606894
def w209 : Nat := 17169109659265855044
def w210 : Nat := 2516987647930278638
def w211 : Nat := 17149969068787297792
def w212 : Nat := 14757394382794312704
def w213 : Nat := 17216960113260031488
def w214 : Nat := 17216699451694776558
def w215 : Nat := 17216961135446650368
def w216 : Nat := 12297829379620864170
def w217 : Nat := 17216961135462187008
def w218 : Nat := 15924971278159633664
def w219 : Nat := 18384537150946419234
def w220 : Nat := 15987178197200461056
def w221 : Nat := 12297829383899119530
def w222 : Nat := 2521772795535434274
def w223 : Nat := 18446744073709486080
def w224 : Nat := 17649876255403734256
def w225 : Nat := 225176545447116
def w226 : Nat := 13474975696904305408
def w227 : Nat := 18154287110368066544
def w228 : Nat := 12259548201515919906
def w229 : Nat := 8594125124872206148
def w230 : Nat := 12297829380182385186
def w231 : Nat := 13524516048731159472
def w232 : Nat := 13527612320535064752
def w233 : Nat := 13527611517561453312
def w234 : Nat := 4919337361663655748
def w235 : Nat := 13527612320720289792
def w236 : Nat := 17654379923751630080
def w237 : Nat := 14411738713266636800
def w238 : Nat := 56295854348697800
def w239 : Nat := 280375465148160
def w240 : Nat := 18373277983784500986
def w241 : Nat := 3673304496252531450
def w242 : Nat := 18028747355170470450
def w243 : Nat := 18085043206150566450
def w244 : Nat := 18374966859163299840
def w245 : Nat := 345656545701004492
def w246 : Nat := 14756269341880667336
def w247 : Nat := 14469160484702308556
def w248 : Nat := 1085102528146640640
def w249 : Nat := 18085042135777344000
def w250 : Nat := 12297642465496268970
def w251 : Nat := 18084768331612160250
def w252 : Nat := 18085043209519104000
def w253 : Nat := 14178673876263027908
def w254 : Nat := 14180925710436975820
def w255 : Nat := 18377781652132396810
def w256 : Nat := 14702225321705917448
def w257 : Nat := 14755143424793693380
def w258 : Nat := 723401728380766730
def w259 : Nat := 18446744073525064960
def w260 : Nat := 792364149773434880
def w261 : Nat := 633891319966337228
def w262 : Nat := 14846905667382070794
def w263 : Nat := 778571665642490574
def w264 : Nat := 14902075601342564874
def w265 : Nat := 723401731681996494
def w266 : Nat := 18377781648021916170
def w267 : Nat := 18422818334185269930
def w268 : Nat := 17723342345312728320
def w269 : Nat := 792364149941864970
def w270 : Nat := 17653254006664656124
def w271 : Nat := 291612525526254604
def w272 : Nat := 3435973836
def w273 : Nat := 18082228416801733360
def w274 : Nat := 6172840429334713770
def w275 : Nat := 18398892596081502720
def w276 : Nat := 6123863036051346684
def w277 : Nat := 6182410724573992396
def w278 : Nat := 12307399677712313036
def w279 : Nat := 17207390839068731904
def w280 : Nat := 6196766167144350924
def w281 : Nat := 12249977907430878924
def w282 : Nat := 17361641481340517628
def w283 : Nat := 13489331139474663936
def w284 : Nat := 18389322302270537472
def w285 : Nat := 6196766167348039920
def w286 : Nat := 12614493563099589120
def w287 : Nat := 13889313185112837324
def w288 : Nat := 3689348814738567936
def w289 : Nat := 12321755120554519040
def w290 : Nat := 18206079296368868520
def w291 : Nat := 866956156969946120
def w292 : Nat := 3722844848079385514
def w293 : Nat := 14747824963728362666
def w294 : Nat := 18422537230001766400
def w295 : Nat := 18228597638108347640
def w296 : Nat := 3684563667122271010
def w297 : Nat := 18422762114489437320
def w298 : Nat := 18422818334753475720
def w299 : Nat := 18422818332179837730
def w300 : Nat := 18422818335359037600
def w301 : Nat := 18422818335611289600
def w302 : Nat := 18446744072277895850
def w303 : Nat := 17316604797659443280
def w304 : Nat := 18446744072841645124
def w305 : Nat := 3427060804
def w306 : Nat := 18446744072850558156
def w307 : Nat := 18230286513738808574
def w308 : Nat := 18446744073457561850
def w309 : Nat := 18398892596656393284
def w310 : Nat := 47851479623453934
def w311 : Nat := 15982393049595305420
def w312 : Nat := 17941488780929988860
def w313 : Nat := 579847299791587340
def w314 : Nat := 14177547959176053952
def w315 : Nat := 18446687779573189836
def w316 : Nat := 12176793295623334140
def w317 : Nat := 12321717518132545740
def w318 : Nat := 12321755119997454540
def w319 : Nat := 6124988955433426380
def w320 : Nat := 12321755120402473200
def w321 : Nat := 12321755120571187200
def w322 : Nat := 18229630835441313960
def w323 : Nat := 18374873400926579200
def w324 : Nat := 868077658830538760
def w325 : Nat := 3746751529407685290
def w326 : Nat := 18432294880304474760
def w327 : Nat := 18389228770771053090
def w328 : Nat := 14771675569963632810
def w329 : Nat := 18229719139968940280
def w330 : Nat := 18442428082547632800
def w331 : Nat := 13889317600137102532
def w332 : Nat := 57496538226377932
def w333 : Nat := 18442516387075259120
def w334 : Nat := 14699973779589745732
def w335 : Nat := 18229714724742558964
def w336 : Nat := 14757245141270676548
def w337 : Nat := 13889322015363483848
def w338 : Nat := 17361652519204354810
def w339 : Nat := 14699974071647521928
def w340 : Nat := 57571305017084108
def w341 : Nat := 18442510889517118960
def w342 : Nat := 187647121205930
def w343 : Nat := 18229723554993205488
def w344 : Nat := 14699973488387620608
def w345 : Nat := 17651002172625452284
def w346 : Nat := 4899991164792392704
def w347 : Nat := 4919131755279862988
def w348 : Nat := 14468034567480590528
def w349 : Nat := 3617008641870147632
def w350 : Nat := 18014673391415521280
def w351 : Nat := 360293467999440640
def w352 : Nat := 18422818335600213760
def w353 : Nat := 14738254668480171008
def w354 : Nat := 6124988955990490880
def w355 : Nat := 6148914692668172970
def w356 : Nat := 6076574521228066044
def w357 : Nat := 17197820544402115584
def w358 : Nat := 13522827170807821056
def w359 : Nat := 18229723553780508840
def w360 : Nat := 18374966857988876800
def w361 : Nat := 868082073989548040
def w362 : Nat := 3746770585886794410
def w363 : Nat := 14757395257822316680
def w364 : Nat := 1085102592486935050
def w365 : Nat := 18432388629420092040
def w366 : Nat := 18389322300846680610
def w367 : Nat := 14771750700680120490
def w368 : Nat := 18229723555127949560
def w369 : Nat := 18442521883202071200
def w370 : Nat := 13889313184978093252
def w371 : Nat := 57421772576539852
def w372 : Nat := 18442521884549511920
def w373 : Nat := 14699973487536426052
def w374 : Nat := 18229723555060577524
def w375 : Nat := 14757395256676992068
def w376 : Nat := 13889313185045465288
def w377 : Nat := 17361641481306831610
def w378 : Nat := 14699973487540882568
def w379 : Nat := 57421773717407948
def w380 : Nat := 18442521884465624560
def w381 : Nat := 2863311530
def w382 : Nat := 17940362863910386940
def w383 : Nat := 578721382771985420
def w384 : Nat := 14178673876195655872
def w385 : Nat := 14719114078006070272
def w386 : Nat := 1082287799853387520
def w387 : Nat := 12249977907702726400
def w388 : Nat := 12153149038211693820
def w389 : Nat := 6148914689804861440
def w390 : Nat := 15948897015967042560
def w391 : Nat := 8598910271345406720
def w392 : Nat := 12297791854480444620
def w393 : Nat := 12297791853048793224
def w394 : Nat := 12297679264776069666
def w395 : Nat := 6149101606781648640
def w396 : Nat := 18350759642045021866
def w397 : Nat := 191968863329059498
def w398 : Nat := 18446739679958006784
def w399 : Nat := 18446744073642507264
def w400 : Nat := 287953294926544896
def w401 : Nat := 12321473641299487486
def w402 : Nat := 12250540864820128258
def w403 : Nat := 18446463685359501564
def w404 : Nat := 12297828652328593920
def w405 : Nat := 18229722472863562752
def w406 : Nat := 18229446478265057532
def w407 : Nat := 70932780707282172
def w408 : Nat := 12297829382461893120
def w409 : Nat := 18158790778732477692
def w410 : Nat := 18229723555195256832
def w411 : Nat := 18374966859414896640
def w412 : Nat := 18374686483949879040
def w413 : Nat := 868082022517312512
def w414 : Nat := 868068879917383692
def w415 : Nat := 3377751462251532
def w416 : Nat := 864704322796784652
def w417 : Nat := 868082074056916992
def w418 : Nat := 1011636502646099466
def w419 : Nat := 18446686903399861248
def w420 : Nat := 18446744072837188608
def w421 : Nat := 3746770585305219072
def w422 : Nat := 14757395255531667456
def w423 : Nat := 12150897202622933152
def w424 : Nat := 278107722415344
def w425 : Nat := 18226345799690747904
def w426 : Nat := 4243651824
def w427 : Nat := 1085102592318504960
def w428 : Nat := 6144129543616877892
def w429 : Nat := 3732415143318664140
def w430 : Nat := 18432388630837264128
def w431 : Nat := 18374966859428331468
def w432 : Nat := 13527612320434006698
def w433 : Nat := 18389322301414886400
def w434 : Nat := 3746770586126266608
def w435 : Nat := 14757395258765525184
def w436 : Nat := 71777214293606640
def w437 : Nat := 12659530246579202730
def w438 : Nat := 14920371757255805952
def w439 : Nat := 18379189048490131200
def w440 : Nat := 3746770586160870144
def w441 : Nat := 14771750701809847296
def w442 : Nat := 3746770586177568768
def w443 : Nat := 14757395258967588864
def w444 : Nat := 1085102592571146240
def w445 : Nat := 18374967954631622400
def w446 : Nat := 18432388630850568192
def w447 : Nat := 724527645467740686
def w448 : Nat := 18082791375345220338
def w449 : Nat := 18374966855992357632
def w450 : Nat := 18389322302022021168
def w451 : Nat := 18389322302273814528
def w452 : Nat := 14771750701826506752
def w453 : Nat := 71776999529499852
def w454 : Nat := 18374910784338644172
def w455 : Nat := 18085034379066405618
def w456 : Nat := 17361654726817545468
def w457 : Nat := 18374966855136706560
def w458 : Nat := 18442508690493862896
def w459 : Nat := 18374742559042843392
def w460 : Nat := 18442296759627559728
def w461 : Nat := 57421774858276044
def w462 : Nat := 18442521884381737200
def w463 : Nat := 1012762419665701386
def w464 : Nat := 14757451330624749312
def w465 : Nat := 723401728448138766
def w466 : Nat := 18085043209384424178
def w467 : Nat := 18442521884432069616
def w468 : Nat := 18442521881198211888
def w469 : Nat := 12259548201513691648
def w470 : Nat := 280594508480256
def w471 : Nat := 3689573114255048448
def w472 : Nat := 12295014589755599520
def w473 : Nat := 4921383587163161676
def w474 : Nat := 9839389423065401484
def w475 : Nat := 18446687728033582272
def w476 : Nat := 225125005839552
def w477 : Nat := 18446744072849771712
def w478 : Nat := 3435187392
def w479 : Nat := 18442521884633333760
def w480 : Nat := 10126498280243760264
def w481 : Nat := 5495601301519879236
def w482 : Nat := 4919131753123957836
def w483 : Nat := 12297829382304604320
def w484 : Nat := 9838263506045799564
def w485 : Nat := 57421771637001420
def w486 : Nat := 14699973487532755980
def w487 : Nat := 10127624197263362184
def w488 : Nat := 11574427654260697770
def w489 : Nat := 14703351238792104960
def w490 : Nat := 1085366475109236480
def w491 : Nat := 4919132337104766156
def w492 : Nat := 18085043166569495280
def w493 : Nat := 18229723503655714032
def w494 : Nat := 4919281286570626116
def w495 : Nat := 18085032214402887930
def w496 : Nat := 18229710361055785212
def w497 : Nat := 13889326379050257600
def w498 : Nat := 17361657973812822000
def w499 : Nat := 14738254667348215944
def w500 : Nat := 1083695196128545290
def w501 : Nat := 47851479048563370
def w502 : Nat := 17365019232600653052
def w503 : Nat := 14754017507505389760
def w504 : Nat := 71777218556133120
def w505 : Nat := 4919131752998126796
def w506 : Nat := 18085043209518512880
def w507 : Nat := 9838263505982884044
def w508 : Nat := 17723342345328457200
def w509 : Nat := 723401728380111360
def w510 : Nat := 361700864190055680
def w511 : Nat := 217020518514033408
def w512 : Nat := 9838263507119295624
def w513 : Nat := 723401728464654090
def w514 : Nat := 4919131755270949956
def w515 : Nat := 18085043209351393530
def w516 : Nat := 18229723554993991932
def w517 : Nat := 13889313185112050880
def w518 : Nat := 9857404096452528264
def w519 : Nat := 724809124739156490
def w520 : Nat := 18226345803935186172
def w521 : Nat := 18229723555195318512
def w522 : Nat := 13889313184910724300
def w523 : Nat := 57421771435723980
def w524 : Nat := 18442521884633395440
def w525 : Nat := 14699973487531969740
def w526 : Nat := 18229710309516180732
def w527 : Nat := 13889326430589862080
def w528 : Nat := 14699974363705297920
def w529 : Nat := 578721382704613384
def w530 : Nat := 38281180957114504
def w531 : Nat := 18446744071705233544
def w532 : Nat := 8608480565726806016
def w533 : Nat := 66992066674950382
def w534 : Nat := 262705969688302
def w535 : Nat := 18384537154654240546
def w536 : Nat := 289360691352306692
def w537 : Nat := 4899991162510656512
def w538 : Nat := 19140590478557252
def w539 : Nat := 720586935663331840
def w540 : Nat := 2814792717434890
def w541 : Nat := 18446744069583014410
def w542 : Nat := 17723342341202247680
def w543 : Nat := 17207390840222969548
def w544 : Nat := 18446744072266754560
def w545 : Nat := 6196766165990113280
def w546 : Nat := 3689348813882916864
def w547 : Nat := 14757320200119158920
def w548 : Nat := 71776849222369450
def w549 : Nat := 18374967589559402410
def w550 : Nat := 18374779942438196480
def w551 : Nat := 71777214289019050
def w552 : Nat := 18374966859426103210
def w553 : Nat := 18374966856562791680
def w554 : Nat := 9838263507123752140
def w555 : Nat := 17723342345244569840
def w556 : Nat := 12153149036796881064
def w557 : Nat := 6076574518398440532
def w558 : Nat := 864704322795998208
def w559 : Nat := 3377751260921868
def w560 : Nat := 18446463479201071308
def w561 : Nat := 9847833801217706154
def w562 : Nat := 6148895926524396612
def w563 : Nat := 18374910784321932288
def w564 : Nat := 71776995251257548
def w565 : Nat := 12297904441321516782
def w566 : Nat := 18374967735588290508
def w567 : Nat := 2459565878785256106
def w568 : Nat := 3674993375305596672
def w569 : Nat := 12297829381900372104
def w570 : Nat := 6148914690950186052
def w571 : Nat := 18374966858559310848
def w572 : Nat := 71777214291247308
def w573 : Nat := 9838263506551089834
def w574 : Nat := 18446518897164091392
def w575 : Nat := 11577242446809702570
def w576 : Nat := 13892690936171643084
def w577 : Nat := 6148914691152302160
def w578 : Nat := 17294086456171626240
def w579 : Nat := 6148914326164296960
def w580 : Nat := 12297922840961417130
def w581 : Nat := 14757170958595522764
def w582 : Nat := 6148914691230946560
def w583 : Nat := 14757395255545037004
def w584 : Nat := 17361641481390063600
def w585 : Nat := 12321755120565660330
def w586 : Nat := 12249977906287782570
def w587 : Nat := 14699973487545339084
def w588 : Nat := 17365863670213570800
def w589 : Nat := 71777214294589440
def w590 : Nat := 12297923206033615530
def w591 : Nat := 12297641735351872170
def w592 : Nat := 14757170082422246604
def w593 : Nat := 17361658038237327600

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 7694517372380015304
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (41120,3,[1,3],false) := mkSlice (w := 5) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (61440,3,[0,1],false) := mkSlice (w := 12) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_2 : SliceProp true s1_R s1_T (52224,3,[0,2],false) := mkSlice (w := 10) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(41120,3,[1,3],false),(61440,3,[0,1],false),(52224,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_2
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,64,128,512,2048,8192,16384]
def s1_QM : List Nat := [1,2,4,16,32,256,1024,4096,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[1,2,0,4,3,7,5,6,8,9]]
def s1_d_3 : List (List Nat) := [[w2,w3,w4,w5],[w3,w4,w6],[w7,w3,w6,w8],[w2,w4,w0,w6],[w7,w4,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [994]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 5 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w3,w4,w1,w5],[w3,w0,w6,w8],[w9,w4,w0,w1,w5],[w2,w4,w0,w1,w5],[w4,w0,w6,w1],[w10,w0,w6,w1,w8],[w7,w0,w6,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 5) (nx := s1_x_3) (decHints s1_P 38 [16289801533670940706,508369388247778817,5926519124229]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 7 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[w3,w0,w1,w5,w8],[w4,w0,w1,w5,w8],[w4,w0,w1,w5],[w11,w0,w1,w5],[w0,w6,w1,w5,w8],[w0,w6,w1,w8],[w12,w0,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 7) (nx := s1_x_4) (decHints s1_P 80 [63403339325628433,1174912922040537091,10233354861184082494,207497686390222341,3533364514018222526,1432283288736715489,504946750]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_5 : 7 = s1_d_5.length := rfl
def s1_d_6 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_6 : LevelN true s1_T 6 s1_d_6 := levelStep_fast (nl := 7) (nx := s1_x_5) (decHints s1_P 20 [37443938867347732,31600153]) s1_cfg s1_l_5 s1_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 7 := lowSearch s1_B s1_l_6 (by decide +kernel)

def s2_T : Nat := 7668058320836127338
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (204,3,[0,2],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(204,3,[0,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,32,64]
def s2_QM : List Nat := [1,4,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [736]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 2893606913523066920
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (170,3,[1,2],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(170,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32]
def s3_QM : List Nat := [1,2,4,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 2170205185142300190
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (85,3,[1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(85,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16]
def s4_QM : List Nat := [1,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [736]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 1939392182312639210
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(13107,4,[0,2,3],false),(21845,4,[2,1,3],false),(61680,4,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,32,64,128,512,2048,4096]
def s5_QM : List Nat := [1,4,16,256,1024,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,1,0]]
def s5_d_5 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 8 [68177811606497]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 1880844493789993498
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (51,3,[0,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(51,3,[0,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16]
def s6_QM : List Nat := [1,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [480]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 7957419012188434030
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (240,3,[0,1],false) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(240,3,[0,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64]
def s7_QM : List Nat := [1,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [480]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12442509728149187756
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 543254994464933770
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43690,3,[3,2,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(1,[(0,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,256,512,1024]
def s9_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,1,5,4,0,3,6]]
def s9_d_3 : List (List Nat) := [[w3,w0,w13,w8],[w11,w3,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w3,w0,w5,w8],[w4,w0,w1,w5,w8],[w11,w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 8 [9144521472]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 14 [5035048650473070640,30]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 13744632839234567870
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (85,3,[1,2],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(85,3,[1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,128]
def s10_QM : List Nat := [1,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 3 6 2 4 1365 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [480]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 2012576792965946350
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (20560,3,[1,3],false) := mkSlice (w := 4) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(13107,4,[0,3,2],false),(3855,4,[0,1,3],false),(20560,3,[1,3],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,256,512,2048,4096]
def s11_QM : List Nat := [1,16,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,2]]
def s11_d_5 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 7 [3170190241760]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 646839366466537722
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,2048]
def s12_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 543520105616308392
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (252645135,7,[0,4,3,1],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (251662080,4,[4,0,1],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(252645135,7,[0,4,3,1],false),(3435973836,6,[0,2,3,4],false),(4294901760,6,[0,1,2,3],false),(2863311530,6,[1,2,3,4],false),(4042322160,4,[0,1,3,4],false),(286331153,4,[3,2,4],false),(251662080,4,[4,0,1],false),(3342387,4,[0,2,4],false),(2852170240,4,[1,2,4],false),(11141290,4,[1,2,4],false),(3422604288,4,[0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(0,[(0,0,3)]),(2,[]),(2,[(0,0,1)]),(8,[]),(0,[(2,0,3)]),(9,[]),(0,[(0,0,2)]),(0,[(0,0,1)]),(0,[(0,2,3)]),(10,[]),(0,[(0,1,3)]),(0,[(0,1,2)]),(4,[]),(0,[(0,0,3),(2,1,4)]),(0,[(2,0,2),(0,0,3)]),(6,[]),(2,[(0,0,1),(1,2,4)]),(1,[(1,0,1)]),(5,[]),(7,[]),(0,[(0,0,3),(1,1,4)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,7,11,12,13,14,15,17,19,23,24,25,26],[0,1,2,4,6,8,9,10,16,18,20,21,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,2048,4096,8192,16384,32768,131072,524288,8388608,16777216,33554432,67108864]
def s13_QM : List Nat := [1,2,4,16,64,256,512,1024,65536,262144,1048576,2097152,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 24 24 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[21,22,6,3,18,0,2,4,19,8,24,5,16,25,12,26],[27,28,1,20,9,10,11,29,30,31,23,15,17,7,13,14],[32,33,34]]
def s13_d_4 : List (List Nat) := [[w14,w0,w15,w13,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w1,w15,w13,w8,w16],[w14,w0,w13,w8,w16],[w3,w0,w15,w13,w8,w16],[w17,w3,w0,w13,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decHints s13_P 22 [16251802471929743408,38579223088]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 4 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w0,w1,w13,w8,w16],[w14,w0,w1,w5,w8,w16],[w3,w0,w13,w8,w16],[w14,w3,w0,w5,w8,w16],[w11,w3,w5,w8,w16],[w0,w1,w18,w8,w16],[w0,w1,w5,w8,w19,w16],[w0,w1,w5,w8,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 4) (nx := s13_x_5) (decHints s13_P 107 [5621311157053561312,3315178244669563275,1949501053617257995,16226715877152698395,12817559007895880376,16263026604636485764,12689766246997052945,18309633178698060000,16491636820759419906,16141180640564649477,103654226804815]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 8 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w3,w0,w1,w5,w8,w16],[w3,w0,w5,w8,w16],[w20,w0,w5,w8,w16],[w4,w0,w1,w5,w8,w16],[w11,w0,w1,w5,w8,w16],[w21,w0,w1,w5,w8,w16],[w0,w22,w1,w5,w8,w16],[w23,w0,w1,w5,w8,w16],[w0,w24,w1,w5,w8,w16],[w0,w1,w5,w25,w8,w16],[w26,w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 8) (nx := s13_x_6) (decHints s13_P 209 [63253672334342112,3330095739238080555,16509657350031104225,12731872826252112688,2387292850190245477,10562597857854903125,154214402554200802,9088802524743663136,7710418750843799008,6795337774509475040,3355430272197376992,16688473986186612710,16173518277640781313,16162875816650204080,2163826656545131337,5179542268949883867,16536675651154862174,18344822842218470914,16658283840497770764,18311943829466095140,536412568321]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 11 = s13_d_7.length := rfl
def s13_d_8 : List (List Nat) := [[w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 11) (nx := s13_x_7) (decHints s13_P 32 [13140129853102969530,16959907380503956326,8968756335983678917]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T : Nat := 3327647950551526958
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32]
def s14_QM : List Nat := [1,16,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 570277004552308714
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17476,3,[2,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3084,3,[0,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(13107,3,[0,3,2],false),(17476,3,[2,3],false),(3084,3,[0,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,64,128,256,512,1024]
def s15_QM : List Nat := [1,4,16,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,8,3,6,7,4,5,11,19,10,9,12,13,14],[15,16,17,18,20]]
def s15_d_3 : List (List Nat) := [[w27,w5,w8,w28],[w1,w5,w29,w28],[w30,w0,w27,w8],[w31,w30,w0,w1],[w32,w5,w8,w28],[w30,w0,w33,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 6 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w1,w5,w34,w8,w28],[w0,w27,w5,w34,w8],[w0,w27,w5,w8],[w30,w0,w1,w34,w8],[w0,w1,w5,w29,w8],[w0,w1,w5,w8,w35],[w31,w0,w1,w5,w8],[w36,w0,w1,w5,w8],[w37,w1,w5,w8,w28],[w38,w0,w1,w5,w8],[w37,w32,w0,w5,w8],[w32,w0,w5,w8],[w0,w1,w5,w39,w8],[w40,w0,w1,w5,w8],[w0,w33,w5,w8,w41],[w0,w33,w5,w8],[w30,w0,w1,w8,w41],[w0,w42,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 6) (nx := s15_x_3) (decHints s15_P 32 [8167286792811307380,3544339916766859266,49]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 18 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w5,w34,w8],[w0,w1,w5,w8,w28],[w37,w0,w1,w5,w8],[w0,w22,w1,w5,w8],[w23,w0,w1,w5,w8],[w0,w1,w5,w8,w41],[w30,w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 18) (nx := s15_x_4) (decHints s15_P 95 [5622869342747165153,656966993875514961,12961518068809408009,16181679823514585859,1018059867172179493,1634859449381159649,13380213878888172411,1270544307394306304]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 7 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 7) (nx := s15_x_5) (decHints s15_P 19 [7012634036544750304,1774353]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 551699372617238440
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(3855,4,[3,0,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,128,256,512,1024]
def s16_QM : List Nat := [1,2,4,16,64,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,1,0]]
def s16_d_5 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 8 [32993439517665]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 2228752873664945902
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096]
def s17_QM : List Nat := [1,16,256,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2016]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 623758066183571624
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,128,2048]
def s18_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 3182967604875373612
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (170,3,[1,2],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(170,3,[1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32]
def s19_QM : List Nat := [1,2,16,64,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 3 5 32 1057 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [480]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 551951160780057768
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (4278255360,7,[1,0,2,4],false) := mkSlice (w := 8) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (252645135,7,[1,3,4,0],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (1431655765,4,[3,1,4,2],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (858980352,4,[0,3,2],false) := mkSlice (w := 16) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(4278255360,7,[1,0,2,4],false),(252645135,7,[1,3,4,0],false),(4294901760,6,[0,1,2,3],false),(2863311530,5,[1,2,3,4],false),(1431655765,4,[3,1,4,2],false),(858980352,4,[0,3,2],false),(3435921408,4,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,0,3)]),(0,[(0,0,1)]),(2,[]),(3,[]),(1,[(1,0,3)]),(0,[(1,0,1)]),(6,[]),(1,[(3,0,3)]),(0,[(3,0,1)]),(1,[(2,0,3)]),(0,[(2,0,1)]),(1,[(0,2,3)]),(0,[(0,1,3)]),(1,[(2,2,3)]),(0,[(3,1,3)]),(1,[(0,0,2)]),(0,[(0,0,3)]),(1,[(3,0,2)]),(0,[(3,0,3)]),(0,[(0,0,1),(1,2,4)]),(3,[(1,0,1)]),(4,[]),(5,[]),(0,[(3,1,3),(1,0,4)]),(0,[(3,1,3),(2,0,4)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,10,11,13,14,15,19,21,23,24,25,26],[0,1,2,4,6,8,9,12,16,17,18,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,1024,2048,8192,16384,32768,524288,2097152,8388608,16777216,33554432,67108864]
def s20_QM : List Nat := [1,2,4,16,64,256,512,4096,65536,131072,262144,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 27 27 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[24,8,5,2,14,21,3,10,11,13,6,9,4,15,16,17],[18,19,20,0,1,25,26,27,7,12,28,29,22,23,30,31],[32,33,34]]
def s20_d_6 : List (List Nat) := [[w0,w1,w13,w8,w16],[w0,w43,w5,w8,w16],[w44,w0,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 43 [16515592697958898688,16514138967713885697,12334816129252974114,16149551601614315566,191410]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 3 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w3,w0,w1,w5,w8,w16],[w0,w1,w45,w5,w8,w16],[w20,w0,w1,w5,w8,w16],[w46,w0,w1,w5,w8,w16],[w21,w0,w1,w5,w8,w16],[w47,w0,w1,w5,w8,w16],[w0,w24,w1,w5,w8,w16],[w48,w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 3) (nx := s20_x_6) (decHints s20_P 210 [425095645260284129,7701188777165587054,16302487646525862880,6835143338122427932,4472320990551909857,2164826992596692491,6776578315222127079,6839611594439009255,16158499719809608416,8465003638906501,2202278913279673833,16149417783382356452,2386821276697386641,2603747143649528834,16149410245834178814,135404873665864369,16480887782367972142,6583782172896126386,5650660739564757310,137273918093287035,68699585970686]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_7 : 8 = s20_d_7.length := rfl
def s20_d_8 : List (List Nat) := [[w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 8) (nx := s20_x_7) (decHints s20_P 24 [2205390025884761035,2205390026422557516,4511303404917300076]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 282605188830462956
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (2570,3,[1,3],false) := mkSlice (w := 1) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(21845,4,[1,2,3],false),(13107,4,[0,3,2],false),(2570,3,[1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,64,128,256,512]
def s21_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[1,2,0]]
def s21_d_5 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 10 [8470500720120800]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 786453085251308266
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,64,128,512,2048]
def s22_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 254726642004981896
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (4278255360,6,[0,2,1,4],false) := mkSlice (w := 8) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (252641280,4,[0,3,1],false) := mkSlice (w := 16) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(2863311530,6,[1,2,3,4],false),(4278255360,6,[0,2,1,4],false),(3435973836,4,[0,2,3,4],false),(252641280,4,[0,3,1],false),(286331153,4,[3,2,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(4,[]),(1,[(0,0,2)]),(1,[(1,1,2)]),(3,[]),(1,[(3,2,3)]),(1,[(0,0,2),(1,1,2)]),(3,[(0,0,2)]),(1,[(3,2,3),(0,0,2)]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,7,11,12,13,14,15,19,23,24,25],[0,1,2,4,5,6,8,9,10,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,128,2048,4096,8192,16384,32768,524288,8388608,16777216,33554432]
def s23_QM : List Nat := [1,2,4,16,32,64,256,512,1024,65536,131072,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 11 11 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,5,10,8,1,7,11,3,12,4,0,9,6,13]]
def s23_d_5 : List (List Nat) := [[w3,w5,w49,w8,w16],[w48,w3,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 25 [6139344395993882848,135303564637188866]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 2 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w3,w1,w5,w8,w16],[w0,w1,w5,w49,w8,w16],[w48,w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 2) (nx := s23_x_5) (decHints s23_P 57 [16682142766613929952,299454603230387763,1290582117281030670,12961656599539259678,16263027179793547745,0]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 3 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 3) (nx := s23_x_6) (decHints s23_P 21 [12758731421314311268,4304061786642]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 859637695904615406
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s24_B s14_B s14_L (by decide +kernel)
def s24_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,3,[0,3,2],false)]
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
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(3,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,6,7,8,9,11],[0,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64,128,256,512,2048]
def s24_QM : List Nat := [1,16,1024,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[2,4,5,0,3,1,6]]
def s24_d_3 : List (List Nat) := [[w50,w0,w1,w8],[w51,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_3 : 2 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w0,w1,w5,w8,w52],[w53,w0,w1,w5,w8],[w30,w0,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (decHints s24_P 8 [1140863504]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 3 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 3) (nx := s24_x_4) (decHints s24_P 12 [445295961445543476]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 12316407014408104684
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s25_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 121591666639371002
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,0,4),(3,17,25),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (4294901760,4,[3,2,1,0],true) := mkSlice (w := 16) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (1426085120,4,[2,1,4],false) := mkSlice (w := 8) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (4456516,3,[2,4],false) := mkSlice (w := 2) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(858993459,6,[0,2,3,4],false),(4294901760,4,[3,2,1,0],true),(251662080,4,[0,1,4],false),(1426085120,4,[2,1,4],false),(4456516,3,[2,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,1)]),(2,[]),(3,[]),(4,[]),(1,[(3,0,1)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(0,[(1,1,3)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(0,[(3,1,3)]),(0,[(3,2,3)]),(1,[(3,2,3)]),(1,[(3,0,3),(1,0,1)]),(5,[]),(0,[(3,1,3),(1,0,4)]),(1,[(0,2,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,21,23,24],[0,2,8,10,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,16777216]
def s26_QM : List Nat := [1,4,256,1024,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 19 19 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[16,4,2,3,5,19,20,23,21,15,22,0,18,24,8,11],[12,1,25,26,27,7,10,33,17,28,6,29,30,9,31,32],[14,13]]
def s26_d_4 : List (List Nat) := [[w54,w1,w34,w8,w16],[w55,w1,w34,w8,w16],[w47,w1,w56,w34,w8],[w57,w47,w1,w34,w8],[w57,w58,w0,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_4 : 5 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w47,w1,w5,w34,w8,w16],[w0,w1,w34,w8,w16,w59],[w60,w0,w1,w34,w8,w16],[w0,w1,w5,w56,w8,w16],[w58,w0,w1,w5,w8,w16],[w47,w1,w34,w8,w16],[w0,w1,w56,w34,w8,w16],[w0,w1,w34,w8,w16,w61],[w57,w0,w1,w34,w8,w16],[w58,w0,w1,w34,w8,w16],[w62,w0,w1,w5,w8,w16],[w0,w1,w5,w63,w8,w16],[w54,w0,w1,w5,w8,w16],[w0,w55,w1,w5,w8,w16],[w60,w0,w1,w5,w25,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 5) (nx := s26_x_4) (decHints s26_P 76 [10714603994517521,11028754603507319299,2675280308219838608,2810923054627033344,12758137464598568992,257]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_5 : 15 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w0,w1,w5,w34,w8,w16],[w0,w1,w34,w8,w16],[w64,w0,w1,w8,w16],[w0,w1,w5,w8,w16,w65],[w47,w0,w1,w5,w8,w16],[w0,w1,w5,w8,w16,w59],[w60,w0,w1,w5,w8,w16],[w0,w1,w5,w25,w16],[w26,w0,w1,w5,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 15) (nx := s26_x_5) (decHints s26_P 196 [16153887260238812128,2168507499494252064,16153160625290244922,10050677579028909601,10237772755569273755,3883296956737404896,17639684267749424,2180551752766505777,16147405852060302131,266751279884151638,14064766629435334715,3522099951543983635,12714999089485319729,5430002027887702500,129215917992914456,16149375001921521918,16433072227253695250,529329727225371]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_6 : 9 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 9) (nx := s26_x_6) (decHints s26_P 34 [11736522493046500875,7713271218234592112,1779057173052066590,39696]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 200413241481364168
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(43690,4,[1,2,3],false),(3855,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,128,512]
def s27_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 2 2 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def s27_d_3 : List (List Nat) := [[w66,w1,w5,w8],[w0,w1,w67,w8],[w68,w1,w5,w8],[w50,w0,w1,w8],[w23,w53,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_3 : 5 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w0,w22,w1,w5,w8],[w0,w1,w5,w8,w52],[w23,w0,w1,w5,w8],[w53,w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 5) (nx := s27_x_3) (decHints s27_P 10 [439430152993]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 4 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 4) (nx := s27_x_4) (decHints s27_P 14 [379184040090011105,30]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 49252528888412906
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) s28_B s14_B s14_L (by decide +kernel)
def s28_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(1431655765,6,[1,2,3,4],false),(13369548,4,[0,2,4],false),(808464432,3,[0,3,4],false),(202116108,3,[0,4,3],false)]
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(0,1,3)]),(0,[(1,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(0,[(3,1,3)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(0,[(3,2,3)]),(2,[]),(4,[]),(3,[]),(1,[(1,1,3),(0,0,4)]),(0,[(1,1,3),(3,2,4)]),(1,[(1,1,3),(3,2,4)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,18,19,21,23],[0,2,4,8,10,16,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,64,128,512,2048,4096,8192,16384,32768,131072,262144,524288,2097152,8388608]
def s28_QM : List Nat := [1,4,16,256,1024,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 20 20 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[16,14,15,20,21,38,18,22,27,28,2,23,24,4,25,26],[31,8,36,9,12,0,17,19,3,5,29,30,7,6,32,33],[34,35,37,10,11,13,1]]
def s28_d_4 : List (List Nat) := [[w69,w0,w1,w8,w16],[w0,w5,w8,w70,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_4 : 2 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w23,w0,w71,w5,w8,w16],[w72,w23,w0,w5,w8,w16],[w72,w0,w1,w8,w41,w16],[w0,w1,w5,w8,w73,w16],[w74,w0,w1,w5,w8,w16],[w0,w1,w5,w8,w16,w75],[w0,w1,w5,w8,w76,w16],[w77,w0,w1,w8,w16,w59],[w77,w26,w0,w1,w5,w16],[w78,w0,w5,w8,w16],[w0,w1,w5,w8,w79,w16],[w0,w1,w71,w8,w16,w59],[w0,w80,w5,w8,w16],[w81,w0,w1,w5,w8,w16],[w81,w0,w1,w5,w16],[w0,w1,w5,w8,w82,w16],[w72,w60,w0,w1,w8,w16],[w0,w1,w5,w8,w83,w16],[w26,w0,w1,w5,w16,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 2) (nx := s28_x_4) (decHints s28_P 40 [144679385283035393,6918688716861087776,38674838740998]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 19 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w23,w0,w5,w8,w16],[w0,w1,w5,w8,w41,w16],[w77,w0,w1,w5,w8,w16],[w0,w1,w71,w5,w8,w16],[w0,w1,w5,w8,w16,w59],[w72,w0,w1,w5,w8,w16],[w60,w0,w1,w5,w8,w16],[w0,w1,w5,w8,w16,w84],[w26,w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 19) (nx := s28_x_5) (decHints s28_P 167 [289107906329973738,2482293039317234401,12832129857483812875,9295445096578304803,3436845810286770450,2475587818177487410,2162784315111398940,5476394815847073793,2793606220430058944,12817935093496983553,10025593846550882487,4473738848754502686,2205375483474936322,1362815943557784033,1190126295745]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 9 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 9) (nx := s28_x_6) (decHints s28_P 19 [1363099056410394300,655296507795255668]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 16918030148870662856
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s29_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_3 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 12172289627275438316
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s30_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_3 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 12172364102008368296
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (16711935,4,[0,1,4,2],false) := mkSlice (w := 0) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s31_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) s31_B s3_B s3_L (by decide +kernel)
def s31_Z : List SliceD := [(16711935,4,[0,1,4,2],false),(4278255360,4,[0,1,2,4],false),(202116108,4,[0,3,4],false),(84215045,4,[1,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,5,7,10,11,13,14,15,18,19,21,22,23,27,29,31],[0,1,2,4,6,8,9,12,16,17,20,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,32,128,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,134217728,536870912,2147483648]
def s31_QM : List Nat := [1,2,4,16,64,256,512,4096,65536,131072,1048576,16777216,33554432,67108864,268435456,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 4 4 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[1,2,3,0]]
def s31_d_6 : List (List Nat) := [[w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 8 [4521221847805922]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 646276407923050744
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s32_B s14_B s14_L (by decide +kernel)
def s32_Z : List SliceD := [(43690,3,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,16,32,64,128,2048]
def s32_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_3 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 1080317444951510782
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s33_B s14_B s14_L (by decide +kernel)
def s33_Z : List SliceD := [(21845,3,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s33_QM : List Nat := [1,256,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := [[w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 47569185175830508
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s34_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) s34_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) s34_B s30_B s30_L (by decide +kernel)
def s34_Z : List SliceD := [(858993459,4,[0,2,3,4],false),(2863311530,4,[1,2,3,4],false),(16711935,4,[0,1,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,19,21,23],[0,1,4,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608]
def s34_QM : List Nat := [1,2,16,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 3 3 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[1,0,2]]
def s34_d_5 : List (List Nat) := [[w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 7 [8055292129]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def stop_T : Nat := 3656420137993124864
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[5,0,2,3,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,5,4,1,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,8,[0,4,2,3,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,4,2,3,1],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,5,2,3,1],false) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71777214294589695,7,[0,5,4,1,2],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (17361641481138401520,6,[0,5,4,3,1],false) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (868082074056920076,7,[5,0,4,3],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (16557098929935,7,[1,5,0,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (281470681743360,6,[0,2,3,1],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18446462598732840960,6,[0,2,3,1],false) := mkSlice (w := 48) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4278255360,6,[0,2,4,1],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (6148820867675914240,6,[5,2,3,1],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (187647121205930,6,[5,2,3,1],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (225176545447116,6,[5,0,2,3],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (2863311530,6,[4,2,3,1],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,5,4,1],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (56294136361779,4,[2,5,0,3],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (67555025218437360,4,[0,5,4,1],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4222189076152335,4,[0,5,1,4],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1095216660480,4,[0,1,2],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1426085120,4,[2,4,1],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (365072220245,4,[5,1,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (225176545394688,3,[3,2,0],true) := mkSlice (w := 34) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4042260480,3,[0,3,1],false) := mkSlice (w := 20) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (289360691352306692,3,[5,3,4],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (10995116280320,3,[1,5],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (16492674416640,3,[0,1],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (167774720,3,[1,4],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (23925373020405760,3,[1,2],false) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (8830452762632,3,[3,5],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (93458488360960,3,[1,2],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (134744072,3,[3,4],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (43520,3,[1,2],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[5,0,2,3,1],false),(1085102592571150095,9,[0,5,4,1,3],false),(4294967295,8,[0,4,2,3,1],false),(18446744069414584320,8,[0,4,2,3,1],false),(18446462603027742720,8,[0,5,2,3,1],false),(71777214294589695,7,[0,5,4,1,2],false),(17361641481138401520,6,[0,5,4,3,1],false),(868082074056920076,7,[5,0,4,3],false),(16557098929935,7,[1,5,0,3],false),(281470681743360,6,[0,2,3,1],false),(18446462598732840960,6,[0,2,3,1],false),(4278255360,6,[0,2,4,1],false),(6148820867675914240,6,[5,2,3,1],false),(187647121205930,6,[5,2,3,1],false),(225176545447116,6,[5,0,2,3],false),(2863311530,6,[4,2,3,1],false),(1080880403494997760,6,[0,5,4,1],false),(56294136361779,4,[2,5,0,3],false),(67555025218437360,4,[0,5,4,1],false),(4222189076152335,4,[0,5,1,4],false),(1095216660480,4,[0,1,2],false),(1426085120,4,[2,4,1],false),(365072220245,4,[5,1,2],false),(225176545394688,3,[3,2,0],true),(4042260480,3,[0,3,1],false),(289360691352306692,3,[5,3,4],false),(10995116280320,3,[1,5],false),(16492674416640,3,[0,1],false),(167774720,3,[1,4],false),(23925373020405760,3,[1,2],false),(8830452762632,3,[3,5],false),(93458488360960,3,[1,2],false),(134744072,3,[3,4],false),(43520,3,[1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,3)]),(1,[(3,1,4)]),(0,[(0,1,4)]),(3,[]),(7,[(0,1,3)]),(0,[(3,3,4)]),(2,[]),(7,[(1,0,3)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(4,[]),(28,[]),(0,[(0,3,4)]),(2,[(3,1,4)]),(8,[]),(2,[(1,1,2)]),(1,[(0,0,4)]),(3,[(1,0,2)]),(1,[(3,0,4)]),(1,[(3,0,1)]),(1,[(1,0,1)]),(1,[(3,0,4),(2,1,5)]),(1,[(0,0,1)]),(1,[(0,0,1),(1,2,5)]),(1,[(2,0,1)]),(32,[]),(0,[(2,0,1)]),(8,[(2,1,2)]),(9,[]),(8,[(0,0,3)]),(10,[(3,2,3)]),(8,[(2,0,3)]),(0,[(0,0,4)]),(8,[(0,0,1)]),(27,[]),(1,[(0,1,4)]),(0,[(2,0,3)]),(12,[]),(7,[]),(7,[(2,1,3)]),(16,[]),(21,[]),(3,[(3,0,4)]),(7,[(1,2,3)]),(7,[(3,2,3)]),(10,[]),(3,[(1,0,4)]),(7,[(3,0,3),(2,1,4)]),(1,[(1,1,2),(0,0,5)]),(0,[(0,0,1)]),(7,[(1,0,2)]),(7,[(3,0,3)]),(17,[]),(14,[]),(22,[]),(13,[]),(3,[(3,3,4)]),(12,[(1,1,3)]),(12,[(3,1,3)]),(19,[]),(1,[(3,0,4),(1,1,5)]),(5,[]),(2,[(0,0,1)]),(4,[(3,2,4)]),(31,[]),(4,[(0,2,4)]),(10,[(1,1,3)]),(0,[(0,0,1),(1,2,5)]),(4,[(1,2,4)]),(3,[(0,3,4)]),(0,[(0,0,1),(1,2,4)]),(10,[(3,1,3)]),(26,[]),(0,[(3,2,4),(0,0,1)]),(3,[(3,2,4)]),(7,[(1,0,2),(3,3,4)]),(33,[]),(4,[(3,3,4)]),(4,[(2,1,3)]),(4,[(1,2,3)]),(0,[(0,0,1),(1,4,5)]),(25,[]),(0,[(0,0,1),(2,4,5)]),(0,[(0,0,1),(2,2,5)]),(3,[(3,0,2)]),(3,[(1,2,4)]),(3,[(1,0,2),(2,4,5)]),(6,[]),(7,[(1,0,2),(0,1,4)]),(15,[]),(3,[(3,0,4),(1,2,5)]),(29,[]),(0,[(2,1,3),(2,4,5)]),(0,[(2,1,3),(1,2,5)]),(11,[]),(4,[(1,0,2),(0,4,5)]),(3,[(1,0,2),(0,4,5)]),(4,[(1,2,3),(0,4,5)]),(3,[(3,2,4),(1,0,2)]),(18,[]),(23,[]),(0,[(2,0,3),(0,0,1)]),(0,[(0,0,1),(1,2,5),(1,2,4)]),(3,[(1,0,2),(1,2,4)]),(0,[(0,0,1),(1,2,4),(3,5,6)]),(3,[(1,2,4),(3,0,5)]),(30,[]),(0,[(3,2,4),(0,0,1),(1,2,6)]),(3,[(1,0,2),(3,4,5)]),(0,[(0,0,1),(2,4,5),(1,2,6)]),(0,[(0,0,1),(1,2,5),(0,4,6)]),(0,[(0,0,1),(1,2,5),(1,4,6)]),(0,[(0,0,1),(1,2,5),(2,4,6)]),(0,[(0,0,1),(1,2,5),(3,4,6)]),(4,[(1,0,2),(3,4,5)]),(3,[(1,0,2),(1,4,5)]),(20,[]),(24,[]),(0,[(0,0,1),(1,2,5),(1,2,4),(3,5,7)]),(3,[(1,0,2),(1,2,4),(3,0,6)]),(0,[(0,0,1),(1,2,5),(2,4,6),(3,4,6)]),(3,[(1,0,2),(2,4,5),(3,4,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[10,11,12,13,17,19,21,23,25,28,29,33,34,35,36,37,39,41,42,44,45,49,50,51,52,53,55,57,60,61],[0,1,2,3,4,5,6,7,8,9,14,15,16,18,20,22,24,26,27,30,31,32,38,40,43,46,47,48,54,56,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [1024,2048,4096,8192,131072,524288,2097152,8388608,33554432,268435456,536870912,8589934592,17179869184,34359738368,68719476736,137438953472,549755813888,2199023255552,4398046511104,17592186044416,35184372088832,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,36028797018963968,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,16384,32768,65536,262144,1048576,4194304,16777216,67108864,134217728,1073741824,2147483648,4294967296,274877906944,1099511627776,8796093022208,70368744177664,140737488355328,281474976710656,18014398509481984,72057594037927936,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 124 124 17179869183 30 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[93,13,39,42,108,27,78,91,36,40,96,63,74,5,16,43],[47,8,57,12,66,55,41,83,9,6,89,30,119,56,54,90],[65,71,87,19,70,102,76,52,31,53,1,46,101,0,118,59],[18,20,44,79,81,45,61,60,68,50,14,69,10,125,80,15],[22,51,139,58,124,21,73,94,7,135,136,24,132,137,35,4],[129,130,141,37,126,133,162,165,64,205,270,11,29,38,127,49],[131,134,98,140,48,143,181,195,196,206,238,249,255,84,26,128],[99,138,95,144,145,146,147,161,163,164,167,62,170,23,175,177],[182,192,193,209,212,216,217,218,222,225,241,256,262,3,34,142],[148,149,150,151,152,153,155,156,157,158,159,160,171,176,183,184],[185,194,199,200,202,203,210,213,215,219,226,229,233,236,242,243],[244,253,263,284,285,97,154,166,169,172,174,178,179,186,187,188],[189,190,191,197,198,204,207,208,211,214,220,227,230,231,234,237],[240,245,246,247,248,250,251,252,254,264,265,267,268,317,350,367],[449,450,453,463,464,486,521,531,566,567,28,612,623,667,668,2],[112,168,173,180,201,72,75,221,223,224,228,232,33,235,239,257],[258,259,260,261,266,269,271,272,273,279,280]]
def stop_d_5 : List (List Nat) := [[w85,w0,w1,w86,w8,w87],[w88,w89,w8,w90,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 2 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[w92,w1,w93,w8,w28,w16,w91],[w0,w1,w94,w95,w8,w16],[w0,w1,w5,w86,w8,w87],[w85,w96,w0,w1,w86,w8,w16],[w97,w98,w99,w1,w5,w8,w16],[w98,w1,w93,w8,w16,w91],[w100,w1,w5,w8,w16,w91],[w101,w1,w5,w8,w16,w91],[w101,w102,w5,w8,w16,w91],[w97,w0,w92,w1,w93,w8,w16],[w97,w99,w92,w1,w5,w8,w16],[w97,w99,w92,w1,w93,w8,w16],[w97,w89,w99,w1,w93,w8,w16],[w92,w1,w93,w8,w90,w16,w91],[w1,w93,w103,w8,w90,w16,w91],[w88,w1,w93,w8,w90,w16,w91],[w89,w1,w93,w8,w90,w16,w91],[w88,w89,w99,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 2) (nx := stop_x_5) (decHints stop_P 84 [15123384541643870693,16541986297957211613,16267253936715324881,16076873263869636880,9259471752445151600,9295728767186047004,1116893948566105272,8133270902020631730,123330228682]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 18 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w0,w102,w5,w13,w8,w16,w91],[w0,w1,w5,w104,w8,w16,w91],[w3,w102,w105,w5,w8,w16,w91],[w3,w0,w102,w5,w106,w8,w16,w91],[w85,w107,w3,w0,w1,w8,w16,w91],[w99,w1,w5,w108,w8,w16,w91],[w66,w46,w22,w5,w109,w16,w91],[w0,w110,w22,w1,w5,w16,w91],[w46,w111,w22,w5,w8,w16,w91],[w0,w110,w22,w5,w16,w91],[w112,w46,w33,w5,w8,w16,w91],[w113,w46,w102,w5,w8,w16,w91],[w0,w27,w114,w5,w8,w16,w91],[w0,w115,w114,w5,w8,w16,w91],[w116,w0,w114,w5,w8,w16,w91],[w0,w27,w1,w117,w8,w16,w91],[w1,w34,w8,w118,w16,w91],[w0,w27,w119,w5,w8,w16,w91],[w0,w27,w1,w120,w8,w16,w91],[w0,w121,w1,w5,w8,w16,w91],[w0,w27,w102,w5,w8,w16,w91],[w107,w0,w27,w1,w8,w16,w91],[w99,w27,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w122,w16,w91],[w123,w0,w1,w5,w8,w16,w91],[w124,w0,w1,w5,w8,w16,w91],[w125,w0,w1,w5,w8,w16,w91],[w0,w121,w102,w5,w8,w16,w91],[w125,w0,w102,w5,w8,w16,w91],[w126,w0,w1,w5,w8,w16,w91],[w0,w127,w1,w5,w8,w16,w91,w128],[w129,w0,w1,w5,w130,w91],[w1,w93,w8,w28,w16,w91],[w0,w131,w5,w8,w16,w132],[w0,w114,w1,w5,w8,w16,w132],[w12,w0,w114,w133,w8,w16,w91],[w134,w0,w114,w49,w8,w16,w91],[w135,w114,w1,w5,w8,w16,w91],[w0,w114,w5,w130,w16,w91],[w135,w114,w5,w8,w16,w91],[w0,w114,w5,w8,w16,w132],[w134,w0,w114,w133,w8,w16,w91],[w0,w114,w5,w130,w133,w16,w91],[w0,w1,w117,w130,w16,w91],[w0,w1,w117,w8,w16,w132],[w134,w0,w1,w136,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 18) (nx := stop_x_6) (decHints stop_P 227 [5800601264861725921,13971676871355916478,12746597487160988394,14654172109067014124,16176397561489383438,18303161590729474326,1490708935751899916,16983607118118391918,16266662715205144087,18307185131710193216,16983795365961917958,359753477530127894,16575214825938990566,4964425029109301327,16230419887770691166,1179909833166315551,6777970085658494718,12560731104932282059,296491071944372196,1950338200218502910,4524866588237106430,18306543963286057185,12785693104116458242,16482834964359999457,13514748244931985409,6830584039747870958]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w137,w0,w1,w5,w16,w132],[w0,w33,w1,w5,w8,w16,w132],[w0,w138,w1,w5,w8,w16,w91],[w139,w0,w1,w5,w8,w16,w91],[w0,w1,w94,w130,w16,w91],[w0,w1,w94,w49,w8,w16,w140],[w12,w0,w1,w94,w8,w16,w140],[w0,w22,w1,w5,w94,w16,w140],[w0,w1,w94,w141,w16,w91],[w0,w1,w94,w142,w8,w16,w140],[w143,w0,w1,w94,w8,w16,w140],[w0,w22,w1,w94,w16,w140],[w0,w1,w5,w130,w87,w91],[w0,w1,w5,w49,w8,w87,w140],[w12,w0,w1,w5,w8,w87,w140],[w0,w1,w5,w67,w8,w87,w91],[w0,w22,w1,w5,w87,w140],[w96,w0,w1,w5,w86,w8,w16],[w144,w0,w1,w5,w8,w16,w91],[w0,w145,w1,w5,w8,w16,w91],[w99,w1,w5,w8,w146,w16],[w147,w0,w1,w5,w8,w16,w91],[w0,w102,w5,w130,w16,w91],[w107,w0,w1,w130,w16,w91],[w0,w1,w5,w130,w148,w91],[w149,w0,w1,w5,w130,w91],[w0,w1,w150,w130,w16,w91],[w151,w0,w1,w130,w16,w91],[w0,w1,w5,w130,w152,w91],[w99,w1,w5,w130,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 18) (nx := stop_x_6) (decHints stop_P 228 [12713635415595249633,18302681543510872033,6779858961990411532,16262586083678728197,5971792338838691413,6692361133674717214,9430820064637018510,351802906366792960,647959662067638656,18325727288980135953,1649741181088489482,5903606550367393038,17429350936133312477,279573581617532592,280681249809687838,8061476704353326334,13457285346766843408,16020200038023385825,1161895382969375968,11421375145343705150,18310244631532437984,3544298126912249865,17284827457273192670,18306828736047808081,792161499809250057,62488475164823520]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w153,w1,w5,w130,w16,w91],[w154,w137,w0,w1,w5,w16],[w137,w99,w1,w5,w16,w91],[w137,w153,w1,w5,w16,w91],[w155,w0,w1,w5,w8,w16,w91],[w156,w0,w102,w5,w49,w8,w16,w91],[w85,w0,w102,w49,w8,w16,w91],[w157,w0,w1,w5,w86,w8,w16,w91],[w85,w0,w1,w86,w8,w16,w91],[w158,w0,w1,w5,w86,w8,w16],[w159,w0,w1,w5,w8,w16,w91],[w97,w99,w1,w5,w49,w8,w16],[w98,w0,w1,w5,w8,w16,w91],[w99,w1,w93,w49,w8,w16,w91],[w98,w99,w1,w5,w8,w16,w91],[w160,w99,w1,w5,w49,w8,w16,w91],[w12,w113,w0,w102,w5,w8,w16,w91],[w12,w0,w102,w106,w8,w16,w91],[w97,w12,w99,w1,w5,w8,w16],[w88,w99,w1,w5,w8,w16,w91],[w12,w99,w1,w93,w8,w16,w91],[w12,w160,w99,w1,w5,w8,w16,w91],[w161,w0,w1,w5,w67,w8,w91],[w66,w162,w1,w5,w8,w16,w91],[w0,w1,w5,w67,w8,w163,w91],[w99,w1,w5,w67,w8,w16,w91],[w153,w1,w5,w67,w8,w16,w91],[w164,w1,w165,w5,w8,w16,w91],[w166,w0,w33,w1,w5,w8,w91],[w112,w167,w1,w5,w8,w16,w91],[w0,w33,w1,w5,w8,w16,w168],[w99,w33,w1,w5,w8,w16,w91],[w153,w33,w1,w5,w8,w16,w91],[w169,w0,w1,w5,w8,w16,w91],[w0,w170,w1,w5,w8,w16,w91],[w0,w171,w1,w5,w8,w16,w91],[w0,w102,w1,w5,w172,w8,w16,w91],[w156,w1,w105,w5,w8,w16,w91],[w156,w0,w1,w5,w106,w8,w16,w91],[w0,w102,w1,w5,w173,w8,w16,w91],[w113,w174,w1,w5,w8,w16,w91],[w85,w113,w0,w1,w5,w8,w16,w91],[w0,w102,w5,w172,w8,w16,w91],[w156,w102,w105,w5,w8,w16,w91],[w156,w0,w102,w5,w106,w8,w16,w91],[w0,w102,w5,w173,w8,w16,w91],[w113,w174,w102,w5,w8,w16,w91],[w85,w113,w0,w102,w5,w8,w16,w91],[w175,w0,w102,w5,w106,w8,w16,w91],[w85,w0,w102,w106,w8,w16,w91],[w0,w102,w5,w130,w106,w16,w91],[w85,w176,w0,w102,w5,w8,w16,w91],[w107,w0,w177,w1,w8,w16,w91],[w97,w0,w1,w93,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 18) (nx := stop_x_6) (decHints stop_P 440 [4715239187438120928,6949024271123745534,14880153414588962558,1288049129403846676,3322335027630649134,1066154931538923180,6046157809075409377,14867577904297680512,13539159581964822528,4524711342620344556,17055383422072554783,16489382600810135554,1005122269130899906,16483422891205926022,2183434723576048821,2242452997240910308,6980383323041950901,9245289501461332987,10001026800585541128,16730399572310377502,4524860395462590549,12889796831388958992,14434282117729745132,612499362060484833,9358974723531038943,16126206153001454366,7357786978423786848,4473573428105344,16149419947593109774,16158443642608963162,13835594677201715215,9286508528017507812,13123237849159230494,16240527038351437793,18007852431981448768,9566463706974920275,1144400156397804414,1577954208842554976,3320212587777113102,2169269098093293328,5828030587866295468,3449790384803602750,16213309042267439120,2238341654695824068,8467000026205713,16916418505879504353,16262521252943014961,2273862476787245151,12851682394]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w99,w178,w1,w5,w8,w16],[w97,w99,w1,w179,w5,w8,w16],[w97,w180,w99,w1,w5,w8,w16],[w97,w99,w1,w5,w93,w8,w16],[w97,w99,w1,w93,w8,w16],[w97,w181,w99,w1,w8,w16],[w0,w92,w1,w5,w8,w16,w91],[w0,w92,w1,w93,w8,w16,w91],[w89,w0,w1,w93,w8,w16,w91],[w99,w1,w5,w182,w8,w16,w91],[w99,w92,w1,w5,w8,w16,w91],[w1,w93,w8,w90,w16,w91],[w99,w92,w1,w93,w8,w16,w91],[w99,w1,w93,w103,w8,w16,w91],[w88,w99,w1,w93,w8,w16,w91],[w89,w99,w1,w93,w8,w16,w91],[w0,w183,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 18) (nx := stop_x_6) (decHints stop_P 294 [16613222561324580832,425078165599178831,6997498776161936942,287773008948551774,14223203372810372072,1145636165905156177,8002645973219795073,7775473612851044446,306251288899749118,17057681826020999185,14636262222267875603,4616592913906216734,18099627482892264750,13911624741327626463,5827409711201603809,14722512497354338796,9151614526545652913,14631704700557087466,2261641746946834270,9115813973869945842,6980612961287964640,9794399137159648254,16658549334747021064,18050246943320730802,13132305137936502642,1016800640090771436,16532959843032687830,13962690323283381746,1004452258751235265,14684864116096310823,16077511410093700879,7983506122234511984,16388844433854820488,13271860484629728752,17541765871963338476,4511464427079288589,4072]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 147 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[w46,w184,w0,w5,w8,w16,w91],[w46,w0,w22,w5,w8,w16,w91],[w30,w0,w1,w13,w8,w16,w91],[w0,w1,w13,w8,w16,w91,w185],[w0,w1,w5,w186,w13,w8,w16,w91],[w187,w0,w1,w5,w13,w8,w16,w91],[w0,w1,w5,w13,w8,w16,w91,w140],[w188,w0,w1,w5,w13,w8,w16,w91],[w2,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w189,w8,w16,w91],[w0,w22,w1,w5,w190,w16,w91],[w0,w191,w1,w5,w8,w16,w91],[w0,w114,w1,w5,w8,w16,w91],[w0,w114,w5,w8,w16,w91],[w0,w1,w120,w8,w16,w91],[w32,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 204 [1383415575962804196,16143150739372379902,1002354373745238167,150868741484247854,3314789943515289086,64314837750001403,1146645355375283118,16523219816278634048,6115956807439417471,4468150297106034766,16145701553300177637,18305133152263286352,1440607209677840901,792329025499492326,5039160676147416587,8061462153557959198,17286248026114899521,16290362111979552257,3306590617988903167,3472242340214205022,18311688759955022430,215757072735003394,11181947217322717156,5118]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w5,w192,w8,w16,w91],[w184,w0,w45,w5,w8,w16,w91],[w23,w184,w0,w1,w5,w16,w91],[w193,w0,w5,w8,w16,w91],[w194,w0,w1,w5,w8,w16,w91],[w0,w1,w195,w5,w8,w16,w91],[w3,w0,w1,w5,w8,w16,w132],[w3,w0,w196,w1,w5,w8,w16],[w197,w0,w1,w5,w8,w16,w91],[w0,w1,w198,w5,w8,w16,w91],[w3,w1,w199,w5,w8,w16,w91],[w3,w200,w1,w5,w8,w16,w91],[w3,w1,w201,w5,w8,w16,w91],[w3,w135,w1,w5,w8,w16,w91],[w202,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 95 [3452485133725793947,7946853002359770690,143678561718624229,2017064956112800233,58516120465895396,2298251972477985534,16502312769459584514,18321135728148234847,2296852295144431630,16511601685213253186,1145360155792420943,5922203677265030660,12700120274504978942,16361]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w203,w0,w1,w5,w8,w16,w91],[w204,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w205,w16,w91],[w206,w0,w1,w5,w8,w16,w91],[w3,w0,w102,w1,w5,w8,w16,w91],[w3,w0,w102,w5,w8,w16,w91],[w107,w3,w0,w1,w5,w8,w16,w91],[w107,w3,w0,w1,w8,w16,w91],[w207,w0,w1,w5,w8,w16,w91],[w208,w0,w1,w5,w8,w16,w91],[w0,w114,w45,w5,w8,w16,w91],[w0,w1,w209,w5,w8,w16,w91],[w0,w1,w45,w117,w8,w16,w91],[w210,w0,w22,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 181 [16435884641331998363,18320748734448554223,13826112421168670743,18321135730837110337,16144937238778470416,6796459664786591323,5625893272978085344,10516080914614751472,6908543557415481312,2170418491316780625,16207988735816563541,16263927891176173595,16145082545837534726,1080373390421672415,6908814290357987808,1179909781512584801,1116980538563559486,13698681380364443180,16230615818816208865,4579846078935576607,714187781846425127,30041383422]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w22,w45,w5,w16,w91,w140],[w188,w0,w22,w45,w5,w16,w91],[w0,w1,w211,w5,w16,w91,w140],[w0,w212,w45,w5,w8,w16,w91],[w0,w1,w213,w5,w8,w16,w91],[w0,w1,w214,w5,w8,w16,w91],[w0,w102,w45,w5,w8,w16,w91],[w0,w1,w215,w5,w8,w16,w91],[w107,w0,w1,w45,w8,w16,w91],[w216,w1,w45,w5,w8,w16,w91],[w99,w1,w45,w5,w8,w16,w91],[w0,w1,w217,w5,w8,w16,w91],[w46,w0,w218,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 164 [1504323337793298843,4602730337422678702,18309349298540314129,1508058125398104871,13835462564678142718,15177096809406271458,1945834765591584746,16911280382612809214,16262498872391564929,16238623874621963803,13539613625745076991,16230651089082413025,6570295285739036172,287689619417374689,16576773732880933935,5641893222382092687,7341444079699674854,2442673034677341374,14730825688855602766,4604577456147982014,9889615314435]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w1,w218,w5,w16,w91,w140],[w20,w0,w1,w5,w8,w16,w132],[w20,w0,w196,w1,w5,w8,w16],[w0,w1,w5,w8,w219,w16,w91],[w0,w1,w220,w5,w8,w16,w91],[w20,w0,w102,w5,w8,w16,w91],[w107,w20,w0,w1,w8,w16,w91],[w20,w221,w1,w5,w8,w16,w91],[w222,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w108,w8,w16,w91,w223],[w0,w1,w5,w224,w8,w16,w91],[w46,w0,w22,w1,w5,w109,w16,w91],[w46,w0,w22,w5,w109,w16,w91],[w46,w0,w114,w1,w5,w8,w16,w91],[w46,w0,w114,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 174 [12889303228131180187,4602800706133296365,16149343461053603392,16171934092468568191,18303649116577480815,2449396483979674418,4529242429079793889,4529282087350517728,16202555070954192096,2305350496197427583,49510029312729061,359797477709833950,15195442298215077094,16263324966953312996,2182854095335723215,16411419325038461921,1418091704183643712,6981710811670447358,16261965188877508958,1990139053086940709,2945646618256794014,755406609390]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w22,w1,w5,w109,w16,w91],[w225,w0,w1,w5,w8,w109,w16,w91],[w46,w0,w226,w22,w1,w5,w16,w91],[w46,w0,w226,w22,w5,w16,w91],[w0,w1,w5,w227,w8,w16,w91],[w23,w0,w226,w1,w5,w16,w91],[w0,w226,w1,w5,w41,w16,w91],[w46,w0,w1,w117,w8,w16,w91],[w0,w22,w114,w1,w5,w8,w16,w91],[w46,w22,w1,w199,w5,w8,w16,w91],[w66,w46,w22,w1,w5,w8,w16,w91],[w66,w46,w1,w5,w8,w16,w91],[w46,w0,w22,w1,w5,w16,w91,w140],[w188,w46,w0,w22,w1,w5,w16,w91],[w46,w0,w22,w114,w5,w8,w16,w91],[w0,w22,w114,w5,w8,w16,w91],[w46,w22,w199,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 308 [12545637383531397376,13250520294390380001,9358689052047470571,16743821447050486830,17055379307869638703,16153873028355231332,22484042358623761,18368809583257913342,1080323976050238984,4602997670764699371,11520682874459975344,792101240847896080,4098379263578618592,3314896844764078158,16438140005766988001,4323703917254045207,16271751874153940193,13105561482023451824,16987210695075300331,63332139185405476,8519775786046434,9086907306083811003,95403605508559072,16545669662126432526,16149363890571599462,1015808204461850129,2165921487618314496,279539912448095457,16257438170893967630,16357353156437278208,16132278694577425927,480517684736]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w66,w46,w22,w5,w8,w16,w91],[w46,w0,w22,w5,w67,w8,w16,w91],[w46,w0,w22,w5,w16,w91,w140],[w188,w46,w0,w22,w5,w16,w91],[w46,w228,w1,w5,w8,w16,w91],[w46,w229,w0,w5,w8,w16,w91],[w46,w230,w1,w5,w8,w16,w91],[w0,w231,w1,w5,w8,w16,w91],[w46,w0,w33,w5,w8,w16,w91],[w0,w232,w1,w5,w8,w16,w91],[w0,w233,w1,w5,w8,w16,w91],[w46,w0,w212,w1,w5,w8,w16,w91],[w46,w0,w212,w5,w8,w16,w91],[w234,w0,w1,w5,w8,w16,w91],[w0,w110,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 183 [16216901524377378560,18305919517241467379,16815891119881642245,16252934604017311235,135567517839072769,5620791292899433214,1656761781120273121,1144478346544853729,1728849878545591984,9504581256530210785,287925914482929637,71512991894343654,6962531364005470515,1010462036398694766,1872952292938748390,2010520853927802082,16311504457137523454,13720745809570565650,16580844443234362338,1144390324769923199,16263597563665120865,3322001850992824447,3725594598]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w46,w0,w102,w1,w5,w8,w16,w91],[w46,w0,w102,w5,w8,w16,w91],[w107,w46,w0,w1,w8,w16,w91],[w0,w235,w1,w5,w8,w16,w91],[w46,w99,w1,w5,w8,w16,w91],[w0,w1,w236,w34,w8,w16,w91],[w4,w0,w27,w1,w5,w8,w16,w91],[w0,w114,w1,w5,w34,w8,w16,w91],[w0,w114,w5,w34,w8,w16,w91],[w0,w1,w117,w34,w8,w16,w91],[w11,w0,w27,w1,w5,w8,w16,w91],[w11,w27,w1,w5,w34,w8,w16,w91],[w11,w1,w34,w8,w16,w91,w185],[w0,w237,w1,w5,w34,w8,w16,w91],[w30,w0,w27,w1,w34,w8,w16,w91],[w0,w27,w1,w5,w29,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 298 [3151986742356595681,4340927140512534798,2197139147377744670,16265381245593170144,198124358841655539,16258295817111070222,16298092615914384819,8855784301511205071,1020036876446327998,9288482851584511974,431818781630101734,16577231147772043748,287738412900688095,16239675760264661216,5638647340733247040,13107847940396689377,17574310635003359980,16185492532759708912,3322254640793439846,16239447422435176991,16244748425393012332,4742262774265965490,17364961739764613422,16234985092144893643,1503662297725856950,7702648778248866686,287673892320907518,12758382322983722982,9086858865276124683,5613249499995682575,16230669171267592478,4690751136198626880,123342]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w31,w0,w27,w1,w5,w8,w16,w91],[w0,w237,w27,w1,w5,w8,w16,w91],[w238,w0,w27,w1,w5,w8,w16,w91],[w0,w27,w1,w5,w8,w16,w84,w91],[w239,w0,w27,w1,w5,w8,w16,w91],[w0,w27,w1,w5,w8,w16,w91,w140],[w188,w0,w27,w1,w5,w8,w16,w91],[w0,w27,w1,w5,w8,w16,w91,w223],[w22,w1,w199,w5,w34,w8,w16,w91],[w66,w22,w1,w5,w34,w8,w16,w91],[w66,w1,w5,w34,w8,w16,w91],[w0,w22,w1,w5,w240,w8,w16,w91],[w241,w0,w22,w1,w5,w8,w16,w91],[w241,w0,w1,w5,w34,w8,w16,w91],[w241,w0,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w29,w34,w16,w91],[w31,w0,w22,w1,w5,w34,w16,w91],[w31,w0,w22,w1,w5,w16,w91],[w0,w22,w1,w5,w34,w16,w91,w140],[w188,w0,w22,w1,w5,w34,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 453 [14684881863461193185,16581914563963565855,3333101694491693087,7945160489896229835,13596439285877447397,4678312433294209532,4652184666297590094,16446601461683634478,4676476119417867881,4475204094830438014,16258822786139667942,4569153685358206547,16225995461318803049,3338827990634495568,5973548000702889190,4499928246615467534,279735553314787300,16212974141362297060,1219296865072055366,2169891565322771758,16144874072485639392,16943131008591520211,1215979590528147684,16213258688058499086,18330970864978485760,16158431543591574788,13691755144591457894,13681989414483112673,16144874003807208683,16266544495556094896,16983078505869102660,2189277314072580111,16550195430715970016,7127985312504933301,12889599026933976014,16478217169641821932,16248647766922759697,7052969941356569041,1216128265923650782,7933951365104009472,9505513617725732321,17545870427087006,3317550262171599589,16158449132872875793,207568047364378130,2657477982]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w0,w1,w18,w34,w8,w16,w91],[w0,w1,w5,w242,w8,w16,w91],[w23,w0,w1,w5,w29,w16,w91],[w225,w31,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w243,w8,w16,w91],[w0,w1,w117,w8,w16,w91],[w30,w0,w1,w29,w34,w16,w91],[w31,w30,w0,w1,w34,w16,w91],[w0,w1,w34,w244,w8,w16,w91],[w245,w0,w1,w5,w8,w16,w91],[w0,w246,w1,w5,w8,w16,w91],[w0,w119,w1,w5,w34,w8,w16,w91],[w0,w119,w1,w5,w8,w16,w91],[w0,w247,w1,w5,w8,w16,w91],[w0,w212,w1,w5,w34,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 203 [1972082857467581414,18330142990305059310,6912657709578775316,16203418256300895840,2163668177368657479,16160043355332419559,6980595159199219280,6786959696889898782,1800877106756755938,72029212861673446,10128033848500878866,1945105264422150430,16364108799832866331,16574652162121231940,16983298271010220990,13524842334011031144,13324942610878844443,4327031580027394785,9124825688156282464,16451098690803740648,14871044179765214806,6194186913874889441,641320955677657574]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w248,w0,w1,w34,w8,w16,w91],[w0,w1,w5,w249,w8,w16,w91],[w250,w1,w5,w34,w8,w16,w91],[w0,w1,w5,w251,w8,w16,w91],[w0,w102,w1,w5,w34,w8,w16,w91],[w0,w102,w5,w34,w8,w16,w91],[w107,w0,w1,w34,w8,w16,w91],[w0,w1,w5,w122,w8,w16,w91],[w216,w1,w5,w34,w8,w16,w91],[w99,w1,w5,w34,w8,w16,w91],[w0,w1,w5,w252,w8,w16,w91],[w0,w253,w22,w5,w8,w16,w91],[w0,w254,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 206 [16237726707958551526,18310473064083800770,9295396315652417044,9682603196622562878,5755920275285869054,8500170729435632576,6133363211287550438,3354239331103008475,16255165480492400609,10133204606757072481,17352341387664679262,18309962621441468051,12568208884610248486,3680846539066861283,16608742052056829921,11813755478350180927,16153974420527652468,7414904100667670113,2179847663492334590,16772011833861488870,7775186573282410090,72023728504955102,2297318421247812030,2779578261827088]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w0,w22,w1,w5,w255,w16,w91],[w0,w256,w1,w5,w8,w16,w91],[w0,w257,w1,w5,w8,w16,w91],[w0,w257,w5,w8,w16,w91],[w258,w0,w1,w5,w8,w16,w259],[w258,w260,w0,w1,w5,w8,w16],[w261,w0,w1,w5,w8,w16,w91],[w23,w0,w1,w5,w236,w16,w91],[w258,w0,w1,w5,w8,w16,w132],[w258,w0,w196,w1,w5,w8,w16],[w0,w1,w262,w5,w8,w16,w91],[w258,w1,w199,w5,w8,w16,w91],[w263,w0,w1,w5,w8,w16,w91],[w0,w1,w264,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 114 [5403853224056770528,18311970201101426656,16347562978120164111,16357916210759245477,14475701693002161701,720101156995530248,16263025884426964960,16436448256788939039,5868156634433317298,18437743464143589630,13178688087827407280,216142085954301921,1233956623938691838,16263025924417788926,18309069523634486811,60097422339]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w265,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w266,w16,w91],[w258,w1,w5,w8,w267,w16,w91],[w0,w1,w5,w268,w8,w16,w91],[w258,w0,w102,w1,w5,w8,w16,w91],[w258,w0,w102,w5,w8,w16,w91],[w258,w107,w0,w1,w8,w16,w91],[w258,w221,w1,w5,w8,w16,w91],[w269,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w270,w8,w16,w91],[w271,w0,w1,w5,w8,w16,w91],[w272,w2,w0,w1,w5,w8,w16,w91],[w4,w0,w127,w1,w5,w8,w16,w91],[w0,w127,w1,w5,w273,w8,w16,w91],[w0,w127,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 184 [1080373252982720225,1260972792866791393,16435884719178518270,3110599750706933839,8533172540178400,6773607223388745435,4603153812891409947,16225960589155302928,18307149947255984131,12722634167758610467,16194453190269247457,648027207723020303,4602967986085232155,16936347256522600112,18329931825297628139,1864681646195860753,16946502102389481582,16581761796016053214,6779859446958194196,16937107937579904701,2182537963675458382,914432973930803260,174138105704933]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w272,w0,w1,w5,w273,w8,w16,w91],[w0,w1,w273,w8,w16,w91,w185],[w274,w0,w1,w5,w8,w16,w91],[w274,w0,w1,w5,w16,w91],[w274,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w275,w16,w91],[w276,w0,w1,w5,w8,w16,w91],[w137,w4,w0,w1,w5,w16,w91],[w277,w0,w1,w5,w8,w16,w91],[w0,w278,w1,w5,w8,w16,w91],[w0,w1,w279,w5,w8,w16,w91],[w280,w0,w1,w5,w8,w16,w91],[w281,w0,w1,w5,w8,w16,w91],[w4,w0,w1,w5,w282,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 170 [1143930054483280870,6909047815849143888,1949578213306916896,14979447354319441150,18310402440911953424,18336091099120918532,12704216823702610945,598470645845281540,1728837104903824992,7025581532511226699,6984720053005127422,12790188904098239742,16213801894009531630,16266468715450265276,2009080834725659295,13611617857273800702,16190136203017744353,16502875688474161583,16559173635350986251,7952759005496286724,3808]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w0,w283,w1,w5,w8,w16,w91],[w4,w0,w1,w5,w284,w16,w91],[w4,w0,w33,w1,w5,w8,w16,w91],[w285,w0,w1,w5,w8,w16,w91],[w0,w286,w1,w5,w8,w16,w91],[w4,w0,w287,w1,w5,w8,w16,w91],[w4,w0,w102,w1,w5,w8,w16,w91],[w4,w0,w102,w5,w8,w16,w91],[w288,w4,w0,w5,w8,w16,w91],[w107,w4,w0,w1,w8,w16,w91],[w0,w289,w1,w5,w8,w16,w91],[w0,w1,w5,w130,w28,w16,w91],[w0,w1,w5,w290,w8,w16,w91],[w129,w0,w1,w5,w49,w8,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 147 [16574371339159096064,14910027475892416543,12758673262518566886,16261965192807453422,17155387547854979199,18307325883745963493,16519764737727875863,5757853216257936915,1013837880665120256,13105484803097080032,287697113305713121,720271452934328289,76565797350538779,16262750365983637088,936214229766156463,3317669547569203168,690018193011247967,6790125540669133310,2533]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w291,w0,w1,w5,w8,w16,w91],[w129,w12,w0,w1,w5,w8,w91],[w292,w0,w1,w5,w8,w16,w91],[w129,w0,w22,w1,w5,w8,w91],[w0,w293,w1,w5,w8,w16,w91],[w129,w53,w0,w1,w5,w8,w91],[w0,w191,w1,w5,w8,w294,w91],[w129,w0,w191,w1,w5,w8,w91],[w0,w1,w5,w295,w8,w16,w91],[w129,w296,w0,w1,w5,w8,w91],[w0,w1,w5,w8,w297,w16,w91],[w0,w1,w5,w8,w298,w16,w91],[w230,w1,w5,w8,w28,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 115 [7949117105276587237,11385697877665877988,6775633783572946915,16392548366472316899,4530625615831404039,4868356555019388414,4692716169598066830,17284954116080012030,13827181145624014388,7945725890439344050,1224520478329013477,12686605197829509088,18303156535703765479,57104373311399959,206]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w0,w1,w5,w8,w299,w16,w91],[w0,w1,w5,w8,w300,w16,w91],[w99,w1,w5,w8,w28,w16,w91],[w0,w1,w5,w8,w301,w16,w91],[w0,w114,w131,w5,w8,w16,w91],[w0,w1,w131,w117,w8,w16,w91],[w0,w131,w117,w8,w16,w91],[w37,w0,w131,w5,w8,w16,w91],[w0,w131,w5,w8,w16,w91,w302],[w0,w114,w1,w117,w8,w16,w91],[w0,w114,w1,w303,w8,w16,w91],[w0,w114,w117,w8,w16,w91],[w0,w114,w303,w8,w16,w91],[w37,w0,w114,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 224 [5868155267502354400,10271689860194515198,207941734996282336,13249693598493960366,497839094828501735,8165000483516587648,3782513650543000462,3306590617988905184,3539796334624762462,16887986107254694622,16311527882595958409,16141180616936283809,16482644554044986875,18303033386072936639,6820106654655177229,16285859070821150179,11953360701188091919,71558322849702750,16743998458224996322,2730146912416964655,16480887656255187486,64370771048992256,1012851462251000846,14863532496257031706,12459051489]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w0,w114,w1,w5,w8,w16,w91,w302],[w0,w114,w1,w5,w133,w8,w16,w91],[w0,w1,w5,w133,w8,w16,w91],[w134,w0,w114,w1,w5,w8,w16,w91],[w134,w0,w1,w5,w8,w16,w91],[w0,w114,w1,w5,w8,w16,w91,w304],[w305,w0,w114,w1,w5,w8,w16,w91],[w0,w114,w5,w49,w8,w16,w91],[w12,w0,w114,w5,w8,w16,w91],[w53,w0,w114,w5,w8,w16,w91],[w0,w114,w5,w8,w16,w91,w306],[w272,w0,w114,w1,w5,w8,w16,w91],[w272,w0,w114,w5,w8,w16,w91],[w0,w114,w1,w5,w8,w16,w91,w185],[w37,w0,w114,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 386 [4467822300165445350,5421776173848333899,18143818990617421854,1066095356755592675,13704713972778519347,16983615946981954776,15336697370930851392,7979021836332821428,4750097969761204963,9300469866351709518,2178823791914699678,14187460048015339068,1065953372931654371,13478986817460224739,14790997872496141118,6781152554187310110,18359942581987292129,16725825720116699136,4477892668956328,9082327020554030143,13476719235339038184,3490041440114711342,16984578881926517870,9808362286551342909,12817531093289920529,15601844661533946091,7983493587156894188,4349983968211324443,4026220259515140142,16149422192395804798,143694005866266168,2369108840076444897,352950413177031914,16892453817050785182,71635587195076228,16158386495151801322,16002380252078706195,16263822822427900128,16149374098907005007,2531534798983231]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w0,w114,w5,w8,w16,w91,w302],[w0,w114,w5,w133,w8,w16,w91],[w134,w0,w114,w5,w8,w16,w91],[w0,w114,w5,w8,w16,w91,w304],[w305,w0,w114,w5,w8,w16,w91],[w0,w114,w5,w8,w16,w91,w185],[w0,w1,w117,w49,w8,w16,w91],[w12,w0,w1,w117,w8,w16,w91],[w0,w1,w117,w8,w16,w91,w185],[w37,w0,w1,w117,w8,w16,w91],[w0,w1,w117,w8,w16,w91,w302],[w0,w1,w117,w307,w8,w16,w91],[w134,w0,w1,w117,w8,w16,w91],[w0,w22,w1,w117,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 340 [339096945332983270,498969371401407262,1023127997106703633,1765838578604981279,4260190291597467443,1290300569563269214,4385610904902672001,9808503024308199198,1504684878217734161,1766224438656889662,12315105267084683326,4540244049131593742,18302769520815779341,17186316583797975042,14654152092417917409,16370046854163837038,17568255647091256241,9302327850218873843,13478729356568695070,9362095799249337150,16248454599279542552,5755888389385612211,16862319307555696129,5425430499494330575,1991400739444162075,5425551134991389694,7983509942422516192,12746082046199394224,6791216298344849387,9300469867492560264,2178859109427641246,1765952943558962939,16234943869384466049,9331952968401021875,16361293772772359704,1144985263550823943,15872]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w53,w0,w1,w117,w8,w16,w91],[w0,w1,w117,w8,w16,w91,w306],[w272,w0,w1,w117,w8,w16,w91],[w0,w1,w117,w8,w16,w91,w308],[w11,w0,w1,w5,w8,w16,w132],[w0,w1,w5,w136,w8,w16,w91],[w11,w0,w1,w5,w130,w16,w91],[w0,w1,w5,w8,w309,w16,w91],[w310,w0,w1,w5,w8,w16,w91],[w11,w135,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w118,w16,w91],[w0,w1,w311,w5,w8,w16,w132],[w0,w196,w1,w311,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 173 [570744871858354144,16739522536653991422,16143151218822087231,16726648308833878063,17640038645364556062,17501520308594623701,18307308295535386987,5584106295419527174,12889634473326328653,13654633689281083115,1244152714435235819,210460684427792872,16425739657389219771,16986416839825285266,16753011179613192367,16505409526887764799,16200569632178700815,16249820752910385311,2377343026352509215,18346361195750047716,18346361169980482650,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w32,w0,w1,w5,w8,w16,w132],[w32,w0,w196,w1,w5,w8,w16],[w0,w1,w5,w312,w8,w16,w91],[w313,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w39,w8,w16,w132],[w0,w196,w1,w5,w39,w8,w16],[w0,w314,w1,w5,w8,w16,w91],[w0,w1,w5,w49,w8,w16,w132],[w12,w0,w1,w5,w8,w16,w132],[w0,w1,w5,w8,w52,w16,w132],[w23,w0,w1,w5,w8,w16,w132],[w0,w1,w5,w8,w41,w16,w132],[w0,w196,w1,w5,w49,w8,w16],[w12,w0,w196,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 126 [3333191394136456859,4791805504561610395,16430063706332633902,4634179504742220593,16478934799516343086,16454462655499747727,16004559708704845999,793513026112266213,11422506954062238180,9407990545753640164,6980548902672917662,4674702371274626814,3319556540596314088,793829687707992804,16216306697181467108,8515717105516097]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w0,w196,w1,w5,w8,w16,w315],[w225,w0,w196,w1,w5,w8,w16],[w0,w196,w1,w5,w8,w16,w59],[w316,w0,w1,w5,w8,w16,w91],[w137,w37,w0,w1,w5,w16,w91],[w0,w317,w1,w5,w8,w16,w91],[w0,w318,w1,w5,w8,w16,w91],[w319,w0,w1,w5,w8,w16,w91],[w37,w0,w33,w1,w5,w8,w16,w91],[w0,w320,w1,w5,w8,w16,w91],[w37,w0,w102,w1,w5,w8,w16,w91],[w37,w0,w102,w5,w8,w16,w91],[w288,w37,w0,w5,w8,w16,w91],[w107,w37,w0,w1,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 168 [54012456419274724,2297997985291963134,16487116591050325507,16435603832679215247,17368692994129309935,431787286739476756,8074919102093791204,857097892581598494,6976046677331740670,1028145291034427646,16219416769386464409,16019796322739428256,18302892653502856672,1009057764855401218,3142979600244543051,16185392320969572366,5756080486896415931,81031508068053680,16153213401875877374,5425445560969584802,11520386930507160320,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w321,w1,w5,w8,w16,w91],[w37,w99,w1,w5,w8,w16,w91],[w0,w1,w5,w130,w16,w65,w91],[w137,w0,w1,w5,w16,w65,w91],[w0,w1,w5,w322,w8,w16,w91],[w0,w1,w5,w49,w323,w8,w16,w91],[w324,w0,w1,w5,w8,w16,w91],[w12,w0,w1,w5,w323,w8,w16,w91],[w0,w1,w5,w67,w8,w16,w65,w91],[w325,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w326,w16,w91],[w0,w1,w5,w8,w327,w16,w91],[w0,w1,w328,w5,w8,w16,w91],[w0,w1,w5,w329,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 184 [16144912975836094688,6794497791178573408,339090210217133542,16838964180832007344,16199996379245709172,4604594193763811503,792072783017999872,12997358940827291622,4891190717516435433,16221477543329071134,16437011210690424274,1027912530120298735,17501302889579372059,16267249099305193136,63828711814495814,1009103202938849278,6908555096664058924,16171884339661438529,2809853753465104592,247667330585251812,2186473107266355681]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w0,w33,w1,w5,w8,w16,w65,w91],[w0,w1,w5,w8,w330,w16,w91],[w0,w331,w1,w5,w8,w16,w91],[w332,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w333,w16,w91],[w0,w334,w1,w5,w8,w16,w91],[w0,w1,w5,w335,w8,w16,w91],[w0,w22,w336,w1,w5,w8,w16,w91],[w0,w22,w336,w5,w8,w16,w91],[w53,w0,w336,w5,w8,w16,w91],[w0,w337,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w338,w8,w16,w91],[w30,w0,w1,w338,w8,w16,w91],[w0,w339,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 169 [4472331372637304037,1265483587967340187,16266414379328351342,6764892504660513103,720042679116829182,16714794667574640609,287774421906506465,16176434947839553504,1071256494885716303,6794562593571741670,5251212781549389796,153298173604585534,17981071172174846,103552262775039166,1368601766740771302,15196304083329878758,4486957479996682705,792074321091520224,10368444120992571426,4782909454417409]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w340,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w341,w16,w91],[w342,w0,w1,w5,w130,w16,w91],[w342,w137,w0,w1,w5,w16,w91],[w342,w0,w1,w5,w67,w8,w16,w91],[w342,w0,w1,w5,w343,w8,w16,w91],[w342,w0,w1,w5,w284,w16,w91],[w342,w0,w344,w1,w5,w16,w91],[w342,w0,w33,w1,w5,w8,w16,w91],[w342,w0,w287,w1,w5,w8,w16,w91],[w0,w1,w5,w345,w8,w16,w91],[w143,w0,w1,w5,w8,w16,w91],[w346,w347,w0,w1,w5,w8,w16,w91],[w347,w0,w22,w1,w5,w8,w16,w91],[w347,w0,w22,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 222 [3333121025260905472,6908997641576775323,4728744437222925489,16640321118890103550,16144913045355643375,2021560861709427120,16241920336141221918,14866470219450883652,5467846585496784614,18306820253994911486,5408331553482728478,16491736403190932494,1243804601293886457,18332153170855506660,5757157431157188610,9101790601096061187,2166232513094163476,13925886395880390885,2306657807742877201,16021511508687999457,16154026920737013728,9029159685558764891,16878931638921717117,18304081331986505300,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w53,w347,w0,w5,w8,w16,w91],[w30,w347,w0,w1,w5,w8,w16,w91],[w0,w1,w94,w49,w8,w16,w91],[w12,w0,w1,w94,w8,w16,w91],[w0,w348,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w94,w8,w16,w91],[w30,w0,w1,w94,w8,w16,w91],[w0,w1,w5,w94,w8,w16,w140],[w0,w348,w1,w94,w8,w16,w91],[w0,w1,w94,w142,w8,w16,w91],[w143,w0,w1,w94,w8,w16,w91],[w349,w0,w1,w94,w8,w16,w91],[w0,w22,w1,w94,w8,w16,w91],[w53,w0,w1,w94,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 277 [2809689702625109248,2008638496017617637,18325754906453991518,6200992769854926851,16220862023485771790,1079492338080888048,3242116804256878817,9215791071431302164,1256474887876108577,16221420160951591150,10110020297056825602,16550166666295305612,11389855993179377152,58513203688955395,16223919917360996782,1990056542487004404,1013413344337795326,17307894513533320790,5768642792348837128,16220862023480530734,5899997192538626288,13915326794909505038,16214364182701608465,16194401788028313861,12686095410475884658,8277770794090958351,806124563598279653,8277770862927872254,85865852901]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w0,w1,w350,w94,w8,w16,w91],[w351,w0,w1,w94,w8,w16,w91],[w0,w1,w94,w8,w16,w140],[w0,w22,w1,w5,w352,w16,w91],[w0,w353,w1,w5,w8,w16,w91],[w354,w0,w1,w5,w49,w8,w16,w91],[w12,w354,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w87,w302],[w0,w1,w5,w49,w8,w87,w91],[w12,w0,w1,w5,w8,w87,w91],[w0,w22,w1,w5,w8,w87,w91],[w53,w0,w1,w5,w8,w87,w91],[w30,w0,w1,w5,w8,w87,w91],[w0,w1,w5,w8,w87,w140],[w355,w0,w1,w5,w8,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 303 [4468168849264506592,714537620089024002,633283985956737790,647984945980905262,10083998364781645840,1723295386823241633,16158406182442018304,5755601415722536505,5841134074531474993,1279377304330457246,5766909969103316302,16253020331064746302,5625489890719629441,1161436259672791013,16189848791914797825,126071302938426961,6118633661242692943,6133511340883334926,13899548879100990319,4604137166795068645,3316027318577784257,7998640384127405575,8277716918021197317,184627815021151205,8277716986858111230,1031869537115475936,10367412650142205665,1157434991699844624,11621243546938268526,16551539513350857359,4688280477418077869,9313086]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w356,w0,w1,w5,w8,w16,w91],[w96,w0,w1,w5,w130,w16,w91],[w96,w0,w1,w5,w49,w8,w16,w140],[w12,w96,w0,w1,w5,w8,w16,w140],[w0,w1,w357,w5,w8,w16,w91],[w96,w0,w1,w5,w67,w8,w16,w91],[w96,w0,w22,w1,w5,w16,w140],[w0,w358,w1,w5,w8,w16,w91],[w0,w1,w5,w130,w16,w91,w302],[w137,w0,w1,w5,w16,w91,w302],[w0,w1,w5,w359,w8,w16,w91],[w0,w1,w5,w49,w360,w8,w16,w91],[w361,w0,w1,w5,w8,w16,w91],[w12,w0,w1,w5,w360,w8,w16,w91],[w0,w1,w5,w67,w8,w16,w91,w302],[w362,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 247 [1031853205080776677,16220862132769525332,12540605625077464659,18325375447622092111,1976538516990713866,16518670436640338799,1544201410413137427,17429385873143501711,1232608914532655398,11592230523084549659,16145652036757742894,2162592020017599007,16148862567020821499,352861927726143219,5695081021493353486,1233951289451262708,1001248265043541505,16435040220160001022,18321294062084030959,5421850048994469149,136302127183029486,4487807053628702336,4472082008960557029,720101431933042916,12735368344813600992,16214082379566497284,16162094211268732608,1580013077023]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w0,w22,w363,w1,w5,w8,w16,w91],[w0,w22,w363,w5,w8,w16,w91],[w364,w0,w22,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w365,w16,w91],[w0,w1,w5,w8,w366,w16,w91],[w0,w1,w367,w5,w8,w16,w91],[w53,w0,w363,w5,w8,w16,w91],[w0,w1,w5,w368,w8,w16,w91],[w30,w0,w363,w1,w5,w8,w16,w91],[w0,w33,w1,w5,w8,w16,w91,w302],[w0,w1,w5,w8,w369,w16,w91],[w30,w364,w0,w1,w8,w16,w91],[w0,w370,w1,w5,w8,w16,w91],[w371,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w372,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 161 [13251118716427324896,5453300478962249956,16478706084260614142,12817540299602395231,215613340634726628,16436729155741948132,16216909071440044335,16429692748310851136,1152363932623438591,3818560108422954571,6776202537552059920,18310402990718980836,16216982177474142468,10512610186660734131,16234151831026012136,1370781494290755137,16723552343750621694,18310245196241965839,3333474446359912720,163816]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w0,w373,w1,w5,w8,w16,w91],[w0,w1,w5,w374,w8,w16,w91],[w0,w22,w375,w1,w5,w8,w16,w91],[w0,w22,w375,w5,w8,w16,w91],[w53,w0,w375,w5,w8,w16,w91],[w0,w376,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w377,w8,w16,w91],[w30,w0,w1,w377,w8,w16,w91],[w0,w378,w1,w5,w8,w16,w91],[w379,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w380,w16,w91],[w381,w0,w1,w5,w8,w146,w16],[w381,w0,w1,w5,w130,w16,w91],[w381,w137,w0,w1,w5,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 132 [16176434947839553504,6981940485631660335,16171885193735430430,16252929082572059318,18303445552188202500,6034795318485180675,16141180422052124414,496953339937304081,14323945116178704494,17287091350377987606,16176420099901161041,16724678632907100495,18338675159277113775,18338904171129856034,12674563105996399895,2449513881820446208,28645]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w381,w0,w1,w5,w67,w8,w16,w91],[w381,w0,w33,w1,w5,w8,w16,w91],[w0,w1,w5,w382,w8,w16,w91],[w383,w0,w1,w5,w8,w16,w91],[w0,w384,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w146,w16,w91],[w0,w385,w1,w5,w8,w16,w91],[w0,w385,w5,w8,w16,w91],[w386,w0,w1,w8,w16,w91],[w0,w1,w5,w8,w146,w16,w223],[w387,w0,w1,w5,w49,w8,w16,w91],[w12,w387,w0,w1,w5,w8,w16,w91],[w388,w0,w1,w5,w8,w16,w91],[w389,w0,w1,w5,w130,w16,w91],[w0,w1,w390,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 244 [279520048812263653,16739406922092176830,11037848694330418360,16478142068393142497,16437593755972776655,11520258700566613592,2153197878197026369,424208070087795950,16182340423216784318,12682435679041425631,16581695602009447393,11666044906838900385,16261964995593496702,3452095590862179890,9359516178214747696,472609671663478272,16743831356882217006,712704528061280399,1687023990858756,16212974413579120155,4616160404140236355,13826061843968025886,16141180666330938945,9124750104702370207,3450033352144191972,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w66,w389,w1,w5,w8,w16,w91],[w389,w0,w1,w5,w67,w8,w16,w91],[w391,w0,w1,w5,w8,w16,w91],[w392,w0,w1,w5,w8,w16,w91],[w389,w393,w1,w5,w8,w16,w91],[w389,w394,w1,w5,w8,w16,w91],[w395,w0,w1,w5,w8,w16,w91],[w389,w250,w1,w5,w8,w16,w91],[w389,w99,w1,w5,w8,w16],[w0,w1,w5,w130,w16,w84,w91],[w0,w1,w5,w130,w16,w91,w140],[w97,w0,w1,w5,w130,w16,w91],[w0,w1,w5,w130,w396,w16,w91],[w397,w0,w1,w5,w130,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 181 [9100418057698856928,16185446059573396704,15996979404204936720,15999007087947285732,1080390845163521770,18321100546733277152,4647679643930779664,9214369228329586942,16174942081394867776,18302927822623074368,1020937221905049113,215650409779265147,1955141110823518692,792072933403058750,3453612820273102509,17296636061216558848,7418520325381415028,4629665395745927904,13465793664650305646,3367289536050572810,15202938544444275632,18304013928564276923,10857861790465]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w0,w1,w5,w130,w16,w398,w91],[w0,w1,w5,w130,w16,w91,w399],[w400,w0,w1,w5,w130,w16,w91],[w0,w1,w5,w130,w16,w91,w223],[w158,w0,w1,w5,w130,w16,w91],[w239,w137,w0,w1,w5,w16,w91],[w137,w0,w401,w1,w5,w16,w91],[w137,w402,w0,w1,w5,w16,w91],[w137,w0,w1,w5,w16,w403,w91],[w137,w0,w1,w5,w16,w91,w223],[w404,w0,w1,w5,w49,w8,w16,w91],[w0,w1,w5,w405,w8,w16,w91],[w250,w0,w1,w5,w49,w8,w16,w91],[w0,w1,w5,w406,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 148 [3025858129587908576,17127999056971628251,1073289366518825119,180115033492655934,17062009569215978238,1152373832304951791,7845510136738131941,16436729137666204158,864226856804458623,12749662709051293259,1368545797894844398,5650169279046352872,9136623324375075439,4675238759264632384,12673907674356318350,17055448327173171920,14640711903556386742,16743850901109379019,15078018270332210753,8064170258911543264,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w407,w0,w1,w5,w8,w16,w91],[w408,w0,w1,w5,w49,w8,w16,w91],[w0,w102,w5,w49,w8,w16,w91],[w107,w0,w1,w49,w8,w16,w91],[w0,w1,w5,w86,w8,w16,w91],[w158,w0,w1,w5,w49,w8,w16,w140],[w216,w0,w1,w5,w49,w8,w16,w91],[w0,w1,w5,w409,w8,w16,w91],[w0,w1,w5,w49,w8,w148,w91],[w97,w0,w1,w5,w49,w8,w16,w223],[w99,w0,w1,w5,w49,w8,w16,w91],[w99,w1,w5,w49,w8,w16,w91],[w153,w1,w5,w49,w8,w16,w91],[w0,w1,w5,w410,w8,w16,w91],[w0,w1,w5,w49,w411,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 397 [5758330679803088539,1963094993083760257,16262505835564360078,15781710046638841366,4480833358136220462,16385489551488887918,11422790878254454917,16550224984214310651,17128563145815554818,9808520615957057339,1228232958786690684,2196693355111493804,14479178276593172187,9362377257039101659,1751757851886741448,138134814381369486,9289457425930022528,2166484291181005662,15123593010471547621,16721322138220253668,4472607499324780113,2298267365669064677,9648221802399690547,16539544295319673758,7962376120367419268,16500057975645175813,13353115493691679952,4488978203067666716,13710335290010023748,6138015282115265536,4488992733981239239,13731244692860095599,3363047533161412748,1046927490886713572,14045248524763199564,13789596350294020841,8996207333009375722,17374404054072943646,792187030931563686,12754476924925705932,9808014380229990540,131114580817505821,405945733096]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w0,w1,w5,w49,w412,w8,w16,w91],[w413,w0,w1,w5,w8,w16,w91],[w12,w404,w0,w1,w5,w8,w16,w91],[w414,w0,w1,w5,w8,w16,w91],[w12,w250,w0,w1,w5,w8,w16,w91],[w415,w0,w1,w5,w8,w16,w91],[w85,w0,w1,w5,w8,w16,w91],[w12,w408,w0,w1,w5,w8,w16,w91],[w12,w0,w102,w5,w8,w16,w91],[w12,w107,w0,w1,w8,w16,w91],[w158,w12,w0,w1,w5,w8,w16,w140],[w12,w216,w0,w1,w5,w8,w16,w91],[w416,w0,w1,w5,w8,w16,w91],[w12,w0,w1,w5,w8,w148,w91],[w97,w12,w0,w1,w5,w8,w16,w223],[w417,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 307 [9223905566550704101,18100950056361527294,12466806183513963822,16446601498657819390,4473729959013400851,16263874903597260260,1224445874134896856,16757418915692347368,5397720626573470906,1656904236740175118,17271835702474116859,16989972440833076786,14982829315859373653,1985616711798070912,9430870555349999966,10245950500507870510,9808471619887369947,1937034163668147900,13295439489019474750,1014136434893687533,9808471619887382235,1954101472960667324,9575178966746128734,1578562645852022030,5639340034349982990,18104131088244593121,16722233009471022587,16508505240439426642,6799395560879947951,6378326446053695461,17874315127471597662,13294172999978641604,16720456719095718895,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w12,w99,w0,w1,w5,w8,w16,w91],[w12,w99,w1,w5,w8,w16,w91],[w12,w153,w1,w5,w8,w16,w91],[w12,w0,w1,w5,w411,w8,w16,w91],[w12,w0,w1,w5,w412,w8,w16,w91],[w0,w1,w199,w5,w67,w8,w16,w91],[w161,w0,w22,w1,w5,w8,w91],[w418,w0,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w150,w8,w16,w91],[w66,w0,w1,w5,w67,w8,w16,w91],[w0,w1,w5,w150,w8,w16,w91],[w0,w200,w22,w1,w5,w8,w16,w91],[w0,w200,w22,w5,w8,w16,w91],[w162,w0,w22,w1,w5,w8,w16,w91],[w0,w1,w5,w67,w8,w16,w419,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 387 [13848093576067813069,6981724035046928868,18157192957512134236,13539050085276233956,1971589571251423372,16487237393058745627,6642453148017485830,16487554258558696494,13542858205058075824,2214628692347380782,4750114872450899036,16728900473605460174,4893163064524804361,9808014842711146720,6810643201781499964,287770678253324005,3319962502110398440,1009105444101046752,17357114877399662817,14979128774245146836,16158441439627316754,7944437567462587971,1170900783139504096,16983321854356683521,63568128910253573,63899543642487630,354571477145292539,13680805180483746750,5621633657752117437,12676419914349543908,5827691707918650880,1233424541445700398,12971920893009563,567908869746561505,647964061988086142,1382833654065037281,16202808922395115550,12539399111199186448,17131695051632586413,13970199218670002884,14551533]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w0,w1,w5,w67,w8,w16,w91,w420],[w421,w0,w1,w5,w67,w8,w16,w91],[w0,w22,w422,w5,w67,w8,w16,w91],[w0,w22,w1,w5,w67,w16,w91,w140],[w423,w0,w1,w5,w67,w8,w16,w91],[w162,w0,w1,w5,w67,w8,w16,w91],[w0,w1,w67,w8,w16,w59,w91],[w424,w0,w1,w5,w67,w8,w16,w91],[w0,w1,w5,w425,w67,w8,w16,w91],[w426,w0,w1,w5,w67,w8,w16,w91],[w0,w1,w5,w67,w8,w16,w91,w223],[w158,w0,w1,w5,w67,w8,w16,w91],[w0,w22,w422,w1,w5,w8,w16,w420],[w0,w22,w422,w5,w8,w16,w420],[w0,w22,w102,w1,w5,w8,w16,w91],[w0,w22,w102,w5,w8,w16,w91],[w427,w0,w22,w1,w5,w8,w16,w420],[w151,w0,w22,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 384 [17128037166567241696,15851265433931353602,7988028984754561102,63337251370565857,13766951410281295488,5628389091455012366,16154955026750620645,77089569431891602,16501438640971440446,12817278465946676660,17200900981104968429,5686645481659174420,10251565072394497725,16500058178753507552,792072653266676692,17132800959219544041,16167408426045537792,6777088424266752220,15010468206235070944,4475485183832867563,14042256759651943397,16993469853380515054,67472494435245698,787232111035567998,16149496963723814926,16168417184264077765,6334328272961032255,720018372531642542,89512262508813932,17127366267068539344,2206922010970004995,1296485437402950624,352281351809795811,1144053054268519326,9862884275884424752,16179197071272459310,16734815370929827252,9362335880322670643,1079457704182821678,16739318985452957403,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w0,w22,w1,w5,w8,w163,w91],[w428,w0,w22,w5,w8,w16,w91],[w429,w0,w5,w8,w16,w91],[w0,w22,w1,w201,w5,w8,w16,w91],[w0,w22,w1,w5,w430,w16,w91],[w0,w22,w201,w5,w8,w16,w91],[w0,w22,w1,w5,w431,w16,w91],[w0,w432,w22,w5,w8,w16,w91],[w0,w22,w5,w8,w433,w16,w91],[w0,w22,w5,w284,w16,w91],[w40,w0,w22,w1,w5,w8,w16,w91],[w434,w0,w1,w5,w8,w16,w91],[w0,w22,w435,w5,w8,w16,w91],[w436,w0,w22,w1,w5,w16,w91],[w0,w437,w22,w1,w5,w8,w16,w91],[w0,w22,w1,w438,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 219 [5827917334078091232,16163489294984273950,12673139238769045615,16213070810966065426,351701060863684102,2008744250987176222,12889405598788542542,383337436620632557,3740889145106688558,2152734907278427134,6476244642451955454,12704620592865811966,31491121087533028,13826102056330990078,16743824764644680112,7944351811129708687,1015527073082818022,16507942294792311781,495710883628843183,3566821690548675006,12817526108934627422,16248424573924425956,16158384596958858832,2201099265137200804]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w0,w1,w438,w5,w8,w16,w91],[w0,w22,w1,w5,w439,w16,w91],[w427,w0,w22,w1,w5,w16,w140],[w440,w0,w1,w5,w8,w16,w91],[w107,w0,w22,w1,w8,w16,w91],[w440,w0,w22,w1,w5,w16,w91],[w158,w0,w22,w1,w5,w16,w140],[w0,w1,w441,w5,w8,w16,w91],[w0,w22,w1,w5,w8,w148,w91],[w99,w22,w1,w5,w8,w16,w91],[w153,w22,w1,w5,w8,w16,w91],[w442,w0,w1,w5,w8,w16,w91],[w0,w22,w443,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 247 [15811723643450294757,2223421430918808318,11736474354607828507,16863163878694902574,137938168265482248,3314899937541413678,16370263168044086245,16508223710615035474,6909522439433616903,3328195172416290304,63922300416774112,4412686499847333294,18303162689956933600,18306256784382223143,18304848881181714955,18302646357259182848,2183135373985638428,2192212889891291360,11387038038838025984,18303164128280436812,280364536253440275,1080305367218644158,16169611950207951080,16581924034367709227,4504697769707359749,14708301952716910284,16158577423362876974,3690]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w0,w22,w443,w5,w8,w16,w91],[w444,w0,w22,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w445,w16,w91],[w99,w1,w5,w8,w52,w16,w91],[w153,w1,w5,w8,w52,w16,w91],[w0,w1,w5,w8,w446,w16,w91],[w447,w0,w1,w5,w8,w16,w91],[w53,w0,w200,w5,w8,w16,w91],[w0,w1,w5,w448,w8,w16,w91],[w23,w0,w1,w5,w449,w16,w91],[w0,w1,w5,w8,w450,w16,w91],[w23,w0,w1,w5,w244,w16,w91],[w0,w1,w5,w8,w451,w16,w91],[w23,w99,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 154 [16574933292021755878,16577329046242590815,1143970580193394688,16734817553586908352,13692036941372376773,1145610844240742115,9304406885237796481,4486024922428607726,10268928318598169569,13178693587976715980,6958031801868738537,189122635683813630,6779043223470775054,18308791759951450085,9290897642356729110,10199824686478581902,2201660435506339816,16738875416162733192,7054905364760287442,46]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w23,w153,w1,w5,w8,w16,w91],[w53,w0,w201,w5,w8,w16,w91],[w53,w0,w102,w5,w8,w16,w91],[w107,w53,w0,w1,w8,w16,w91],[w53,w0,w1,w5,w8,w148,w91],[w0,w1,w452,w5,w8,w16,w91],[w53,w99,w1,w5,w8,w16,w91],[w53,w153,w1,w5,w8,w16,w91],[w53,w0,w443,w5,w8,w16,w91],[w453,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w454,w8,w16,w91],[w0,w1,w5,w455,w8,w16,w91],[w0,w1,w5,w456,w457,w8,w16,w91],[w97,w0,w1,w5,w456,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 167 [9514977985106020326,16153846786339902462,1023985836638633527,231900230766911456,16180959502377621502,16135486037919945055,5502836069136072192,3111425229543694478,14403849369861354208,1145047894289416930,9806586023467417088,35999226141962208,16508223713567906302,16133036249291031007,5412835133470470066,16164841860276038670,16158493723465764943,16185472930497568815,1073334464150507136,210187053086]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w0,w1,w5,w8,w458,w16,w91],[w427,w0,w1,w5,w459,w8,w16,w91],[w225,w0,w1,w5,w8,w430,w16,w91],[w0,w1,w5,w8,w460,w41,w16,w91],[w225,w0,w1,w5,w8,w439,w16,w91],[w225,w461,w0,w1,w5,w8,w16,w91],[w225,w0,w1,w5,w8,w462,w16,w91],[w463,w0,w1,w5,w8,w16,w91],[w239,w0,w1,w5,w343,w8,w16,w91],[w0,w1,w464,w5,w8,w16,w91],[w465,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w466,w8,w16,w91],[w30,w0,w1,w282,w8,w16,w91],[w0,w1,w5,w8,w467,w16,w91],[w0,w1,w5,w8,w468,w16,w91],[w239,w0,w1,w5,w284,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 181 [16487128132016078400,3316870470717148680,16718767305656263144,16725812563554133426,9574686535060612050,16851603185371185918,209450393388908130,44613796387020872,16020966811189009896,6812795811511817952,18338657957080629728,2881844035468649478,17136733204315692513,12830727086301838944,18302681542888948965,6332638312455463965,3174502159957561598,7962434374078816798,2881830764957400579,7084136005935165416,2233364507958054238]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w469,w0,w1,w5,w284,w16,w91],[w470,w0,w1,w5,w284,w16,w91],[w471,w0,w1,w5,w8,w16,w91],[w472,w0,w33,w1,w5,w8,w16,w91],[w473,w0,w1,w5,w8,w16,w91],[w40,w0,w33,w1,w5,w8,w16,w91],[w30,w40,w0,w1,w8,w16,w91],[w474,w0,w1,w5,w8,w16,w91],[w0,w33,w1,w5,w8,w41,w16,w475,w91],[w74,w0,w33,w1,w5,w8,w16,w91],[w164,w0,w33,w1,w5,w8,w16,w91],[w0,w33,w1,w165,w5,w8,w16,w91],[w112,w0,w33,w1,w5,w8,w16,w91],[w167,w0,w33,w1,w5,w8,w16,w91],[w0,w33,w1,w5,w8,w16,w475,w91],[w476,w0,w33,w1,w5,w8,w16,w91],[w0,w33,w1,w5,w8,w16,w91,w477],[w478,w0,w33,w1,w5,w8,w16,w91],[w239,w0,w33,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 334 [13698570172622614760,16722708109961805798,12315099769748742639,16940006990392728430,7934464802144969006,12704620468214902347,1144404803988645614,5300987773449017745,1958585755502752948,4670208299250024702,6805202799958072190,16592405532200829060,13756295695412093138,12700124691162996705,4350085121290670308,15341994729636409503,6791603318360707563,2167609788528374497,8052170523374653924,16378259103749443886,4325694032827247536,11191087793238391825,3335810805186607966,7034427380300199137,2153196157376797198,1037148750123909278,2189282952873795245,9128038041637493760,15341988308050255420,1035898388329252587,15852792446615633724,4558802124258936334,2198014584829883333,16744005736247230689,16842029109791535135,16200264103169285765,5756089504147246661,65152]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w0,w33,w1,w5,w8,w16,w91,w223],[w99,w1,w5,w8,w41,w16,w91],[w153,w1,w5,w8,w41,w16,w91],[w0,w1,w5,w8,w479,w16,w91],[w480,w0,w1,w5,w8,w16,w91],[w481,w0,w1,w5,w8,w16,w91],[w30,w0,w437,w1,w8,w16,w91],[w30,w99,w1,w5,w8,w16,w91],[w30,w153,w1,w5,w8,w16,w91],[w30,w0,w443,w1,w5,w8,w16,w91],[w30,w444,w0,w1,w8,w16,w91],[w482,w0,w1,w5,w8,w16,w91],[w97,w483,w0,w1,w5,w8,w16],[w484,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 182 [16746086497511930342,7199072598873756665,16622447774436354062,16738805053584736783,6817618712397994449,16442097772667170790,7380978332275572354,18321276499778232808,2873313047449952258,1031852154843685742,16141744096215580642,612735702924136831,195027124276199040,10234966753495818030,503981927166959592,16743821563602730523,6776202333333753344,3386250759362375656,6116466988752580581,8223537765242900990,18302681542620486462,405084824603]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w485,w0,w1,w5,w8,w16,w91],[w0,w486,w1,w5,w8,w16,w91],[w487,w0,w1,w5,w8,w16,w91],[w488,w0,w1,w5,w8,w16,w140],[w0,w489,w1,w5,w8,w16,w91],[w490,w0,w1,w5,w8,w16,w91],[w491,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w492,w8,w16,w91],[w0,w212,w1,w5,w493,w8,w16,w91],[w0,w1,w5,w493,w8,w16,w91],[w494,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w495,w8,w16,w91],[w0,w1,w495,w8,w16,w91],[w0,w1,w5,w496,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 220 [1945134612891054053,18304848825346527205,16518719530775602194,16149906180792017535,2185570391775242672,9853373377649774299,14547540086406496316,9177878918226420451,1080330720418991713,4602971281128779750,4819196791585963617,10244588534382050022,12492489891128721891,6792804632898714958,15195547680756149292,16921411164388237290,3019682372864043459,19417151937660046,5412770828211077608,3208814864427377182,12709132052224664094,2232411583713189857,10358199990968627176,503987544512399488,9216624325624528411,343204044016]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w0,w497,w1,w5,w498,w8,w16,w91],[w0,w497,w1,w5,w8,w16,w91],[w0,w499,w1,w5,w8,w16,w91],[w500,w0,w1,w5,w8,w16,w91],[w501,w0,w1,w5,w8,w16,w140],[w0,w1,w5,w502,w8,w16,w91],[w0,w503,w1,w5,w8,w16,w91],[w504,w0,w1,w5,w8,w16],[w505,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w506,w8,w16,w91],[w507,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w508,w8,w16,w91],[w156,w0,w102,w1,w5,w8,w16,w91],[w0,w102,w1,w105,w5,w8,w16,w91],[w113,w0,w102,w1,w5,w8,w16,w91],[w174,w0,w102,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 232 [12892643447333051931,16608793537730850793,7151961622929534402,9683845040798882894,1006528184240137758,1800962447134220084,49509973482299360,1946678815336438782,18339570841553288190,6056796545067509004,16262516803020854526,1945660461949668923,16226186201099471358,7917815118021340402,16437010541775689470,18303068570411466991,17567099656506433810,1864512026300637257,12414729597073215007,12745272784231461605,1864966199756126689,1009617047683909806,1031391319968056801,16211485177022762208,1864680413910343340,3314897394646798252,4336432151758880283,425201070305953183]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w0,w102,w1,w5,w106,w8,w16,w91],[w0,w1,w5,w106,w8,w16,w91],[w85,w0,w102,w1,w5,w8,w16,w91],[w156,w0,w102,w5,w8,w16,w91],[w0,w102,w105,w5,w8,w16,w91],[w113,w0,w102,w5,w8,w16,w91],[w174,w0,w102,w5,w8,w16,w91],[w0,w102,w5,w106,w8,w16,w91],[w85,w0,w102,w5,w8,w16,w91],[w509,w107,w0,w1,w8,w16,w91],[w510,w107,w0,w1,w8,w16,w91],[w85,w107,w0,w1,w8,w16,w91],[w511,w107,w0,w1,w8,w16,w91],[w512,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 385 [1161279111292526383,14259517044883131920,13671608899504846570,17130227073112919613,18090878224911048240,12553482363883887406,9431415974063210203,1197541781475028440,3331571062206095617,2139557403146043648,9812846944860716062,4336457288860507867,251921071295531054,215614775818584334,324000779368945649,5756090821930057232,16145684033272417408,14978990916670328338,14456462513868405232,792100283643788810,1979881662020923005,1927918806745812222,1720850785698946862,3885136306886468398,16385489255664911347,11422790878254454917,284257890554744892,6826480800586303203,17527476356539947836,16734840215801488131,18310228783024443423,12961647791065522432,2201138709156269677,18094054143867075089,12752092853701763390,18225986205143304222,9359357534231441731,4538395330349636636,9832748849938059489,16392816076909977309,9938795534181146202,18325305079198312350,647201]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w513,w0,w1,w5,w8,w16,w91],[w514,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w515,w8,w16,w91],[w0,w1,w515,w8,w16,w91],[w0,w1,w5,w516,w8,w16,w91],[w0,w517,w1,w5,w8,w16,w91],[w518,w0,w1,w5,w8,w16,w91],[w519,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w520,w8,w16,w91],[w97,w99,w0,w1,w5,w8,w16],[w97,w99,w1,w5,w8,w16],[w97,w444,w0,w1,w5,w8,w16],[w180,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 270 [936275657085569248,13596673910165928928,6820106106780499135,16501749941027401954,16042352381180133025,2232411102676852705,16225941760035922657,215645359612764191,2732029254964330417,18369075663514626590,17136444035081167110,5800933738214923872,12695616816610600574,16437855632398335977,4602964684711127478,4149474621637066320,557848762007980110,13150260146144616350,18310229221112183265,15705994248226715401,4540733567451189750,14952052969384730369,5753621687695261190,3526854386452562060,8506720129176732431,16262920356052012846,12990318992518161023,3179083958604054460,5497784801078534686,16429243591341121506,11385351844804308561]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w0,w1,w5,w93,w8,w16,w91],[w0,w1,w93,w8,w16,w91],[w99,w1,w179,w5,w8,w16,w91],[w180,w99,w1,w5,w8,w16,w91],[w99,w1,w5,w93,w8,w16,w91],[w99,w1,w93,w8,w16,w91],[w181,w99,w1,w8,w16,w91],[w99,w1,w5,w8,w90,w16,w91],[w160,w99,w1,w5,w8,w16,w91],[w0,w443,w1,w5,w521,w8,w16,w91],[w0,w1,w5,w521,w8,w16,w91],[w0,w522,w1,w5,w8,w16,w91],[w523,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w524,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 465 [1044838310598254112,18428397552642479840,2185059530963876732,16772498056474944224,16772498056474923013,15700141053989109253,18157261323258688046,6926127337962864991,1048280991191392774,14000649171328616063,16483176715040727268,2670056118908485727,16122407685108982318,17383664295335813712,13025748090807393938,16573401378270705660,2731383568438915073,138679683126152206,2196949706073966176,4548210267043006048,2196918734056202722,15772184787972708578,13753676121298628846,14753352348269799932,2201171830137456644,68928513534485216,2441727150170999822,2161998201154965326,4477115436570151970,790891694049403629,2440967518100976047,13839330896618055874,14929023892939928040,2310327723553319109,2442447291768898302,2442447292136230386,7281747542224997874,4602730013564133406,13972417906208681600,6782633244172878562,461584306486293216,6784477537987724896,864142606068789984,16158460130113869560,2179995239594262124,12962491118123665894,14620424897173479663,1131221302329257964,10080936345434305000,4323047613910778126,215780320862031515,2264889293081260008,197543603855]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w0,w525,w1,w5,w8,w16,w91],[w0,w1,w5,w526,w8,w16,w91],[w0,w527,w1,w5,w8,w16,w91],[w0,w528,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 147) (nx := stop_x_7) (decHints stop_P 34 [16176434947839553504,18325498625301303599,16216616024525889816,568542133499133451,4862]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((((((((((((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26) ++ stop_d_8_27) ++ stop_d_8_28) ++ stop_d_8_29) ++ stop_d_8_30) ++ stop_d_8_31) ++ stop_d_8_32) ++ stop_d_8_33) ++ stop_d_8_34) ++ stop_d_8_35) ++ stop_d_8_36) ++ stop_d_8_37) ++ stop_d_8_38) ++ stop_d_8_39) ++ stop_d_8_40) ++ stop_d_8_41) ++ stop_d_8_42) ++ stop_d_8_43) ++ stop_d_8_44) ++ stop_d_8_45) ++ stop_d_8_46) ++ stop_d_8_47) ++ stop_d_8_48) ++ stop_d_8_49)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26) stop_l_8_27) stop_l_8_28) stop_l_8_29) stop_l_8_30) stop_l_8_31) stop_l_8_32) stop_l_8_33) stop_l_8_34) stop_l_8_35) stop_l_8_36) stop_l_8_37) stop_l_8_38) stop_l_8_39) stop_l_8_40) stop_l_8_41) stop_l_8_42) stop_l_8_43) stop_l_8_44) stop_l_8_45) stop_l_8_46) stop_l_8_47) stop_l_8_48) stop_l_8_49)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 728 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w46,w3,w0,w1,w5,w8,w16,w91],[w46,w3,w0,w5,w8,w16,w91],[w46,w0,w1,w5,w8,w16,w91],[w3,w0,w1,w5,w13,w8,w16,w91],[w0,w1,w5,w13,w8,w16,w91],[w529,w0,w1,w5,w8,w16,w91],[w9,w0,w1,w5,w8,w16,w91],[w3,w0,w1,w5,w8,w190,w16,w91],[w0,w1,w5,w8,w190,w16,w91],[w530,w0,w1,w5,w8,w16,w91],[w184,w3,w0,w1,w5,w8,w16,w91],[w184,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 384 [16437624129849281001,10250440202793868886,4747083058564180711,16029975313511343502,1648792933183322338,8290694707646490126,16658420191985339150,5324951299854118553,4766005645853057646,4624728305156744574,6816726138105383694,18343976219076357778,16793405798141039113,2248434500397249264,8447417965976007733,7058620715308372660,16326280091344917807,8134111766418350640,2173796107984842722,16191300659399500063,12704622048294166051,16933617191702540782,337775134101081067,18302824462575789294,2658265064692245504,17501935961824702002,11665610442225673058,3308490014893007726,3908897848883613454,3450371554519431470,13484817045937712,1098966132720550670,18327928777052683849,16191019051565899818,9435288296177404720,12947864475946651147,5124890152567746784,5107119226379079924,16509704427420912414,44474030643798194]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w3,w0,w1,w5,w8,w16,w91,w531],[w532,w3,w0,w1,w5,w8,w16,w91],[w3,w0,w45,w5,w8,w16,w91],[w3,w0,w1,w5,w34,w8,w16,w91],[w3,w0,w1,w5,w8,w28,w16,w91],[w37,w3,w0,w1,w5,w8,w16,w91],[w3,w0,w1,w5,w8,w16,w91,w302],[w389,w3,w0,w1,w5,w8,w16,w91],[w3,w0,w22,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 193 [16662790923880383200,18321400778402561604,8074919489747017737,2173233282580406814,9090268655868551929,3016931128978251751,9088457448502649102,1026871798911807461,16176453636857586763,5611676725871150071,14868038517843303422,16187058425257941311,4647680173362164722,26991975345873102,16156661807855896830,16141180623386964271,575968720321396799,1084806772117520357,10524789214162390542,18302825562436198494,137674257785642755,17151371895768678910,12453865]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w23,w3,w0,w1,w5,w8,w16,w91],[w3,w0,w422,w1,w5,w8,w16,w91],[w272,w3,w0,w1,w5,w8,w16,w91],[w3,w0,w1,w5,w8,w41,w16,w91],[w30,w3,w0,w1,w5,w8,w16,w91],[w3,w0,w1,w5,w8,w16,w91,w185],[w427,w3,w0,w1,w5,w8,w16,w91],[w3,w0,w1,w5,w457,w8,w16,w91],[w3,w0,w1,w5,w8,w16,w91,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 312 [3523142083802767888,3335907227263438411,7966938013880618498,18346334416629083723,2182889704367712512,13067036194841325545,6333388071969623634,10806641478790853813,1010465141883740391,3233591122339346148,16187611481124548832,18304851024370328866,11179339823362091778,14430166238816750,10380772657612102451,2161956420906273566,1009666143215353499,2202329044101423115,4510671205636784096,18343196329725956064,17574454211954409473,12745222816498115890,4178877968066678274,8135125958751490016,1010465137320337934,5425524177022899172,5773584730079510501,2193831419074082718,1220440563725144032,2350843893599301646,64722615350079712,12817277871393345243,4821578869481273577,17501146776726069392,961547464899]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w188,w3,w0,w1,w5,w8,w16,w91],[w97,w3,w0,w1,w5,w8,w16,w91],[w4,w0,w1,w45,w5,w8,w16,w91],[w11,w0,w1,w45,w5,w8,w16,w91],[w0,w22,w45,w5,w8,w16,w91],[w0,w1,w211,w5,w8,w16,w91],[w533,w0,w1,w5,w8,w16,w91],[w534,w0,w1,w5,w8,w91],[w0,w1,w45,w5,w8,w16,w84,w91],[w239,w0,w1,w45,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 319 [1009563745302618336,13019907504948481538,5976292226997571588,18302891396448653536,16651776614425814272,18325746010469252864,1145394191633997832,71497117533208064,2009715604301198562,359746936227562238,16289786956683300587,13977960682739858965,3323444517301850555,359754976475741801,3426924574328730593,1233988500947295776,6815845753683874319,71664375074559456,1050429518652109792,12684175145947303435,2369088223330566887,8133697398015462923,16577199471606152169,4172926904645350194,16383697327666115086,504006110786807730,8246757841040882666,4478648802725587246,17414151356057436129,16301762286753866215,2209928353098232086,16311662998448037857,14851736813624945330,5668628947108804326,16599744515621895142,319]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w0,w1,w45,w5,w8,w16,w91,w140],[w188,w0,w1,w45,w5,w8,w16,w91],[w0,w1,w45,w5,w8,w16,w91,w223],[w3,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w535,w16,w91],[w0,w1,w218,w5,w8,w16,w91],[w20,w46,w0,w5,w8,w16,w91],[w20,w0,w1,w5,w8,w28,w16,w91],[w20,w37,w0,w1,w5,w8,w16,w91],[w20,w0,w1,w5,w8,w16,w91,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 284 [7344720905475382118,12889641821889523071,877748026895964909,1256102949295600358,11524064835609170543,17370919306508128096,1506223809104888072,2297186470926606753,13250080903853895360,7328172483677924880,1797076878191433214,18360171160596346086,10086064657496794629,18439434515244785894,796612727780486688,16293619823922034914,16366730422908550814,16366642440510300962,3358535362303879713,801243819151600431,2369088223335809566,8133697399784976398,13064676484669508585,10243335059790495968,16185533608309435183,4634169467677482574,13465793664650305646,18306821890354011690,8011344565603460105,5832131203714792964,6043942783274715134,4292882942]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w20,w389,w0,w1,w5,w8,w16,w91],[w20,w0,w1,w5,w457,w8,w16,w91],[w20,w0,w1,w5,w8,w16,w91,w140],[w188,w20,w0,w1,w5,w8,w16,w91],[w97,w20,w0,w1,w5,w8,w16,w91],[w46,w0,w1,w5,w108,w8,w16,w91],[w0,w1,w5,w108,w8,w16,w91],[w536,w0,w1,w5,w8,w16,w91],[w537,w0,w1,w5,w8,w16,w91],[w46,w0,w1,w5,w8,w109,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 286 [9214538847668793568,16171934023738785344,33669643961826892,5823119264580502895,232759674957477374,3679118747211484974,211022532897160923,16156927558848021758,1224421160928669106,16150154739274354178,2297080915737729266,5755612616144383680,16144559056433114816,1040578255231283215,12334798894735025442,144085544178036709,2297313999780766958,4670199201624489552,6781170444172976478,1202916947029562081,4269995478643053331,16221433106472808823,3523951917874313458,16791669530910830823,17358967472999260335,3129574297475016548,12818373731339659051,1014965449506308576,801099668960624358,5696207023783301094,2102930540236009239,16218586077934982190,8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w0,w1,w5,w8,w109,w16,w91],[w538,w0,w1,w5,w8,w16,w91],[w46,w0,w226,w1,w5,w8,w16,w91],[w0,w226,w1,w5,w8,w16,w91],[w258,w46,w0,w1,w5,w8,w16,w91],[w46,w4,w0,w1,w5,w8,w16,w91],[w11,w46,w0,w1,w5,w8,w16,w91],[w46,w0,w22,w1,w5,w8,w16,w91],[w46,w0,w22,w5,w8,w16,w91],[w23,w46,w0,w1,w5,w8,w16,w91],[w53,w46,w0,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 470 [16366486642410959179,16395620401475151794,13511804811266486516,3724687875370629519,3524032558727602702,12675164801353691806,1166406321652923952,8871554123905762110,143586042469933470,11389691288519565602,18310200320680990575,8422013909665804804,801336318741084928,12902262746852143391,12875922430174634976,13361931652543770848,1271968793943736416,13684642669357046539,16563706196365680609,1184416594711916639,1197924172707954574,4603154779094442622,18307308277012278800,14047256761302138637,18332234449794506031,12745906097464913926,8075403883638226913,3680512987614687036,8426516783944441888,12326546204995455219,1299871098932511200,1030356439258358513,2314925587776835216,1722941420076859878,16037846169138782953,1843070346019009510,2319672637742316943,3344045194640552929,16785492432078376474,16149504566669389339,17574750074414109078,1292780714675467940,17501395939525472481,287782776688153028,18332306003211458281,1184421430378555652,1098476088049244606,1016193261168086674,44478446941364666]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w225,w46,w0,w1,w5,w8,w16,w91],[w272,w46,w0,w1,w5,w8,w16,w91],[w46,w0,w1,w5,w8,w41,w16,w91],[w30,w46,w0,w1,w5,w8,w16,w91],[w46,w0,w1,w5,w8,w16,w59,w91],[w46,w0,w1,w5,w8,w16,w91,w185],[w46,w0,w1,w5,w8,w16,w84,w91],[w239,w46,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 307 [10266832906541457920,2586207900722810539,1029511224259388482,17585994575175249440,4467817000710693952,4502873215767471138,1718081364612700391,12704625003283408142,16706174148789928169,720100998572849014,12029925163306753766,17358615557492011233,10439310051373999819,1080331672095937777,1013504397392575457,16833923113391058451,16252957840058297878,4688213183035018904,16695886438658350046,17369821793061457443,18323424711136252173,4765622190458411787,9043524945149230676,17678009334642708846,1229453209317139931,18310236273953802238,16279370350055029513,17419448155351023147,16576340762156735478,1018066446242947279,16640267421212638843,7185037878873692937,1152477171720118974]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w46,w0,w1,w5,w8,w16,w91,w140],[w188,w46,w0,w1,w5,w8,w16,w91],[w46,w0,w1,w5,w8,w16,w91,w223],[w258,w0,w1,w34,w8,w16,w91],[w4,w0,w1,w5,w34,w8,w16,w91],[w1,w5,w34,w8,w28,w16,w91],[w11,w0,w1,w5,w34,w8,w16,w91],[w11,w1,w5,w34,w8,w16,w91],[w0,w27,w1,w5,w34,w8,w16,w91],[w0,w27,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 374 [1238064433739793126,4476506635681742458,17417758476076833755,1869284060081036196,3023289322377921249,16706684970499730913,16626745450275110515,17072022479500730636,7125175035726147553,7498061885924710142,17754564938634000270,5629920677200127500,7053286149898772039,1224523773565264462,16671802037153404642,16029124785462345260,16560546231129095398,12673419615559425569,16004577491261926640,16653825314903912422,5635664626837239602,11064887093296527735,2247065405185585633,1306096558387632430,71609968826913313,1994650100998927073,3878507124413687518,7072936456508252110,1022566009608935558,792141158937411407,1027805091580495263,17311806449686777409,11461227290805265479,12581340258695908982,16658326629148204615,4866688331634663060,13003927604821210123,17987166698460359506,5521263308836926467,7]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := [[w0,w22,w1,w5,w34,w8,w16,w91],[w23,w0,w1,w5,w34,w8,w16,w91],[w225,w0,w1,w5,w34,w8,w16,w91],[w272,w0,w1,w5,w34,w8,w16,w91],[w30,w0,w1,w34,w8,w16,w91],[w0,w1,w34,w8,w16,w59,w91],[w0,w1,w34,w8,w16,w91,w185],[w0,w1,w5,w29,w34,w8,w16,w91],[w0,w1,w5,w29,w8,w16,w91],[w0,w1,w5,w8,w35,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 525 [1440482417604235552,208011008802722276,12934057061140270640,5544449492424613648,7062209244928210383,10488484295810269214,16160046761690173774,3508441484533698192,2162258616268672782,8643505689522215601,2278558759651830262,7624422522770831662,10511786980510074878,16576340543556149662,16286421706797878834,4676440839646668720,11394142121935249982,4630841735306616804,4819447790767812366,4909554730220258319,14939933585719709669,1032465955118943322,306274454361996882,2163995503338317070,230437871352722151,3400520299405967920,13898143772037083647,16357129997284051976,432645277321490016,14768202290645960288,9114069629123837539,463385190304067554,7960990006912958048,12961973264235868386,9173707593564168675,27040297636498574,209254015018366693,12577670820388572222,4500471579030916754,1465908771815947745,497044017368197918,3810430232959705522,16248559874771800038,3328975772756017183,801336572726261504,12627542642057591054,18328824751876759728,536967259696794371,3485759302517263147,16870001716950589294,10025544089036258872,3047]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := [[w31,w0,w1,w5,w34,w8,w16,w91],[w31,w0,w1,w5,w8,w16,w91],[w36,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w34,w8,w16,w84,w91],[w239,w0,w1,w5,w34,w8,w16,w91],[w0,w1,w5,w34,w8,w16,w91,w140],[w188,w0,w1,w5,w34,w8,w16,w91],[w0,w1,w5,w34,w8,w16,w91,w223],[w258,w0,w253,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 361 [16073597819216666167,1015893902419170321,13695978209831544331,13467606727028250271,16696780462832285665,1022898650545847835,17434247045038935739,12775408825106901219,16370042481852763668,12371862871236351473,16686653755727274878,8880548080003390960,260776339188689774,15196585785923069038,11092682408435017958,1454221566877020897,18334100657452278494,16695937894624386823,1287785532760784481,16298029103161019946,2159024017638563425,283937752568817329,14874793337124761115,4602975680381197883,12567153394329954801,16265053718796265599,17645588353831714831,7965918866546876701,1041425588643028753,1162455443456471014,13970833645513313420,11607156189306950120,3322424015381868518,6910349332254947052,16578346097079361058,16621412336694125684,16581695559040918053,2174084537207111203,5655234849970006759,1963166889015295974,16004559705752011262,6464043110113]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := [[w0,w253,w1,w5,w8,w16,w91],[w539,w0,w1,w5,w8,w16,w91],[w258,w0,w1,w5,w8,w255,w16,w91],[w0,w1,w5,w8,w255,w16,w91],[w540,w0,w1,w5,w8,w16,w91],[w258,w0,w1,w5,w236,w8,w16,w91],[w0,w1,w5,w236,w8,w16,w91],[w258,w0,w1,w5,w8,w16,w91,w541],[w258,w0,w1,w5,w542,w8,w16,w91],[w258,w0,w1,w5,w8,w28,w16,w91],[w258,w1,w5,w8,w28,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 316 [2514519438600068753,12757311342062427794,1346905141675302435,1947523796766248599,17442137127698751774,13106106084129653277,16964497823962172962,15267484288570755870,16162899972901962981,16374566943614435505,2471984575755648580,16081850557503054563,5273211732803597601,11664950907538696734,17807759722507592414,6783516092018164253,16869962911114470122,3523004562535546501,2523139603378864866,13691523291202838638,12540873354800341471,15051890242061202148,12890548993190310886,17573251500150067376,18333360587348361757,2164888920863410947,71502027637336875,1362125719997543908,16434195797914163710,16261972580536025784,7944683857196761327,4501317049788061664,12538513823566267875,3951032877349986875,5756495677972428256,7681]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := [[w11,w258,w1,w5,w8,w16,w91],[w258,w37,w0,w1,w5,w8,w16,w91],[w258,w0,w1,w5,w8,w16,w91,w302],[w258,w389,w0,w1,w5,w8,w16,w91],[w258,w0,w22,w1,w5,w8,w16,w91],[w23,w258,w0,w1,w5,w8,w16,w91],[w258,w0,w422,w1,w5,w8,w16,w91],[w272,w258,w0,w1,w5,w8,w16,w91],[w258,w0,w1,w5,w457,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 241 [5635096099908297216,16212978322474655794,10367460360910405251,946283403862336560,792100812680716078,11596927234564231136,18303033385770950372,18320819072025300750,18325181937960869888,17446365376906518539,16109497434826088672,16164014941572993825,1008861150445437106,16851917755723791874,16074160494074260997,16824905190360355121,2176612178752170425,1193429420507896731,8575695987017320190,16509758688747183889,1945014855368434873,6044233399829141989,3683364915875153406,16141743642825109728,16153937973336756335,8614911166320082519,16149470718322663168,1301000646299619599,2812556647663102]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_13 : List (List Nat) := [[w258,w0,w1,w5,w8,w16,w91,w140],[w188,w258,w0,w1,w5,w8,w16,w91],[w97,w258,w0,w1,w5,w8,w16,w91],[w11,w4,w1,w5,w8,w16,w91],[w11,w0,w1,w5,w8,w16,w91],[w4,w0,w1,w543,w5,w8,w16,w91],[w2,w4,w0,w1,w5,w8,w16,w91],[w2,w0,w1,w5,w8,w16,w91],[w4,w0,w1,w5,w273,w8,w16,w91],[w0,w1,w5,w273,w8,w16,w91],[w37,w4,w0,w1,w5,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_13 : LevelN true stop_T 9 stop_d_9_13 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 389 [720663771118375904,2157530861285681966,16108983401606799715,301349212526327601,16003877585995558425,193901765536518112,157074246318555662,1153235830682215694,12745190235680268462,16191318002194542569,161567254656454192,16645583498981489454,1008262607522672641,16374560891377689312,16743998458225483954,2301605369418227759,16302530571918061106,3882158327691620005,11394159732313940574,18307185131646819867,1184413424160795415,16215771327626809598,16279979587924987431,3326217369453224335,8156347617993683249,4278949864289677617,12835578282431918449,1228087482091707105,16365516680218413835,2580106157592669163,7125607350662205710,12889850918465512190,2387312314842590830,1233479310599150865,17312363766480789731,16999728436973605917,2161365403845726475,16289714333385747236,8173572852146038225,12766322942055162806,16286421948788795154,353284368436707599]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_14 : List (List Nat) := [[w37,w0,w1,w5,w8,w16,w91],[w4,w0,w1,w5,w8,w16,w91,w544],[w545,w4,w0,w1,w5,w8,w16,w91],[w4,w0,w1,w5,w8,w28,w16,w91],[w4,w0,w1,w5,w28,w16,w91],[w4,w1,w5,w8,w28,w16,w91],[w4,w0,w1,w5,w8,w16,w91,w302],[w389,w4,w0,w1,w5,w8,w16,w91],[w4,w0,w1,w5,w49,w8,w16,w91],[w12,w4,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_14 : LevelN true stop_T 9 stop_d_9_14 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 345 [16632047896143303655,3346933971730817202,2164857331345254251,1157390531579236836,1362143312988975105,5412768976354678782,10237441578679278382,6115897081925210368,1994570060605037326,12746451387318077950,1720496121041518049,11392954429266071553,1990030151727046912,14890556305476423678,16653884073272915938,13755996876675367007,7214189488479548384,16397226224694212064,22484673024098495,339096945483979390,17501302604153375518,16262499422731072541,22484673020952703,1022545679045300734,18352571912891199211,4944050362138264605,3380805726994153813,18368826168126092305,10672952683793526804,16938300646356291307,1462876108301078542,16945621800470113259,16941996916791447598,1074971553431344654,6634616847150026256,16554136847480282315,864386830355926585,1429467110939]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_15 : List (List Nat) := [[w4,w0,w1,w5,w8,w52,w16,w91],[w23,w4,w0,w1,w5,w8,w16,w91],[w4,w0,w422,w1,w5,w8,w16,w91],[w4,w0,w1,w5,w8,w16,w91,w306],[w272,w4,w0,w1,w5,w8,w16,w91],[w546,w4,w0,w1,w5,w8,w16,w91],[w4,w0,w1,w5,w8,w41,w16,w91],[w4,w0,w1,w5,w8,w16,w91,w185],[w427,w4,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_15 : LevelN true stop_T 9 stop_d_9_15 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 268 [7656646300715102689,4606813947966856702,12717720328400272993,18310388246106886113,16244027217978319108,2369390511851532543,18332994159744692711,16608736553409056798,787763660196814514,15284636622930445566,18368843726130831328,16437559060390207492,63470417049989344,16503438640006775263,162656313022734080,12538554720194782478,368715926273515755,1940690667010158817,16583069713623503327,10369167518258106610,796009167032057361,1288001378003259659,7976685439558945646,1031464956339413358,13682097163891242209,193901215785627138,1728840549312369166,7926810200554673888,2370879209269564135,16236916952728833554,16626745451295252075,18329685534642696889,909573]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_16 : List (List Nat) := [[w4,w0,w1,w5,w8,w16,w91,w140],[w97,w4,w0,w1,w5,w8,w16,w91],[w11,w0,w1,w5,w28,w16,w91],[w37,w1,w5,w8,w28,w16,w91],[w0,w1,w5,w49,w8,w28,w16,w91],[w12,w0,w1,w5,w8,w28,w16,w91],[w0,w22,w1,w5,w8,w28,w16,w91],[w53,w0,w1,w5,w8,w28,w16,w91],[w0,w191,w1,w5,w8,w28,w16,w91],[w0,w191,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_16 : LevelN true stop_T 9 stop_d_9_16 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 322 [11551699715276931553,16146809921170443054,7444977289573404256,14996953246016334638,16599735603800891829,76570980371001519,6260022117373492752,12817441244804160270,16006602376329908193,16545741139244475027,10600922866011074102,13827069699120052199,18438931151044484608,5899509277110951730,6797872013007588940,16489118539735321059,16445725570295725648,3467742499936943664,3333706740730422334,16419571071320019423,7052406152893693442,14845521464817606144,2158034551077634019,2157752598058229782,9101176979959308326,12370826256778670560,4485813790748570336,15999319155474960352,2160285326278402019,8587485249962958918,11385632521032333088,235224322377990883,4251963213061561913,16357606522060189815,2180555243626376769,10354917]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_17 : List (List Nat) := [[w296,w0,w1,w5,w8,w28,w16,w91],[w0,w1,w5,w8,w28,w16,w315,w91],[w225,w0,w1,w5,w8,w28,w16,w91],[w0,w1,w5,w8,w28,w16,w91,w306],[w272,w0,w1,w5,w8,w28,w16,w91],[w38,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w28,w16,w59,w91],[w0,w1,w5,w8,w28,w16,w91,w185],[w239,w0,w1,w5,w8,w28,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_17 : LevelN true stop_T 9 stop_d_9_17 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 245 [18306586027998722016,8871608459486028806,17501176915784885614,8061511778395256349,7936380756747222592,16695936793490611968,12745888467767983617,18303725021596484839,423966933469094912,11521622909754016510,12539625415494598146,6807631633794556383,11410540217730235872,820181800104146912,12538566608127518190,16365644325095399436,1023368126406015728,8350855869066841650,3667370757079303395,18310244631482075070,16301629864712070166,1008245442894606342,18303209312161239271,7052546880984595205,16167485824104074764,2298527949362446415,3459014163100066224,423966241922605086,190]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_18 : List (List Nat) := [[w0,w1,w5,w8,w294,w28,w91],[w129,w0,w1,w5,w8,w28,w91],[w129,w0,w1,w5,w8,w91],[w0,w1,w5,w8,w28,w16,w91,w223],[w4,w0,w1,w5,w8,w16,w91],[w11,w0,w1,w131,w5,w8,w16,w91],[w11,w0,w131,w5,w8,w16,w91],[w0,w131,w5,w8,w16,w91],[w11,w0,w114,w1,w5,w8,w16,w91],[w11,w0,w114,w5,w8,w16,w91],[w0,w114,w1,w5,w8,w16,w91],[w0,w114,w5,w8,w16,w91],[w11,w0,w1,w117,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_18 : LevelN true stop_T 9 stop_d_9_18 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 529 [16397169614479642224,12334931970494752693,8902344856823543274,16401674148108625742,6205387317452202784,143612618754355939,2825770310394492135,2160973415281275683,8314171797610034165,8280531312049609563,8421966727262232670,5620747422167729896,2572153419521450086,17442013844396499038,16311482492658050589,3340842033997737650,9090249915113815563,2441146636846509579,3089555506756321566,13767428451003775902,16398418812916150507,5107927493875752483,16011961740403379715,12623062195704341986,3328566803032056308,7940939257963757113,16743998458225352754,16296026707022745647,3076151963477810674,16409915542933225122,5124522309466127283,16887975112012067555,16397046758854688290,11431792673165041197,17501996057005928424,2586041581553542941,6774301021937265246,2450800998354920931,2286459290021706683,3614124213976116156,10889126528795145010,13194977850248339106,11393882581284712927,2174130041644626403,17491543208210005007,9358404381271914269,5756149783645256624,1135173745715650105,16121667036942114348,12372938347257918337,11774694158511514339,2243567711049362447,16083237334466506540,16085213557367383937,16083362468488673665,9358387731706737281,4327715348876369403,2587919148105171423,1665751809066413071,3613700954796192226,7940939257963757113,16743998458225352754,47]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_19 : List (List Nat) := [[w0,w1,w5,w117,w8,w16,w91],[w0,w1,w117,w8,w16,w91],[w11,w0,w1,w303,w8,w16,w91],[w0,w1,w5,w8,w28,w16,w91],[w11,w37,w0,w1,w5,w8,w16,w91],[w11,w37,w0,w1,w5,w16,w91],[w11,w37,w1,w5,w8,w16,w91],[w11,w0,w1,w5,w8,w16,w91,w302],[w11,w0,w1,w5,w49,w8,w16,w91],[w11,w12,w0,w1,w5,w8,w16,w91],[w11,w0,w22,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_19 : LevelN true stop_T 9 stop_d_9_19 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 485 [10584343075619934738,2158123489652106018,2158230154258543592,3596836889648423895,10511135685752185486,16373734619842481712,17506602939203859120,1809870022201504424,4115713512286581474,2158127547071893983,8727407028804730729,17542631205200499167,17455567495189731613,17686162532568785523,6783516092018161437,16383535959976583914,8277617206933200421,17790201989240513358,12674095417954329568,58116551608611760,4910926853788942815,17501401697056055057,5406569182942796061,17295227862190325835,1153221536574908701,16213132488337318558,17810012513461050881,4697226949295559709,17344264757183702366,3329251597684532253,9577579709989101067,1460135907911795966,16081818265467690481,16070249080364602001,5435282761841534785,3683942858348421195,13477054851790584811,4483665750025777934,14115329195537288891,5643260455048973881,3755493096606941667,2158091730735206884,9302327850218939337,12920470119501009182,12929478199088717311,9358254689060658683,16375338230439554623,7979004220312271808,2198065039436973283,12961674476782853819,2746619493823332331,16399011552767349216,3539794753620614642,9092785104525844590,4260624219360]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_20 : List (List Nat) := [[w11,w53,w0,w1,w5,w8,w16,w91],[w11,w0,w1,w5,w8,w16,w91,w306],[w272,w11,w0,w1,w5,w8,w16,w91],[w11,w0,w1,w5,w8,w16,w91,w185],[w37,w0,w1,w311,w5,w8,w16,w91],[w37,w32,w0,w1,w5,w8,w16,w91],[w32,w0,w1,w5,w8,w16,w91],[w37,w0,w1,w5,w39,w8,w16,w91],[w0,w1,w5,w39,w8,w16,w91],[w37,w0,w1,w5,w8,w16,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_20 : LevelN true stop_T 9 stop_d_9_20 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 387 [210460681871159520,2158122435310903227,16176420512226009961,12540250862413295759,18136047082497126371,9768834842199013405,354571514831309102,1144035818044202480,18302787128081952384,3102433212980134672,2513282499096883424,2200451383885202145,2158042636621218271,16172004598650955913,16256035316562587271,16081823763022749169,12746036859510853777,17717453532769956530,1288048657590903284,1089383921727773438,16839418464062635591,13034561907228024306,6807508589647645673,2160577409384870372,5181871453593574202,5758330291412179838,2158407358068418337,3750103434462622810,4270048255251530571,8378740910364734583,12973475376287822308,813826819984984900,16685348224097997540,16841107314459749939,17285958855960436210,3667855540212459952,16460264173340845779,10694393201447017970,16221415201422184715,2388098651376767152,16841055436832994228,11664057441122725498,12704388980815105651,52890269353751520,12890742776709375070,42413725153]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_21 : List (List Nat) := [[w0,w1,w5,w8,w16,w132],[w37,w0,w196,w1,w5,w8,w16],[w0,w196,w1,w5,w8,w16],[w37,w0,w1,w5,w49,w8,w16,w91],[w12,w37,w0,w1,w5,w8,w16,w91],[w37,w0,w1,w5,w8,w52,w16,w91],[w23,w37,w0,w1,w5,w8,w16,w91],[w37,w0,w1,w5,w8,w16,w315,w91],[w225,w37,w0,w1,w5,w8,w16,w91],[w37,w0,w1,w5,w8,w16,w91,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_21 : LevelN true stop_T 9 stop_d_9_21 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 313 [2440793009599511103,8279791575626353533,18132019496510050078,854028050224843524,17316092264364858235,13093573461149739549,16336725965267919543,16657159092290928245,16684180690057174512,8792713652786111728,1958575321265734910,2663675734302779278,12891477451655486967,2161624325930618854,2159388861953888011,17346353625608347419,13437469311827566372,10440629146962879648,6477560842616172772,18329546988348678623,17374395537603576580,10255228851649272605,1028687544290184775,792168321243991625,16081892070181692651,13827486810759909553,11664233335602749024,16433084266521964140,9109165622612091167,5408288300468265392,16274353124464794443,6909005502922875298,1043601462307081824,410637266712528098,16133035149749247790,12962110697806495233,16343070947024980711,2158033853682528263,5611504919405125675,10657604888554102990,5827623262228594297,3756005630]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_22 : List (List Nat) := [[w272,w37,w0,w1,w5,w8,w16,w91],[w37,w0,w1,w5,w8,w41,w16,w91],[w37,w0,w1,w5,w8,w16,w59,w91],[w37,w0,w1,w5,w8,w16,w91,w185],[w37,w0,w1,w5,w8,w16,w84,w91],[w37,w0,w1,w5,w8,w16,w91,w140],[w37,w0,w1,w5,w8,w16,w91,w223],[w0,w1,w5,w49,w8,w16,w65,w91],[w12,w0,w1,w5,w8,w16,w65,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_22 : LevelN true stop_T 9 stop_d_9_22 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 288 [12745339906155835616,929156586229059186,16502875714293345214,5425445676651536607,3345789555258546913,16442107541318991386,215680406627876370,21994526242506722,266239241748668475,16507379292395803134,3116058502824181260,1728848658211006251,21193181081178085,3314947310543915851,16577188583558013019,18310385103152530116,13021225956893450260,16073715005751578593,16108919432691980881,16074524014367697841,16941966622286814641,11169098165968047585,8596979165609787547,4500981553470244066,17352335258425492706,16167467346147937309,425042629036476004,6552816615162897950,4882429410649510372,3334041544045796366,4511531861511815647,5165538895588261861,16430536999904893966,14043686969672594159,8279013]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_23 : List (List Nat) := [[w0,w22,w1,w5,w8,w16,w65,w91],[w0,w1,w5,w8,w52,w16,w65,w91],[w23,w0,w1,w5,w8,w16,w65,w91],[w53,w0,w1,w5,w8,w16,w65,w91],[w0,w547,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w41,w16,w65,w91],[w30,w0,w1,w5,w8,w16,w65,w91],[w62,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w323,w8,w16,w91],[w548,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_23 : LevelN true stop_T 9 stop_d_9_23 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 402 [1013573662061654752,13177600958051130864,13969899971114307072,656973465196453384,8061491840452576382,16581688970540613185,2371902658272161983,5756075385790065330,18332678398405414192,16839488278163284240,2297962803389464083,17311462180422131200,6785937556981726237,12818404592949714917,3327067516159934954,17596775924445013023,3750139718628854813,2187473291961910060,1018064871276799095,16509706688362296293,12979165187611814320,16442109921785389025,13826401166949988787,4511778270556946017,12746433794327294737,148059196425773025,3183110467950084878,6790264962555154912,1306478137098664692,13219722629242499339,12817650359116198373,16433965298978697699,12747635428706430546,2453917486601536435,13308665830276800011,12784626379259850264,16767992925740830944,12813267653369069585,16767430475818863408,12683236850192988023,1220774066001936613,16072846853265416239,73722454555374289,5634813673543185633,40148247085981323]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_24 : List (List Nat) := [[w0,w336,w1,w5,w8,w16,w91],[w0,w1,w5,w338,w8,w16,w91],[w0,w1,w5,w8,w549,w16,w91],[w0,w1,w5,w550,w8,w16,w91],[w342,w0,w1,w5,w49,w8,w16,w91],[w342,w12,w0,w1,w5,w8,w16,w91],[w342,w0,w22,w1,w5,w8,w16,w91],[w342,w0,w1,w5,w8,w52,w16,w91],[w342,w23,w0,w1,w5,w8,w16,w91],[w342,w53,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_24 : LevelN true stop_T 9 stop_d_9_24 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 415 [4403940888553651835,796709634067074683,2157756892185333371,5103105345699569485,13105954602097184292,17502128339004843445,7553063867827649821,3331294026355060294,13141756282039554527,12818853736960026544,17790077240174601191,16388214097136823581,8907740631382827151,16072098783791680766,12988388052394097617,4891106058591662256,3106933431064723502,6774514135949249323,12989765270800191460,13899326589566511559,16491370328102947273,11249493989294989153,6469917723729359918,6672415296640048605,4925913260362282046,1001026567629258307,4820472159873032420,17680107594053586503,1009437448583450544,11033256896778788987,1010444448416264672,8865052205599216095,16069091619707560160,2306951123192123345,16161695501589039072,9106313510723125955,16436166561448258226,16445965380815699555,4507394458221733410,6940013737201781555,7185037908299067630,10199859739942915582,690709564582114022,16088228595446610702,16180941635317548753,14403655091895853091,138568075707106]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_25 : List (List Nat) := [[w342,w0,w422,w1,w5,w8,w16,w91],[w342,w546,w0,w1,w5,w8,w16,w91],[w342,w0,w1,w5,w8,w41,w16,w91],[w342,w30,w0,w1,w5,w8,w16,w91],[w342,w427,w0,w1,w5,w8,w16,w91],[w342,w0,w1,w5,w457,w8,w16,w91],[w342,w97,w0,w1,w5,w8,w16,w91],[w347,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w94,w8,w16,w91],[w0,w1,w94,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_25 : LevelN true stop_T 9 stop_d_9_25 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 498 [8592405724627676768,5408366916901604939,1017233965821453899,13251312214346186983,8092940004743865829,7947422550822728775,16581723823347380198,12988915356841942514,7342114663532396131,18310394108737872974,7473229476555300099,16263591029106219262,16263314769007502402,857006546425721119,16144012695522446850,1989779543668351123,13322123666255643438,712044966563545571,8891810452387806094,16577278420571340379,16100619412308288432,2180146728492561633,6579261382223836646,4047186404723502,16552892501445705830,16838962189862569843,16608714579096137313,1041428515947770207,17502965065732477664,16262506432218734128,1948649080582432188,2471913382404219038,17680602126099554791,13051045481795237290,16623829790582842352,3325669880663200293,6510483086619047141,3344860753373618655,16511306902787717797,3337420984283177969,16246491830478317426,2157258314723962401,139646627293962190,16110971213746937333,2467499943495016417,1089290701073604639,7710426509510500383,16301641629106745694,2450228568434606321,8227631290533146849,1041143445050258034,17650133876820079071,9159752812070919965,17428682527873310735,68152195830119080,17428665172432461419,48675498]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_26 : List (List Nat) := [[w0,w1,w5,w8,w352,w16,w91],[w354,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w87,w91],[w96,w0,w1,w5,w8,w16,w302],[w96,w0,w1,w5,w49,w8,w16,w91],[w12,w96,w0,w1,w5,w8,w16,w91],[w96,w0,w22,w1,w5,w8,w16,w91],[w53,w96,w0,w1,w5,w8,w16,w91],[w30,w96,w0,w1,w5,w8,w16,w91],[w96,w0,w1,w5,w8,w16,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_26 : LevelN true stop_T 9 stop_d_9_26 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 495 [517406181186998288,2158037581444604766,16383715425811358671,8272727558554820703,4224623535882707486,16288124772207866090,1011970779990695584,2229809439898168834,94195573580242443,8246779701654103648,9219395615447544434,3310148885351888567,16116729598322990864,10452276283326378754,12819129002367311786,7956541325023031784,16101462678126469090,16433918594049275394,18295062089804210615,10440787481512496669,3523345626104668389,3312892193942663397,12389525605228602624,11609813658762350565,12890835836306022629,5844457416405631250,1034331540593463902,64564306834935378,16542537123433058277,17708688024959771952,13546235296871682093,206899577301864421,3310161818826985754,11033256893263962288,2164509446206517728,689578985813696991,17501000444358549294,1010880063423389741,865499273277341186,16533523660238087438,937557885825711619,652474401510261390,6819219356606419470,17502586970497717221,3471706730216652573,18304851054435152608,3521827063412425238,16873754181256501472,3322497498246356485,207075436563329503,16167378197312908804,2158607592543878682,206984913632747295,13866037964408468917,18135739711502421504,440980041382338605,244791152994912]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_27 : List (List Nat) := [[w0,w1,w5,w49,w8,w16,w91,w302],[w12,w0,w1,w5,w8,w16,w91,w302],[w0,w22,w1,w5,w8,w16,w91,w302],[w0,w1,w5,w8,w52,w16,w91,w302],[w23,w0,w1,w5,w8,w16,w91,w302],[w53,w0,w1,w5,w8,w16,w91,w302],[w0,w363,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w41,w16,w91,w302],[w30,w0,w1,w5,w8,w16,w91,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_27 : LevelN true stop_T 9 stop_d_9_27 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 303 [17374411286192095205,5841977400403165485,1359927148323699726,2166493503498085506,4520503917217208548,4696681463649556804,1247462280942263880,16158423845230735374,16456485022319689918,581772523358641667,3315632306823694638,1251971091166466783,1359827596310733886,9216122576335146634,1506470630857369600,13251913508723961329,17193363482039162036,508353716395450340,1512747760964491534,16471041324271028704,8585117786378731631,1027635117687064388,5525721110768993511,4269610585185891507,16077364559739100763,1359881154541254418,3311470312254283341,16480278196371252465,1162736956544705203,18309698835136570414,11594537229175744540,1029038286177990414,508347166615445480,17378817979344360206,17315866609811821280,4292878893]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_28 : List (List Nat) := [[w364,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w360,w8,w16,w91],[w551,w0,w1,w5,w8,w16,w91],[w158,w0,w1,w5,w8,w16,w302],[w0,w375,w1,w5,w8,w16,w91],[w0,w1,w5,w377,w8,w16,w91],[w0,w1,w5,w8,w552,w16,w91],[w0,w1,w5,w553,w8,w16,w91],[w381,w389,w0,w1,w5,w8,w16],[w381,w0,w1,w5,w49,w8,w16,w91],[w381,w12,w0,w1,w5,w8,w16,w91],[w381,w0,w22,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_28 : LevelN true stop_T 9 stop_d_9_28 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 497 [5281789165689758991,1373793011328278297,3115103245516933907,6797587388973704286,5832976454225826527,2173899762517073694,138053734570723816,2390834026164977776,3310349196083860191,12745950418983324482,9502792074956501216,16335593849108695918,2309907780727422469,13538772854260338915,5625013931224006885,16369224681190306019,5632840077809156229,136237180557189802,8494528765173949457,1042340180174966014,1018067550458809971,16105485734388855735,16510875881901742370,16577211889145159280,8480891569540234873,16510905495212390686,3746188806990328355,16648451509969625919,4505824068841301808,2512848274363715115,936242831189159486,18336601725625151975,13772815851330921754,229111233201079264,1018623541924203319,3326820951523505072,16694878897273959911,136240479272644092,8936547218307146769,6128972985899194638,10368830589348613715,3687868782416682755,6808443064565465317,11028959650747237352,6614591789669367484,18328467137854760245,16501441376448024577,3315745602125333231,10511524943692303980,16182046954855800329,1319519716376718832,16149434237927157774,143556522084001482,3161606385157]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_29 : List (List Nat) := [[w381,w0,w1,w5,w8,w52,w16,w91],[w381,w23,w0,w1,w5,w8,w16,w91],[w381,w53,w0,w1,w5,w8,w16,w91],[w381,w0,w1,w5,w8,w41,w16,w91],[w381,w30,w0,w1,w5,w8,w16,w91],[w381,w97,w0,w1,w5,w8,w16],[w554,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w555,w8,w16,w91],[w0,w1,w5,w8,w146,w16,w91],[w387,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_29 : LevelN true stop_T 9 stop_d_9_29 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 394 [8148958032773119568,1008335593455849446,16721708248556707816,71521586698006179,1080319239593668582,11046909769671376517,10801198573616656608,792078167801983717,2298369491974621413,16251258145892269569,1265483393704534063,3242175214723981166,4469556561471278594,3666442666463264785,193725049882071008,12569951077459171118,3161090100291915307,9225625005408145383,17595579626957512878,12690757478639138010,5036910802295077632,4620211494658196596,5972910689158377034,8587978522936139790,9452478256637929999,7723181950460687508,12690757479813484366,425224783867689728,3328730832178315694,3330995962447015547,16085224953241744095,16890188041869474610,11402044291266715189,16113494698659211899,12731933563060923698,795745855256529808,498226149733741290,17501320732999999745,12258247464374493997,16225936243109027846,2393039024]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_30 : List (List Nat) := [[w389,w0,w1,w5,w49,w8,w16,w91],[w12,w389,w0,w1,w5,w8,w16,w91],[w389,w0,w22,w1,w5,w8,w16,w91],[w53,w389,w0,w1,w5,w8,w16,w91],[w389,w0,w1,w5,w8,w16,w315,w91],[w225,w389,w0,w1,w5,w8,w16,w91],[w30,w389,w0,w1,w5,w8,w16,w91],[w389,w0,w1,w5,w8,w16,w59,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_30 : LevelN true stop_T 9 stop_d_9_30 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 299 [16469915148252893156,3310396624752356848,18327649393682408675,10253027172951126038,1028877093391189221,1210985675607707209,16072857838922818590,17286379201355468594,1054651752070323776,11578770726087568880,12253734994946613294,15996982554031682528,16216897123191295495,13692038040988606208,651612389275206628,5120039782189293326,10512543511887217662,1728827983226866404,351859646056632292,8371611645648317936,90041817531659488,16695937467674660350,359735897311016008,265714450303029220,2298100252352119038,16154658651664178689,16262749553022599344,3359950167166987806,5755612616030290410,16464627034624745905,424004750386822669,4467818422381446064,11521484029691097391,156522063986177]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_31 : List (List Nat) := [[w239,w389,w0,w1,w5,w8,w16,w91],[w389,w0,w1,w5,w8,w16,w223],[w556,w0,w1,w5,w8,w16,w91],[w557,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w130,w8,w16,w91],[w0,w1,w5,w130,w16,w91],[w137,w0,w1,w5,w8,w16,w91],[w137,w0,w1,w5,w16,w91],[w0,w1,w5,w49,w8,w16,w84,w91],[w239,w0,w1,w5,w49,w8,w16,w91],[w0,w1,w5,w49,w457,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_31 : LevelN true stop_T 9 stop_d_9_31 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 407 [1018060442816233051,16433083372646993531,1945667192136589744,71498698565223166,16132067706156412847,12572874979221680672,12983298158442332130,2371061943187161826,8876075556257274686,12745803645562184206,11387889803823124000,1040366602161270761,6815889685207518835,819261395533994471,843613434190890766,6911158460234895839,1011967472777093298,14136219653320346411,13637707873049579019,819252577314926816,12672015568388178655,3312400686437441013,16851366093283057648,840777941027696799,16117034162903470815,16388848998984365138,4255393734430026016,17501995433249904106,12300195891924851485,12056945231070945038,4130609226603582175,2159106221931621035,11759706773177150445,5380575796722151401,13055363443558363246,3634381615754502939,3311129425532961503,16911553239402865605,11275903189143817779,1052950806338266158,18066276402325143053,11275938815093237037,12961837923601106190,16200653481831940323,5971556162314371407,1023138115195824822,12674601853520723588,16570200916646487412,9288006958096340368,16545114931329302757,121303541539648]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_32 : List (List Nat) := [[w0,w1,w5,w49,w8,w16,w91,w140],[w188,w0,w1,w5,w49,w8,w16,w91],[w97,w0,w1,w5,w49,w8,w16,w91],[w0,w1,w5,w49,w8,w16,w91,w223],[w158,w0,w1,w5,w49,w8,w16,w91],[w558,w0,w1,w5,w8,w16,w91],[w559,w0,w1,w5,w8,w16,w91],[w12,w0,w1,w5,w8,w16,w84,w91],[w239,w12,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_32 : LevelN true stop_T 9 stop_d_9_32 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 443 [12645102916778788581,6137979708135106507,12890170945071218395,17571693771348824045,14448090593796281389,15811631841489565415,2196646471783408398,6046022863642149055,17204005411508681742,1034398639084201931,16505186921184235132,4475963964730043398,11667716199446675180,9648901187031273196,720104145790336046,6153656472182558947,4269944018440930019,9826359893902462949,3310398056383709413,5225538063094637958,11259253884088917006,3358742138506011359,17305643198331091396,13426039225911362861,13234763093892117226,11296767266176559046,16081928331465763694,12911394441053849698,11243797568085185507,11254747309932456718,3818580698200203022,8785038609164348912,5818462971234037335,16366328122683642974,1011938690704411536,6815932002178304827,3967171956213455328,4255394078185959950,16721019453468218858,16556608194611122249,9304064568986648502,12714470362021014814,4259840842586660401,14681984738999722782,13939450068024219109,16555921483815076069,6682284512208675024,16359009888509117710,15125446846785315025,14251008680075048928,3667549470625908865,65126138658436]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_33 : List (List Nat) := [[w12,w0,w1,w5,w457,w8,w16,w91],[w12,w0,w1,w5,w8,w16,w91,w140],[w188,w12,w0,w1,w5,w8,w16,w91],[w97,w12,w0,w1,w5,w8,w16,w91],[w12,w0,w1,w5,w8,w16,w91,w223],[w158,w12,w0,w1,w5,w8,w16,w91],[w0,w22,w1,w199,w5,w8,w16,w91],[w0,w1,w199,w5,w8,w16,w91],[w66,w0,w22,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_33 : LevelN true stop_T 9 stop_d_9_33 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 448 [3976098914807152357,1033591859311907045,1032943783295450704,12817534695456116276,14448087531525125869,15811633009720801003,16990395704169864078,18364365564750015986,11524063711269352196,16518847458645827376,3329493313311075264,13596280752587062364,1061889835905639694,16989197288111189740,1184143365911929664,13585142021387906078,5628108755587949918,13560879175338688236,12046554225888715566,4283731782587682789,6378472565669868574,16072880753406267406,7983880401558854770,3340595855056707200,16559017708574437052,1034717719151832262,14876198106477347045,3311768804408110581,6655227588669000712,1742325486381379260,13899267695623483068,11521628776174293989,5973394348120628272,18326523132575092958,4892466684380833835,18315944002014339253,16145510081544511686,4485831760754565152,280349283777027808,18270544096959332606,8061526759648916192,826132483910628848,16438956543206461051,16072910763465117953,4259968803536795010,1648801143693895483,2164421489067024398,16170224974657027615,805583616695397296,16202245079773541600,1010920535892471903,143556549160214203,6283451]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_34 : List (List Nat) := [[w66,w0,w1,w5,w8,w16,w91],[w23,w0,w22,w1,w5,w8,w16,w91],[w23,w0,w22,w5,w8,w16,w91],[w23,w0,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w67,w8,w16,w91],[w0,w1,w5,w67,w8,w16,w91],[w0,w22,w1,w5,w8,w16,w419,w91],[w0,w22,w1,w5,w8,w16,w91,w420],[w421,w0,w22,w1,w5,w8,w16,w91],[w0,w22,w5,w8,w52,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_34 : LevelN true stop_T 9 stop_d_9_34 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 469 [2449693361263296032,66341106520813794,16316790126659833379,16288215974201706740,339089517995896312,339102286746005986,3311199078389690850,3521830550488802200,77880680108124843,9835461233721683600,17191341550079097040,11547197896464408072,14857631557333737310,1144110982878670346,3684194595060645424,16599870110379866601,1012112137556422201,795861897868182239,428352146213630697,4098484259650261021,3310392798026271518,9430271588836445128,12686615858738421949,810260367412203744,14037413335059700046,2098126284007415298,16144853848223375546,3438492962137267857,16130780279197569759,18159322787743659969,15871861513609236781,11027976903707369449,18148622495225451231,6426071303497264626,13257237658837630903,3314019353643649840,10166592521612811385,12820288953113243872,14117331140987455200,16415866996745176802,16416148536938073544,9430257141538488735,279426449626828301,689859425265891102,269937523068408543,3312363282660125230,13321904081319506137,16873593614505526240,765858437184163330,17955274335746812990,16069090946441007840,138078877377236610,6115939592525729968,11401108794732619744,16082553184005956319,498222795786858914]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_35 : List (List Nat) := [[w225,w0,w22,w1,w5,w8,w16,w91],[w0,w22,w422,w1,w5,w8,w16,w91],[w0,w22,w422,w5,w8,w16,w91],[w272,w0,w22,w1,w5,w8,w16,w91],[w546,w0,w22,w5,w8,w16,w91],[w0,w22,w1,w5,w8,w41,w16,w91],[w0,w22,w1,w5,w8,w16,w59,w91],[w0,w22,w1,w5,w8,w16,w91,w185],[w427,w0,w22,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_35 : LevelN true stop_T 9 stop_d_9_35 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 430 [10875563140115847392,3362814578192998462,12889340481662713824,7926591934207450627,1014629404400027625,3355192788955357098,14031575902752474849,12707757821216596454,16873628365774397029,12892180852324855445,10492985718507310752,12315443529732982318,16258298819544015038,17302445739157908997,12190667910272841773,16890187529449406442,16834075732243942926,16144047890981924357,12682671784678298015,16117504413121142422,16095486436239648418,10871775343458298018,846301698478825534,3494251153112891662,616124046909824814,10944660380215806877,12362003857498434238,10384897975338836448,10294141195585295071,10799696837784502784,1147792147011199070,18306503430876450304,7710196014183475503,12262721272831586528,3317924629313357289,137014405058535401,12601294056113310494,3310965962037895903,7967061524099555306,805758073452798432,77880808879030506,16829501974328239435,3312430948030285960,11883053183316179161,6821141461393008958,1587655391]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_36 : List (List Nat) := [[w0,w22,w1,w5,w8,w16,w84,w91],[w0,w22,w1,w5,w8,w16,w91,w140],[w0,w22,w1,w5,w16,w91,w140],[w188,w0,w22,w1,w5,w16,w91],[w97,w0,w22,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w8,w16,w91,w223],[w158,w0,w22,w1,w5,w8,w16,w91],[w68,w0,w1,w5,w8,w16,w91],[w428,w0,w1,w5,w8,w16,w91],[w239,w0,w1,w5,w8,w52,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_36 : LevelN true stop_T 9 stop_d_9_36 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 368 [6776434062684950496,16397110492459616227,287676098710208591,17306200736223376095,16397676489871646779,16149464808431496692,11887339022084583535,937557061158797275,216334269095864000,17129094505278893102,4137851374219035601,10863160447820643584,13721442417681811820,14505543608528931737,13186189307996407014,16887951874408237903,17005640704279240880,16167478648556502636,16361015471248190968,8876017486323920896,18304848885477004000,18302716725466489600,698866418442231578,17059882199545810560,137013305570291665,16068964880778921648,16099813293478955698,651102253207194546,17501045205567069214,1152360645360933677,12745199056897966314,14989056875140731114,16144048132713214947,5827808748211409263,16158448368177831966,11087962535693930527,13322333853967319294,7926584935435406882,1040349010249953257,8352328449497632995,16792284681925980958,17575524101110259823,940701665193879248,4830138878]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_37 : List (List Nat) := [[w0,w1,w5,w8,w52,w16,w91,w223],[w23,w0,w200,w1,w5,w8,w16,w91],[w0,w200,w1,w5,w8,w16,w91],[w23,w228,w0,w1,w5,w8,w16,w91],[w228,w0,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w8,w16,w91],[w0,w1,w5,w18,w8,w16,w91],[w23,w0,w1,w5,w8,w16,w560,w91],[w23,w53,w0,w5,w8,w16,w91],[w225,w23,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_37 : LevelN true stop_T 9 stop_d_9_37 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 374 [3311525592506114022,2449619816323147788,16117963252695072744,7487993184892387778,3310622579660940158,16478758867464019864,16265050544303963674,8119956586146697375,8579214850209111822,8269417118958514702,2181122718691111438,3311294338582545119,6980964368235226172,16262513861828949966,720043300427706447,16248546210743426635,16290067473064927407,1022565814996053488,5705540719590564464,1161624611601989164,16216938757483520513,1093977794460954113,17282257004829613714,819258212355203253,7799671672996555022,16361190002582020110,16802386920849219952,2369894621019779231,16749136788252242147,7183777980184809068,1048545461555893502,16110276298007285128,11538190617954955682,18340594601687121419,16776810111982964482,3596358400699207264,1036364561511475411,12352966471412883008,6792571188469102606,16797873387449529056,2368680149909416706,48320845462765792]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_38 : List (List Nat) := [[w272,w23,w0,w1,w5,w8,w16,w91],[w23,w0,w1,w5,w8,w16,w59,w91],[w23,w0,w1,w5,w8,w16,w91,w185],[w239,w23,w0,w1,w5,w8,w16,w91],[w23,w0,w1,w5,w16,w91,w140],[w188,w23,w0,w1,w5,w16,w91],[w23,w0,w1,w5,w8,w16,w91,w223],[w0,w51,w1,w5,w8,w16,w91],[w561,w0,w1,w5,w8,w16,w91],[w53,w0,w422,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_38 : LevelN true stop_T 9 stop_d_9_38 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 293 [12912919709527304207,3312883196176013289,1129992190403976028,7962416822030467560,5628354452598457577,4289782607674931689,16721019417389020648,1175413725185645822,9291175628970256718,16795609759060267342,16077307408151351567,16621588319226959810,5647689754062401718,795747343210774144,10407795014228873192,16721617643550060875,6926781426813115955,16897084662067326630,13736185478493827103,9362638267756097867,1263371854487232735,9808433025234398184,10101000452525779515,3311525184484188134,16613089831474882732,2198021600063135364,16838519961198551014,10729701296986065676,16316139641191271166,8134111766418350640,16144048012418491625,11811157993289612949,16217088161665164256,711672714496732773]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_39 : List (List Nat) := [[w53,w0,w1,w5,w8,w16,w84,w91],[w53,w0,w1,w5,w8,w16,w91,w140],[w97,w53,w0,w1,w5,w8,w16,w91],[w53,w0,w1,w5,w8,w16,w91,w223],[w158,w53,w0,w1,w5,w8,w16,w91],[w393,w0,w1,w5,w8,w16,w91],[w562,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w563,w8,w16,w91],[w564,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w457,w8,w16,w315,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_39 : LevelN true stop_T 9 stop_d_9_39 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 254 [1512663957586720736,4314517348761239211,16171300903972757710,17127453130039881759,12889526631220878855,1224431279307530221,3683470483237548767,12334812659546196197,18304851101679120357,2585223196123589126,13164831136817591008,1135715263966225386,15194949433216142334,17342075748811795121,18302769540492176685,18327842791993960978,196997910557089801,18343583357591246638,6597246448225542656,10899520124749443086,2370864822353923326,8998859016251516786,2810849703497871337,16767499449818931378,281676191192113333,10524410072434533808,16167524546147713534,18327374762949410457,6591545901814374436,5627316933689454]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_40 : List (List Nat) := [[w97,w0,w1,w5,w8,w16,w315,w91],[w0,w565,w1,w5,w8,w16,w91],[w394,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w456,w8,w16,w91],[w0,w1,w5,w8,w566,w16,w91],[w0,w1,w5,w459,w8,w16,w91],[w225,w0,w422,w1,w5,w8,w16,w91],[w225,w0,w1,w5,w8,w41,w16,w91],[w225,w30,w0,w1,w5,w8,w16,w91],[w225,w427,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_40 : LevelN true stop_T 9 stop_d_9_40 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 435 [16157508630830012128,18326504640330226480,2395879864605597721,2732193928689122126,16911622921971181426,7934179996148492470,6821614375921385697,16298775751177917151,12889988290455675056,1002816464392158762,5323337223699974987,16407812195580818030,2350854009384384688,16911877153504345659,13173837320263981944,10055231041535079861,13105601235583581867,12339302270984294378,16191046501744044638,18350794129458457267,16446595236040466187,12325889960798696882,12961428633612606350,12325883469005240504,6583867796388798238,17488011388955715086,16911826383574167104,3310396480779904432,10280431911539314605,16553518152806099632,15413902443148274139,15218764648331247849,16734986626294215657,1026825404614067808,11380193702314839611,12891780686650403102,11331329470265001187,16154658295183522590,18304574462880702512,10443813031095036172,17152215368904859758,16552826385940880987,9288033094650039888,4614190404510636814,3311288247663525918,4484299191113486285,16806970976073811428,12563721968254313910,320527]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_41 : List (List Nat) := [[w225,w0,w1,w5,w457,w8,w16,w91],[w225,w97,w0,w1,w5,w8,w16,w91],[w0,w1,w201,w5,w8,w16,w91],[w567,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w343,w8,w16,w91],[w0,w1,w5,w8,w430,w16,w91],[w568,w0,w1,w5,w8,w16,w91],[w30,w0,w422,w1,w5,w8,w16,w91],[w0,w422,w1,w5,w8,w16,w59,w91],[w239,w0,w422,w1,w5,w8,w16,w91],[w569,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_41 : LevelN true stop_T 9 stop_d_9_41 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 492 [5827777961885861856,16174465150156465589,996103675878199807,18303771084393940366,12709123217472510724,9790881932822380773,12673147907779457038,16159162028555976944,8544777373958384,16165354333299269691,220448769416687631,3346931605201876750,1462031549173014082,1041227005556436468,8876848900221162207,3091173685675222926,8584554829632927534,16302599515672835874,2170753720227331697,11087895340448092901,16246490976301782846,18344253157958300145,797675942384146185,16803478999722341297,16623878100571206133,16605584536491463856,12910498740470492725,15829358833017892402,1023359358047500010,17204508046088392354,12892129025419579041,16213247735838220464,480229343380659718,16280132634259924576,10596425325127721336,1800900750434623854,16838422998587152105,10835168140498828821,2237826181375385614,16798008680218571251,16365920908010749955,16791083032897775029,3450635884772061231,16221503093080122800,3311850361566651830,6982188492825617950,18331257629660210838,7137748986955360285,16595216225674353582,2314824975508497848,10584225355261682446,16143995716790510206,9]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_42 : List (List Nat) := [[w570,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w571,w8,w16,w91],[w572,w0,w1,w5,w8,w16,w91],[w0,w135,w1,w5,w8,w16,w91],[w230,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w282,w8,w16,w91],[w0,w1,w5,w8,w431,w16,w91],[w0,w1,w5,w449,w8,w16,w91],[w272,w0,w1,w5,w8,w41,w16,w91],[w272,w30,w0,w1,w5,w8,w16,w91],[w0,w432,w1,w5,w8,w16,w91],[w573,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_42 : LevelN true stop_T 9 stop_d_9_42 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 406 [12731930343796440720,10915572881764022503,508356240173173502,16334661304382120114,12686177316222008978,8134448891778425523,1034436139268251875,18345941253916636080,11419903738521577998,16675437957716349407,16658302584384186144,16451219425367847088,16239447192117711105,1019696852819422720,1018673484439741151,3427008568819769867,16509681173583224638,5425481105317082369,8441687018351959584,6582108227710711845,3310965047131280357,9359237486349097294,2187407468051052555,2513112332316349368,3864896819802698467,16374613292920040238,16870734046717718735,6774505319721758299,3311237226424083173,16191252878710016860,7963455625715658224,424098883662720523,10270152730246785854,11199939873902881323,9649277212794885630,16154658363901943038,5633431945762177200,4604999410670121704,10369589402052918784,1040527014876401296,7651038425830188979,1017831012113084393,8496443633190773367,678616361406]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_43 : List (List Nat) := [[w0,w1,w5,w8,w284,w16,w91],[w0,w1,w5,w284,w16,w91],[w0,w344,w1,w5,w8,w16,w91],[w0,w344,w1,w5,w16,w91],[w0,w1,w5,w8,w574,w91],[w239,w546,w0,w1,w5,w8,w16,w91],[w472,w0,w1,w5,w8,w41,w16,w91],[w472,w0,w1,w5,w8,w16,w91],[w40,w0,w1,w5,w8,w41,w16,w91],[w40,w0,w1,w5,w8,w16,w91],[w0,w33,w1,w5,w8,w41,w16,w91],[w0,w33,w1,w5,w8,w16,w91],[w30,w0,w1,w8,w41,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_43 : LevelN true stop_T 9 stop_d_9_43 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 434 [3609404415722599913,4081069626402694958,12335728717533931822,1023364857622032618,13201051260803464866,3310965061759131514,12241592661343988106,16821483429241449278,1146568557000188085,18345107478177439920,13468589780330482450,8278143308214663792,18343981567895267630,3325669893614758658,6803565244607008999,16550982266356383323,15019477054966884752,6560388305918061280,16581761796092421742,1246172253962745276,2225630330570931737,16639443945555689726,17199496285304906166,8110522294404833056,3340894836040579298,16285315452533342691,71605582349533201,16582271288283434521,16348046937274847343,2225587173328170525,1042915848087798526,8872529339942429407,7958738462253442958,3337981050972140004,16840620226585239149,17861608797780619547,10263108573759389229,13663093534629048297,4508173472238790301,16923522690893886442,17451217641071914480,6858404229442649901,3625924497591185047,2161096563430727155,11903821965547985982,17469232047696242974,10317177945764036397,10628102194336030507,12623021153405803070,702063311691052010,1072664913377335662,49515844740637550]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_44 : List (List Nat) := [[w239,w0,w1,w5,w8,w41,w16,w91],[w74,w0,w1,w5,w8,w41,w16,w91],[w0,w1,w5,w8,w41,w16,w91,w223],[w0,w42,w1,w5,w8,w16,w91],[w575,w0,w1,w5,w8,w16,w91],[w0,w576,w1,w5,w8,w16,w91],[w30,w427,w0,w1,w8,w16,w91],[w30,w0,w1,w5,w8,w16,w91,w223],[w158,w30,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w457,w8,w16,w59,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_44 : LevelN true stop_T 9 stop_d_9_44 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 329 [12951763845079152358,16406382505929145955,9933205637733190322,1656871336326195352,18338889555575174883,17500726461217106460,17500828232929201772,5650286703087922827,11321551539036119528,16848222319959140398,7959518048764186275,4252240519201026783,16455651556069598011,1061510445944811089,3306752576912899571,16180928658349960030,18339749497999089205,6781117650229998338,12746067533720924641,18345944631057518131,3315188271851235332,4464450639163363737,2209832111988271632,9225774336326393864,16153090258993298302,2368947142813157042,16149976367971184864,279027506377407988,16406666116237897220,3524650540585967364,16717511960277565091,3099600798120542319,16147936293670712032,9835300732170830191,4251431424797606368,265717762626752735,6142]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_45 : List (List Nat) := [[w97,w0,w1,w5,w8,w16,w59,w91],[w483,w0,w1,w5,w8,w16,w91],[w577,w0,w1,w5,w8,w16,w91],[w0,w435,w1,w5,w8,w16,w91],[w97,w0,w1,w5,w8,w16,w185],[w0,w1,w5,w244,w8,w16,w91],[w436,w0,w1,w5,w8,w16,w91],[w0,w437,w1,w5,w8,w16,w91],[w488,w0,w1,w5,w8,w16,w91],[w0,w287,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w439,w16,w91],[w0,w1,w578,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_45 : LevelN true stop_T 9 stop_d_9_45 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 505 [6615365653832611552,12683515011356360734,4604963659768397315,8277663797885219058,12817913308600505314,2355631304695772854,16297966252778728334,5900279630548558521,16072831665568751406,16072917223129396995,8290690313636182019,1126175779277441806,3332962921465243578,1662419664709415653,16526821682461972242,1374460665260061363,14884608707474469131,14549207537541685983,575951552588634896,278992300451030315,4490098029158903815,16514966889129277155,2337615288009612531,13333763415397645835,13241391311997648368,3099882277633851520,16335593849106598686,3687888641691878198,278957340134346295,6188706406696992314,2178795399177429086,16676442666455420936,8864174569415463157,16648423421537843470,11736132435242285872,16077376723916570957,16334100544330199299,8134149862086289266,6327041700244451879,18367982009449517086,8239179949853425725,16102752775504354903,9361307445216834785,6911120534898194443,1491055445048223408,3310958670668247678,13299943133110526731,3143011071800716797,858534839291129315,13177635963345703169,12258247531906900144,16191815458467766280,16919502601086438179,13]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_46 : List (List Nat) := [[w239,w427,w0,w1,w5,w8,w16,w91],[w427,w0,w1,w5,w8,w16,w140],[w404,w0,w1,w5,w8,w16,w91],[w579,w0,w1,w5,w8,w16,w91],[w0,w212,w1,w5,w8,w16,w91],[w248,w0,w1,w5,w8,w16,w91],[w0,w580,w1,w5,w8,w16,w91],[w250,w0,w1,w5,w8,w16,w91],[w0,w581,w1,w5,w8,w16,w91],[w0,w1,w5,w498,w8,w16,w91],[w239,w97,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w267,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_46 : LevelN true stop_T 9 stop_d_9_46 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 590 [16550984680396587754,18341340883400419184,16746222203458693891,16718767421681427902,16374714427794956847,13020270592625326212,2175716766350577633,2297838701524661688,1022039896986553888,8880554151321277407,16392582578482635294,517345865566428704,16302485298114203905,16150504271830388977,8584554829632908918,2314823331114874658,12890760365396084654,2482259829743031777,8062845066431768364,6582976416444119775,13984766533062308330,10024638107597609970,3179169333135518270,6605279880662397411,11940645621777803867,3584599458034396733,12746155951212345614,16362137032713118514,9303939087224352290,8784454570091941400,8584492524431008398,8584554829632927522,2181403644185705250,16646428485835702544,2171601294058929697,2995424065737724895,64652257026831118,16288216012097011239,8277569033552014840,18340346952916959362,9086898624279306759,9287018816715418895,14952358542199480195,2187474667524292833,795879340173561208,13308224758484450955,9384968524265410808,10055146240379150887,1431987717392093670,12740913637137371352,16192279464270410544,6591027942662016562,10055199326177294366,38436730719714107,713290624092082152,4251431427893101360,3527179558954508256,8122089310046286304,5265797872762348782,8877123929582637543,3111444079516573486,40099084758954727]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_47 : List (List Nat) := [[w501,w0,w1,w5,w8,w16,w91],[w461,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w462,w16,w91],[w0,w1,w5,w457,w8,w16,w140],[w408,w0,w1,w5,w8,w16,w91],[w582,w0,w1,w5,w8,w16,w91],[w0,w102,w1,w5,w8,w16,w91],[w0,w102,w5,w8,w16,w91],[w288,w0,w5,w8,w16,w91],[w107,w0,w1,w5,w8,w16,w91],[w107,w0,w1,w8,w16,w91],[w158,w0,w1,w5,w8,w16,w140],[w0,w221,w1,w5,w8,w16,w91],[w216,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_47 : LevelN true stop_T 9 stop_d_9_47 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 677 [2842377686065750503,16680813441068443506,16285315450075041322,16683779699421752913,16105858422655578754,16873725029464902675,7726913082751462273,795763130682959198,7734331124540814728,1674870560713074734,6817173446571778417,10795477905620120037,6832769156228001269,7962911563527495486,1386689989019861495,11415283110343061809,16911366180684304400,16393111846164585986,4463606053080047775,1431878776021314273,1018673471919427119,4026831781426065635,17321652384731423246,2173864368209483565,16686654303886208539,16654942476847693296,3143084967558440752,136365480003495726,63435340594209809,4463685422396877694,17825878386057017154,17550487293527093237,13200577757969489671,12739471543145668093,8232003102370219445,3779328856515159007,868310562327047155,15795071857097186907,17571751818343572191,14754601461416705835,3882860170680053952,12901720202749369134,4465921421413662373,10949326282732855218,2158129471217480159,17518486932590103755,17524560852934451773,2173844831645518893,3513338433184838371,16071375168503802459,6583044237920778321,16887155797910236075,16072844654240916147,2369803517114070130,3539180337368314083,12962365909357370867,16083025930069348833,2173978260663056242,16743867795970046179,4463932812445302265,6570966137406616355,11477692273478722227,12740315968078945778,3691594836473857461,16334773232618816223,16196604195801608385,13610353132165627558,18021280211226685666,16892588672915495725,16081920576938436026,17358982356251671089,17359741484779651901,16451216126931260221,17195557422348115617,17429602625562776034,16904575834329674557,3323813901965680168,2173934781197197791,2443793728965848561,17498202565150]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_48 : List (List Nat) := [[w0,w583,w1,w5,w8,w16,w91],[w0,w1,w5,w584,w8,w16,w91],[w188,w97,w0,w1,w5,w8,w16],[w0,w585,w1,w5,w8,w16,w91],[w586,w0,w1,w5,w8,w16,w91],[w0,w587,w1,w5,w8,w16,w91],[w0,w1,w5,w588,w8,w16,w91],[w0,w1,w5,w8,w148,w91],[w97,w0,w1,w5,w8,w16,w223],[w99,w0,w1,w5,w8,w16,w91],[w99,w1,w5,w8,w16,w91],[w153,w0,w1,w5,w8,w16,w91],[w153,w1,w5,w8,w16,w91],[w0,w443,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_48 : LevelN true stop_T 9 stop_d_9_48 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 705 [7932159781284966634,12192333870143813094,16335600446184792846,11990189377283288773,12775531982032843118,2228330081642757652,6593809246169808378,16879073495519815259,1431874195769635770,13449121463451659182,4314923500830601906,18151543788902811726,17358897059849548605,13395871205704581949,5972917705619960550,2196487785519389486,8225668758159979490,3379808725145367079,3337697293051516814,8216662136825404955,3330939820336051543,10391395531066916341,12947884251491664355,5765680776039257574,136582434689050293,2338462718444333886,12046552399081243619,10247921383757612003,2822033337654906418,3523835979337246519,8876018408692867807,3595756965692890931,7718759774129168942,3344782595881401214,10239785885993286459,17491475036353127183,16106611661286929213,3526848674841791602,16335170536423548990,1022583069166812658,16072829260907351819,3764431236871627075,10019117339740049890,1797185231244365678,16290115722575081698,16072834018509205200,2585823638212976833,16111115289588064043,2458509032211537522,3125765193978617387,4463879435378364190,4463705213523340259,17088701937819185748,4890673091831153631,16080997888350007850,16101177522632186690,11253932187588439550,3137754527985357535,2323293207714065694,6985613768593935341,13777601074448534302,2483491614585943266,6807158363101012599,8584554829632927522,2181122649971914530,1014965449507356944,16317230235788671456,9430456453173288562,16072271720649528048,13308736335069969090,16074189239605195234,2200868421519995651,7089358653817511467,12987804497851867746,7839866944603571167,14753288737277752843,13172126408508628798,12890251749380402682,3600135587000795874,42514393886]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_49 : List (List Nat) := [[w444,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w411,w8,w16,w91],[w589,w0,w1,w5,w8,w16,w91],[w0,w590,w1,w5,w8,w16,w91],[w591,w0,w1,w5,w8,w16,w91],[w0,w592,w1,w5,w8,w16,w91],[w0,w1,w5,w593,w8,w16,w91],[w0,w1,w5,w8,w445,w16,w91],[w0,w1,w5,w412,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_49 : LevelN true stop_T 9 stop_d_9_49 := levelStep_fast (nl := 728) (nx := stop_x_8) (decHints stop_P 389 [14760316838893484070,4038464602738915358,16408344270906374200,10145962206899773025,16081856320145079244,3116070802901153027,434036487219306254,6774505320258627078,1012044940375895544,2200921063695446201,3512600859664653867,13178297669768461835,3314847112023555888,16072846853263996723,13106089742562111571,5634814221687521970,16338675573417713291,8225668758159978591,5683756204416266791,287811347033427998,2842377686065751527,13754212555091486578,864990325927050787,2463030156815493214,1020603758024270455,878449048277683724,15124739066907650574,359874419615250563,16195550165890047595,14205828713053854578,12837194924868604384,720026316110396643,3615882792963952235,16423270987356571438,16383546319437118962,2585348763549745311,7124561432739361514,12820071433420418558,3317779261163217632,11388542972882106088,1514]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((((((((((((((((((((((((((((((((((((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10) ++ stop_d_9_11) ++ stop_d_9_12) ++ stop_d_9_13) ++ stop_d_9_14) ++ stop_d_9_15) ++ stop_d_9_16) ++ stop_d_9_17) ++ stop_d_9_18) ++ stop_d_9_19) ++ stop_d_9_20) ++ stop_d_9_21) ++ stop_d_9_22) ++ stop_d_9_23) ++ stop_d_9_24) ++ stop_d_9_25) ++ stop_d_9_26) ++ stop_d_9_27) ++ stop_d_9_28) ++ stop_d_9_29) ++ stop_d_9_30) ++ stop_d_9_31) ++ stop_d_9_32) ++ stop_d_9_33) ++ stop_d_9_34) ++ stop_d_9_35) ++ stop_d_9_36) ++ stop_d_9_37) ++ stop_d_9_38) ++ stop_d_9_39) ++ stop_d_9_40) ++ stop_d_9_41) ++ stop_d_9_42) ++ stop_d_9_43) ++ stop_d_9_44) ++ stop_d_9_45) ++ stop_d_9_46) ++ stop_d_9_47) ++ stop_d_9_48) ++ stop_d_9_49)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10) stop_l_9_11) stop_l_9_12) stop_l_9_13) stop_l_9_14) stop_l_9_15) stop_l_9_16) stop_l_9_17) stop_l_9_18) stop_l_9_19) stop_l_9_20) stop_l_9_21) stop_l_9_22) stop_l_9_23) stop_l_9_24) stop_l_9_25) stop_l_9_26) stop_l_9_27) stop_l_9_28) stop_l_9_29) stop_l_9_30) stop_l_9_31) stop_l_9_32) stop_l_9_33) stop_l_9_34) stop_l_9_35) stop_l_9_36) stop_l_9_37) stop_l_9_38) stop_l_9_39) stop_l_9_40) stop_l_9_41) stop_l_9_42) stop_l_9_43) stop_l_9_44) stop_l_9_45) stop_l_9_46) stop_l_9_47) stop_l_9_48) stop_l_9_49)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 514 = stop_d_9.length := rfl
def stop_d_10_0 : List (List Nat) := [[w3,w0,w1,w5,w8,w16,w91],[w0,w1,w45,w5,w8,w16,w91],[w20,w0,w1,w5,w8,w16,w91],[w46,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w34,w8,w16,w91],[w258,w0,w1,w5,w8,w16,w91],[w4,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w28,w16,w91],[w11,w0,w1,w5,w8,w16,w91],[w37,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w16,w65,w91],[w342,w0,w1,w5,w8,w16,w91],[w96,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w16,w91,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10_0 : LevelN true stop_T 10 stop_d_10_0 := levelStep_fast (nl := 514) (nx := stop_x_9) (decHints stop_P 1177 [3429933060048613609,3414276732842296307,12889572817975251445,17363261380529130275,16817559672057934379,3398290341656236272,11110138796961111848,10530576571756461854,7347998797571529279,2271495872166621737,18122385916025762340,16817559367068164021,13645761486070059507,4605464938303877863,15191179234118333936,16819553297589018258,12381515914015576752,10929048786497954807,15560193362562249721,10570204765295784169,8008219363602164494,11492948476139831073,2806674589221587710,17359453185538323535,10083998932044746640,5112552412717626103,13237125184987551479,13198773662288415608,1508962202995878770,10338955190468574105,5726592909742106550,11254380803634188182,17985399478602772375,11238653260461488502,2267466730969741679,3395428767702677438,9582691868684251086,15632532098565782383,17998347405744511311,11119272707438655976,18209446305136114940,1079991941741694972,17004958689432174479,8698624302401709303,4281642001779570491,8106474893556186991,16812485028431469047,17509119039388985841,17626851387641143063,12842903509680763634,10550625450951654646,2373342234144229625,3325203846866141007,11500116602232186527,11072654954327063449,14554401697104105212,1437250479499900543,6699431331213811807,15095829347589236431,2571757143685379541,3164331458561618571,6409402864685937330,1941244528070670578,3084734990635439090,17345012324673904415,1090452685742792668,5845096248992931313,6704555742589227487,1287851359488511778,13407742804280615097,3396012228685667824,9220272030181584760,13294399252894175091,2196516332524771319,17577863797662495207,2458386099395035677,4764233838877680095,8626119379313883065,4120291741078594015,2440732340699872591,428813598374198074,8876221177080035455,16103617942995673567,7742730036846312993,12696174525439242931,18023160731839754871,3761032987120968477,8295056782746918393,2159812331108315615,3593646549700304803,12842914491858680988,3112755262058040120,17892562240949659322,17906084790692999862,16286175134369178397,16079009501852999154,6061268079279551297,16097023927757447215,2158071885431285569,212300998485451652,4746605952826441586,10931395156219238297,7918726535232373215,4254515292306082669,17828470782791486331,17810469072260555805,17830297733679482141,12780946866778331111,16137274867394254839,5899554014406094913,17605097658537811442,2159003091654628637,8742014114529246069,2159142555136155501,13217437213899058613,809231190917979632,8246779726305288055,4259995259266822770,7052362267197826875,2158176257485697969,2157761555027058502,17561605720387783526,12962406882998973981,10049137943649317608,13122911970600804142,13199255898263238071,16767941450618955958,17359331892239698832,2157480103021106717,12876891622311103462,12860916808410378472,15191178893855980323,17325874688036657954,3971597017301063453,1021537935833723359,2158831391593171851,10889127447561714551,6582920345035684667,2159679095478841823,12818859111644617655,8205292901247660258,13795053317345371837,12718692075705242086,16108001937535660262,2370778872391578241,2742453747206006567,3344828849597058830,141161759319650335,2742542768246522335,2160215026792358130,1089426223993851784,16625787349649760806,11491867898032899570,16695197721747584950,7740348739912331954,5835400539786835215,18339185276938387935,3326888382050334749,2158648719936885215,13093388160920260377,10511170819988830133,2158036450119366579,17501750740034399049,3137652328604854557,14]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_1 : List (List Nat) := [[w381,w0,w1,w5,w8,w16,w91],[w389,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w49,w8,w16,w91],[w12,w0,w1,w5,w8,w16,w91],[w0,w22,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w52,w16,w91],[w23,w0,w1,w5,w8,w16,w91],[w53,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w16,w315,w91],[w225,w0,w1,w5,w8,w16,w91],[w0,w422,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w16,w91,w306],[w272,w0,w1,w5,w8,w16,w91],[w546,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10_1 : LevelN true stop_T 10 stop_d_10_1 := levelStep_fast (nl := 514) (nx := stop_x_9) (decHints stop_P 939 [17357639384348437291,16336968035487938845,17357639950002957200,4255386574149888285,8246779703540715051,4551935386651374306,16083477497236758003,2157402204839739025,17527761444985244698,2539812615169714717,16334769294420390082,13334713530168516082,11664057414149075174,13232102433218422454,7749303438862577894,9187196107383061262,12644558676923742735,17502887760405199615,16112223576709118237,2160227683007527585,8928982186395139018,1151265617178730091,12819135399100882426,12817080981264654247,3356221720511964850,2161184523829948895,16070565252824162084,18050954282310807665,1512808950337095965,2157762342760591839,12747785154126274427,17562229510435966616,13483200842590821149,13741010070278025695,2274530976350281203,1050938977645694613,1051785028755691183,2160830063764892011,16085508896835362801,17690666256171921761,4299281769189849117,16085764901540194619,2159126236955391169,4295341077218582396,18141026385768661471,859094604637522973,5726601692330587471,152542642075103126,16079572504128274911,18195069607826412145,17991751849725651229,4403942993851653405,15123085337583529739,17775918697365420212,13173555760999390493,11074222805709962902,18001415033025699801,14780244142746873117,15122965200624541593,1017243956380564894,2157435124568940299,16090831438288641838,10944274850075629025,2159833491238145886,7052544237081127310,16129675027878977011,3452428156955897745,12313368780550774257,10858435485044554030,12302675157865540366,18076918926270243322,17919820847114215254,3598903015852072858,12894332653471872687,3145399099945093944,17975266449331823283,2158123698787819496,17614105109866549077,16834633390154971856,17578076143124187889,6853908713499916752,1096329500256579817,2160268744376573757,12618517292271069839,16072954342502686634,16117993778560539889,1050377655214313713,2204071313531791659,12325037292805807883,9358386941352305119,14564062447535660535,17230194832989616105,840778945781612009,16116993480973091551,16079514437735330306,206934849999545633,17705253567514929444,648118024115182109,3310964544500608651,6609865563944705904,17503436424675544715,13311236280668626989,1048142641972175800,16072937846372100281,2787984023562534402,2440714798180872089,10055146180130758438,2157762888221439410,4292749277431462285,10381605940802552543,16094557878745109215,16094558620538679826,12885599771694576658,13119794316500136166,17799342382788114102,7430366771391443229,8155439373838627559,7746523346740252267,16625232529432174350,12474401222676091824,207046148125227433,11614214618593562271,6854033562471050745,10892847671900561315,4746638005246222174,3146709213926202870,16225892088134426414,6605378769918278633,16338798722885069659,12891900477800852978,16072831477212242616,3310395000427295266,4768732437013211954,13308386166481817131,15202352712295624930,2158651248463553785,6560782713106849666,13627314031028800603,16337189800675057145,8227506294349179794,13092177296138548665,10962569696710406341,18024214737115602702,2512940619683967533,3251209853624589981,12060954219095234861,17503572517298600631,18062705083554581789,126111848264237]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_2 : List (List Nat) := [[w0,w1,w5,w8,w41,w16,w91],[w30,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w16,w59,w91],[w0,w1,w5,w8,w16,w91,w185],[w427,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w16,w84,w91],[w239,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w457,w8,w16,w91],[w0,w1,w5,w8,w16,w91,w140],[w188,w0,w1,w5,w8,w16,w91],[w97,w0,w1,w5,w8,w16,w91],[w0,w1,w5,w8,w16,w91,w223],[w158,w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10_2 : LevelN true stop_T 10 stop_d_10_2 := levelStep_fast (nl := 514) (nx := stop_x_9) (decHints stop_P 1013 [17073409836227073375,3665652117710954291,16078745614182862641,13290649673748689714,2205121275646566307,3311327561859846623,3312744531018094931,17276064778480625921,13326095978159987441,17920732467609644963,11723832605811639085,13419481340252173099,4489820148990154736,16082892321111880415,3725516960271645746,3113870478231145355,11065231472682281739,12732574108001980412,2158272545173151219,11664105460210982792,16110423920914371519,10890512701769879826,15217093524298136590,16085504039628878651,8573044938822106674,11681759151415161785,12747633237274467826,16094557902205399987,17428823707175784625,12767134428246719382,12747632396283254201,6558417482043404771,16407713734501523291,8041588312036848306,16140040077340310680,12951316648846818081,3108660164001248693,11516231044575715118,3326917372544545247,13470206643194315487,17501748694934073830,17501751500243424301,10029000953378337837,1039069471889076457,16098977308474950367,3310399381361310274,12747082790714895284,14382674158938023608,16101415023101735407,12181706966920231537,18167076221985199033,10570710217424822062,3310403923142654763,11237239673961818852,10075992671667812082,373221425596784430,13970055122070648242,10087814620684345139,13094940394638204718,16769490564624343973,2174576394903039474,13107922335036022411,3831985939206432950,10056793829100424843,7290748254047887118,10028177762499104395,716801260387461902,2174406479264555954,4259030813761506187,16072004893308269023,16077440601521257185,12626952259473095698,3311752880929682366,6582867568991570900,15193096433511650015,13400322115009746418,3312037242052766583,17819608647444687765,18136522923616745245,5971609901006856058,16090218778062141114,3311525290010408962,2237068605944064949,4497772181903912440,7726785440741485355,7765663686931909390,17556986759730585454,4247802721974657019,13367210544996244236,5971542396711596770,2158187522489966398,16113630922139623214,17501745465118474242,10584216012971570477,890405605290991403,18170778467419762219,3904043299976982059,16338024666649441036,4263514605754574515,13070254526694108715,16337104702823854306,13286427102648086000,10019993960231702754,13977905567306026539,17761924192940913743,890405458629233445,13970125490793422379,2160220261294220791,2173844831645469615,3101954689953671691,16077335730436377374,11974491857882364258,7750948651196681835,15433256371862298382,17920358039676325483,1038973810846197293,16104203160705268575,8967194014586731281,2158186612514678455,17525161873828339691,17587365488855289901,17515675371966458658,17358761112566983458,3310962334510215970,9160575293160582038,2157852187054448428,3246685363638235651,517336381519769131,2823179596884795179,16139526622137212715,2160568797016340929,13308386297732325311,13343650330658923192,12951845512722722291,3326914252103542963,16337010722440835807,17501751706401840114,3111577423002171181,17358764617254202155,3310399408602584877,10441238888148003751,3310401622196031115,8246779702613543895,13219914145083847282,17562562860609827766,12819693164233915933,3331523728174723558,862077253917813547,757948011]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10 : List (List Nat) := ((stop_d_10_0 ++ stop_d_10_1) ++ stop_d_10_2)
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := (LevelN_append (LevelN_append stop_l_10_0 stop_l_10_1) stop_l_10_2)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 41 = stop_d_10.length := rfl
def stop_d_11 : List (List Nat) := [[w0,w1,w5,w8,w16,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 41) (nx := stop_x_10) (decHints stop_P 60 [4610616164071045391,17374697104470725108,18378959048548494753,8212366681783549729,3284241505483775996,6874170195388398143,18205238309078992375,6916603237824973695,8067621344408629980,4552527838353277936,14]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 3656420137993124864
def wit : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.or, [6,4]⟩, ⟨.and, [0,7]⟩, ⟨.not, [8]⟩, ⟨.and, [9,2]⟩, ⟨.or, [1,2]⟩, ⟨.and, [3,7]⟩, ⟨.or, [10,12]⟩, ⟨.and, [1,13]⟩, ⟨.or, [3,5]⟩, ⟨.and, [11,15]⟩, ⟨.or, [8,16]⟩, ⟨.not, [14]⟩, ⟨.and, [18,17]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 34) (p1 := 38) (p2 := 39) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127832__k14

theorem PEqualNP.Outside.V_meta_127832__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3656420137993124864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3656420137993124864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127832__k14.upper, PEqualNP.Outside.V_meta_127832__k14.lower⟩
