import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128081__k13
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
def w0 : Nat := 17361641481138401520
def w1 : Nat := 18446744069414584320
def w2 : Nat := 12297829382473034410
def w3 : Nat := 14757395258967641292
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18374966859414961920
def w6 : Nat := 18229723555195321596
def w7 : Nat := 3674993371882992384
def w8 : Nat := 868082074056920076
def w9 : Nat := 14699973488387620608
def w10 : Nat := 14699973487531969536
def w11 : Nat := 6148820867675914240
def w12 : Nat := 12659524727630441130
def w13 : Nat := 1080880403494997760
def w14 : Nat := 18374686483949813760
def w15 : Nat := 1085086035472220160
def w16 : Nat := 18085043209519168250
def w17 : Nat := 17577817561837401072
def w18 : Nat := 14757170082422194176
def w19 : Nat := 14771750698387243008
def w20 : Nat := 723401728380766730
def w21 : Nat := 11574438692158220970
def w22 : Nat := 3689292520605548544
def w23 : Nat := 5787213827046133840
def w24 : Nat := 14757170083281174528
def w25 : Nat := 57421771435671756
def w26 : Nat := 12297641735351828480
def w27 : Nat := 3689292524041469952
def w28 : Nat := 18226345803934399728
def w29 : Nat := 17578661999602102512
def w30 : Nat := 14699749188015554304
def w31 : Nat := 18229445395933298688
def w32 : Nat := 9838263505978427528
def w33 : Nat := 17216961135462248174
def w34 : Nat := 13522827173100698538
def w35 : Nat := 4919131752989213764
def w36 : Nat := 17510262536618963712
def w37 : Nat := 18158790778715962368
def w38 : Nat := 3675217672255110912
def w39 : Nat := 11574427654092267680
def w40 : Nat := 17651002172490708212
def w41 : Nat := 17578393774649966592
def w42 : Nat := 14973571339666640844
def w43 : Nat := 18229710309516177648
def w44 : Nat := 47851476196393130
def w45 : Nat := 18374966855136706560
def w46 : Nat := 14700029562624999168
def w47 : Nat := 225179981368524
def w48 : Nat := 868068828377776128
def w49 : Nat := 13889313184910721216
def w50 : Nat := 4340410370284600380
def w51 : Nat := 18229445395983826944
def w52 : Nat := 5497853135693827148
def w53 : Nat := 14757395255531667456
def w54 : Nat := 6845575888801652480
def w55 : Nat := 217017207094444032
def w56 : Nat := 12249977906276641280
def w57 : Nat := 868068828428304384
def w58 : Nat := 17361376567808163840
def w59 : Nat := 17361376567555522560
def w60 : Nat := 1080863910820577280
def w61 : Nat := 66992066674950382
def w62 : Nat := 9857404096456984780
def w63 : Nat := 18446650250148948650
def w64 : Nat := 7378697629483820646
def w65 : Nat := 18446744073692839680
def w66 : Nat := 13889313185112837324
def w67 : Nat := 18442505391958978800
def w68 : Nat := 768438411859724970
def w69 : Nat := 278163506396412
def w70 : Nat := 18374742555620291328
def w71 : Nat := 18158790778766294784
def w72 : Nat := 795740797412248074
def w73 : Nat := 17578658688232845552
def w74 : Nat := 18442521884633399280
def w75 : Nat := 217017207296557056
def w76 : Nat := 18446462598732840960
def w77 : Nat := 2459565876494606882
def w78 : Nat := 6124988953138320640
def w79 : Nat := 10127624197330734220
def w80 : Nat := 3472328296227680304
def w81 : Nat := 17365598692207165440
def w82 : Nat := 4278255360
def w83 : Nat := 12731870419501494448
def w84 : Nat := 14771525306237779968
def w85 : Nat := 18432332555757604044
def w86 : Nat := 12288259087233755784
def w87 : Nat := 6872211557990727680
def w88 : Nat := 12943542831852598176
def w89 : Nat := 6076574518398440532
def w90 : Nat := 17216886076613765802
def w91 : Nat := 18229710309566705904
def w92 : Nat := 14916149568230969088
def w93 : Nat := 17072280789786094828
def w94 : Nat := 11719107999768421026
def w95 : Nat := 12587190073825341102
def w96 : Nat := 15914838024376868060
def w97 : Nat := 13889313185719185648
def w98 : Nat := 14699749187159851008
def w99 : Nat := 216176080698999552
def w100 : Nat := 864704322795998208
def w101 : Nat := 14974415773995368448
def w102 : Nat := 13474975696904305408
def w103 : Nat := 17940362863843014904
def w104 : Nat := 18422818335611355050
def w105 : Nat := 17149969068787297792
def w106 : Nat := 12658122850304700330
def w107 : Nat := 17650997757264326896
def w108 : Nat := 12587185658598959786
def w109 : Nat := 15986934255957377024
def w110 : Nat := 18226349102469283824
def w111 : Nat := 18229723554993205488
def w112 : Nat := 18446727516357980400
def w113 : Nat := 18378344610675883788
def w114 : Nat := 17197820544983690922
def w115 : Nat := 9847833801217706154
def w116 : Nat := 187647121205930
def w117 : Nat := 3689348813882916864
def w118 : Nat := 18389097997620215808
def w119 : Nat := 12587185658615802538
def w120 : Nat := 12370168451504515754
def w121 : Nat := 14757448242492669180
def w122 : Nat := 18226067696211984384
def w123 : Nat := 2531904945526088226
def w124 : Nat := 18084767257870336000
def w125 : Nat := 9838263506551089834
def w126 : Nat := 3674937300229226496
def w127 : Nat := 14973359357260730112
def w128 : Nat := 4554000141936430848
def w129 : Nat := 17578658688434958576
def w130 : Nat := 18084954904991541930
def w131 : Nat := 13892690936171643084
def w132 : Nat := 264917625139440
def w133 : Nat := 17364456273855836410
def w134 : Nat := 18413248040372076424
def w135 : Nat := 18432388630850633676
def w136 : Nat := 1012762419733073422
def w137 : Nat := 16927600444109941482
def w138 : Nat := 12153149036796881064
def w139 : Nat := 17294086455919964160
def w140 : Nat := 18446742978492890880
def w141 : Nat := 14700029563480637184
def w142 : Nat := 1085097073538173450
def w143 : Nat := 18374689778256839424
def w144 : Nat := 6727533419927764992
def w145 : Nat := 12370168451571886762
def w146 : Nat := 10127619782104352904
def w147 : Nat := 11791455899252665002
def w148 : Nat := 5859272520612467024
def w149 : Nat := 361695345157406720
def w150 : Nat := 3674937296789962752
def w151 : Nat := 12659337080509235200
def w152 : Nat := 8309268101867795280
def w153 : Nat := 18085032171453214960
def w154 : Nat := 17577830755976937456
def w155 : Nat := 14973342864586309632
def w156 : Nat := 4553983649262010368
def w157 : Nat := 17361654727019658492
def w158 : Nat := 17197820545268907946
def w159 : Nat := 2449995583548205738
def w160 : Nat := 18226345803984732144
def w161 : Nat := 18378077429350272012
def w162 : Nat := 3472275316997554176
def w163 : Nat := 17577549349719638016
def w164 : Nat := 864916305201908940
def w165 : Nat := 13527593556008217258
def w166 : Nat := 18216212550151634124
def w167 : Nat := 11718545041224934048
def w168 : Nat := 19140590478557252
def w169 : Nat := 17721934948970067440
def w170 : Nat := 14703351238792891404
def w171 : Nat := 3689348814738567936
def w172 : Nat := 6655295901103053916
def w173 : Nat := 18446650248717314730
def w174 : Nat := 17577814263302516976
def w175 : Nat := 11577242446809702570
def w176 : Nat := 13527405908887011328
def w177 : Nat := 17050888365133589664
def w178 : Nat := 3472328299663654140
def w179 : Nat := 15914595186925895680
def w180 : Nat := 18157101903085501434
def w181 : Nat := 868068832470564864
def w182 : Nat := 4557361348983324672
def w183 : Nat := 3746713415867891712
def w184 : Nat := 4543075445939912460
def w185 : Nat := 14703140132560309260
def w186 : Nat := 2459565878785256106
def w187 : Nat := 3472328299461538032
def w188 : Nat := 13902824189954408688
def w189 : Nat := 868294004923223244
def w190 : Nat := 3472540227093983472
def w191 : Nat := 18229670572529274060
def w192 : Nat := 14973568041131756748
def w193 : Nat := 13889326430791978188
def w194 : Nat := 18446687778714209484
def w195 : Nat := 14754004313567183040
def w196 : Nat := 18422724877122972330
def w197 : Nat := 17940925822386501882
def w198 : Nat := 8574984534393648896
def w199 : Nat := 13455272147882261178
def w200 : Nat := 14766965554206919918
def w201 : Nat := 54044020174749888
def w202 : Nat := 18446744069431099644
def w203 : Nat := 16131858542571080908
def w204 : Nat := 9165809525243010816
def w205 : Nat := 12948890937695707296
def w206 : Nat := 6727533419961450496
def w207 : Nat := 14916149564808364800
def w208 : Nat := 15948653659686240256
def w209 : Nat := 18229445395731185664
def w210 : Nat := 4294901760
def w211 : Nat := 18158794077301178112
def w212 : Nat := 17216698429492559872
def w213 : Nat := 17506321826814554866
def w214 : Nat := 3396328892856938274
def w215 : Nat := 4244438268
def w216 : Nat := 6872316418017198080
def w217 : Nat := 9280934547926319308
def w218 : Nat := 9165809523649150976
def w219 : Nat := 6075448601311466576
def w220 : Nat := 578721382738299402
def w221 : Nat := 6076574521228066044
def w222 : Nat := 6704836252929907980
def w223 : Nat := 17216886076900092586
def w224 : Nat := 1085102592318504960
def w225 : Nat := 1011636502646099466
def w226 : Nat := 15948653659115814912
def w227 : Nat := 18446727516610621680
def w228 : Nat := 217017211338817536
def w229 : Nat := 3458817294656929536
def w230 : Nat := 14974187289516638208
def w231 : Nat := 18373277983784500986
def w232 : Nat := 17577605424812667648
def w233 : Nat := 864691128656461824
def w234 : Nat := 795460421947099914
def w235 : Nat := 13522620834281816064
def w236 : Nat := 17578393774599438336
def w237 : Nat := 3458817294420996336
def w238 : Nat := 4543850550098067456
def w239 : Nat := 216172782164115456
def w240 : Nat := 14915938461998386944
def w241 : Nat := 12731852758595969184
def w242 : Nat := 13889366167627297008
def w243 : Nat := 6869396808222965760
def w244 : Nat := 17510275730758500096
def w245 : Nat := 12442507520535997098
def w246 : Nat := 18158794077250846464
def w247 : Nat := 1084254856221035532
def w248 : Nat := 18445896337359437052
def w249 : Nat := 13245881256972
def w250 : Nat := 12610271374108307200
def w251 : Nat := 9838263507123752140
def w252 : Nat := 15982393049595305420
def w253 : Nat := 14468034567615334600
def w254 : Nat := 2497847057451721386
def w255 : Nat := 12295014589755599520
def w256 : Nat := 65866149587976426
def w257 : Nat := 18391855615719571260
def w258 : Nat := 191968863329059498
def w259 : Nat := 922126094231669964
def w260 : Nat := 16204198715729174752
def w261 : Nat := 17348130476094714048
def w262 : Nat := 18374403900871474942
def w263 : Nat := 18446674533894045888
def w264 : Nat := 18446463479201071308
def w265 : Nat := 6872222596056680970
def w266 : Nat := 9151454081649226496
def w267 : Nat := 9178194612458631936
def w268 : Nat := 18446744070270235392
def w269 : Nat := 5476460711041321984
def w270 : Nat := 5476460711360093952
def w271 : Nat := 17077628894667907232
def w272 : Nat := 5787401474167339770
def w273 : Nat := 868077658881067530
def w274 : Nat := 1011636502662876938
def w275 : Nat := 18446500716567527594
def w276 : Nat := 3674974683624614570
def w277 : Nat := 11718553880267631274
def w278 : Nat := 18230289820863627264
def w279 : Nat := 14757395258954271744
def w280 : Nat := 15875188690177228800
def w281 : Nat := 15996504402874925056
def w282 : Nat := 18389322302270537472
def w283 : Nat := 18157383382340401914
def w284 : Nat := 3435973836
def w285 : Nat := 3684544975424594466
def w286 : Nat := 17866052336102733808
def w287 : Nat := 16204198715964976878
def w288 : Nat := 18370463191067066096
def w289 : Nat := 1229764177543757824
def w290 : Nat := 792645629229665024
def w291 : Nat := 5476460714044489472
def w292 : Nat := 11601168182206791680
def w293 : Nat := 17050888365452361632
def w294 : Nat := 4254277713131092746
def w295 : Nat := 5787125525465989120
def w296 : Nat := 13522676909374845696
def w297 : Nat := 18226332609794863344
def w298 : Nat := 4919056694427058176
def w299 : Nat := 18446686903399874304
def w300 : Nat := 18158513701836095232
def w301 : Nat := 17578393774852079616
def w302 : Nat := 6076574518331068496
def w303 : Nat := 12150897202622933152
def w304 : Nat := 144680345810897418
def w305 : Nat := 795740797479619082
def w306 : Nat := 3472275316744912896
def w307 : Nat := 13889366164393488624
def w308 : Nat := 2531904947884108458
def w309 : Nat := 12610265876550167040
def w310 : Nat := 17221746281935448746
def w311 : Nat := 18230554734446506224
def w312 : Nat := 13889101254852870144
def w313 : Nat := 4543906625191097088
def w314 : Nat := 18230567992808239344
def w315 : Nat := 10127619782693857962
def w316 : Nat := 18158777584626761472
def w317 : Nat := 14974203843129114624
def w318 : Nat := 18389322083230547712
def w319 : Nat := 10126498280243760264
def w320 : Nat := 2531624570060940066
def w321 : Nat := 5495601301519879236
def w322 : Nat := 13889101254246531072
def w323 : Nat := 3473119738441433088
def w324 : Nat := 14738179901698377864
def w325 : Nat := 18374702972597702400
def w326 : Nat := 3689345503271596080
def w327 : Nat := 14699976786117185280
def w328 : Nat := 10342674360942759816
def w329 : Nat := 262709978263278
def w330 : Nat := 15924971278159633664
def w331 : Nat := 5711777382218878788
def w332 : Nat := 18393901841219077188
def w333 : Nat := 15875430926332779600
def w334 : Nat := 15914683491453522000
def w335 : Nat := 8319081243147980880
def w336 : Nat := 18397292786619535440
def w337 : Nat := 17207390840222969548
def w338 : Nat := 4919131755279862988
def w339 : Nat := 18082228416801733360
def w340 : Nat := 12541590431802895884
def w341 : Nat := 12153149038211693820
def w342 : Nat := 15982242639840564480
def w343 : Nat := 8589302374813881600
def w344 : Nat := 1229764174680489984
def w345 : Nat := 4539697694678990592
def w346 : Nat := 18428941610357145792
def w347 : Nat := 18158513701785698304
def w348 : Nat := 216453157629263616
def w349 : Nat := 17509995355293351936
def w350 : Nat := 864971504121609984
def w351 : Nat := 18388250265551646768
def w352 : Nat := 13527593557153524394
def w353 : Nat := 18226291996584102912
def w354 : Nat := 18229670572478745804
def w355 : Nat := 18158777584576425984
def w356 : Nat := 216189274838535936
def w357 : Nat := 18216198479838769152
def w358 : Nat := 17510259238084079616
def w359 : Nat := 864707621330882304
def w360 : Nat := 17524614461899665408
def w361 : Nat := 868082077290777804
def w362 : Nat := 11574427654260697770
def w363 : Nat := 14974415777431342284
def w364 : Nat := 3688501078391795760
def w365 : Nat := 16782920098433788136
def w366 : Nat := 17068903038525172960
def w367 : Nat := 931696389470948590
def w368 : Nat := 9866974391696263406
def w369 : Nat := 14754017507706719424
def w370 : Nat := 2449995581255328256
def w371 : Nat := 2488276762212442760
def w372 : Nat := 25333134456914010
def w373 : Nat := 9404222468949967490
def w374 : Nat := 18410996206198128512
def w375 : Nat := 3074316605982386858
def w376 : Nat := 18377218693588909832
def w377 : Nat := 9991951188350372522
def w378 : Nat := 17316604797659443280
def w379 : Nat := 1148435428713435120
def w380 : Nat := 790956753599204090
def w381 : Nat := 12442509728149187756
def w382 : Nat := 18388477864458649392
def w383 : Nat := 1084258154755919628
def w384 : Nat := 3688504376926679856
def w385 : Nat := 12307399677712313036
def w386 : Nat := 12297266423929547432
def w387 : Nat := 71495735022846206
def w388 : Nat := 18376092776501935876
def w389 : Nat := 12288822045777242762
def w390 : Nat := 9856278179370010824
def w391 : Nat := 57984729979158734
def w392 : Nat := 18414373957459050380
def w393 : Nat := 633891319966337228
def w394 : Nat := 3732415143318664140
def w395 : Nat := 12286007253059807872
def w396 : Nat := 18422255377067868072
def w397 : Nat := 11596945995831746800
def w398 : Nat := 9259542123273814144
def w399 : Nat := 38281180957114504
def w400 : Nat := 2814792717434890
def w401 : Nat := 12316969972951591662
def w402 : Nat := 12252792698994076170
def w403 : Nat := 3038287259199220266
def w404 : Nat := 70932776479359228
def w405 : Nat := 14719114078010526788
def w406 : Nat := 18420003542893920160
def w407 : Nat := 18446686903399861248
def w408 : Nat := 225176545447116
def w409 : Nat := 280375465148160
def w410 : Nat := 14757320200978148010
def w411 : Nat := 18389322297992282112
def w412 : Nat := 17793993642536400624
def w413 : Nat := 18374966855187038976
def w414 : Nat := 18446744072428237728
def w415 : Nat := 6365935209784433242
def w416 : Nat := 6655194350946811904
def w417 : Nat := 17723336826295808240
def w418 : Nat := 18446744069418516540
def w419 : Nat := 18374966858408313600
def w420 : Nat := 18229630835441313960
def w421 : Nat := 3689573994672749820
def w422 : Nat := 12442505312973335210
def w423 : Nat := 11790612573833964458
def w424 : Nat := 1012758004523534858
def w425 : Nat := 18302815806888651264
def w426 : Nat := 14757320200119158920
def w427 : Nat := 216174985431984810
def w428 : Nat := 18446465910152626176
def w429 : Nat := 18446641419696186018
def w430 : Nat := 17578572591318409890
def w431 : Nat := 18172077483437915952
def w432 : Nat := 6221254864141965914
def w433 : Nat := 14055717878902026480
def w434 : Nat := 11791455899454778026
def w435 : Nat := 12439129820814682794
def w436 : Nat := 6438275382605666906
def w437 : Nat := 12369976380566993914
def w438 : Nat := 11790602635279639200
def w439 : Nat := 4327942681516830960
def w440 : Nat := 12369886976595176106
def w441 : Nat := 12442507520586525354
def w442 : Nat := 11790611474322336426
def w443 : Nat := 17577816462325773040
def w444 : Nat := 15914595187515392000
def w445 : Nat := 15852913684692139776
def w446 : Nat := 18446744069427953868
def w447 : Nat := 18374966855992357632
def w448 : Nat := 4338036043643342028
def w449 : Nat := 6655194350896283648
def w450 : Nat := 17577821959883913200
def w451 : Nat := 3689358749152853052
def w452 : Nat := 17795682518166861558
def w453 : Nat := 434041037028460038
def w454 : Nat := 7349986743765984768
def w455 : Nat := 18403677745132797798
def w456 : Nat := 1717986918
def w457 : Nat := 11024980115648977152
def w458 : Nat := 17867178253189707764
def w459 : Nat := 12948890935000825856
def w460 : Nat := 9259542124553882828
def w461 : Nat := 11529390972207169280
def w462 : Nat := 16126510432973225984
def w463 : Nat := 2305878194441433856
def w464 : Nat := 9280934545765433344
def w465 : Nat := 18446744071575470284
def w466 : Nat := 17077628895408999628
def w467 : Nat := 5476460713202207948
def w468 : Nat := 16126510434567085824
def w469 : Nat := 5503201240575639552
def w470 : Nat := 1369115177760330496
def w471 : Nat := 6651918149842132048
def w472 : Nat := 14468034568457485050
def w473 : Nat := 18373277983801278458
def w474 : Nat := 3602934681688537850
def w475 : Nat := 14846905668204166922
def w476 : Nat := 242841156377820
def w477 : Nat := 18414247513621826700
def w478 : Nat := 17279378288871780096
def w479 : Nat := 13777548102799175424
def w480 : Nat := 2531867418459832320
def w481 : Nat := 10127469664996884480
def w482 : Nat := 15875276994704855120
def w483 : Nat := 8319081245505966160
def w484 : Nat := 8309141314433187840
def w485 : Nat := 11790603734791267232
def w486 : Nat := 8309229618960814160
def w487 : Nat := 15914683492043018320
def w488 : Nat := 15875430926919991120
def w489 : Nat := 8309422033495719760
def w490 : Nat := 15875469409239760720
def w491 : Nat := 12649639989245414540
def w492 : Nat := 5787368362327465180
def w493 : Nat := 17197782431729123072
def w494 : Nat := 1224979100076408832
def w495 : Nat := 4323521613979991040
def w496 : Nat := 1010580540
def w497 : Nat := 14051445245434970880
def w498 : Nat := 4340344141888880640
def w499 : Nat := 14106118461138862080
def w500 : Nat := 14916994002573066240
def w501 : Nat := 3472275316947025920
def w502 : Nat := 14916766394254295040
def w503 : Nat := 3472553476209048828
def w504 : Nat := 12152963597322551296
def w505 : Nat := 18374311181134310058
def w506 : Nat := 144302835230616234
def w507 : Nat := 6076481798661275648
def w508 : Nat := 18375534216021540864
def w509 : Nat := 13889101254903398400
def w510 : Nat := 4543006125167738880
def w511 : Nat := 4543019370846882828
def w512 : Nat := 18446518897164091392
def w513 : Nat := 18446475848706886668
def w514 : Nat := 18443353124014915584
def w515 : Nat := 3458764518098731008
def w516 : Nat := 14916203436532826112
def w517 : Nat := 14915921970145984512
def w518 : Nat := 18446690201112727296
def w519 : Nat := 17216698428347252736
def w520 : Nat := 17506321826949298938
def w521 : Nat := 18299532665150570496
def w522 : Nat := 12150899444595862186
def w523 : Nat := 12153151244275329706
def w524 : Nat := 14916149565009694464
def w525 : Nat := 14974187286282829824
def w526 : Nat := 12731852759673905312
def w527 : Nat := 14916202341567889152
def w528 : Nat := 10088212701240133632
def w529 : Nat := 17940362863876700922
def w530 : Nat := 12587467133575735978
def w531 : Nat := 6701458501702541056
def w532 : Nat := 5859553999867367504
def w533 : Nat := 216440994281878512
def w534 : Nat := 11719116830187498154
def w535 : Nat := 16927600444379429626
def w536 : Nat := 17221671147209228288
def w537 : Nat := 17149894302281804288
def w538 : Nat := 3472540226285531376
def w539 : Nat := 14915938462803693312
def w540 : Nat := 17578450068735787008
def w541 : Nat := 17197558131356991488
def w542 : Nat := 17508573660954947834
def w543 : Nat := 6075448601328244048
def w544 : Nat := 18226067696262316032
def w545 : Nat := 216172782366425088
def w546 : Nat := 13450768480613366522
def w547 : Nat := 14920144094780915712
def w548 : Nat := 13522808482549443242
def w549 : Nat := 17582036387903828208
def w550 : Nat := 18226291996634447616
def w551 : Nat := 14920368395153047296
def w552 : Nat := 2522053175310033408
def w553 : Nat := 15914876661902671872
def w554 : Nat := 17072280789819780846
def w555 : Nat := 8286754158174828288
def w556 : Nat := 15852913684104928512
def w557 : Nat := 17279448434277674700
def w558 : Nat := 4629775479221308620
def w559 : Nat := 3689330049743462946
def w560 : Nat := 1085099281100835852
def w561 : Nat := 18374953665074098944
def w562 : Nat := 17149969069072514816
def w563 : Nat := 16208139425533583598
def w564 : Nat := 18298404497500732912
def w565 : Nat := 17649876255403734256
def w566 : Nat := 18154287110368066544
def w567 : Nat := 4919056697290326016
def w568 : Nat := 17005851681654631424
def w569 : Nat := 12898506148373639936
def w570 : Nat := 16126510436727971788
def w571 : Nat := 3617008645272435450
def w572 : Nat := 14482108531202509050
def w573 : Nat := 14846905667382070794
def w574 : Nat := 8318992938620354560
def w575 : Nat := 1012199461189586444
def w576 : Nat := 17651002172625452284
def w577 : Nat := 15987178196928613580
def w578 : Nat := 940140767623253260
def w579 : Nat := 15982149181352181760
def w580 : Nat := 17940362863910386940
def w581 : Nat := 8589208916325498880
def w582 : Nat := 17197782431443897344
def w583 : Nat := 4923841768745926656
def w584 : Nat := 13889101255105511424
def w585 : Nat := 6269106340270987008
def w586 : Nat := 12322036599842974464
def w587 : Nat := 12369888076039367594
def w588 : Nat := 12538212680541974016
def w589 : Nat := 6701458501668986112
def w590 : Nat := 17216961134316923562
def w591 : Nat := 17197558131071778816
def w592 : Nat := 17508573660988502778
def w593 : Nat := 13455272148960213754
def w594 : Nat := 14920371753833201664
def w595 : Nat := 14920144093975609344
def w596 : Nat := 17582036387954159856
def w597 : Nat := 14920368394347727872
def w598 : Nat := 16932104112457837306
def w599 : Nat := 17221671151218961066
def w600 : Nat := 3459029428208726256
def w601 : Nat := 9847833798924828672
def w602 : Nat := 4923916899462414336
def w603 : Nat := 13902824186717405184
def w604 : Nat := 864704322846330624
def w605 : Nat := 14771525302798516224
def w606 : Nat := 17149894301996591616
def w607 : Nat := 14771526398015176704
def w608 : Nat := 13892478953765732352
def w609 : Nat := 13474957005206628864
def w610 : Nat := 4539644918120845056
def w611 : Nat := 18215934597048041472
def w612 : Nat := 17524350579108937728
def w613 : Nat := 17072843748329581806
def w614 : Nat := 12658117352746560170
def w615 : Nat := 18230514997409074380
def w616 : Nat := 3472275313561632768
def w617 : Nat := 18378925161421209600
def w618 : Nat := 1224997790627664128
def w619 : Nat := 1229764173535182848
def w620 : Nat := 289360691352306692
def w621 : Nat := 4899991162510656512
def w622 : Nat := 4919056694140731392
def w623 : Nat := 3617008641903833650
def w624 : Nat := 18014673391583296000
def w625 : Nat := 360293467831665920
def w626 : Nat := 14902075604643794638
def w627 : Nat := 14178673876263027908
def w628 : Nat := 17654379923751630080
def w629 : Nat := 6124895494649937920
def w630 : Nat := 12297641736783462400
def w631 : Nat := 17216923606038006988
def w632 : Nat := 4919281870686178508
def w633 : Nat := 6125175870115086080
def w634 : Nat := 18062524867779689130
def w635 : Nat := 1085086039514480640
def w636 : Nat := 1081144286285725440
def w637 : Nat := 14974412466062085324
def w638 : Nat := 13889326430589865164
def w639 : Nat := 17294102948594384640

def s0_T : Nat := 162132060524249664
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1,0,2],[0,2],[],[1],[0,1,0,2,1,0],[1,0,2,1],[0,2,1],[0,1,2,1,0]],[6,9],[0,1,2,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [64,512]
def s0_QM : List Nat := [1,2,4,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 16383 2 14 16384 16385 268435455 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[184,11,142,162,52,110,133,38,187,65,70,2,372,203,217,126],[39,247,0,111,60,106,62,163,135,66,166,44,198,199,384,221],[50,131,234,248,249,158,435,614,260,172,156,19,15,17,26,78],[104,82,53,57,54,109,64,114,165,71,72,73,186,464,468,660],[277,205,390,394,213,216,200,206,194,225,227,232,235,693,316,655],[215,521,706,341,252,122,253,719,103,169,77,175,83,270,732,229],[275,168,1,420,421,130,14,132,138,20,120,32,157,31,462,170],[55,56,58,34,61,80,100,76,33,42,67,68,196,197,74,185],[556,189,650,191,101,102,564,565,654,478,387,192,204,207,208,117],[210,487,288,212,289,389,398,675,195,484,653,587,588,301,222,315],[224,226,41,596,689,690,415,233,694,604,580,492,697,238,236,239],[502,240,228,140,287,610,335,152,246,621,230,254,255,402,188,164],[345,303,258,534,528,245,443,261,722,263,173,174,339,268,729,267],[362,271,311,312,178,89,403,608,734,533,391,259,231,624,457,733],[367,63,307,308,309,123,364,125,434,256,437,431,21,84,85,326],[439,440,441,143,144,145,266,147,148,209,151,86,333,35,99,160],[340,161,136,155,105,91,45,463,456,193,276]]
def s0_d_2 : List (List Nat) := [[w2,w166,w113],[w2,w93,w113],[w2,w365,w5],[w61,w2,w103],[w61,w2,w28],[w2,w366,w5],[w68,w253,w5],[w61,w254,w0],[w367,w2,w0],[w68,w3,w113],[w368,w2,w0],[w68,w369,w5],[w62,w86,w0],[w61,w94,w0],[w62,w255,w0],[w25,w167,w0],[w168,w370,w0],[w25,w2,w197],[w25,w371,w0],[w372,w20,w3],[w256,w2,w6],[w373,w49,w5],[w2,w6,w257],[w258,w49,w5],[w62,w2,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 25 = s0_d_2.length := rfl
def s0_d_3_0 : List (List Nat) := [[w2,w3,w0,w5],[w25,w254,w0,w5],[w25,w2,w28,w5],[w25,w7,w2,w0],[w68,w3,w0,w5],[w2,w3,w0,w374],[w375,w3,w0,w5],[w2,w3,w103,w134],[w68,w0,w166,w5],[w56,w3,w114,w0],[w44,w3,w114,w0],[w86,w3,w0,w5],[w2,w93,w16,w5],[w2,w93,w5,w74],[w25,w2,w103,w5],[w86,w3,w0,w134],[w62,w2,w0,w5],[w2,w3,w0,w376],[w377,w3,w0,w5],[w2,w3,w0,w134],[w68,w259,w0,w5],[w68,w3,w16,w5],[w25,w198,w2,w0],[w68,w3,w378,w5],[w68,w49,w3,w5],[w44,w259,w2,w0],[w68,w3,w5,w74],[w379,w2,w3,w0],[w32,w2,w260,w5],[w61,w32,w2,w0],[w380,w2,w3,w5],[w61,w2,w10,w0],[w32,w2,w261,w5],[w25,w32,w56,w0],[w2,w381,w3,w5],[w32,w199,w0,w5],[w32,w2,w0,w382],[w25,w86,w3,w0],[w25,w383,w2,w3],[w2,w3,w0,w113],[w25,w255,w3,w0],[w25,w2,w6,w74],[w25,w384,w2,w0],[w86,w3,w0,w104],[w61,w2,w0,w6],[w62,w2,w0,w135],[w2,w385,w3,w0],[w62,w2,w0,w74],[w44,w136,w3,w5],[w44,w3,w105,w0],[w61,w2,w3,w0],[w86,w3,w261,w5],[w61,w2,w3,w260],[w386,w3,w0,w5],[w387,w2,w3,w0],[w61,w136,w2,w3],[w61,w2,w200,w0],[w2,w3,w0,w388],[w389,w3,w0,w5],[w390,w2,w0,w5],[w391,w2,w3,w0],[w25,w2,w0,w17],[w168,w77,w0,w5],[w168,w56,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_0 : LevelN true s0_T 3 s0_d_3_0 := levelStep_fast (nl := 25) (nx := s0_x_2) (decHints s0_P 37 [15438150362952121723,11208132634053932022,12516623467230891389,9787443315165850687,16212324769229]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3_1 : List (List Nat) := [[w201,w2,w6,w5],[w201,w13,w2,w3],[w2,w3,w0,w392],[w393,w2,w0,w5],[w25,w115,w2,w0],[w44,w25,w77,w0],[w25,w2,w200,w0],[w25,w2,w3,w133],[w25,w94,w0,w5],[w25,w2,w0,w36],[w25,w394,w2,w0],[w62,w56,w2,w0],[w56,w3,w0,w104],[w2,w137,w6,w5],[w395,w3,w0,w5],[w256,w2,w3,w0],[w50,w2,w3,w5],[w50,w2,w49,w5],[w50,w2,w6,w5],[w138,w2,w49,w5],[w2,w3,w0,w396],[w258,w3,w0,w5],[w2,w3,w133,w104],[w2,w200,w133,w5],[w62,w2,w169,w5],[w44,w3,w169,w5],[w62,w397,w2,w5],[w44,w62,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_1 : LevelN true s0_T 3 s0_d_3_1 := levelStep_fast (nl := 25) (nx := s0_x_2) (decHints s0_P 21 [13857562832406576123,14194542219388365376,58247091060977]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3 : List (List Nat) := (s0_d_3_0 ++ s0_d_3_1)
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := (LevelN_append s0_l_3_0 s0_l_3_1)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 92 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := [[w25,w2,w10,w0,w5],[w25,w2,w3,w0,w5],[w398,w2,w3,w0,w5],[w32,w2,w3,w0,w134],[w2,w3,w93,w0,w5],[w2,w3,w0,w134],[w399,w2,w3,w0,w5],[w68,w3,w139,w0,w5],[w68,w2,w3,w0,w5],[w68,w3,w0,w5],[w32,w2,w33,w0,w5],[w32,w2,w0,w5,w135],[w25,w32,w2,w0,w5],[w32,w56,w3,w0,w5],[w44,w2,w10,w3,w0],[w25,w2,w3,w0,w135],[w25,w2,w3,w0,w74],[w2,w3,w0,w104,w135],[w44,w3,w33,w0,w5],[w86,w3,w0,w5,w135],[w86,w2,w3,w0,w5],[w86,w3,w0,w5],[w2,w3,w0,w262,w5],[w61,w2,w3,w33,w0],[w61,w2,w3,w0,w5],[w61,w2,w3,w0],[w400,w2,w3,w0,w5],[w2,w401,w3,w0,w5],[w168,w2,w3,w0,w5],[w402,w2,w3,w0,w5],[w32,w2,w3,w0,w5],[w201,w2,w3,w0,w5],[w2,w106,w3,w0,w5],[w115,w2,w3,w0,w5],[w2,w3,w33,w0,w5],[w25,w13,w2,w3,w0],[w25,w56,w2,w3,w0],[w44,w25,w2,w3,w0],[w25,w2,w0,w6,w5],[w44,w20,w3,w0,w5],[w25,w7,w2,w3,w0],[w25,w7,w2,w0],[w44,w56,w3,w0,w5],[w44,w2,w3,w0,w5],[w2,w3,w137,w0,w5],[w403,w2,w3,w0,w5],[w56,w2,w3,w0,w104],[w56,w3,w0,w104],[w138,w2,w3,w0,w5],[w404,w2,w3,w0,w5],[w44,w2,w3,w0,w104],[w56,w2,w3,w0,w5],[w44,w2,w3,w133,w5],[w2,w95,w3,w0,w5],[w2,w3,w0,w113],[w44,w2,w405,w0,w5],[w62,w2,w3,w0,w5],[w62,w2,w0,w5],[w2,w3,w0,w6,w5],[w44,w78,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 92) (nx := s0_x_3) (decHints s0_P 234 [17442253308123104496,17416281247620484964,12377282363197640596,17491505608291864364,6986144115565027316,17608852383140476687,6881772219726630741,14266101411084210424,15416872722511231503,1652943432164179551,5112552617945791759,18379039405133329775,142830576132369286,3120122565156600943,5545886206851677967,17473711408917115007,9174384071507703617,9185082167005243381,9201125388301735928,2264140689774004219,14420398580179204279,2243234556830991801,17869860888230623172,12822186882779822443,5256703300181593996,2272338207321722845,10345324254439895542,1106720820511575242,18270853617293706948,10375433705620499688,15104812525951060479,11519163257603094704,17564935103950365429,17987319230075739938,3672047915909226409,11476014760469839263,7129953690398427903,25602331373711340]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 60 = s0_d_4.length := by decide +kernel
def s0_d_5 : List (List Nat) := [[w32,w2,w3,w0,w5],[w2,w3,w33,w0,w5],[w25,w2,w3,w0,w5],[w56,w2,w3,w0,w5],[w2,w3,w0,w6,w5],[w44,w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_5 : LevelN true s0_T 5 s0_d_5 := levelStep_fast (nl := 60) (nx := s0_x_4) (decHints s0_P 171 [12655670410343821179,13518390664072444166,14467449575469415087,17797642449195803385,11744314072180461530,12676209893409800666,861545227434840831,17379146595075937055,13793388485714100011,13528720894793086679,8142279341930171380,1142538751059427263,14964357651051299576,17784535660038451955,17455773741861097340,17527936060150778780,16139771860951561932,12817020185337524945,12402335967228329921,5827418427775385375,1008279511602372088,3593692947473089974,15050914634629511885,9358447017541447930,8133221602685935412,16126578758114146769,10439288401983241681,4580756722546577906,2070826784733466100,16085465836768170207,4310210098024546257]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
def s0_x_5 := toC16 s0_d_5
theorem s0_n_5 : 6 = s0_d_5.length := rfl
def s0_d_6 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_6 : LevelN true s0_T 6 s0_d_6 := levelStep_fast (nl := 6) (nx := s0_x_5) (decHints s0_P 24 [16072234158394179807,16077073864981533200,17942587146153155072,17591305679433433357,18307377693453144589,8269603]) s0_cfg s0_l_5 s0_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 7 := lowSearch s0_B s0_l_6 (by decide +kernel)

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
def s1_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 255020220199601034
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,128,256,512]
def s3_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_3 : List (List Nat) := [[w44,w3,w0,w5],[w2,w3,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 4 [12816]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 48078937664442250
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,5,[0,4,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,5,[0,4,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,7,8,14,21],[0,5,6,12,20,24,29,30])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,128,256,16384,2097152]
def s4_QM : List Nat := [1,32,64,4096,1048576,16777216,536870912,1073741824]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 255 5 8 256 4311810305 1099511627775 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w2,w3,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [2272]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 166072770328658510
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[0,2],[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,64,512]
def s5_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,1,3]]
def s5_d_3 : List (List Nat) := [[w25,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 4 [12816]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 11961767389986602
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,5,[0,3,2,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,3,5,8,11,12,13,14,19,21],[0,4,7,15,18,23,24,27,28])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,256,2048,4096,8192,16384,524288,2097152]
def s6_QM : List Nat := [1,16,128,32768,262144,8388608,16777216,134217728,268435456]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w2,w3,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [2272]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 10272304543006887566
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,128]
def s7_QM : List Nat := [1,16,32,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 9263482833078222990
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[1,2,3,7,15],[0,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,128,32768]
def s8_QM : List Nat := [1,16,32,64,256,512,1024,2048,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,4,2,3,6,9,8,10,5]]
def s8_d_2 : List (List Nat) := [[w94,w3,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w2,w3,w0,w406],[w39,w2,w3,w74],[w94,w3,w0,w5],[w20,w2,w3,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 2 [36]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 4 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w32,w2,w3,w0,w5],[w39,w2,w3,w0,w5],[w20,w2,w3,w0,w5],[w2,w3,w0,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 4) (nx := s8_x_3) (decHints s8_P 13 [9299231449153]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 4 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (decHints s8_P 20 [244164012115366676,1342]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 11905546268068872
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,10,11,14,17,19,21],[1,2,6,7,8,12,15,16,23,25,26,30])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,1024,2048,16384,131072,524288,2097152]
def s9_QM : List Nat := [2,4,64,128,256,4096,32768,65536,8388608,33554432,67108864,1073741824]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 4095 7 12 4096 (ofL [281543712968705,4097]) (ofL [1152921504606846975,16777215]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_7 : List (List Nat) := [[w2,w3,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [110560]) s9_cfg (LevelN_nil true s9_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 994551217227914
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,7,11,16],[0,5,6,9,10,18,20,23,24,27])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,128,2048,65536]
def s10_QM : List Nat := [1,32,64,512,1024,262144,1048576,8388608,16777216,134217728]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 4 10 1024 1074791425 1099511627775 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w2,w3,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2272]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 9290504843165597934
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,32768]
def s11_QM : List Nat := [1,16,256,512,1024,2048,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [992]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 16909608121728171774
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,22,30),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,2,4,10,19,29,30],[0,18,20,22,26,28])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,16,1024,524288,536870912,1073741824]
def s12_QM : List Nat := [1,262144,1048576,4194304,67108864,268435456]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 7 6 64 69810262081 4398046511103 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w2,w3,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [3040]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 623933996633991338
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,6,[3,4,2,1],true) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,6,[3,4,2,1],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,11,13,15,19,21,23,27],[0,9,10,17,20,29,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,2048,8192,32768,524288,2097152,8388608,134217728]
def s13_QM : List Nat := [1,512,1024,131072,1048576,536870912,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 8 7 128 567382630219905 72057594037927935 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_6 : List (List Nat) := [[w2,w3,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [135136]) s13_cfg (LevelN_nil true s13_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 623758066183571624
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [8,32,128,2048]
def s14_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 615313688031266954
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s15_B s7_B s7_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,3,7,11],[0,2,4,5,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,128,2048]
def s15_QM : List Nat := [1,4,16,32,64,256,512,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [992]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 3381691970726276846
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s16_QM : List Nat := [1,16,256,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 623934348821309692
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,5,[2,0,3,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3472328296227680304,4,[3,4,0],true) := mkSlice (w := 4) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (14757395258967641292,5,[3,4,2,0],true) := mkSlice (w := 2) s17_B s11_B s11_L (by decide +kernel)
def s17_Z : List SliceD := [(18374966859414961920,4,[0,1,2,4],false),(3689348814741910323,5,[2,0,3,4],false),(3472328296227680304,4,[3,4,0],true),(12249977906276641280,3,[1,2,4],false),(12297829382473034410,4,[1,2,3,4],false),(12297641735351828480,3,[1,2,3],false),(18446462603027742720,4,[0,1,2,3],false),(14757395258967641292,5,[3,4,2,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,4,11,13,15,19,23,27],[0,10,12,18,20,25,26,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,16,2048,8192,32768,524288,8388608,134217728]
def s17_QM : List Nat := [1,1024,4096,262144,1048576,33554432,67108864,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,2,0,4,6,3,5,7,8]]
def s17_d_5 : List (List Nat) := [[w2,w3,w0,w14,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [2]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 1 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w2,w3,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 1) (nx := s17_x_5) (decHints s17_P 23 [14696288056381920,2484737248775]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 16933230029544811262
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,2,3,4,5,6,7,9,11,13,14,15],[0,8,10,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,2048,8192,16384,32768]
def s18_QM : List Nat := [1,256,1024,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 12 4 16 18764998447377 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [992]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 9851774511022115000
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,16,32,128,2048,32768]
def s19_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12320910682756000508
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s20_QM : List Nat := [1,2,256,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w2,w3,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 16909539943417299196
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (14757395258967641292,5,[3,4,2,0],true) := mkSlice (w := 2) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (17361641481138401520,5,[3,4,1,0],true) := mkSlice (w := 4) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (12297829382473034410,5,[4,1,2,3],false) := mkSlice (w := 1) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,4,2,3],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (868082074056920076,3,[3,4,0],true) := mkSlice (w := 2) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(93823560602965,4,[1,2,3],false),(14757395258967641292,5,[3,4,2,0],true),(17361641481138401520,5,[3,4,1,0],true),(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,5,[4,1,2,3],false),(14355442858917939,3,[0,2,4],false),(3689348814741910323,4,[0,4,2,3],false),(71777214294589695,4,[0,1,2,4],false),(1085102592571150095,4,[0,4,1,3],false),(868082074056920076,3,[3,4,0],true),(187647121205930,4,[1,2,3],false),(4222189076152335,3,[0,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_11
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,1,3)]),(2,[(2,1,3)]),(3,[]),(4,[]),(3,[(0,0,2),(1,4,3)]),(3,[(0,0,2),(1,2,3)]),(3,[(2,1,2),(3,4,0)]),(5,[]),(1,[]),(3,[(2,0,2),(1,2,3)]),(3,[(0,0,1)]),(2,[]),(6,[]),(7,[]),(8,[]),(3,[(0,0,2)]),(9,[]),(3,[(2,0,2)]),(10,[]),(3,[(1,2,3)]),(11,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[1]],[2,3,4,5,6,14,15,17,23,27,29,30],[0,1,11,12,13,16,20,22,26,28])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,32,64,16384,32768,131072,8388608,134217728,536870912,1073741824]
def s21_QM : List Nat := [1,2,2048,4096,8192,65536,1048576,4194304,67108864,268435456]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 22 22 1023 12 10 1024 (ofL [1127000493261825,1127000493261825]) (ofL [1152921504606846975,1152921504606846975]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,9,3,4,13,12,14,15,22,1,24,8,2,27,23,25],[17,19,29,32,33,26,30,5,6,7,10,11,16,37,18,20],[36,39,21,31,28]]
def s21_d_3 : List (List Nat) := [[w26,w170,w0,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w11,w3,w0,w5,w263],[w11,w170,w0,w5,w4],[w11,w3,w0,w5,w264],[w2,w170,w0,w4,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 1) (nx := s21_x_3) (decHints s21_P 1 [8]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 4 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w11,w49,w3,w0,w5,w4],[w11,w10,w3,w0,w5,w4],[w25,w11,w3,w0,w5,w4],[w2,w3,w0,w5,w4,w263],[w2,w3,w0,w5,w4,w407],[w2,w10,w3,w0,w4,w140],[w2,w170,w0,w5,w4],[w2,w3,w0,w5,w4,w264],[w25,w2,w3,w0,w4,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 4) (nx := s21_x_4) (decHints s21_P 25 [3660074650235418888,1707754911698775003,507]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 9 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w11,w3,w0,w5,w4],[w2,w49,w3,w0,w5,w4],[w2,w10,w3,w0,w5,w4],[w25,w2,w3,w0,w5,w4],[w408,w2,w3,w0,w5,w4],[w2,w3,w0,w5,w4,w140],[w409,w2,w3,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 9) (nx := s21_x_5) (decHints s21_P 206 [11138449831584999907,3629340246769447392,12710296422438145074,8463742822494834756,1258004116787704370,6585407526329666224,8382698920680302123,1446961426524541228,3690332708134411025,1253138997316747808,13970184804857282561,13486933652107436036,432441597219312660,4689410509142435358,8962363567252731223,96]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 7 = s21_d_6.length := rfl
def s21_d_7 : List (List Nat) := [[w2,w3,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 7) (nx := s21_x_6) (decHints s21_P 27 [1158746310551768802,12707386859019878827,2498]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 1178826034466719754
def s22_R : List Nat := [0,1,2,3,4,5]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,1,5),(3,1,9),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (18374966855136706560,7,[0,2,4,1],false) := mkSlice (w := 40) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (71777214294589695,6,[4,1,5,0,2],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (4294967295,6,[4,1,3,0,2],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (14757395258967641292,6,[4,3,5,0,2],false) := mkSlice (w := 2) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (6148820867675914240,6,[3,5,1,2],true) := mkSlice (w := 16) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (18374966859414961920,8,[1,4,5,2,0],false) := mkSlice (w := 8) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (3689348814741910323,6,[4,2,3,5,0],false) := mkSlice (w := 0) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (12297829382473034410,6,[2,3,5,4,1],true) := mkSlice (w := 1) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (361695345157406720,4,[3,5,1],true) := mkSlice (w := 16) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (6148914691236517205,7,[4,2,1,3,5],false) := mkSlice (w := 0) s22_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (1085102592571150095,7,[1,0,4,3,5],false) := mkSlice (w := 0) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (18446744069414584320,8,[1,4,3,2,0],false) := mkSlice (w := 32) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (18446462603027742720,8,[0,3,5,1,2],true) := mkSlice (w := 16) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (723390690314813440,4,[3,5,1],true) := mkSlice (w := 17) s22_B s7_B s7_L (by decide +kernel)
def s22_Z : List SliceD := [(18374966855136706560,7,[0,2,4,1],false),(71777214294589695,6,[4,1,5,0,2],false),(4294967295,6,[4,1,3,0,2],false),(14757395258967641292,6,[4,3,5,0,2],false),(6148820867675914240,6,[3,5,1,2],true),(18374966859414961920,8,[1,4,5,2,0],false),(3689348814741910323,6,[4,2,3,5,0],false),(12297829382473034410,6,[2,3,5,4,1],true),(361695345157406720,4,[3,5,1],true),(6148914691236517205,7,[4,2,1,3,5],false),(1085102592571150095,7,[1,0,4,3,5],false),(18446744069414584320,8,[1,4,3,2,0],false),(18446462603027742720,8,[0,3,5,1,2],true),(723390690314813440,4,[3,5,1],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3),(0,4,1)]),(1,[(2,0,3),(3,1,2)]),(2,[(2,0,3),(3,1,2)]),(3,[(0,0,2),(0,5,1)]),(1,[(3,1,2),(1,0,3)]),(3,[(0,1,2)]),(3,[(2,3,4),(0,1,2)]),(4,[(1,2,3)]),(5,[]),(6,[(2,2,3)]),(3,[]),(1,[(1,1,4)]),(7,[]),(8,[]),(9,[]),(3,[(2,3,4)]),(6,[]),(0,[(3,0,3),(1,4,1)]),(10,[(3,0,4),(3,5,3)]),(3,[(0,3,4)]),(0,[(3,0,3),(3,4,1)]),(11,[(0,3,4),(3,5,0)]),(5,[(0,3,4),(3,5,0)]),(1,[(2,1,4)]),(0,[(0,0,1)]),(1,[(3,1,2)]),(6,[(1,1,2)]),(6,[(3,1,2)]),(1,[]),(1,[(0,1,2)]),(2,[]),(4,[(2,1,2),(1,4,0)]),(0,[(0,0,1),(3,4,2)]),(9,[(3,2,3),(3,5,4)]),(11,[(0,3,4),(3,5,1)]),(4,[(2,1,2),(3,4,0)]),(10,[(2,0,3)]),(10,[]),(10,[(3,0,3)]),(4,[(1,2,3),(2,0,2)]),(0,[(0,0,1),(1,1,3)]),(0,[(0,0,1),(1,4,3)]),(0,[]),(0,[(0,0,1),(3,4,3)]),(11,[]),(4,[(2,1,2)]),(12,[(2,2,3),(3,5,1)]),(4,[]),(0,[(3,0,2),(1,0,1)]),(0,[(3,1,2),(1,4,0)]),(12,[]),(3,[(0,0,2)]),(0,[(3,0,1),(3,4,3)]),(0,[(3,2,3)]),(2,[(3,1,2)]),(4,[(0,0,2),(1,2,3)]),(4,[(2,1,2),(1,2,3)]),(1,[(2,0,3)]),(4,[(0,0,2),(1,4,3)]),(2,[(2,0,3)]),(4,[(3,1,2),(1,4,3)]),(4,[(3,1,2),(3,4,0)]),(6,[(1,0,4)]),(6,[(2,0,4)]),(0,[(3,2,3),(3,0,2)]),(0,[(2,1,3)]),(0,[(1,1,3),(2,1,3)]),(10,[(2,0,4),(3,5,3)]),(2,[(1,1,4)]),(0,[(1,1,3)]),(11,[(0,0,1)]),(0,[(1,1,3),(2,4,2)]),(0,[(3,1,3),(0,2,3)]),(1,[(2,2,4)]),(11,[(2,1,3),(1,5,4)]),(11,[(2,1,3),(3,5,4)]),(12,[(1,3,4),(3,5,2)]),(10,[(3,0,4),(3,5,2)]),(0,[(1,1,3),(0,4,2)]),(11,[(1,0,3),(0,5,1)]),(1,[(3,1,2),(2,5,4)]),(0,[(2,1,2),(1,4,3)]),(13,[]),(0,[(0,1,2),(3,4,3)]),(2,[(2,1,4)]),(0,[(3,1,3)]),(0,[(0,2,3),(1,1,3)]),(1,[(2,1,4),(3,5,2)]),(2,[(0,1,2)]),(0,[(2,1,3),(0,4,2)]),(0,[(0,2,3)]),(3,[(2,0,2)]),(0,[(3,1,2),(3,4,0)]),(0,[(3,1,3),(1,1,3)]),(2,[(1,2,4)]),(0,[(2,0,3)]),(12,[(2,1,3),(1,5,2)]),(0,[(2,0,3),(3,4,2)]),(12,[(2,1,3),(3,5,2)]),(0,[(0,2,3),(1,4,1)]),(2,[(2,2,4)]),(0,[(3,2,3),(2,4,1)]),(0,[(2,1,3),(2,4,2)]),(5,[(2,0,4),(1,5,3)]),(0,[(3,0,3),(2,4,1)]),(11,[(0,0,4),(1,5,3)]),(5,[(0,0,4),(2,5,3)]),(5,[(0,0,4)]),(5,[(1,0,3)]),(0,[(0,0,3),(3,4,1)]),(0,[(1,0,3),(1,1,3)]),(5,[(2,0,3)]),(5,[(1,0,4)]),(5,[(1,0,4),(2,0,3)]),(0,[(3,1,3),(1,0,3)]),(10,[(0,0,3)]),(5,[(3,3,4),(2,5,0)]),(4,[(3,1,2)]),(12,[(0,2,3)]),(4,[(3,0,2)]),(5,[(3,0,4)]),(11,[(1,0,4)]),(5,[(0,0,1)]),(0,[(2,2,3),(2,4,0)]),(11,[(1,0,4),(2,5,1)]),(0,[(1,0,3),(2,4,2)]),(0,[(1,0,1),(1,4,3)]),(5,[(3,0,4),(1,5,3)]),(5,[(3,0,4),(3,5,1)]),(11,[(3,0,4),(3,5,1)]),(4,[(0,0,2)]),(12,[(2,3,4),(3,5,1)]),(12,[(0,1,3),(1,5,4)]),(12,[(2,1,4),(0,1,3)]),(5,[(3,0,4),(3,5,3)]),(11,[(2,0,4),(1,5,3)]),(9,[(1,1,2)]),(11,[(2,0,4),(3,5,3)]),(5,[(2,0,4),(3,5,3)]),(5,[(2,0,4)]),(0,[(3,0,3),(1,1,3)]),(5,[(2,0,4),(1,0,3)]),(0,[(3,1,3),(3,0,3)]),(4,[(1,0,2)]),(11,[(2,0,4),(3,5,1)]),(4,[(1,1,2)]),(0,[(3,0,3)]),(5,[(3,0,1)]),(5,[(3,0,3),(0,5,4)]),(11,[(0,3,4),(1,5,0)]),(5,[(0,3,4),(1,5,0)]),(5,[(0,0,4),(0,5,3)]),(4,[(2,0,2)]),(5,[(0,3,4)]),(4,[(3,0,1)]),(10,[(0,0,4)]),(4,[(0,1,2)]),(9,[(0,2,3)]),(5,[(0,3,4),(3,5,1)]),(5,[(3,3,4),(1,0,3)]),(5,[(0,3,4),(3,0,3)]),(5,[(0,3,4),(1,0,3)]),(12,[(2,1,3),(0,1,3)]),(0,[(0,0,1),(3,0,3)]),(11,[(0,3,4)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(12,[(3,0,4),(0,1,3)]),(11,[(0,1,4),(1,3,4)]),(12,[(2,1,3),(3,0,4)]),(12,[(0,1,3)]),(11,[(2,1,4),(1,3,4)]),(12,[(2,1,3)]),(5,[(2,1,4),(1,3,4)]),(5,[(2,0,3),(1,3,4)]),(11,[(1,3,4)]),(0,[(1,0,1)]),(0,[(3,1,3),(1,0,1)]),(0,[(0,1,3),(1,0,1)]),(0,[(1,0,1),(0,4,3)]),(11,[(1,3,4),(0,5,1)]),(11,[(2,1,3),(2,5,4)]),(5,[(1,3,4)]),(5,[(3,3,4)]),(11,[(3,3,4)]),(5,[(3,3,4),(3,0,3)]),(0,[(2,0,1),(1,1,3)]),(11,[(3,3,4),(1,0,3)]),(0,[(2,0,1),(3,4,3)]),(5,[(2,3,4),(2,5,0)]),(0,[(3,0,1),(1,4,3)]),(5,[(2,3,4),(1,5,0)]),(3,[(0,0,1)]),(5,[(2,3,4),(0,5,0)]),(5,[(2,3,4),(3,5,0)]),(5,[(2,3,4)]),(11,[(2,3,4),(3,5,1)]),(11,[(3,0,1)]),(0,[(3,0,1),(3,0,3)]),(0,[(3,0,1),(0,0,3)]),(0,[(3,0,1),(3,1,3)]),(11,[(2,3,4)]),(12,[(3,0,4),(2,2,3)]),(10,[(3,0,3),(3,5,4)]),(12,[(3,2,3),(3,0,4)]),(5,[(1,0,4),(2,5,3)]),(11,[(1,0,3),(2,5,4)]),(5,[(2,0,3),(1,5,4)]),(0,[(0,0,3)]),(11,[(1,0,3),(0,5,4)]),(5,[(2,0,3),(3,5,4)]),(11,[(0,1,4),(1,5,3)]),(11,[(0,1,4)]),(0,[(0,0,2)]),(0,[(0,0,2),(3,4,3)]),(0,[(0,0,2),(3,0,3)]),(0,[(3,0,2)]),(11,[(2,1,4)]),(5,[(2,1,4)]),(0,[(3,0,2),(0,2,3)]),(5,[(2,1,4),(0,0,1)]),(0,[(3,0,3),(0,4,2)]),(0,[(3,0,2),(3,0,3)]),(11,[(2,1,4),(0,0,1)]),(4,[(2,0,2),(3,4,1)]),(11,[(2,1,3),(2,1,4)]),(0,[(3,1,2),(3,0,2)]),(5,[(2,1,4),(1,1,4)]),(0,[(3,0,2),(1,0,2)]),(5,[(1,0,1)]),(11,[(2,0,1),(2,1,4)]),(11,[(0,0,3),(1,5,4)]),(5,[(0,0,3)]),(5,[(2,1,3),(0,5,0)]),(11,[(0,0,3),(3,5,1)]),(11,[(2,1,3),(0,5,0)]),(11,[(2,0,3),(0,0,1)]),(0,[(0,1,3)]),(12,[(2,3,4),(0,1,3)]),(5,[(1,0,3),(0,5,4)]),(5,[(1,0,3),(2,5,4)]),(11,[(3,0,3),(0,5,1)]),(11,[(3,0,1),(1,0,3)]),(5,[(3,0,3)]),(5,[(3,0,1),(0,5,3)]),(12,[(0,2,3),(1,3,4)]),(10,[(2,0,4)]),(12,[(0,1,3),(1,3,4)]),(12,[(2,1,3),(1,3,4)]),(5,[(1,0,3),(0,0,1)]),(0,[(2,2,3),(1,1,3)]),(4,[(0,1,2),(1,2,3)]),(12,[(2,2,3),(1,3,4)]),(11,[(1,0,3),(0,0,1)]),(11,[(1,0,3)]),(5,[(3,0,1),(1,0,3)]),(0,[(0,1,3),(1,1,3)]),(11,[(0,1,3)]),(12,[(0,2,3),(2,5,4)]),(0,[(2,1,2)]),(5,[(0,1,3)]),(5,[(1,0,3),(0,5,1)]),(5,[(2,1,3),(1,5,4)]),(5,[(2,1,3),(3,5,4)]),(5,[(2,1,3),(2,5,0)]),(5,[(2,0,3),(2,1,3)]),(11,[(2,1,3)]),(12,[(1,3,4)]),(5,[(1,0,3),(2,5,1)]),(12,[(1,3,4),(0,5,2)]),(11,[(1,0,3),(3,5,1)]),(11,[(3,0,1),(1,5,3)]),(11,[(0,0,1),(1,5,3)]),(11,[(1,0,3),(2,5,1)]),(12,[(1,3,4),(2,5,2)]),(11,[(2,0,3),(1,5,4)]),(12,[(2,1,3),(2,3,4)]),(5,[(2,0,3),(1,5,1)]),(11,[(2,0,3)]),(12,[(2,3,4),(3,5,2)]),(5,[(2,0,3),(3,5,1)]),(5,[(0,1,3),(0,5,0)]),(11,[(2,0,3),(3,5,1)]),(12,[(2,3,4)]),(0,[(3,1,3),(2,2,3)]),(11,[(3,0,1),(2,0,3)]),(11,[(0,0,1),(0,5,3)]),(0,[(3,1,3),(0,1,3)]),(12,[(2,3,4),(2,2,3)]),(5,[(2,0,3),(0,0,1)]),(5,[(3,0,1),(2,0,3)]),(0,[(3,1,3),(2,1,3)]),(5,[(2,0,3),(3,0,3)]),(5,[(2,1,3)]),(12,[(2,3,4),(1,5,1)]),(11,[(2,0,3),(1,5,1)]),(5,[(1,1,3)]),(11,[(3,0,3)]),(6,[(3,1,3)]),(10,[(2,3,4)]),(0,[(2,2,3)]),(5,[(3,0,3),(1,5,1)]),(0,[(2,1,3),(1,4,2)]),(9,[(0,2,4)]),(12,[(0,2,3),(1,5,4)]),(5,[(1,1,3),(1,5,0)]),(4,[(0,1,2),(1,4,3)]),(3,[(2,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2),(1,4,3)]),(0,[(3,0,3),(3,4,2)]),(10,[(3,0,4)]),(0,[(0,0,3),(1,4,1)]),(0,[(3,1,3),(1,4,0)]),(12,[(2,1,3),(1,5,4)]),(0,[(0,1,2),(3,1,3)]),(0,[(3,1,2),(3,1,3)]),(0,[(3,1,3),(3,4,2)]),(0,[(3,1,3),(0,4,2)]),(5,[(1,1,3),(3,5,0)]),(12,[(2,2,3),(1,5,4)]),(0,[(0,1,3),(1,4,0)]),(0,[(0,1,3),(3,4,2)]),(0,[(3,1,2),(0,1,3)]),(0,[(0,2,3),(1,4,0)]),(1,[(1,0,3)]),(10,[(3,0,3),(3,5,2)]),(0,[(0,2,3),(0,1,2)]),(12,[(2,1,4),(2,5,3)]),(0,[(1,0,3)]),(1,[(1,2,4)]),(11,[(0,0,1),(1,5,4)]),(11,[(0,1,3),(1,5,4)]),(0,[(3,1,2),(3,4,3)]),(5,[(0,0,1),(1,5,4)]),(5,[(0,0,1),(1,5,3)]),(5,[(0,0,1),(3,5,3)]),(0,[(0,2,3),(3,4,1)]),(11,[(0,0,1),(3,5,3)]),(12,[(2,1,4),(1,5,3)]),(5,[(3,0,1),(1,5,4)]),(5,[(3,0,1),(1,5,3)]),(5,[(3,0,1),(3,5,3)]),(12,[(2,1,4),(3,5,3)]),(12,[(2,2,4),(1,5,3)]),(12,[(2,2,4),(3,5,3)]),(12,[(2,2,4)]),(12,[(3,2,3),(2,2,4)]),(0,[(1,0,2)]),(5,[(1,1,4),(0,5,0)]),(0,[(1,2,3)]),(5,[(1,0,1),(2,5,3)]),(12,[(1,1,3),(2,5,4)]),(4,[(3,0,2),(3,4,1)]),(12,[(3,1,3),(3,5,2)]),(0,[(1,1,2)]),(12,[(3,2,3),(1,5,4)]),(12,[(3,2,3),(3,5,1)]),(5,[(3,1,3),(3,5,0)]),(0,[(2,1,2),(3,4,3)]),(5,[(0,0,4),(1,5,3)]),(5,[(0,0,4),(1,0,4)]),(11,[(0,0,4),(1,0,4)]),(0,[(0,0,3),(1,0,3)]),(11,[(0,0,4)]),(0,[(3,0,3),(1,0,3)]),(11,[(1,0,4),(2,0,3)]),(11,[(1,0,4),(2,5,3)]),(0,[(1,0,3),(2,4,1)]),(5,[(1,0,4),(0,5,1)]),(11,[(1,0,4),(0,5,1)]),(0,[(1,0,3),(0,4,2)]),(11,[(3,0,4),(1,5,3)]),(0,[(2,0,3),(1,4,1)]),(5,[(3,0,4),(2,0,4)]),(11,[(3,0,4),(2,0,4)]),(0,[(2,0,3),(3,0,3)]),(11,[(3,0,4)]),(12,[(2,1,4)]),(11,[(2,0,4)]),(5,[(2,0,4),(3,5,1)]),(11,[(2,0,4),(1,0,3)]),(11,[(0,3,4),(1,0,3)]),(12,[(3,0,4)]),(5,[(0,1,4),(1,3,4)]),(0,[(0,0,2),(1,0,1)]),(11,[(2,0,3),(1,3,4)]),(0,[(1,0,1),(2,4,3)]),(5,[(1,3,4),(0,5,1)]),(0,[(1,0,1),(0,4,2)]),(5,[(2,1,3),(2,5,4)]),(0,[(1,0,1),(3,4,2)]),(0,[(2,0,1),(1,4,3)]),(11,[(3,3,4),(3,0,3)]),(0,[(2,0,1),(2,1,3)]),(5,[(2,3,4),(3,5,1)]),(0,[(3,0,1),(3,4,2)]),(0,[(0,0,2),(1,4,3)]),(5,[(0,1,4),(1,5,3)]),(0,[(0,0,2),(1,4,1)]),(5,[(0,1,4)]),(5,[(2,1,3),(2,1,4)]),(5,[(0,0,3),(1,5,4)]),(5,[(0,0,3),(3,5,1)]),(5,[(0,0,3),(1,0,3)]),(11,[(0,0,3)]),(0,[(1,1,3),(2,4,0)]),(5,[(2,0,3),(1,0,3)]),(12,[(2,3,4),(1,3,4)]),(11,[(2,0,3),(1,0,3)]),(12,[(1,3,4),(0,5,1)]),(0,[(2,2,3),(2,4,1)]),(11,[(2,0,3),(3,5,4)]),(12,[(2,1,4),(0,5,3)]),(11,[(2,0,3),(2,1,3)]),(5,[(3,0,3),(1,5,4)]),(11,[(3,0,3),(1,5,4)]),(0,[(2,1,3),(1,4,0)]),(5,[(3,0,3),(3,5,1)]),(11,[(3,0,3),(3,5,1)]),(0,[(2,1,3),(3,4,2)]),(12,[(2,2,3)]),(5,[(2,0,1)]),(5,[(3,0,1),(0,0,1)]),(11,[(3,0,1),(0,0,1)]),(0,[(2,2,3),(0,2,3)]),(11,[(3,0,1),(1,5,4)]),(0,[(2,2,3),(1,4,0)]),(0,[(2,2,3),(1,4,1)]),(11,[(3,0,1),(3,5,3)]),(10,[(1,0,3)]),(5,[(0,1,3),(1,5,4)]),(0,[(0,1,2),(1,4,0)]),(0,[(3,1,2),(1,4,3)]),(12,[(1,1,4)]),(5,[(1,1,4)]),(12,[(1,1,3)]),(12,[(3,2,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[],[3,4,3]],[1,3,11,16,17,18,19,20,26,27,28,30,35,43,50,51,52,54,60],[0,2,4,5,7,9,10,12,14,15,21,23,24,25,29,31,33,34,36,38,39,40,41,42,44,45,47,48,49,53,55,56,58,59,61,62])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,2048,65536,131072,262144,524288,1048576,67108864,134217728,268435456,1073741824,34359738368,8796093022208,1125899906842624,2251799813685248,4503599627370496,18014398509481984,1152921504606846976]
def s22_QM : List Nat := [1,4,16,32,128,512,1024,4096,16384,32768,2097152,8388608,16777216,33554432,536870912,2147483648,8589934592,17179869184,68719476736,274877906944,549755813888,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,9007199254740992,36028797018963968,72057594037927936,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 439 439 68719476735 19 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[13,16,10,47,37,12,28,14,82,8,50,30,42,44,115,85],[69,152,111,38,108,172,18,170,63,46,267,283,9,53,90,15],[300,65,35,7,19,24,182,216,57,218,27,262,23,122,130,197],[147,195,243,45,293,70,176,74,112,157,309,146,153,183,237,308],[166,192,263,379,11,139,330,103,208,77,159,266,278,49,165,254],[401,175,75,95,213,118,135,232,315,260,25,58,98,257,17,51],[128,138,155,33,43,120,212,233,261,55,92,136,158,32,39,83],[203,297,356,68,78,107,143,184,201,217,264,296,380,22,150,276],[439,20,41,52,97,132,229,406,86,117,121,303,384,137,156,169],[259,270,365,0,467,54,578,280,79,531,537,174,242,247,248,272],[351,446,21,594,462,484,167,561,235,310,435,441,444,461,59,61],[509,186,573,190,219,238,691,726,271,284,336,342,440,454,450,34],[452,40,459,460,464,472,632,635,66,72,76,510,518,532,536,687],[689,690,543,548,549,579,581,104,129,142,164,547,648,249,265,285],[849,340,378,442,443,456,445,449,599,602,458,463,471,476,480,631],[483,633,496,505,677,530,535,538,545,546,692,558,707,565,566,571],[713,727,582,583,110,127,149,529,187,562,194]]
def s22_d_3 : List (List Nat) := [[w265,w30,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w171,w2,w107,w45,w4],[w265,w9,w6,w4,w1],[w20,w11,w30,w6,w1],[w69,w2,w410,w0,w5],[w39,w30,w6,w63,w1],[w171,w108,w0,w45,w4],[w12,w3,w17,w411,w4],[w82,w12,w10,w29,w4],[w7,w12,w29,w45,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (decHints s22_P 2 [5567823]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 9 = s22_d_4.length := rfl
def s22_d_5_0 : List (List Nat) := [[w64,w3,w412,w5,w4,w1],[w64,w3,w0,w45,w4,w65],[w2,w3,w107,w45,w4,w65],[w171,w2,w107,w5,w4,w1],[w52,w2,w6,w5,w4,w202],[w52,w2,w6,w413,w4,w1],[w52,w2,w6,w45,w4,w65],[w266,w2,w3,w203,w0,w4],[w266,w267,w2,w3,w0,w4],[w204,w2,w53,w3,w0,w4],[w87,w34,w3,w0,w5,w268],[w87,w34,w3,w19,w0,w5],[w172,w2,w3,w5,w4,w202],[w269,w2,w88,w6,w4,w1],[w2,w88,w6,w5,w4,w414],[w270,w2,w205,w6,w4,w1],[w2,w88,w6,w45,w4,w1],[w82,w2,w205,w6,w5,w4],[w39,w9,w6,w4,w63,w1],[w116,w39,w9,w6,w4,w1],[w34,w3,w271,w0,w5,w4],[w272,w3,w17,w5,w4,w1],[w272,w9,w3,w0,w4,w1],[w11,w3,w17,w16,w14,w1],[w11,w30,w3,w0,w16,w1],[w11,w3,w0,w16,w70,w1],[w415,w3,w29,w5,w4,w1],[w206,w3,w29,w16,w5,w1],[w12,w3,w17,w5,w4,w1],[w20,w89,w3,w5,w4,w202],[w20,w2,w207,w6,w4,w1],[w20,w26,w9,w6,w4,w1],[w20,w11,w9,w6,w4,w1],[w2,w30,w96,w0,w4,w1],[w79,w2,w141,w0,w4,w1],[w416,w2,w3,w29,w5,w1],[w273,w23,w3,w5,w4,w1],[w23,w3,w17,w14,w63,w1],[w142,w23,w9,w3,w4,w1],[w23,w30,w3,w0,w63,w1],[w23,w3,w0,w70,w63,w1],[w2,w9,w417,w6,w4,w1],[w69,w117,w11,w2,w0,w5],[w11,w2,w30,w0,w6,w1],[w8,w11,w2,w30,w0,w1],[w11,w30,w3,w90,w0,w1],[w13,w11,w2,w3,w0,w118],[w11,w3,w0,w70,w173,w1],[w50,w2,w3,w5,w4,w418],[w50,w2,w3,w419,w4,w1],[w50,w2,w3,w45,w4,w65],[w274,w2,w9,w6,w4,w1],[w2,w9,w0,w6,w275,w1],[w2,w9,w208,w0,w6,w1],[w276,w2,w0,w6,w5,w4],[w142,w2,w9,w6,w4,w1],[w2,w9,w0,w420,w4,w1],[w12,w9,w0,w6,w4,w1],[w21,w9,w0,w6,w4,w1],[w69,w421,w2,w0,w5,w4],[w69,w117,w2,w0,w143,w4],[w69,w117,w2,w0,w5,w63],[w39,w2,w30,w6,w4,w1],[w20,w2,w30,w6,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 9) (nx := s22_x_4) (decHints s22_P 13 [17406158539840615759,62804164047998989,35917714925030899]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w2,w30,w0,w6,w63,w1],[w422,w3,w0,w5,w4,w1],[w12,w3,w0,w51,w5,w1],[w12,w3,w0,w71,w4,w1],[w423,w3,w0,w5,w4,w1],[w21,w3,w0,w51,w5,w1],[w21,w3,w0,w71,w4,w1],[w424,w2,w3,w51,w5,w1],[w2,w3,w0,w51,w425,w1],[w119,w3,w0,w51,w5,w1],[w277,w3,w0,w278,w5,w1],[w2,w426,w0,w71,w4,w1],[w142,w2,w3,w71,w4,w1],[w427,w2,w3,w0,w5,w4],[w120,w3,w0,w45,w4,w65],[w120,w279,w0,w5,w4,w1],[w2,w121,w0,w143,w4,w1],[w2,w3,w0,w143,w4,w428],[w8,w144,w2,w9,w0,w1],[w8,w2,w9,w0,w429,w1],[w108,w3,w0,w45,w4,w65],[w171,w108,w0,w5,w4,w1],[w8,w12,w10,w74,w4,w1],[w8,w2,w9,w0,w275,w1],[w8,w2,w9,w208,w0,w1],[w2,w9,w0,w430,w4,w1],[w8,w276,w2,w0,w5,w4],[w8,w142,w2,w9,w4,w1],[w8,w12,w9,w0,w4,w1],[w8,w21,w9,w0,w4,w1],[w8,w2,w30,w0,w63,w1],[w2,w3,w0,w431,w4,w1],[w432,w3,w0,w5,w4,w1],[w12,w3,w0,w122,w5,w1],[w145,w3,w0,w209,w5,w1],[w12,w10,w3,w17,w4,w1],[w2,w433,w3,w5,w4,w1],[w434,w3,w0,w5,w4,w1],[w435,w3,w0,w5,w4,w1],[w12,w3,w280,w0,w5,w1],[w34,w3,w19,w281,w0,w5],[w12,w9,w3,w29,w4,w1],[w119,w9,w3,w0,w4,w1],[w12,w3,w17,w5,w4,w268],[w119,w3,w0,w282,w4,w1],[w206,w3,w0,w283,w5,w1],[w436,w3,w0,w5,w4,w1],[w437,w3,w17,w5,w4,w1],[w438,w12,w3,w5,w4,w1],[w273,w12,w3,w5,w4,w1],[w284,w12,w3,w29,w5,w4],[w12,w10,w29,w5,w4,w1],[w7,w12,w29,w5,w4,w1],[w12,w3,w17,w14,w4,w1],[w210,w12,w3,w29,w5,w4],[w12,w3,w17,w45,w4,w1],[w82,w12,w3,w29,w5,w4],[w12,w97,w9,w3,w4,w1],[w12,w97,w3,w282,w4,w1],[w439,w2,w3,w5,w4,w1],[w440,w3,w19,w0,w5,w4],[w146,w12,w9,w0,w4,w1],[w123,w12,w9,w0,w4,w1],[w142,w12,w9,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 9) (nx := s22_x_4) (decHints s22_P 11 [1005148100954552751,16097820614478364464,27643281329]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_2 : List (List Nat) := [[w12,w3,w0,w211,w4,w1],[w21,w3,w0,w211,w4,w1],[w441,w3,w0,w5,w4,w1],[w12,w3,w174,w5,w4,w1],[w442,w3,w0,w5,w4,w1],[w12,w3,w443,w5,w4,w1],[w12,w3,w444,w0,w5,w1],[w12,w3,w445,w0,w4,w1],[w72,w2,w3,w5,w4,w446],[w72,w2,w3,w447,w4,w1],[w72,w2,w3,w45,w4,w65],[w72,w2,w279,w5,w4,w1],[w448,w2,w0,w5,w4,w1],[w13,w2,w3,w0,w118,w63],[w449,w147,w3,w0,w5,w1],[w12,w3,w450,w5,w4,w1],[w147,w3,w0,w31,w5,w1],[w285,w2,w0,w5,w118,w4],[w2,w121,w0,w70,w4,w1],[w451,w2,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_2 : LevelN true s22_T 5 s22_d_5_2 := levelStep_fast (nl := 9) (nx := s22_x_4) (decHints s22_P 2 [147194079]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ (s22_d_5_1 ++ s22_d_5_2))
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 (LevelN_append s22_l_5_1 s22_l_5_2))
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 148 = s22_d_5.length := by decide +kernel
def s22_d_6_0 : List (List Nat) := [[w2,w3,w17,w103,w5,w4,w1],[w2,w9,w3,w0,w103,w4,w1],[w2,w3,w286,w6,w5,w4,w1],[w64,w3,w0,w452,w5,w4,w1],[w453,w64,w3,w0,w5,w4,w1],[w454,w64,w3,w0,w5,w4,w1],[w64,w3,w0,w5,w455,w4,w1],[w456,w64,w3,w0,w5,w4,w1],[w64,w457,w3,w0,w5,w4,w1],[w64,w3,w0,w5,w74,w4,w1],[w13,w64,w3,w0,w5,w4,w1],[w64,w3,w0,w45,w5,w4,w1],[w64,w3,w0,w5,w4,w1,w65],[w82,w64,w3,w0,w5,w4,w1],[w32,w3,w287,w0,w5,w4,w1],[w8,w2,w3,w288,w5,w4,w1],[w136,w2,w3,w28,w5,w4,w1],[w27,w2,w3,w212,w0,w5,w1],[w2,w30,w3,w33,w0,w4,w1],[w289,w2,w18,w3,w0,w5,w1],[w2,w3,w213,w28,w5,w4,w1],[w2,w3,w109,w0,w36,w5,w1],[w2,w3,w109,w0,w28,w5,w1],[w13,w2,w10,w3,w109,w0,w1],[w214,w35,w3,w0,w5,w4,w1],[w2,w3,w40,w37,w5,w4,w1],[w2,w3,w17,w40,w5,w4,w1],[w2,w9,w3,w0,w40,w4,w1],[w13,w175,w3,w40,w5,w4,w1],[w2,w3,w40,w458,w5,w4,w1],[w2,w24,w3,w40,w5,w4,w1],[w2,w9,w3,w40,w4,w1],[w7,w2,w3,w40,w14,w4,w1],[w2,w46,w3,w40,w5,w4,w1],[w290,w175,w3,w40,w5,w4,w1],[w2,w83,w24,w3,w5,w4,w1],[w2,w83,w9,w3,w4,w1],[w7,w2,w83,w3,w14,w4,w1],[w2,w83,w46,w3,w5,w4,w1],[w2,w3,w107,w45,w5,w4,w1],[w2,w3,w107,w5,w4,w1,w65],[w82,w2,w3,w107,w5,w4,w1],[w2,w176,w24,w3,w0,w5,w1],[w2,w176,w9,w3,w0,w4,w1],[w52,w2,w37,w6,w5,w4,w1],[w215,w52,w2,w6,w5,w4,w1],[w52,w2,w6,w45,w5,w4,w1],[w52,w2,w6,w5,w4,w1,w65],[w82,w52,w2,w6,w5,w4,w1],[w7,w52,w2,w19,w0,w5,w4],[w52,w2,w9,w0,w4,w1],[w291,w52,w2,w459,w0,w4,w1],[w291,w52,w2,w0,w4,w1],[w460,w2,w3,w203,w0,w5,w4],[w461,w2,w3,w203,w0,w5,w4],[w54,w2,w3,w462,w0,w4,w1],[w463,w216,w2,w3,w0,w5,w4],[w54,w464,w2,w3,w0,w4,w1],[w54,w217,w2,w3,w0,w4,w465],[w54,w218,w217,w2,w3,w0,w4],[w54,w218,w2,w3,w0,w4,w1],[w54,w218,w2,w3,w0,w4],[w54,w2,w3,w466,w0,w4,w1],[w467,w54,w2,w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 75 [17406136923164975561,2027117675556738840,14680526640742419532,572349617046614473,1729174309902977777,17420532245172255663,14298772419308887076,18070816589982172666,17897081915625201649,11605212327472295921,706300]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 : List (List Nat) := [[w54,w292,w2,w53,w3,w0,w4],[w54,w2,w3,w468,w0,w4,w1],[w7,w216,w2,w10,w3,w0,w4],[w7,w267,w2,w3,w0,w5,w4],[w54,w204,w2,w3,w0,w4,w1],[w204,w2,w3,w0,w4,w1],[w7,w469,w2,w3,w0,w5,w4],[w7,w87,w2,w10,w3,w0,w1],[w7,w87,w34,w3,w0,w5,w1],[w7,w87,w2,w3,w19,w0,w5],[w87,w2,w9,w3,w0,w1],[w172,w2,w10,w6,w5,w4,w1],[w215,w172,w2,w3,w5,w4,w1],[w2,w88,w6,w5,w4,w1],[w39,w2,w9,w6,w4,w1],[w7,w2,w3,w177,w0,w4,w1],[w470,w2,w3,w177,w0,w4,w1],[w471,w2,w3,w28,w5,w4,w1],[w2,w88,w10,w3,w0,w4,w1],[w2,w88,w3,w19,w0,w5,w4],[w269,w2,w88,w3,w0,w4,w1],[w270,w2,w205,w3,w0,w4,w1],[w39,w34,w3,w19,w0,w5,w4],[w7,w2,w3,w271,w0,w5,w4],[w2,w9,w3,w293,w0,w4,w1],[w2,w3,w293,w0,w4,w1],[w26,w3,w17,w16,w5,w4,w1],[w26,w9,w3,w0,w16,w4,w1],[w11,w98,w3,w0,w16,w5,w1],[w11,w3,w17,w16,w5,w4,w1],[w11,w24,w3,w0,w16,w5,w1],[w11,w9,w3,w0,w16,w4,w1],[w7,w11,w3,w0,w16,w14,w1],[w38,w11,w3,w0,w16,w5,w1],[w47,w11,w3,w0,w16,w5,w1],[w2,w9,w0,w16,w6,w4,w1],[w2,w3,w0,w16,w51,w5,w1],[w2,w3,w0,w16,w71,w4,w1],[w8,w2,w9,w0,w16,w4,w1],[w2,w10,w3,w17,w16,w4,w1],[w2,w9,w3,w29,w16,w4,w1],[w167,w3,w17,w16,w5,w4,w1],[w148,w3,w17,w16,w5,w4,w1],[w2,w3,w17,w124,w5,w4,w1],[w149,w2,w3,w17,w5,w4,w1],[w2,w3,w17,w16,w14,w4,w1],[w2,w97,w9,w3,w16,w4,w1],[w2,w9,w3,w0,w283,w4,w1],[w2,w472,w9,w3,w0,w4,w1],[w2,w3,w174,w16,w5,w4,w1],[w2,w141,w3,w0,w16,w4,w1],[w2,w24,w3,w0,w124,w5,w1],[w2,w9,w3,w0,w473,w4,w1],[w474,w2,w3,w19,w0,w5,w4],[w2,w9,w3,w0,w124,w4,w1],[w149,w2,w9,w3,w0,w4,w1],[w2,w30,w3,w0,w16,w4,w1],[w2,w3,w0,w16,w70,w4,w1],[w20,w13,w2,w10,w6,w4,w1],[w20,w2,w9,w0,w6,w4,w1],[w20,w2,w3,w0,w51,w5,w1],[w20,w2,w3,w0,w71,w4,w1],[w20,w89,w10,w6,w5,w4,w1],[w215,w20,w89,w3,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 118 [825375752339656927,12431622859094512351,6860440152153653023,6913322263388102136,17550469435695269368,2214500515024744248,17921034232466251999,4583711053715726168,13530271197637325811,13154939451023997772,5735140197744254459,13956851753658620823,17955731838986694553,9437169018994225704,8009643758515329835,17307578767769516249,6209885870410905133,17686646134551241439,7124426005811347233,8]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_2 : List (List Nat) := [[w20,w178,w2,w6,w5,w4,w1],[w20,w2,w9,w6,w4,w1],[w20,w8,w2,w9,w0,w4,w1],[w20,w219,w3,w28,w5,w4,w1],[w294,w2,w3,w19,w0,w5,w4],[w2,w9,w3,w475,w0,w4,w1],[w2,w98,w96,w0,w5,w4,w1],[w27,w2,w96,w0,w5,w4,w1],[w38,w2,w96,w0,w5,w4,w1],[w210,w2,w3,w179,w0,w5,w1],[w476,w2,w3,w0,w5,w4,w1],[w150,w79,w2,w0,w5,w4,w1],[w79,w2,w24,w0,w5,w4,w1],[w7,w79,w2,w19,w0,w5,w4],[w79,w2,w9,w0,w4,w1],[w7,w79,w2,w0,w14,w4,w1],[w79,w2,w46,w0,w5,w4,w1],[w2,w3,w0,w5,w477,w4,w1],[w295,w2,w18,w3,w0,w5,w1],[w2,w3,w478,w0,w5,w4,w1],[w2,w479,w3,w0,w5,w4,w1],[w480,w2,w3,w0,w5,w4,w1],[w481,w2,w3,w0,w5,w4,w1],[w2,w151,w3,w17,w5,w4,w1],[w2,w151,w9,w3,w0,w4,w1],[w2,w3,w280,w0,w5,w4,w1],[w152,w2,w10,w3,w0,w4,w1],[w23,w2,w10,w3,w17,w4,w1],[w2,w3,w482,w0,w5,w4,w1],[w483,w2,w3,w0,w5,w4,w1],[w152,w2,w3,w19,w0,w5,w4],[w484,w2,w3,w0,w5,w4,w1],[w152,w2,w3,w0,w14,w4,w1],[w23,w34,w3,w17,w5,w4,w1],[w23,w34,w3,w19,w0,w5,w4],[w23,w125,w3,w29,w5,w4,w1],[w23,w125,w9,w3,w0,w4,w1],[w23,w2,w9,w3,w29,w4,w1],[w485,w2,w3,w17,w5,w4,w1],[w23,w3,w17,w180,w5,w4,w1],[w220,w23,w3,w29,w5,w4,w1],[w23,w3,w17,w5,w4,w63,w1],[w116,w23,w3,w17,w5,w4,w1],[w23,w2,w3,w17,w14,w4,w1],[w486,w2,w3,w0,w5,w4,w1],[w23,w2,w3,w174,w5,w4,w1],[w23,w2,w141,w3,w0,w4,w1],[w2,w3,w487,w0,w5,w4,w1],[w2,w9,w3,w488,w0,w4,w1],[w23,w9,w3,w0,w4,w63,w1],[w116,w23,w9,w3,w0,w4,w1],[w489,w2,w3,w0,w5,w4,w1],[w23,w2,w30,w3,w0,w4,w1],[w2,w3,w490,w0,w5,w4,w1],[w2,w491,w3,w0,w5,w4,w1],[w492,w2,w3,w0,w5,w4,w1],[w23,w2,w3,w0,w70,w4,w1],[w8,w221,w2,w3,w5,w4,w1],[w222,w2,w3,w6,w5,w4,w1],[w2,w3,w17,w153,w5,w4,w1],[w2,w9,w3,w0,w153,w4,w1],[w26,w2,w9,w0,w6,w4,w1],[w26,w2,w3,w0,w51,w5,w1],[w26,w2,w3,w0,w71,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_2 : LevelN true s22_T 6 s22_d_6_2 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 54 [16077371955799773663,10677017527782733521,6063009301636853670,16081835639726642677,7124578001364135522,11321471308946942975,14595928888432337394,18239009352602951153,1456594804]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_3 : List (List Nat) := [[w8,w26,w2,w9,w0,w4,w1],[w2,w296,w3,w19,w0,w5,w4],[w26,w34,w3,w19,w0,w5,w4],[w2,w9,w3,w493,w0,w4,w1],[w11,w2,w98,w0,w6,w5,w1],[w11,w2,w24,w0,w6,w5,w1],[w11,w2,w9,w0,w6,w4,w1],[w7,w11,w2,w0,w6,w14,w1],[w38,w11,w2,w0,w6,w5,w1],[w11,w2,w3,w0,w51,w5,w1],[w11,w2,w3,w0,w71,w4,w1],[w69,w11,w2,w3,w0,w5,w1],[w181,w11,w2,w3,w0,w5,w1],[w8,w11,w2,w24,w0,w5,w1],[w8,w11,w2,w9,w0,w4,w1],[w8,w7,w11,w2,w0,w14,w1],[w8,w38,w11,w2,w0,w5,w1],[w11,w2,w3,w0,w122,w5,w1],[w11,w2,w3,w0,w297,w5,w1],[w298,w2,w9,w3,w0,w4,w1],[w11,w34,w3,w84,w0,w5,w1],[w11,w34,w3,w19,w0,w5,w4],[w15,w11,w2,w3,w17,w5,w1],[w57,w11,w2,w3,w0,w5,w1],[w11,w2,w3,w0,w17,w14,w1],[w11,w2,w9,w24,w3,w0,w1],[w11,w24,w3,w223,w0,w5,w1],[w11,w2,w3,w0,w91,w5,w1],[w494,w2,w3,w19,w0,w5,w4],[w11,w2,w9,w18,w3,w0,w1],[w15,w11,w2,w9,w3,w0,w1],[w38,w11,w3,w90,w0,w5,w1],[w11,w2,w30,w18,w3,w0,w1],[w11,w2,w3,w0,w154,w5,w1],[w11,w2,w30,w3,w0,w1],[w11,w2,w3,w155,w0,w5,w1],[w11,w2,w3,w42,w0,w14,w1],[w156,w11,w2,w3,w0,w5,w1],[w47,w224,w11,w2,w3,w0,w5],[w47,w11,w3,w0,w5,w173,w1],[w11,w2,w3,w0,w14,w5,w118],[w11,w2,w3,w0,w157,w5,w1],[w11,w2,w3,w0,w70,w1],[w2,w9,w3,w137,w0,w4,w1],[w182,w2,w24,w3,w0,w5,w1],[w182,w2,w9,w3,w0,w4,w1],[w495,w50,w2,w3,w5,w4,w1],[w50,w2,w3,w5,w257,w4,w1],[w496,w50,w2,w3,w5,w4,w1],[w50,w2,w497,w3,w5,w4,w1],[w498,w50,w2,w3,w5,w4,w1],[w50,w2,w499,w3,w5,w4,w1],[w50,w2,w3,w14,w5,w4,w1],[w210,w50,w2,w3,w5,w4,w1],[w50,w2,w3,w45,w5,w4,w1],[w50,w2,w3,w5,w4,w1,w65],[w82,w50,w2,w3,w5,w4,w1],[w2,w49,w3,w110,w5,w4,w1],[w2,w3,w0,w41,w31,w5,w1],[w8,w12,w3,w6,w5,w4,w1],[w8,w21,w3,w6,w5,w4,w1],[w27,w2,w3,w0,w31,w5,w1],[w225,w2,w10,w6,w5,w4,w1],[w2,w10,w226,w0,w6,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_3 : LevelN true s22_T 6 s22_d_6_3 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 70 [2016402893297286703,3744306443771048767,3419568512922791367,17447955369805611760,16999864801642380323,17831368504435523775,3310923627219771243,17618014731942027175,15842779790870307597,14321169797973335822,16275883837782728141,649506725369]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_4 : List (List Nat) := [[w2,w10,w500,w0,w6,w5,w4],[w178,w2,w207,w0,w6,w4,w1],[w2,w207,w0,w6,w4,w1],[w501,w2,w0,w6,w5,w4,w1],[w2,w502,w0,w6,w5,w4,w1],[w503,w2,w0,w6,w5,w4,w1],[w13,w183,w2,w0,w6,w4,w1],[w27,w2,w0,w31,w6,w5,w1],[w12,w10,w0,w6,w5,w4,w1],[w21,w10,w0,w6,w5,w4,w1],[w2,w9,w158,w0,w6,w4,w1],[w159,w2,w19,w0,w6,w5,w4],[w2,w9,w0,w6,w4,w63,w1],[w116,w2,w9,w0,w6,w4,w1],[w2,w9,w0,w6,w4,w299,w1],[w126,w2,w19,w0,w6,w5,w4],[w2,w9,w0,w6,w4,w227,w1],[w15,w2,w9,w0,w6,w4,w1],[w7,w12,w0,w6,w5,w4,w1],[w7,w21,w0,w6,w5,w4,w1],[w69,w117,w2,w0,w5,w4],[w2,w30,w3,w0,w6,w4,w1],[w2,w30,w18,w0,w6,w4,w1],[w2,w30,w0,w6,w4,w1],[w2,w127,w0,w6,w5,w4,w1],[w2,w18,w58,w0,w6,w5,w1],[w128,w2,w0,w6,w5,w4,w1],[w156,w2,w0,w6,w5,w4,w1],[w2,w3,w58,w0,w31,w5,w1],[w69,w224,w2,w3,w0,w5,w4],[w12,w3,w0,w37,w5,w4,w1],[w99,w12,w3,w0,w5,w4,w1],[w12,w3,w0,w31,w6,w5,w1],[w12,w3,w0,w31,w5,w1],[w21,w3,w0,w37,w5,w4,w1],[w99,w21,w3,w0,w5,w4,w1],[w15,w2,w3,w0,w51,w5,w1],[w15,w2,w3,w0,w71,w4,w1],[w228,w2,w3,w0,w31,w5,w1],[w504,w2,w3,w0,w51,w5,w1],[w2,w3,w0,w51,w505,w5,w1],[w506,w2,w3,w0,w278,w5,w1],[w507,w2,w3,w0,w51,w5,w1],[w2,w3,w0,w51,w91,w5,w1],[w57,w2,w3,w0,w51,w5,w1],[w2,w3,w0,w71,w4,w63,w1],[w116,w2,w3,w0,w71,w4,w1],[w2,w3,w0,w71,w4,w227,w1],[w2,w3,w0,w300,w6,w4,w1],[w2,w3,w0,w300,w31,w4,w1],[w120,w3,w0,w45,w5,w4,w1],[w120,w3,w0,w5,w4,w1,w65],[w82,w120,w3,w0,w5,w4,w1],[w2,w3,w0,w6,w143,w4,w1],[w2,w3,w0,w14,w5,w508,w4],[w69,w2,w121,w0,w5,w4,w1],[w69,w2,w3,w0,w143,w4,w1],[w8,w2,w95,w9,w0,w4,w1],[w2,w95,w9,w3,w0,w4,w1],[w144,w2,w3,w0,w36,w5,w1],[w144,w2,w3,w0,w5,w113,w1],[w8,w7,w144,w2,w0,w5,w1],[w8,w94,w2,w9,w0,w4,w1],[w15,w2,w3,w0,w301,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_4 : LevelN true s22_T 6 s22_d_6_4 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 132 [18270941304352735455,1107074014005645325,3750932859536052473,1141931889642765711,12546460888225877833,17996910812173660895,16135867481767206800,17852263381185015777,6353998842088660765,4674528548786205151,8362608303258471927,2158616062005018399,16100120135034936350,17456460745014114289,16084992857499472909,2157228517249310082,10583302927414147007,18082479844035103729,2157400010008361303,17294631629015826431,207089862633806125,5777544036345896803,16082369615306367391,1004391636417771328,8083385389018177301,4548063889936616953,16112992358282790991,41073637890]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_5 : List (List Nat) := [[w100,w12,w3,w0,w5,w4,w1],[w100,w21,w3,w0,w5,w4,w1],[w181,w2,w3,w0,w41,w5,w1],[w12,w3,w0,w36,w5,w4,w1],[w21,w3,w0,w36,w5,w4,w1],[w108,w3,w0,w45,w5,w4,w1],[w108,w3,w0,w5,w4,w1,w65],[w82,w108,w3,w0,w5,w4,w1],[w48,w2,w3,w58,w0,w5,w1],[w8,w2,w509,w0,w5,w4,w1],[w8,w2,w24,w0,w41,w5,w1],[w8,w2,w9,w0,w41,w4,w1],[w8,w2,w3,w110,w5,w4,w1],[w2,w24,w3,w0,w41,w5,w1],[w2,w9,w3,w0,w41,w4,w1],[w8,w13,w183,w2,w0,w4,w1],[w8,w12,w10,w0,w5,w4,w1],[w8,w21,w10,w0,w5,w4,w1],[w8,w184,w2,w19,w0,w5,w4],[w8,w510,w2,w0,w5,w4,w1],[w8,w184,w2,w0,w14,w4,w1],[w8,w2,w34,w19,w0,w5,w4],[w8,w125,w2,w9,w0,w4,w1],[w8,w511,w2,w0,w5,w4,w1],[w8,w2,w141,w0,w4,w1],[w8,w2,w9,w24,w0,w4,w1],[w8,w2,w9,w0,w4,w512,w1],[w8,w2,w9,w0,w4,w513,w1],[w8,w2,w9,w158,w0,w4,w1],[w8,w159,w2,w19,w0,w5,w4],[w8,w2,w9,w0,w4,w63,w1],[w116,w8,w2,w9,w0,w4,w1],[w8,w2,w9,w0,w160,w4,w1],[w8,w2,w9,w0,w4,w299,w1],[w8,w126,w2,w19,w0,w5,w4],[w8,w2,w9,w0,w4,w227,w1],[w8,w15,w2,w9,w0,w4,w1],[w8,w7,w12,w0,w5,w4,w1],[w8,w7,w21,w0,w5,w4,w1],[w8,w2,w30,w0,w4,w1],[w8,w2,w127,w0,w5,w4,w1],[w8,w2,w18,w58,w0,w5,w1],[w8,w22,w2,w110,w5,w4,w1],[w8,w128,w2,w0,w5,w4,w1],[w8,w2,w155,w0,w5,w4,w1],[w8,w2,w42,w0,w14,w4,w1],[w13,w2,w3,w0,w161,w4,w1],[w8,w12,w3,w5,w74,w4,w1],[w2,w185,w0,w5,w161,w4,w1],[w2,w3,w0,w14,w5,w514,w4],[w162,w2,w18,w3,w0,w5,w1],[w38,w2,w3,w101,w0,w5,w4],[w162,w2,w18,w3,w101,w0,w5],[w27,w2,w3,w92,w0,w4,w1],[w229,w2,w10,w3,w101,w0,w4],[w515,w2,w3,w101,w0,w5,w4],[w2,w3,w92,w516,w0,w4,w1],[w2,w3,w517,w92,w0,w4,w1],[w229,w2,w3,w101,w0,w14,w4],[w2,w3,w92,w0,w4,w518,w1],[w27,w2,w3,w230,w0,w5,w1],[w80,w2,w30,w3,w0,w4,w1],[w225,w2,w3,w28,w5,w4,w1],[w27,w2,w3,w519,w0,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_5 : LevelN true s22_T 6 s22_d_6_5 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 58 [18159321954616579577,206884399833329709,4192273609493586445,13815807744769449756,17305642728386006522,16128782009548896813,15000920121405076754,5827413873936257247,7355186954126810888,41082408271]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_6 : List (List Nat) := [[w2,w3,w520,w111,w5,w4,w1],[w2,w3,w226,w0,w28,w5,w1],[w186,w302,w3,w0,w5,w4,w1],[w2,w3,w129,w111,w5,w4,w1],[w27,w2,w3,w0,w209,w5,w1],[w145,w53,w3,w0,w5,w4,w1],[w303,w3,w0,w231,w5,w4,w1],[w2,w3,w0,w28,w521,w5,w1],[w304,w302,w3,w0,w5,w4,w1],[w2,w3,w73,w28,w5,w4,w1],[w12,w3,w0,w28,w5,w4,w1],[w21,w3,w0,w28,w5,w4,w1],[w15,w2,w3,w0,w122,w5,w1],[w75,w2,w3,w0,w209,w5,w1],[w145,w3,w0,w111,w5,w4,w1],[w522,w3,w0,w28,w5,w4,w1],[w75,w145,w3,w0,w5,w4,w1],[w75,w523,w3,w0,w5,w4,w1],[w75,w2,w3,w129,w5,w4,w1],[w27,w2,w3,w524,w0,w4,w1],[w27,w2,w3,w525,w0,w5,w1],[w187,w2,w3,w129,w5,w4,w1],[w27,w2,w3,w0,w29,w5,w4],[w2,w10,w3,w59,w17,w4,w1],[w15,w2,w10,w3,w17,w4,w1],[w2,w10,w3,w0,w232,w4,w1],[w7,w12,w10,w3,w0,w4,w1],[w7,w21,w10,w3,w0,w4,w1],[w305,w2,w53,w3,w5,w4,w1],[w27,w2,w526,w3,w5,w4,w1],[w305,w27,w2,w3,w5,w4,w1],[w27,w2,w3,w527,w0,w4,w1],[w306,w2,w3,w129,w5,w4,w1],[w27,w145,w3,w0,w5,w4,w1],[w75,w2,w307,w3,w5,w4,w1],[w72,w2,w10,w3,w5,w4,w1],[w13,w12,w10,w3,w0,w4,w1],[w13,w21,w10,w3,w0,w4,w1],[w233,w12,w3,w0,w5,w4,w1],[w75,w12,w3,w0,w5,w4,w1],[w308,w2,w3,w0,w5,w4,w1],[w528,w12,w3,w0,w5,w4,w1],[w308,w12,w3,w0,w5,w4,w1],[w146,w12,w10,w0,w5,w4,w1],[w123,w12,w10,w0,w5,w4,w1],[w309,w12,w10,w3,w0,w4,w1],[w233,w21,w3,w0,w5,w4,w1],[w75,w21,w3,w0,w5,w4,w1],[w234,w2,w3,w17,w5,w4,w1],[w2,w235,w3,w84,w0,w5,w1],[w34,w3,w19,w310,w0,w5,w4],[w159,w34,w3,w19,w0,w5,w4],[w234,w2,w3,w19,w0,w5,w4],[w2,w235,w3,w19,w0,w5,w4],[w2,w3,w17,w197,w5,w4,w1],[w148,w115,w3,w0,w5,w4,w1],[w2,w9,w3,w0,w529,w4,w1],[w125,w9,w3,w158,w0,w4,w1],[w2,w3,w17,w311,w5,w4,w1],[w2,w24,w3,w59,w29,w5,w1],[w2,w24,w3,w0,w236,w5,w1],[w148,w2,w3,w19,w0,w5,w4],[w2,w9,w3,w29,w160,w4,w1],[w237,w2,w3,w19,w17,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_6 : LevelN true s22_T 6 s22_d_6_6 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 64 [11500148337934309769,17838581787145772851,17567401630926214645,333066257810202571,11946411494512209392,16069684677909506547,2975797018101361682,5827610698817966633,401854]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_7 : List (List Nat) := [[w2,w9,w3,w59,w29,w4,w1],[w15,w2,w9,w3,w29,w4,w1],[w2,w9,w3,w0,w236,w4,w1],[w57,w2,w9,w3,w0,w4,w1],[w7,w12,w3,w17,w5,w4,w1],[w7,w530,w3,w0,w5,w4,w1],[w206,w2,w3,w0,w29,w5,w1],[w531,w2,w3,w0,w29,w4,w1],[w167,w3,w0,w180,w5,w4,w1],[w220,w532,w3,w0,w5,w4,w1],[w2,w3,w17,w43,w5,w4,w1],[w2,w3,w17,w130,w5,w4,w1],[w533,w2,w3,w17,w5,w4,w1],[w57,w2,w3,w59,w29,w5,w1],[w12,w3,w0,w17,w5,w4,w1],[w21,w3,w0,w17,w5,w4,w1],[w15,w2,w3,w0,w163,w5,w1],[w15,w12,w3,w17,w5,w4,w1],[w2,w12,w3,w17,w5,w4,w1],[w12,w3,w17,w5,w4,w1],[w15,w21,w3,w17,w5,w4,w1],[w15,w2,w3,w163,w17,w5,w1],[w57,w2,w3,w0,w236,w5,w1],[w119,w3,w0,w29,w5,w4,w1],[w277,w3,w0,w17,w5,w4,w1],[w57,w119,w3,w0,w5,w4,w1],[w57,w534,w3,w0,w5,w4,w1],[w57,w2,w3,w91,w5,w4,w1],[w238,w2,w3,w84,w0,w5,w1],[w2,w97,w3,w91,w5,w4,w1],[w2,w9,w3,w535,w0,w4,w1],[w238,w2,w3,w19,w0,w5,w4],[w2,w97,w9,w3,w160,w4,w1],[w15,w2,w97,w9,w3,w4,w1],[w7,w12,w188,w3,w5,w4,w1],[w2,w9,w3,w223,w0,w4,w1],[w126,w2,w3,w84,w19,w0,w5],[w2,w9,w3,w0,w91,w4,w1],[w2,w9,w24,w3,w59,w0,w1],[w7,w2,w3,w536,w0,w5,w4],[w2,w24,w3,w537,w0,w4,w1],[w2,w312,w3,w91,w5,w4,w1],[w2,w24,w3,w59,w91,w5,w1],[w119,w24,w3,w0,w5,w4,w1],[w57,w538,w2,w3,w5,w4,w1],[w2,w24,w3,w539,w0,w4,w1],[w2,w24,w3,w0,w130,w5,w1],[w7,w2,w3,w19,w281,w0,w5],[w2,w9,w3,w0,w540,w4,w1],[w189,w7,w2,w19,w0,w5,w4],[w313,w2,w3,w19,w0,w5,w4],[w7,w12,w3,w19,w0,w5,w4],[w7,w21,w3,w19,w0,w5,w4],[w2,w3,w158,w0,w160,w4,w1],[w274,w2,w9,w3,w0,w4,w1],[w2,w9,w3,w541,w0,w4,w1],[w2,w9,w3,w0,w542,w4,w1],[w2,w9,w3,w208,w0,w1],[w543,w2,w9,w3,w0,w4,w1],[w126,w2,w3,w0,w314,w5,w4],[w2,w9,w3,w0,w544,w4,w1],[w545,w2,w3,w19,w0,w5,w4],[w2,w546,w3,w19,w0,w5,w4],[w2,w9,w3,w547,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_7 : LevelN true s22_T 6 s22_d_6_7 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 75 [562315827035123186,16103515469053164735,12889153283609720242,7074578430801161721,18208861924902517026,12889279241320062923,14919565484851604991,229105896478971377,2262147177426843999,794337717876014776,17843135744432325343,3314578739097587586,2160287321133883212,17524314372732805070,130]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_8 : List (List Nat) := [[w2,w548,w3,w19,w0,w5,w4],[w2,w9,w3,w0,w549,w4,w1],[w2,w9,w3,w90,w0,w4,w1],[w2,w9,w3,w0,w43,w4,w1],[w2,w9,w3,w0,w130,w4,w1],[w2,w9,w3,w0,w550,w4,w1],[w189,w2,w9,w0,w4,w1],[w15,w12,w9,w3,w0,w4,w1],[w2,w12,w9,w3,w0,w4,w1],[w12,w9,w3,w0,w4,w1],[w15,w21,w9,w3,w0,w4,w1],[w21,w9,w3,w0,w4,w1],[w2,w9,w3,w551,w0,w4,w1],[w15,w2,w3,w0,w211,w4,w1],[w239,w12,w3,w0,w5,w4,w1],[w239,w21,w3,w0,w5,w4,w1],[w57,w12,w3,w0,w5,w4,w1],[w57,w21,w3,w0,w5,w4,w1],[w315,w2,w3,w0,w5,w4,w1],[w552,w12,w3,w0,w5,w4,w1],[w315,w12,w3,w0,w5,w4,w1],[w7,w146,w12,w0,w5,w4,w1],[w123,w7,w12,w0,w5,w4,w1],[w2,w30,w3,w90,w0,w4,w1],[w2,w3,w154,w43,w5,w4,w1],[w2,w30,w3,w0,w43,w4,w1],[w2,w18,w3,w0,w316,w4,w1],[w2,w3,w58,w0,w43,w5,w1],[w2,w3,w0,w51,w43,w5,w1],[w2,w3,w0,w316,w43,w4,w1],[w2,w3,w240,w127,w0,w4,w1],[w38,w2,w3,w317,w0,w5,w4],[w162,w2,w18,w3,w317,w0,w5],[w190,w2,w3,w154,w5,w4,w1],[w190,w2,w30,w3,w0,w4,w1],[w128,w2,w18,w3,w0,w5,w1],[w2,w18,w58,w0,w191,w5,w1],[w164,w2,w18,w0,w81,w5,w1],[w2,w241,w46,w3,w5,w4,w1],[w72,w2,w46,w3,w5,w4,w1],[w2,w241,w3,w5,w318,w4,w1],[w72,w2,w3,w5,w318,w4,w1],[w284,w72,w2,w3,w5,w4,w1],[w72,w2,w3,w45,w5,w4,w1],[w72,w2,w3,w5,w4,w1,w65],[w82,w72,w2,w3,w5,w4,w1],[w2,w3,w73,w110,w5,w4,w1],[w2,w242,w3,w110,w5,w4,w1],[w319,w2,w42,w0,w5,w4,w1],[w320,w2,w131,w0,w5,w4,w1],[w13,w2,w3,w553,w0,w5,w1],[w321,w2,w42,w0,w5,w4,w1],[w243,w2,w3,w42,w0,w5,w1],[w2,w66,w554,w0,w5,w4,w1],[w243,w2,w131,w3,w0,w5,w1],[w164,w2,w42,w0,w5,w4,w1],[w2,w3,w155,w0,w81,w5,w1],[w12,w3,w42,w0,w5,w4,w1],[w21,w3,w42,w0,w5,w4,w1],[w156,w2,w3,w0,w81,w5,w1],[w2,w66,w0,w191,w5,w4,w1],[w12,w66,w3,w0,w5,w4,w1],[w21,w66,w3,w0,w5,w4,w1],[w2,w322,w0,w191,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_8 : LevelN true s22_T 6 s22_d_6_8 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 79 [14929189683036336431,8947795059020603847,8970081934222554063,3312171985017106911,9430435562663370627,661453893345869021,3314582117227034399,15119392312447071635,3310288859982278140,14549982123471603084,3895039780036793585,17569350335685448950,16090435616501597229,119816712130882]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_9 : List (List Nat) := [[w164,w323,w2,w0,w5,w4,w1],[w13,w2,w3,w0,w118,w4],[w48,w147,w3,w0,w5,w4,w1],[w147,w3,w0,w5,w4,w1],[w48,w12,w3,w43,w5,w4,w1],[w12,w3,w0,w244,w5,w4,w1],[w48,w12,w3,w0,w41,w5,w1],[w55,w245,w3,w0,w5,w4,w1],[w245,w3,w0,w5,w4,w1],[w55,w12,w3,w73,w5,w4,w1],[w12,w3,w0,w246,w5,w4,w1],[w55,w12,w3,w0,w31,w5,w1],[w12,w3,w192,w0,w5,w4,w1],[w12,w193,w3,w0,w5,w4,w1],[w60,w12,w3,w5,w67,w4,w1],[w60,w12,w3,w0,w81,w5,w1],[w123,w146,w3,w0,w5,w4,w1],[w555,w12,w3,w0,w5,w4,w1],[w12,w3,w556,w0,w5,w4,w1],[w123,w12,w3,w179,w0,w5,w1],[w12,w3,w179,w0,w5,w1],[w12,w3,w557,w0,w5,w4,w1],[w558,w12,w3,w0,w5,w4,w1],[w48,w245,w3,w0,w5,w4,w1],[w48,w21,w3,w43,w5,w4,w1],[w21,w3,w0,w244,w5,w4,w1],[w48,w21,w3,w0,w41,w5,w1],[w55,w147,w3,w0,w5,w4,w1],[w55,w21,w3,w73,w5,w4,w1],[w21,w3,w0,w246,w5,w4,w1],[w55,w21,w3,w0,w31,w5,w1],[w21,w3,w192,w0,w5,w4,w1],[w21,w193,w3,w0,w5,w4,w1],[w60,w21,w3,w5,w67,w4,w1],[w60,w21,w3,w0,w81,w5,w1],[w15,w2,w3,w41,w43,w5,w1],[w48,w2,w192,w0,w5,w4,w1],[w15,w2,w3,w73,w31,w5,w1],[w55,w2,w193,w0,w5,w4,w1],[w15,w2,w3,w58,w5,w112,w1],[w2,w324,w0,w5,w85,w4,w1],[w2,w3,w0,w70,w4,w173,w1],[w47,w559,w2,w0,w5,w4,w1],[w2,w3,w0,w70,w4,w194,w1],[w2,w195,w0,w5,w85,w4,w1],[w247,w2,w3,w5,w67,w4,w1],[w2,w185,w0,w5,w85,w4,w1],[w2,w3,w0,w325,w4,w194,w1],[w132,w560,w2,w3,w5,w4,w1],[w2,w3,w157,w5,w4,w112,w1],[w132,w2,w3,w157,w5,w4,w1],[w2,w3,w0,w70,w4,w112,w1],[w132,w2,w3,w0,w70,w4,w1],[w47,w326,w2,w0,w5,w4,w1],[w47,w2,w121,w0,w5,w4,w1],[w47,w2,w3,w0,w325,w4,w1],[w2,w327,w3,w0,w76,w4,w1],[w2,w195,w0,w5,w248,w4,w1],[w2,w3,w0,w561,w4,w112,w1],[w249,w326,w2,w0,w5,w4,w1],[w2,w327,w3,w0,w4,w112,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_9 : LevelN true s22_T 6 s22_d_6_9 := levelStep_fast (nl := 148) (nx := s22_x_5) (decHints s22_P 74 [5047957675876272799,13850224578085650207,16357974951047760904,17327441739147934962,17396875359278659468,18041388281444158765,6852553512994196781,14291625798731166410,17388643919211767282,6980304982837859373,11282340982260]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6 : List (List Nat) := (((s22_d_6_0 ++ s22_d_6_1) ++ (s22_d_6_2 ++ (s22_d_6_3 ++ s22_d_6_4))) ++ ((s22_d_6_5 ++ s22_d_6_6) ++ (s22_d_6_7 ++ (s22_d_6_8 ++ s22_d_6_9))))
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append (LevelN_append (LevelN_append s22_l_6_0 s22_l_6_1) (LevelN_append s22_l_6_2 (LevelN_append s22_l_6_3 s22_l_6_4))) (LevelN_append (LevelN_append s22_l_6_5 s22_l_6_6) (LevelN_append s22_l_6_7 (LevelN_append s22_l_6_8 s22_l_6_9))))
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 637 = s22_d_6.length := by decide +kernel
def s22_d_7_0 : List (List Nat) := [[w2,w3,w40,w5,w4,w1],[w7,w2,w3,w0,w103,w5,w4,w1],[w2,w3,w0,w286,w5,w4,w1],[w198,w2,w3,w0,w6,w5,w4,w1],[w64,w3,w0,w5,w4,w1],[w13,w32,w3,w33,w0,w5,w4,w1],[w32,w2,w3,w0,w37,w5,w4,w1],[w32,w2,w3,w0,w17,w5,w4,w1],[w32,w2,w9,w3,w0,w4,w1],[w13,w328,w2,w3,w0,w5,w4,w1],[w328,w2,w3,w0,w5,w4,w1],[w13,w32,w106,w3,w0,w5,w4,w1],[w32,w106,w3,w0,w5,w4,w1],[w2,w105,w0,w6,w5,w4,w1],[w2,w3,w33,w0,w36,w5,w4,w1],[w8,w2,w3,w105,w0,w5,w4,w1],[w8,w2,w33,w0,w36,w5,w4,w1],[w8,w2,w105,w0,w5,w4,w1],[w2,w3,w33,w0,w28,w5,w4,w1],[w27,w2,w3,w33,w0,w5,w4,w1],[w136,w2,w10,w3,w0,w5,w4,w1],[w2,w10,w3,w212,w0,w5,w4,w1],[w13,w2,w10,w3,w33,w0,w4,w1],[w38,w2,w3,w33,w0,w5,w4,w1],[w2,w18,w3,w105,w0,w5,w4,w1],[w2,w3,w0,w288,w5,w4,w1],[w289,w2,w3,w0,w5,w4,w1],[w2,w3,w562,w0,w4,w1],[w13,w2,w3,w563,w0,w5,w4,w1],[w2,w3,w287,w0,w5,w4,w1],[w329,w2,w3,w0,w5,w76,w4,w1],[w329,w2,w3,w0,w5,w4,w1],[w2,w10,w3,w0,w213,w5,w4,w1],[w8,w2,w3,w330,w0,w5,w4,w1],[w2,w3,w0,w564,w5,w4,w1],[w8,w2,w3,w109,w0,w5,w1],[w2,w10,w3,w109,w0,w5,w1],[w13,w2,w3,w109,w0,w5,w1],[w13,w77,w35,w3,w0,w5,w4,w1],[w77,w2,w3,w0,w36,w5,w4,w1],[w77,w2,w3,w0,w28,w5,w4,w1],[w13,w77,w2,w10,w3,w0,w4,w1],[w13,w214,w2,w3,w0,w5,w4,w1],[w214,w2,w3,w0,w5,w4,w1],[w2,w102,w3,w40,w5,w4,w1],[w2,w3,w40,w6,w5,w4,w1],[w7,w2,w3,w0,w40,w5,w4,w1],[w13,w2,w3,w40,w5,w4,w1],[w7,w2,w3,w40,w5,w4,w1],[w22,w2,w3,w40,w5,w4,w1],[w290,w2,w3,w40,w5,w4,w1],[w2,w3,w40,w14,w5,w4,w1],[w2,w83,w102,w3,w5,w4,w1],[w7,w2,w83,w3,w5,w4,w1],[w22,w2,w83,w3,w5,w4,w1],[w2,w83,w3,w14,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_0 : LevelN true s22_T 7 s22_d_7_0 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 1024 [4503602826551767013,382533324318504960,6002728072808417780,10489165555126698017,547591983168818678,16095971388840521898,17732969042378103392,1725049050161604515,2179656319014665135,5617800332369802463,13969886635512684995,17353299482883436288,17564565457391051597,2616016468596547416,8697945570789588143,2045111101624646815,16999712808395928002,2432544179828231036,5919266303003204636,3101584451920230807,18257838084697361195,7349968395689186829,2171933385390302464,9809552646380048264,106790107140127183,15133265667217087849,9804649848617705473,16079836355536126420,2814170809258377840,8133311500751158049,11671834494396944196,2340778828398386945,17461667363292052017,15448558380728554402,9832569624436380434,16584832358711581017,12876548591787022673,4806240970462115936,3110668687537431688,13261894798362212485,2319324181607943664,6776543641934375006,1766947588614781253,9698893409091618583,8267017390675151018,13157658322716268373,4825758918747798178,18262342535013237807,12461776959025660024,11058995847825942913,795624728271151762,229719246522493739,18282520273774172962,2314853044455317465,2679509317965765410,17447185921014051645,2511646640125616020,3429197749194532143,3520445859592901877,11518511639674826499,17293913800365348093,12641814517119909970,9868372905504970876,5709295975872575375,8750309418120390650,8166459155101941983,12875985578920331161,6796046246784991410,3672686068836598241,2198057348272093983,1247585350184923951,10309104688338895105,5618241105503961337,2098097213618724820,16118928606140252236,17336032098973437764,673719793148543235,3436804102078070912,3672836720036923523,15122808001910869007,17461826847591466180,17523308301120646962,1279287365675857229,13903508980358918897,18162819969208812880,18095377492567822272,6160942986638218573,1496533198859738613,18095237868533222415,10092443412545613745,9799921096922967838,281505746113008833,3436804102078120176,4490985759327584387,600419187581027460,1253393086788554624,13309268641602490248,6115607489293987656,5736475581572146423,3391747843634318838,7275054113926091030,17996669985075037743,6889401171358134114,4467852418421302770,16158990093704499457,17294595950874041362,454623810300473442,6938032484096]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_1 : List (List Nat) := [[w2,w3,w565,w5,w4,w1],[w2,w3,w0,w566,w5,w4,w1],[w567,w2,w3,w0,w5,w4,w1],[w2,w102,w3,w0,w6,w5,w4,w1],[w2,w102,w0,w6,w5,w4,w1],[w8,w2,w102,w0,w5,w4,w1],[w22,w2,w102,w3,w0,w5,w4,w1],[w2,w3,w107,w5,w4,w1],[w7,w2,w176,w3,w0,w5,w4,w1],[w35,w2,w3,w0,w37,w5,w4,w1],[w35,w2,w0,w37,w6,w5,w4,w1],[w35,w2,w3,w0,w17,w5,w4,w1],[w35,w2,w24,w3,w0,w5,w4,w1],[w35,w2,w9,w3,w0,w4,w1],[w7,w35,w2,w3,w0,w14,w4,w1],[w35,w2,w46,w3,w0,w5,w4,w1],[w13,w331,w2,w3,w0,w5,w4,w1],[w331,w2,w3,w0,w5,w4,w1],[w13,w35,w175,w3,w0,w5,w4,w1],[w2,w3,w0,w14,w5,w332,w4,w1],[w2,w3,w0,w5,w332,w4,w1],[w2,w10,w93,w0,w5,w4,w1],[w2,w568,w93,w0,w5,w4,w1],[w52,w2,w6,w5,w4,w1],[w7,w52,w2,w0,w5,w4,w1],[w52,w2,w569,w0,w5,w4,w1],[w54,w2,w3,w570,w0,w4,w1],[w54,w217,w2,w3,w0,w4,w1],[w54,w292,w2,w3,w0,w4,w1],[w54,w2,w53,w3,w0,w4,w1],[w7,w216,w2,w3,w0,w5,w4],[w87,w2,w10,w3,w0,w5,w1],[w7,w87,w2,w3,w0,w5,w1],[w172,w2,w3,w6,w5,w4,w1],[w39,w2,w10,w3,w6,w5,w4,w1],[w39,w2,w10,w6,w5,w4,w1],[w7,w39,w2,w6,w5,w4,w1],[w39,w2,w3,w37,w6,w5,w4,w1],[w2,w10,w3,w177,w0,w5,w4,w1],[w2,w3,w177,w0,w5,w4,w1],[w39,w2,w10,w3,w28,w5,w4,w1],[w39,w2,w3,w28,w5,w4,w1],[w7,w39,w2,w10,w3,w0,w4,w1],[w7,w2,w88,w3,w0,w5,w4,w1],[w2,w88,w3,w0,w5,w4,w1],[w7,w39,w34,w3,w0,w5,w4,w1],[w7,w39,w2,w3,w19,w0,w5,w4],[w39,w2,w9,w3,w0,w4,w1],[w26,w10,w3,w0,w16,w5,w4,w1],[w7,w26,w3,w0,w16,w5,w4,w1],[w11,w10,w3,w0,w16,w5,w4,w1],[w7,w11,w3,w0,w16,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_1 : LevelN true s22_T 7 s22_d_7_1 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 1052 [16599848105102290917,17767141882314956421,12734115437169731273,13065712861792219826,13157658322744847154,2355585487209189552,2198365813651548513,1007822114173026372,16107361621815267784,9811233701865847936,11495695328670650692,3451281303066044926,17870352040931679760,6115672788916235549,6115671963498217613,4294462984682016254,17946564393657133317,2933433311169289501,17713184108126571825,1973176840743660829,17497011339135141403,14686765854555401501,1953167156094877361,68578678075956235,16116399080592896447,10685180397289332177,5231321244194272599,3101725223767590020,9827698604652366635,10766241208892089592,12126015056110777722,8120749550201379241,2610745564870867064,13617705999498687442,12948540463943587663,4770711101573641459,8427311547262712635,5702185118232017871,8427166443554426659,578721390644183521,7268700242416512520,11242759250546051521,6781850117554686575,14151681661866533343,5154494538264382472,10589848621288819595,10590462871898356015,3393771355308975327,1319293348820203193,9769135597656543627,7724635507849213063,8524734546482231599,17955688348908386607,10830583804309431844,7388022862066922486,12966772894990274804,17781985918258700767,1215803220152456781,1221714066778120042,8578780284653093135,17428665215366330303,16117368156447514098,8685023297050274404,2160712831767279551,4220118321364792431,18070677971649760755,8932484269791291661,17428839096829939935,8284142037847537783,12422983804794385908,14300299970923919151,9749724685063123706,12733224250861253855,17621331120363112560,13901028113861291147,12424040131277142202,4289545826750819645,11476213861480218427,12844064877494662832,4549744614500987827,12913704965518898098,4573242180892745590,17559710081802834929,17294630771502497571,13166469115213569827,1018922790931790008,4579035506557391167,16108404569380090944,16112762697821048692,17562290066110223106,9503635364083809264,2368622984235574008,10333788826626472388,13386544284471773638,11279437389900033528,17359620916647795780,11280374642617147240,4583710267694595723,13770334163252678131,11034275879640122293,13201450683126347122,5725466691735188403,8083391342717440327,12732435568531252178,4271120088418284467,16085469440176492347,6133405052791646210,3416251412542320687,1872027574081618672,10084035238311096609,16110212607786678172,6313017473244436994,8605139897070349143,1946363839728665124,17357639525545519723,207037610198800461,17357523394504472756,2472356288105361298,16096656913955086194,17883558837133889521,10240608283135037485,16074180617339536095,3313442276654039042,12810044643959037936,18138777322587365931,16103952040328936272,12734966854867529986,18138748634960476096,18117836971165044781,18412086960629764300,17511405609069562693,12337978397289294157,3007]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_2 : List (List Nat) := [[w11,w18,w3,w0,w16,w5,w1],[w11,w3,w0,w16,w14,w5,w1],[w8,w2,w3,w16,w6,w5,w4,w1],[w2,w10,w0,w16,w6,w5,w4,w1],[w7,w2,w0,w16,w6,w5,w4,w1],[w2,w3,w0,w16,w37,w5,w4,w1],[w99,w2,w3,w0,w16,w5,w4,w1],[w100,w2,w3,w0,w16,w5,w4,w1],[w2,w3,w0,w36,w16,w5,w4,w1],[w8,w2,w10,w0,w16,w5,w4,w1],[w8,w7,w2,w0,w16,w5,w4,w1],[w2,w3,w0,w16,w28,w5,w4,w1],[w2,w10,w3,w0,w231,w5,w4,w1],[w571,w2,w53,w3,w0,w5,w4,w1],[w7,w2,w10,w3,w0,w16,w4,w1],[w2,w98,w3,w0,w16,w5,w4,w1],[w27,w2,w3,w0,w16,w5,w4,w1],[w13,w2,w10,w3,w0,w16,w4,w1],[w2,w10,w3,w0,w124,w5,w4,w1],[w149,w2,w10,w3,w0,w5,w4,w1],[w7,w2,w3,w17,w16,w5,w4,w1],[w2,w3,w0,w17,w16,w5,w4,w1],[w2,w3,w17,w16,w5,w4,w1],[w7,w2,w188,w3,w16,w5,w4,w1],[w7,w2,w3,w0,w180,w5,w4,w1],[w7,w2,w572,w3,w0,w5,w4,w1],[w150,w2,w3,w0,w16,w5,w4,w1],[w2,w24,w3,w0,w16,w5,w4,w1],[w7,w2,w3,w19,w0,w16,w5,w4],[w2,w9,w3,w0,w16,w4,w1],[w7,w2,w3,w0,w124,w5,w4,w1],[w149,w7,w2,w3,w0,w5,w4,w1],[w7,w2,w3,w0,w16,w14,w4,w1],[w38,w2,w3,w0,w16,w5,w4,w1],[w22,w2,w18,w3,w0,w16,w5,w1],[w2,w46,w3,w0,w16,w5,w4,w1],[w2,w3,w42,w0,w16,w5,w4,w1],[w2,w66,w3,w0,w16,w5,w4,w1],[w2,w3,w0,w16,w5,w85,w4,w1],[w47,w2,w3,w0,w16,w5,w4,w1],[w20,w8,w2,w3,w6,w5,w4,w1],[w20,w2,w10,w0,w6,w5,w4,w1],[w20,w7,w2,w0,w6,w5,w4,w1],[w20,w13,w2,w3,w6,w5,w4,w1],[w20,w2,w3,w0,w37,w5,w4,w1],[w99,w20,w2,w3,w0,w5,w4,w1],[w20,w89,w3,w6,w5,w4,w1],[w20,w2,w10,w3,w6,w5,w4,w1],[w20,w2,w10,w6,w5,w4,w1],[w20,w7,w2,w6,w5,w4,w1],[w20,w2,w3,w37,w6,w5,w4,w1],[w20,w100,w2,w3,w0,w5,w4,w1],[w20,w2,w3,w0,w36,w5,w4,w1],[w20,w8,w2,w10,w0,w5,w4,w1],[w20,w8,w7,w2,w0,w5,w4,w1],[w20,w80,w2,w10,w3,w5,w4,w1],[w2,w10,w3,w573,w0,w5,w4,w1],[w20,w2,w10,w3,w28,w5,w4,w1],[w20,w2,w3,w0,w28,w5,w4,w1],[w20,w2,w3,w28,w5,w4,w1],[w20,w187,w2,w53,w3,w5,w4,w1],[w20,w7,w2,w10,w3,w0,w4,w1],[w20,w13,w2,w10,w3,w0,w4,w1],[w7,w294,w2,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_2 : LevelN true s22_T 7 s22_d_7_2 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 488 [17296074382784979831,402191497798328293,16133568659730850590,3315559445857957524,220096049504787976,1303546914150392031,17363510574925680385,16084418535571673174,6158489511390214292,4642931132501198583,6293763941387788034,6133445011656537936,6588486433533613312,1949493570727723344,17831254333152072927,18216932450544058925,12744913158789866025,17002890862299647473,8006008088895811759,3048359364271408880,17559780497458973168,2235283259835501133,17317753520738946550,16125505660263440941,14169695671797359268,18068366186528623543,11118814300183355693,2243287518431542463,12740661268930492355,3470059710616547760,6531590873043936479,17703895329227010640,7764132298221402701,1673646521597423701,12192769401443682,17510890335433463077,1099917927405199861,9853775788538119935,1110005121704479752,14118983702605682047,9799841950835258591,5488566300655668992,1242136739287719756,9816505014430576863,16356562766945814545,18378992490636751071,5544202168359071714,10055276573745479439,4561285456675243201,14178937873460421827,17527993208787645428,14191116822462758896,1758523648522941812,1111067490943299828,6293763935323025663,7283817106791683899,3387544966138233590,1166154086234977344,5081400819602939121,21476746412915823]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_3 : List (List Nat) := [[w20,w2,w3,w0,w17,w5,w4,w1],[w20,w7,w2,w3,w19,w0,w5,w4],[w20,w2,w9,w3,w0,w4,w1],[w20,w2,w3,w42,w0,w5,w4,w1],[w20,w2,w66,w3,w0,w5,w4,w1],[w2,w10,w96,w0,w5,w4,w1],[w2,w18,w96,w0,w5,w4,w1],[w2,w3,w179,w0,w5,w4,w1],[w2,w3,w96,w0,w14,w5,w4,w1],[w574,w2,w3,w0,w5,w4,w1],[w7,w79,w2,w0,w5,w4,w1],[w22,w79,w2,w0,w5,w4,w1],[w79,w2,w3,w0,w14,w5,w4,w1],[w295,w2,w3,w0,w5,w4,w1],[w2,w250,w18,w3,w0,w5,w4,w1],[w22,w2,w250,w3,w0,w5,w4,w1],[w2,w151,w10,w3,w0,w5,w4,w1],[w7,w2,w151,w3,w0,w5,w4,w1],[w2,w10,w3,w333,w0,w5,w4,w1],[w2,w3,w333,w0,w5,w4,w1],[w7,w23,w2,w10,w3,w0,w4,w1],[w23,w2,w98,w3,w0,w5,w4,w1],[w27,w23,w2,w3,w0,w5,w4,w1],[w7,w152,w2,w3,w0,w5,w4,w1],[w152,w2,w3,w0,w5,w4,w1],[w7,w23,w34,w3,w0,w5,w4,w1],[w7,w23,w115,w3,w0,w5,w4,w1],[w7,w23,w2,w3,w17,w5,w4,w1],[w23,w2,w3,w17,w5,w4,w1],[w150,w23,w2,w3,w0,w5,w4,w1],[w23,w2,w24,w3,w0,w5,w4,w1],[w7,w23,w2,w3,w19,w0,w5,w4],[w23,w2,w9,w3,w0,w4,w1],[w7,w23,w2,w3,w0,w14,w4,w1],[w2,w18,w3,w334,w0,w5,w4,w1],[w2,w3,w334,w0,w5,w4,w1],[w38,w23,w2,w3,w0,w5,w4,w1],[w22,w23,w2,w18,w3,w0,w5,w1],[w22,w335,w2,w3,w0,w5,w4,w1],[w335,w2,w3,w0,w5,w4,w1],[w23,w2,w46,w3,w0,w5,w4,w1],[w2,w3,w0,w14,w5,w336,w4,w1],[w2,w3,w0,w5,w336,w4,w1],[w23,w2,w3,w0,w5,w85,w4,w1],[w47,w23,w2,w3,w0,w5,w4,w1],[w8,w2,w337,w0,w5,w4,w1],[w575,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w576,w5,w4,w1],[w338,w2,w0,w6,w5,w4,w1],[w8,w2,w3,w339,w5,w4,w1],[w221,w2,w3,w0,w6,w5,w4,w1],[w221,w2,w3,w0,w5,w4,w1],[w8,w56,w2,w3,w6,w5,w4,w1],[w8,w2,w340,w3,w0,w5,w4,w1],[w2,w340,w3,w0,w5,w4,w1],[w251,w2,w3,w577,w0,w5,w4,w1],[w2,w18,w252,w0,w5,w4,w1],[w578,w2,w3,w0,w5,w4,w1],[w2,w3,w579,w0,w5,w4,w1],[w2,w3,w0,w580,w5,w4,w1],[w581,w2,w3,w0,w5,w4,w1],[w22,w251,w2,w0,w5,w4,w1],[w13,w62,w2,w3,w0,w4,w1],[w2,w3,w169,w6,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_3 : LevelN true s22_T 7 s22_d_7_3 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 1011 [17640359465804197999,3312024496424350338,14688421749226634435,12732152994109243063,17074491748198631371,8970128752830329567,14119198434008008999,4912777244162897236,9797721431788191522,16085515539202019857,4909733054870192048,18065309346491660159,11664419068916648781,12837116442931504292,987659409405686448,16079646114083521247,2615083357526634164,804784284952532546,1244212931799744529,16106271185776278367,1842291951530210370,1139275464980625487,5616297490697700689,16076338992433651707,3133655826562422850,10827412940620114773,4818643461601954665,1631479478310600713,3117299249992977914,5880660907086800598,17646279795012476963,11035021938901601293,9171942393144243570,5971537339855898616,804784287282756256,4694175258949800671,8458553363234247391,6108057522006870895,5971562776276184567,5140139435867735281,7290749011603125401,17344121587074654122,15778448727138571565,5971617386745626575,5900442486454673288,10182066740302173407,8018611718033633826,8037563954233085432,16108081558006051360,18218432126269750850,13897975346392663597,4677200277675045096,17601806733915939551,7124496007502815187,10223446715697127238,4550134116976222069,16128508283711729141,13671596057943079380,2462257088394833398,13743784072040094907,13477896112814960126,10821578583185259707,17520741923872029627,6314684804435939152,11053823003080122455,16087054349505833510,3312649175915850338,6156882564826395123,12256152104174135879,5504207163569123505,393355320247242534,12293043190301331984,7124485981166809273,17739105898185547597,2459097114835202755,8133254809334845798,10818287820407767074,2453101885902200937,8148548232749629663,11052029134667453556,4692947292258347526,8072720046668845076,8584547016979296535,1953209428140134,17816521717052453087,1690054011608827693,5959024314210162289,16070864304357826304,16491936824391761600,2830358817924072061,3110592107897263474,13042701657920560907,9377169698408584530,7608306301654095786,2486562224295611048,9824417365824645839,2466164210625829466,9806679413892000523,1004726326391822167,3101725224305299862,5225401134341360427,1228122787257858451,1743749622885849224,9819085897086699690,1735385882066746639,9180579658749505544,585828225366]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_4 : List (List Nat) := [[w341,w2,w3,w0,w6,w5,w4,w1],[w341,w2,w3,w0,w5,w4,w1],[w8,w78,w2,w3,w6,w5,w4,w1],[w8,w222,w2,w3,w0,w5,w4,w1],[w222,w2,w3,w0,w5,w4,w1],[w2,w18,w3,w342,w0,w5,w4,w1],[w2,w3,w342,w0,w5,w4,w1],[w22,w78,w2,w18,w3,w0,w5,w1],[w22,w343,w2,w3,w0,w5,w4,w1],[w343,w2,w3,w0,w5,w4,w1],[w2,w10,w3,w0,w153,w5,w4,w1],[w7,w2,w3,w0,w153,w5,w4,w1],[w8,w26,w2,w3,w6,w5,w4,w1],[w26,w2,w10,w0,w6,w5,w4,w1],[w7,w26,w2,w0,w6,w5,w4,w1],[w26,w2,w3,w0,w37,w5,w4,w1],[w99,w26,w2,w3,w0,w5,w4,w1],[w100,w26,w2,w3,w0,w5,w4,w1],[w26,w2,w3,w0,w36,w5,w4,w1],[w8,w26,w2,w10,w0,w5,w4,w1],[w8,w7,w26,w2,w0,w5,w4,w1],[w2,w10,w3,w582,w0,w5,w4,w1],[w26,w2,w3,w0,w28,w5,w4,w1],[w7,w26,w2,w10,w3,w0,w4,w1],[w13,w26,w2,w10,w3,w0,w4,w1],[w7,w2,w296,w3,w0,w5,w4,w1],[w7,w26,w34,w3,w0,w5,w4,w1],[w26,w2,w3,w0,w17,w5,w4,w1],[w7,w26,w2,w3,w19,w0,w5,w4],[w26,w2,w9,w3,w0,w4,w1],[w26,w2,w3,w42,w0,w5,w4,w1],[w26,w2,w66,w3,w0,w5,w4,w1],[w8,w11,w2,w3,w6,w5,w4,w1],[w11,w2,w10,w0,w6,w5,w4,w1],[w7,w11,w2,w0,w6,w5,w4,w1],[w11,w2,w18,w3,w0,w6,w5,w1],[w11,w2,w18,w0,w6,w5,w1],[w11,w2,w3,w0,w37,w5,w4,w1],[w99,w11,w2,w3,w0,w5,w4,w1],[w11,w2,w3,w0,w31,w6,w5,w1],[w11,w2,w3,w0,w31,w5,w1],[w11,w2,w3,w0,w6,w14,w5,w1],[w100,w11,w2,w3,w0,w5,w4,w1],[w11,w2,w3,w0,w36,w5,w4,w1],[w48,w11,w2,w3,w0,w5,w1],[w8,w11,w2,w10,w0,w5,w4,w1],[w8,w7,w11,w2,w0,w5,w4,w1],[w8,w11,w2,w18,w0,w5,w1],[w8,w11,w2,w3,w0,w14,w5,w1],[w344,w2,w53,w3,w0,w5,w4,w1],[w11,w2,w3,w0,w28,w5,w4,w1],[w7,w11,w2,w10,w3,w0,w4,w1],[w11,w2,w98,w3,w0,w5,w1],[w13,w11,w2,w10,w3,w0,w4,w1],[w15,w11,w2,w10,w3,w0,w5,w1],[w7,w583,w2,w3,w0,w5,w4,w1],[w7,w11,w34,w3,w0,w5,w4,w1],[w11,w2,w3,w0,w17,w5,w4,w1],[w7,w11,w2,w3,w84,w0,w5,w1],[w11,w2,w24,w3,w0,w5,w1],[w7,w11,w2,w3,w19,w0,w5,w4],[w11,w2,w9,w3,w0,w4,w1],[w7,w11,w2,w18,w3,w0,w5,w1],[w15,w7,w11,w2,w3,w0,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_4 : LevelN true s22_T 7 s22_d_7_4 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 634 [4920278435826570260,13225568427172762712,16107156013132051122,1257313021685789136,9770966491982680601,12139900580886054212,8277484221680520074,5902016849600634753,5225400812541810594,804784285375691159,9537117102555156777,3110592176635615048,9368176477012592651,9307268407392001794,3743042004073374449,3408655875328927623,7460056133459114799,9760695533223116917,1006387430135181191,7779916539417562989,8488432593991267039,3423569969151129842,2046827150386839227,14679416408584690722,8983538527701613767,2831625564945387243,9357109626190459015,17332152162434924079,4578810599095377741,2309696299838418419,17294729403674341378,17644979430221864904,6139350618868144908,14912790436441808807,153133420063657005,10096516245183997726,17545985510720800647,18288681442273181751,6546917974118039373,8578723996670317395,13676782098045765511,16107174335904495613,3676770040626934021,12682279616266281784,4638142155878030093,7506935089959066587,212605226319842739,4430623656527962543,12960901495325687223,15828987051521211837,14758541233803032959,4313469918471065085,8096906778621759707,17081585501200655836,6003491318514090719,423247667602467315,12014340325816937979,8707953639590590847,8120193392025170546,12165650719771300575,9194097002343378426,3313649732186668473,16100471962048787016,16074189566810913922,1576115209691319557,12740539013927148640,16071969498173929419,18288485793339524626,16954132804698887981,12966862563245744107,16072698432816402655,1004540408774441733,28757581598]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_5 : List (List Nat) := [[w7,w11,w2,w3,w0,w14,w1],[w11,w18,w3,w90,w0,w5,w1],[w11,w2,w18,w3,w0,w43,w5,w1],[w11,w2,w3,w0,w43,w5,w1],[w38,w11,w2,w18,w3,w0,w5,w1],[w38,w11,w2,w3,w0,w5,w1],[w13,w11,w2,w18,w3,w0,w5,w1],[w11,w2,w3,w42,w0,w5,w4,w1],[w11,w2,w66,w3,w0,w5,w4,w1],[w60,w11,w2,w3,w0,w5,w1],[w13,w11,w2,w3,w0,w14,w1],[w11,w3,w0,w14,w5,w196,w1],[w11,w2,w3,w0,w14,w5,w85,w1],[w47,w11,w2,w3,w0,w5,w76,w1],[w47,w11,w2,w3,w0,w5,w1],[w11,w2,w3,w0,w14,w5,w67,w1],[w11,w2,w3,w0,w5,w67,w1],[w7,w2,w3,w137,w0,w5,w4,w1],[w2,w584,w3,w0,w5,w4,w1],[w22,w345,w2,w3,w0,w5,w4,w1],[w7,w182,w2,w3,w0,w5,w4,w1],[w50,w2,w3,w5,w4,w1],[w2,w49,w3,w6,w14,w5,w4,w1],[w2,w49,w24,w3,w0,w5,w4,w1],[w2,w49,w9,w3,w0,w4,w1],[w7,w2,w49,w3,w0,w14,w4,w1],[w2,w49,w46,w3,w0,w5,w4,w1],[w2,w3,w0,w14,w5,w346,w4,w1],[w2,w3,w0,w5,w346,w4,w1],[w585,w2,w3,w0,w6,w5,w4,w1],[w138,w2,w10,w0,w6,w5,w4,w1],[w138,w2,w3,w0,w37,w5,w4,w1],[w2,w586,w3,w0,w6,w5,w4,w1],[w89,w2,w10,w0,w6,w5,w4,w1],[w89,w2,w3,w0,w37,w5,w4,w1],[w89,w2,w10,w3,w0,w5,w4,w1],[w2,w3,w0,w36,w6,w5,w4,w1],[w2,w3,w0,w41,w6,w5,w4,w1],[w8,w13,w2,w3,w6,w5,w4,w1],[w8,w15,w2,w3,w6,w5,w4,w1],[w8,w2,w3,w0,w37,w5,w4,w1],[w8,w2,w3,w0,w31,w5,w4,w1],[w8,w2,w3,w6,w14,w5,w4,w1],[w27,w2,w3,w0,w6,w5,w4,w1],[w13,w2,w10,w3,w0,w6,w4,w1],[w2,w10,w3,w0,w31,w5,w4,w1],[w2,w10,w114,w0,w6,w5,w4,w1],[w186,w2,w53,w0,w6,w5,w4,w1],[w178,w2,w53,w0,w6,w5,w4,w1],[w178,w2,w0,w6,w5,w4,w1],[w2,w98,w0,w6,w5,w4,w1],[w27,w2,w53,w0,w6,w5,w4,w1],[w27,w2,w0,w6,w5,w4,w1],[w13,w2,w10,w0,w6,w4,w1],[w15,w2,w10,w0,w6,w5,w4,w1],[w2,w10,w0,w31,w6,w5,w4,w1],[w2,w24,w0,w6,w5,w4,w1],[w2,w9,w0,w6,w4,w1],[w15,w7,w2,w0,w6,w5,w4,w1],[w7,w2,w0,w6,w14,w4,w1],[w38,w2,w3,w0,w6,w5,w4,w1],[w2,w18,w3,w0,w37,w5,w4,w1],[w38,w2,w18,w0,w6,w5,w4,w1],[w38,w2,w0,w6,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_5 : LevelN true s22_T 7 s22_d_7_5 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 871 [14898812180934439787,14824348778566790654,7763072825656459756,15809937062756314076,4224907646875786204,6772770156572280862,15796529659021636401,9767214690930303195,9213481771028295687,7728561788846815219,3313144589282874079,15895447737103801481,12943252606647400831,18283971834925231606,15856556054219382679,13343596875495781685,8680530576429167925,16130768024620611336,13343588693671019232,689064816700091612,14754034964890501248,1007422992871464508,16203912006580362302,13676112500793144116,14619805986254008013,3690697413479706098,13974019432387435383,16499691215207935485,4030983068137684559,17789464651985510623,724461354634707981,15856538428673884976,6156512496480595392,1546281778992254448,13157657922911677227,2355576137065382064,878096540683901983,82718106827367903,16098730368665796744,17296534924872774693,16083020513892346413,578714619378268066,17297097875160303662,11523073163963372125,11736108112711671284,16129354600240307980,11736130190155767008,5413826046801856450,12732981129102695458,3526735368128868785,16097512683869127035,1301546294435922098,12734396998319752770,9409497911221334706,11174470331947510031,9699444659602819343,17356707002098061863,17496353777479522320,2832852498521851288,8891277271684372113,1338138220858843428,4688576513308241857,11460152595324509081,1004626038309856277,5827401667621890591,2964002650261027835,6768997161385458813,16106476314199233043,2609237141927884272,10345033413488156962,16112522639578967549,1005501341400693426,16100102522000301935,10200610215495792368,1462701376624648945,5697738607836083679,17730496880798527773,17602472323034468138,16118116941341633325,17356801555526916848,16946476082148077851,1656006207081935071,4774450500348866783,4289779093922749339,4759732872105643119,18193235569770625295,1156349780568267611,10446586650719116785,17356735584930946952,15347510113749904892,1093496061668749602,16072781856132751614,10448128892889594127,3314314850687180731,17424223745977006979,10444381612687707181,3312695623164694363,12834796268525522780,10101006305928919844,6697417681963982427,1108155188780909279,17705355894094625174,16658238255651831648,13278264889998446459,2981705890731242933,84830729164243440,11843901806032100201,5752488847875524737,17527926590524068093,17946582793420238643,12100465688014634]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_6 : List (List Nat) := [[w13,w2,w18,w0,w6,w5,w4,w1],[w2,w18,w0,w37,w6,w5,w4,w1],[w2,w46,w0,w6,w5,w4,w1],[w13,w22,w2,w0,w6,w5,w4,w1],[w13,w2,w42,w0,w6,w5,w4,w1],[w13,w2,w131,w0,w6,w5,w4,w1],[w2,w66,w0,w6,w5,w4,w1],[w60,w2,w3,w0,w6,w5,w4,w1],[w2,w3,w58,w0,w6,w5,w4,w1],[w13,w2,w3,w0,w37,w6,w4,w1],[w13,w2,w3,w0,w31,w5,w4,w1],[w55,w13,w2,w3,w0,w5,w4,w1],[w13,w2,w3,w0,w6,w14,w4,w1],[w12,w3,w0,w6,w5,w4,w1],[w21,w3,w0,w6,w5,w4,w1],[w15,w2,w3,w0,w37,w5,w4,w1],[w99,w15,w2,w3,w0,w5,w4,w1],[w15,w2,w3,w0,w31,w6,w5,w1],[w15,w2,w3,w0,w31,w5,w1],[w2,w3,w0,w347,w6,w5,w4,w1],[w228,w2,w3,w0,w6,w5,w4,w1],[w2,w3,w0,w37,w31,w5,w4,w1],[w228,w2,w3,w0,w5,w4,w1],[w587,w3,w0,w5,w4,w1],[w2,w3,w0,w51,w5,w4,w1],[w2,w3,w0,w51,w5,w1],[w2,w3,w0,w71,w4,w1],[w348,w2,w3,w0,w6,w5,w4,w1],[w48,w2,w3,w0,w31,w5,w4,w1],[w2,w3,w0,w347,w31,w5,w4,w1],[w348,w2,w3,w0,w31,w5,w4,w1],[w120,w3,w0,w5,w4,w1],[w2,w3,w0,w6,w5,w67,w4,w1],[w2,w3,w0,w14,w5,w248,w4,w1],[w69,w2,w3,w0,w6,w5,w4,w1],[w69,w2,w3,w0,w5,w76,w4,w1],[w69,w2,w3,w0,w5,w4,w1],[w2,w95,w3,w0,w36,w5,w4,w1],[w8,w2,w588,w3,w0,w5,w4,w1],[w8,w7,w2,w95,w0,w5,w4,w1],[w7,w2,w95,w3,w0,w5,w4,w1],[w94,w2,w3,w0,w36,w5,w4,w1],[w8,w589,w2,w3,w0,w5,w4,w1],[w8,w144,w2,w3,w0,w5,w1],[w8,w7,w94,w2,w0,w5,w4,w1],[w2,w3,w0,w301,w5,w4,w1],[w100,w15,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w36,w41,w5,w4,w1],[w8,w22,w2,w0,w36,w5,w4,w1],[w8,w13,w2,w3,w0,w36,w4,w1],[w8,w2,w3,w0,w349,w5,w4,w1],[w181,w8,w2,w3,w0,w5,w4,w1],[w8,w2,w3,w0,w36,w14,w4,w1],[w22,w2,w3,w0,w36,w5,w4,w1],[w15,w2,w3,w0,w36,w5,w4,w1],[w181,w2,w3,w0,w5,w4,w1],[w108,w3,w0,w5,w4,w1],[w48,w13,w2,w3,w0,w5,w4,w1],[w8,w7,w2,w0,w41,w5,w4,w1],[w8,w15,w2,w3,w0,w41,w5,w1],[w350,w8,w2,w3,w0,w5,w4,w1],[w7,w2,w3,w0,w41,w5,w4,w1],[w55,w2,w3,w0,w41,w5,w4,w1],[w13,w2,w3,w0,w41,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_6 : LevelN true s22_T 7 s22_d_7_6 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 795 [1805895475524518623,16304406132335087856,18082198446838804241,2806350666485592743,3313225320731898479,7000363098772029981,8428250300946532,579569145846455793,2517744047474483474,4756877487191749298,16072818640379550498,7568415253121818709,96228609379177999,3310146181115609902,5034957716649791483,9154988311368343302,17308181697810951420,2162666665786811741,14041942212542859015,6772628646540357104,8140769656680476788,6187667920629135119,15194992714209784310,18060119772109811189,141957807274408130,7852820758848427487,2305998237653934658,6849182328987189250,16096133420727016973,4752039438566095873,18231098907624689887,11215473734993709925,15560696140674848118,3107678041189561951,7345571511570657835,9360413105360014859,8277430671816123998,3038249892268996853,17941795381487008302,802319779765288463,2441146613378001707,17524315052125851422,6187942787020939232,2441146613379247613,3314103066805800926,2203370590074126142,16123218700007529995,3311960878591226930,2164850631559536462,18137933999826169314,2441150997986004269,1100670462014269857,16109756272366923625,6772674008209095253,16286421828666324566,17870432890119522317,16122374271604334125,10444430354621171813,12732039655459873010,17415435439712382457,2157479581520668253,17601455124762679057,11067385937487020419,3432511074017993439,1287935077664338612,2386329536148549106,14042087247952672831,1233411059492134395,5841695456286425311,13897960022360787312,15446768963996815983,16599691059639179013,16084621421436307217,1597948791256220402,986296016857924050,15793892985880633307,13177803393234662879,8493748555364544525,17426593502464215489,1880839388598034244,16077883613717036961,12876548559240521458,17543173867272016096,16071553117860101933,4906972085288941173,1342830385918448095,1707173905211789791,16118152106232680481,8336017116573477874,8018363029327124309,3110598318793253565,1144182048772136433,16001342136877045502,16104881615521480832,6773117932947766514,17323386691155134647,18335807573995997021,17377596645382944605,1287924106841567293,9646606076829097737,17750359749756454930,38625]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_7 : List (List Nat) := [[w15,w2,w3,w0,w41,w5,w1],[w2,w3,w0,w349,w41,w5,w4,w1],[w350,w2,w3,w0,w41,w5,w4,w1],[w8,w80,w2,w3,w14,w5,w4,w1],[w8,w27,w2,w0,w5,w4,w1],[w8,w13,w2,w10,w0,w4,w1],[w8,w15,w2,w10,w0,w5,w4,w1],[w8,w2,w24,w3,w0,w5,w4,w1],[w8,w2,w9,w3,w0,w4,w1],[w8,w7,w2,w3,w0,w14,w4,w1],[w8,w7,w184,w2,w0,w5,w4,w1],[w8,w184,w2,w0,w5,w4,w1],[w8,w7,w2,w34,w0,w5,w4,w1],[w8,w7,w115,w2,w0,w5,w4,w1],[w8,w150,w2,w0,w5,w4,w1],[w8,w7,w2,w84,w0,w5,w4,w1],[w8,w2,w24,w0,w5,w4,w1],[w8,w7,w2,w19,w0,w5,w4],[w8,w2,w9,w0,w4,w1],[w8,w15,w7,w2,w0,w5,w4,w1],[w8,w7,w2,w0,w14,w4,w1],[w8,w38,w2,w0,w5,w4,w1],[w8,w13,w2,w18,w0,w5,w4,w1],[w8,w2,w46,w3,w0,w5,w4,w1],[w8,w22,w2,w46,w0,w5,w4,w1],[w8,w2,w46,w0,w5,w4,w1],[w8,w13,w22,w2,w0,w5,w4,w1],[w8,w13,w2,w42,w0,w5,w4,w1],[w8,w2,w42,w0,w5,w4,w1],[w8,w13,w2,w131,w0,w5,w4,w1],[w8,w60,w2,w3,w0,w5,w4,w1],[w8,w2,w3,w58,w0,w5,w4,w1],[w8,w13,w2,w3,w0,w14,w4,w1],[w8,w12,w3,w0,w5,w4,w1],[w8,w21,w3,w0,w5,w4,w1],[w8,w2,w3,w0,w5,w161,w4,w1],[w2,w3,w0,w14,w5,w161,w4,w1],[w2,w3,w0,w5,w161,w4,w1],[w249,w2,w3,w0,w5,w76,w4,w1],[w8,w2,w3,w0,w5,w67,w4,w1],[w2,w199,w10,w3,w0,w5,w4,w1],[w2,w18,w3,w92,w0,w5,w4,w1],[w162,w2,w3,w0,w5,w4,w1],[w2,w18,w3,w92,w0,w4,w1],[w2,w10,w3,w101,w0,w5,w4],[w162,w2,w3,w101,w0,w5,w4],[w229,w2,w3,w101,w0,w5,w4],[w2,w3,w92,w0,w76,w4,w1],[w2,w10,w3,w230,w0,w5,w4,w1],[w80,w27,w2,w3,w0,w5,w4,w1],[w80,w38,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w14,w5,w351,w4,w1],[w2,w3,w0,w5,w351,w4,w1],[w2,w3,w114,w0,w28,w5,w4,w1],[w27,w2,w3,w590,w0,w5,w4,w1],[w225,w2,w10,w3,w0,w5,w4,w1],[w2,w10,w3,w591,w0,w5,w4,w1],[w2,w10,w3,w0,w592,w5,w4,w1],[w2,w10,w3,w226,w0,w5,w1],[w186,w2,w3,w0,w111,w5,w4,w1],[w219,w2,w10,w3,w0,w5,w4,w1],[w27,w2,w3,w0,w111,w5,w4,w1],[w2,w10,w3,w0,w122,w5,w4,w1],[w75,w2,w53,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_7 : LevelN true s22_T 7 s22_d_7_7 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 967 [2164570170365837568,10864360662223593674,1256241631454021110,12619401165570066561,18338458617459460852,14166517009230376778,13237245870651783615,18430133735585526967,16100436787294068797,2160194086961743875,17420523777982172641,2045111103127297837,815219696884367906,2471099753367804699,2644206862548999243,17375275441442648651,2094756675329192221,18263749743197938824,16118451232084848925,17924394680735297297,4911212974676355165,16134130419077654514,15542441687246646405,2157822372462337521,16069439373564960514,17370997908344947842,18221810168432037856,1953192457054359613,2644361052678012402,3352330846350864971,17421244785651189215,15052355909308911405,4463562096304202273,6769776513855146784,10605410955032206617,17731761697912569787,13192133049653614637,10799382872384986036,16121656578690639030,16123236250653342483,2283393148952464659,1246172310320931068,9430331950183339087,9470807322012399542,16037292934086857800,9430331992079067377,4693278478321009911,143228285652767711,3324835467518958953,15141628759318275039,16713159638465202305,12104126711614799487,2099279820884156895,4936620438449296934,3611308773822702658,3611310902537764338,15137183453504872927,17451201780847347817,2584821042848530221,14141933908047820432,9164245154557604623,6768966362055249165,11470113503806606663,17297222119204974598,17321475258990938205,17345596402703546973,860996155055509293,16100921856808054835,9240805942603155573,10799447591940330463,6293684890694919274,2099843399345773853,17659141226398884319,11144608739727004221,17700799217694092043,1005517535957447197,6270454482360880965,18043627747975958864,12982507920873187933,3099614587181744818,10537842586096503595,2237709228764499440,613530452626187,14970567694934179170,17302867162395702982,7201451983247542877,2157827008279655999,2572160984695111842,267626781831079618,18208341820325662,13593516707063938548,4463068035239837920,49743352891637938,7201860806286248715,795806997234846572,823272928896230367,14781904358060270047,4463261529687504582,17781051560959175699,7834677813499000386,3316549282916378079,4662878245796974700,2584885964826454559,3260804949417632252,18024495584115912553,8462275330629295971,4612268854337400837,2440670144369370694,3110592726532496893,4274828588279524619,17320662130572682357,5998219075398886205,4277848426111774200,17112217338759132639,275620992914751191,16811774522569536479,18280362881204301297,10733537910238826388,16107114547276887007,13083869475040522289,16099064601577072451,17398239201126971955,814485207903046422,10459810106717807537,1606630902]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_8 : List (List Nat) := [[w303,w2,w3,w0,w28,w5,w4,w1],[w2,w3,w0,w28,w231,w5,w4,w1],[w304,w2,w3,w0,w111,w5,w4,w1],[w219,w2,w3,w0,w28,w5,w4,w1],[w22,w2,w3,w0,w28,w5,w4,w1],[w15,w2,w3,w0,w28,w5,w4,w1],[w2,w3,w0,w122,w28,w5,w4,w1],[w2,w3,w0,w122,w5,w4,w1],[w75,w2,w3,w0,w111,w5,w4,w1],[w75,w2,w3,w0,w5,w4,w1],[w2,w593,w53,w3,w0,w5,w4,w1],[w2,w10,w3,w594,w0,w5,w4],[w2,w10,w3,w595,w0,w5,w4,w1],[w187,w27,w2,w3,w0,w5,w4,w1],[w2,w10,w3,w0,w17,w4,w1],[w7,w183,w2,w3,w0,w4,w1],[w7,w2,w10,w3,w59,w0,w4,w1],[w15,w7,w2,w10,w3,w0,w4,w1],[w2,w3,w0,w297,w5,w4,w1],[w2,w352,w53,w3,w0,w5,w4,w1],[w2,w10,w3,w0,w596,w5,w4,w1],[w27,w2,w352,w3,w0,w5,w4,w1],[w344,w27,w2,w3,w0,w5,w4,w1],[w306,w27,w2,w3,w0,w5,w4,w1],[w27,w2,w3,w0,w129,w5,w4,w1],[w2,w3,w0,w129,w5,w4,w1],[w75,w27,w2,w3,w0,w5,w4,w1],[w27,w2,w307,w3,w0,w5,w4,w1],[w13,w183,w2,w3,w0,w4,w1],[w2,w165,w10,w3,w0,w5,w4,w1],[w2,w10,w3,w0,w73,w5,w4,w1],[w13,w22,w2,w10,w3,w0,w4,w1],[w13,w15,w2,w10,w3,w0,w4,w1],[w2,w10,w3,w0,w130,w5,w4,w1],[w2,w10,w3,w0,w353,w5,w4,w1],[w2,w3,w0,w353,w5,w4,w1],[w2,w10,w0,w354,w5,w4,w1],[w15,w12,w10,w3,w0,w5,w4,w1],[w2,w12,w10,w3,w0,w5,w4,w1],[w12,w10,w3,w0,w5,w4,w1],[w15,w21,w10,w3,w0,w5,w4,w1],[w21,w10,w3,w0,w5,w4,w1],[w233,w15,w2,w3,w0,w5,w4,w1],[w2,w10,w3,w597,w0,w5,w4,w1],[w75,w15,w2,w3,w0,w5,w4,w1],[w2,w34,w3,w0,w17,w5,w4,w1],[w2,w34,w3,w84,w0,w5,w4,w1],[w2,w34,w3,w19,w0,w5,w4],[w234,w7,w2,w3,w0,w5,w4,w1],[w7,w2,w235,w3,w0,w5,w4,w1],[w125,w2,w3,w0,w29,w5,w4,w1],[w125,w2,w9,w3,w0,w4,w1],[w7,w2,w3,w0,w197,w5,w4,w1],[w2,w24,w3,w0,w29,w5,w4,w1],[w2,w9,w3,w0,w29,w4,w1],[w7,w148,w2,w3,w0,w5,w4,w1],[w7,w2,w3,w59,w17,w5,w4,w1],[w15,w7,w2,w3,w17,w5,w4,w1],[w7,w2,w3,w0,w163,w5,w4,w1],[w57,w117,w2,w3,w0,w5,w4,w1],[w167,w2,w3,w0,w17,w5,w4,w1],[w2,w3,w0,w17,w180,w5,w4,w1],[w220,w2,w3,w0,w29,w5,w4,w1],[w148,w2,w3,w0,w17,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_8 : LevelN true s22_T 7 s22_d_7_8 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 824 [4463119361780199739,17821656276455520211,8914276241930285885,17700041500368253919,3593665451996990301,2611508632753355553,11887993678308786081,17687166458782664159,11885458617690861476,4547613037454115807,18244032546733207743,18060347047891915837,6288115177705391165,17488078474425130837,4917357506985956413,16078728020586343775,7818389780889096753,4878440782529039212,16069021720036123103,7798892622373111749,7823893806253727502,17621562731460690235,4890728950300801697,4463266084553728506,7360719066780079300,8872694582867785369,16446567643337962130,6769307789387842527,13914317887591540396,16115500014584591813,12615216967022747731,3458188635917336053,10965695886391706352,11887901466192593169,3416426951243686111,17657254227920288429,4465089375853586229,13105349781225147189,8445934516104355319,16088333388324155615,6869735316430828883,16094763292599647667,6043561653318841939,8463552593599389511,2159832123068520981,12802069738784153376,3888950496562688688,17965949166299067359,814335830574101719,9828479286383861606,18280919425230455961,12849710051207438397,17582127572838596083,4464392082408149789,5526010295968063413,10706592813832415634,17481040406915311348,9273671054901881554,2460356138175230904,4256437103302734447,16644863518032106043,5984111683869859821,14637082337575255379,16095537273371877270,4466285764161696355,17500728933238050118,13182945883344711431,18425034362595365407,2243344221611061309,13182633203002634450,9139778254595777503,2611507726916718317,3735369014244340447,18388041109783901139,16072908330651028525,6043673466277917267,18036697653251633404,4563903430629734237,16072324464173332511,6248835602423086675,13079094705606877067,9673157692263771638,18042510368553689771,16099232225188368429,12804209494596463746,4590924986803246064,17379327456470309733,8659300440493907730,13131919473942716196,3593738628384850508,9447983458501934583,3163180048501241687,18136588452791786338,9001547201184069181,2864416764808862475,795866634218502082,15437773338760461810,3235237730291033408,15956152887847871967,8349618793459347640,3312290922916953586,2260235018370514117,1973691401308598859,1955207798248747446,17447140815989852962,4463261536988657469,12803938747455105943,4464553269354606769,2455103078386491366,16140441456285597172,13203975911694531633,17717111584888971074,16073168936841677605,11483598586833141297,2932590192087916429,5453681015503959435,9183929265592989151,8520236512300651231,4465307133305314807,1005955685524081416]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_9 : List (List Nat) := [[w2,w18,w3,w0,w17,w5,w4,w1],[w2,w3,w59,w17,w5,w4,w1],[w15,w2,w3,w0,w17,w5,w4,w1],[w15,w2,w3,w17,w5,w4,w1],[w2,w3,w0,w163,w17,w5,w4,w1],[w2,w3,w0,w163,w5,w4,w1],[w57,w2,w3,w0,w29,w5,w4,w1],[w57,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w17,w14,w4,w1],[w2,w97,w24,w3,w0,w5,w4,w1],[w2,w97,w9,w3,w0,w4,w1],[w7,w2,w3,w598,w0,w5,w4,w1],[w7,w238,w2,w3,w0,w5,w4,w1],[w15,w7,w2,w188,w3,w5,w4,w1],[w2,w3,w0,w174,w5,w4,w1],[w2,w141,w3,w0,w4,w1],[w2,w9,w24,w3,w0,w4,w1],[w7,w2,w3,w599,w0,w5,w4,w1],[w7,w2,w3,w0,w311,w5,w4,w1],[w7,w2,w3,w84,w59,w0,w5,w1],[w2,w24,w3,w223,w0,w5,w4,w1],[w298,w2,w24,w3,w0,w5,w4,w1],[w2,w312,w24,w3,w0,w5,w4,w1],[w2,w24,w3,w0,w91,w5,w4,w1],[w2,w3,w0,w91,w5,w4,w1],[w57,w2,w24,w3,w0,w5,w4,w1],[w600,w2,w3,w84,w0,w5,w4,w1],[w2,w24,w3,w59,w0,w5,w1],[w7,w601,w2,w3,w19,w0,w5,w4],[w7,w2,w3,w19,w310,w0,w5,w4],[w159,w7,w2,w3,w19,w0,w5,w4],[w7,w602,w2,w3,w19,w0,w5,w4],[w7,w2,w603,w3,w19,w0,w5,w4],[w7,w2,w3,w19,w0,w314,w5,w4],[w604,w117,w2,w9,w3,w0,w4,w1],[w237,w7,w2,w3,w19,w0,w5,w4],[w7,w2,w3,w605,w19,w0,w5,w4],[w126,w7,w2,w3,w19,w0,w5,w4],[w7,w2,w3,w19,w59,w0,w5,w4],[w15,w7,w2,w3,w19,w0,w5,w4],[w2,w9,w3,w158,w0,w4,w1],[w159,w2,w3,w19,w0,w5,w4],[w2,w9,w3,w0,w160,w4,w1],[w237,w2,w3,w19,w0,w5,w4],[w126,w2,w3,w19,w0,w5,w4],[w2,w9,w18,w3,w0,w4,w1],[w2,w9,w3,w59,w0,w4,w1],[w15,w2,w9,w3,w0,w4,w1],[w7,w2,w3,w90,w0,w5,w4,w1],[w7,w2,w3,w0,w43,w5,w4,w1],[w7,w2,w3,w0,w232,w5,w4,w1],[w2,w3,w0,w232,w5,w4,w1],[w7,w2,w3,w0,w130,w5,w4,w1],[w189,w7,w2,w0,w5,w4,w1],[w239,w15,w2,w3,w0,w5,w4,w1],[w7,w313,w2,w3,w0,w5,w4,w1],[w57,w15,w2,w3,w0,w5,w4,w1],[w15,w7,w12,w3,w0,w5,w4,w1],[w7,w2,w12,w3,w0,w5,w4,w1],[w7,w12,w3,w0,w5,w4,w1],[w15,w7,w21,w3,w0,w5,w4,w1],[w7,w21,w3,w0,w5,w4,w1],[w38,w2,w3,w90,w0,w5,w4,w1],[w2,w18,w3,w606,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_9 : LevelN true s22_T 7 s22_d_7_9 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 1059 [10020581598152459231,2464466426055960502,16107984723405325279,18063128018594194307,18172552064404492397,11702671756410995485,9502497923608063023,16071933664523992568,10055243441859865475,18393791422688730931,9502545864530452282,3593655886497521580,15130626066492373757,11719002046462559967,7923689264278131186,4463263711263207328,4466144067918946280,4465059674601021256,12876203759926334729,16098563574474202898,16074106496020774275,11520487191087018305,17883228005802061304,5449652376881395215,13449557320622270027,15490849194553074097,4463092380136771058,13242152868491883593,1955232604135070203,18356315505002986254,10655247454427623789,13300220119540181943,16079009487682293936,17551617416224580118,11042248108885881885,3311578249177199535,4774419741360185218,17769353788201001506,6967828045636807365,16103907093697913374,16581728126966347106,2227995588872314409,3312338787412762123,12805452692069542824,16121516338190577150,1948689453127957651,10655272632111467291,18065529559623712445,4465708356822062109,16075385522798664681,7922782683240481046,2161699092682675857,10169868402244575092,14957544153927986677,15374829496230947027,17300260218775721720,4797423263161780797,18415033434882810847,2971809983024998701,7608542390562389519,12732430478697751263,4464348343198331570,18064565093073674039,2801024199033590813,11808284419920682817,16209265341221429493,18306887217112038898,12734166394650817248,16564123147474764016,1973169390085124349,17379216902871691698,17879153057613179453,6578381577782300624,1955039707342763487,3526800867920583515,1953206674848947019,4568688477085571874,12804362778903298757,4463400779523404321,2605014772396874937,16074179672302023999,17988466702288890390,18132582447000485725,8963941641047367425,1955044692994802150,3313438848790048242,16999467894891077554,16190917507800227819,17883525302340166064,7039608164319216237,16105700067385735215,12733979674211643616,1004500714345213424,14637507464399150862,13167230522580745719,1431963654792077163,16950209750956188087,17343839012426014699,17417723596506390402,816261703061873235,4568431166058055182,17671900010115961589,16105699859176033107,12835742925944911795,16092326793617019633,1012009957170869427,16099293279807398111,795830962200901907,8978838390622433583,7040895529335790620,13482839666977860379,12835753765937810210,14680529495868291886,3148610680793587559,16986376224523664156,16936660626636127211,18103906125601356558,17852765760635585503,7005031720251960381,12974795673413886492,3314288444350509488,16986365299282599769,7925281871193650446,4746583005134938467,5287814436928024608,8184209163198419935,16446870127913813365,3434775307269350048,18239527847594209468,3482729642097655619,13274043053849585375,9529363447789248282,4558755869125317704,5738551246005616116,17549453816863081716,17385828611064717265,4746726897375730749,495388208785931774,16132167385392889332,9502431404888098243,6134840830220815624,7925438796558386911,17679658652612520899,16120421492416414829,11042259486596003203,5040429993653808896,18060524185349911071,14114224323815726881,12664471753096296125,6865159422523531477,5106807940792001012,16100914816930307845,508749490877595190,2683565579573822431,2302182938666822637,17540956704131117287,16127739887810977387,7778560083993096787,16083927900008427371,15426679063106681921,16115836726136740530,1860]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_10 : List (List Nat) := [[w38,w2,w3,w0,w43,w5,w4,w1],[w2,w18,w3,w0,w355,w5,w4,w1],[w356,w2,w18,w3,w0,w5,w4,w1],[w13,w2,w3,w0,w43,w5,w4,w1],[w2,w3,w0,w355,w43,w5,w4,w1],[w356,w2,w3,w0,w43,w5,w4,w1],[w2,w18,w3,w240,w0,w5,w4,w1],[w2,w18,w3,w240,w0,w4,w1],[w190,w38,w2,w3,w0,w5,w4,w1],[w2,w18,w3,w0,w154,w5,w4,w1],[w38,w2,w18,w3,w607,w0,w5,w4],[w2,w30,w18,w3,w0,w4,w1],[w2,w3,w0,w154,w5,w4,w1],[w2,w30,w3,w0,w4,w1],[w2,w165,w18,w3,w0,w5,w1],[w22,w2,w18,w3,w139,w0,w5,w1],[w13,w22,w2,w18,w3,w0,w5,w1],[w2,w18,w3,w0,w357,w5,w4,w1],[w2,w3,w0,w357,w5,w4,w1],[w2,w18,w0,w166,w5,w4,w1],[w13,w2,w3,w127,w0,w5,w4,w1],[w2,w18,w3,w127,w0,w5,w4,w1],[w2,w3,w127,w0,w5,w4,w1],[w13,w2,w608,w3,w0,w5,w4,w1],[w13,w2,w18,w3,w0,w81,w5,w1],[w2,w18,w3,w58,w0,w5,w1],[w2,w165,w46,w3,w0,w5,w4,w1],[w22,w2,w241,w3,w5,w4,w1],[w72,w22,w2,w3,w5,w4,w1],[w22,w2,w609,w3,w0,w5,w4,w1],[w72,w2,w3,w5,w4,w1],[w2,w46,w3,w0,w73,w5,w4,w1],[w22,w2,w3,w0,w358,w5,w4,w1],[w359,w22,w2,w3,w0,w5,w4,w1],[w13,w2,w3,w0,w73,w5,w4,w1],[w2,w3,w0,w358,w73,w5,w4,w1],[w359,w2,w3,w0,w73,w5,w4,w1],[w2,w242,w46,w3,w0,w5,w4,w1],[w22,w610,w2,w3,w0,w5,w4,w1],[w22,w2,w3,w0,w110,w5,w4,w1],[w13,w22,w2,w46,w3,w0,w4,w1],[w2,w3,w0,w110,w5,w4,w1],[w22,w2,w3,w0,w360,w5,w4,w1],[w2,w3,w0,w360,w5,w4,w1],[w361,w22,w2,w0,w5,w4,w1],[w13,w128,w2,w3,w0,w5,w4,w1],[w22,w128,w2,w3,w0,w5,w4,w1],[w128,w2,w3,w0,w5,w4,w1],[w13,w323,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w611,w5,w4,w1],[w2,w3,w0,w612,w5,w4,w1],[w2,w106,w3,w42,w0,w5,w4,w1],[w2,w106,w131,w3,w0,w5,w4,w1],[w13,w319,w2,w3,w0,w5,w4,w1],[w13,w320,w2,w3,w0,w5,w4,w1],[w362,w2,w3,w363,w0,w5,w4,w1],[w362,w2,w66,w3,w0,w5,w4,w1],[w13,w2,w3,w613,w0,w5,w4,w1],[w13,w321,w2,w3,w0,w5,w4,w1],[w13,w243,w2,w3,w0,w5,w1],[w2,w66,w3,w363,w0,w5,w4,w1],[w2,w3,w42,w0,w81,w5,w4,w1],[w13,w2,w3,w155,w0,w5,w4,w1],[w2,w3,w155,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_10 : LevelN true s22_T 7 s22_d_7_10 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 848 [7923079718496093151,17867064032263336404,5106990898715947302,10877439880092318830,6259732986044282873,16077709250781988592,18045854789281419601,8054076465095928413,18168961255987757060,5002919726972884703,16085840619770385108,16083794580402468563,1821939008234452566,17420986230950262317,16135126550163811389,17424073687677298578,13740985849902533949,16941657988130915264,9884835068199246862,17408965517388452241,6967828045636803013,13969915486116211759,16104012646814173129,2164992468509965154,14898716585332166118,17200307128936513009,9382652453514764464,9847747558803452467,2635359213515801139,7030563928082314618,50299017835980441,15344369082824655664,1139347570152250703,18429537997345478442,15267002166057693501,3101619644889076805,5899457255315540779,11991187302741515762,17441069930807558246,16078045008172625213,16072553165067516883,18290207862652358691,288301110066081085,14831443863217764800,11920458444745710601,9261653217803618272,17636346688975144272,5536452215021825341,3605136760898279135,16717505738558267257,4464726973141123076,17870429343161732261,37367881373875549,5637930468565204472,4638212769395599071,10324786220965503081,11054482377955807840,15278732859488034959,5108172030918731413,16097925413047967218,4464706140554261987,6293502234887070226,16584832389942915807,12735968201128712481,6293527931941597874,11630992440095777956,1311393063975455514,797673689264160938,6159468396801032203,12255589005890005527,16077056756595994801,2159566042450227747,6289687126163447685,10814290742731210839,15199661022409073257,10172757356861271,5767751211647330710,391908100588168159,9096698539586871061,7595571319132923537,9752393732688068080,830645328271725023,18037443297770690439,5879007251742303853,16419933482940429954,31581340287933210,18294712250486619591,18286268282064338963,798247911372877843,729270737149407787,5899546724202176354,8464919999116145057,16078592473158347509,7608349779520791331,47968881442]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_11 : List (List Nat) := [[w15,w2,w3,w42,w0,w5,w4,w1],[w2,w3,w42,w0,w14,w4,w1],[w2,w66,w3,w58,w0,w5,w4,w1],[w13,w156,w2,w3,w0,w5,w4,w1],[w156,w2,w3,w0,w5,w4,w1],[w15,w2,w66,w3,w0,w5,w4,w1],[w614,w3,w0,w5,w4,w1],[w13,w2,w3,w0,w615,w5,w4,w1],[w164,w13,w2,w3,w0,w5,w4,w1],[w13,w15,w2,w3,w0,w81,w5,w1],[w2,w322,w3,w58,w0,w5,w4,w1],[w2,w3,w58,w0,w191,w5,w4,w1],[w164,w2,w3,w0,w81,w5,w4,w1],[w616,w2,w3,w58,w0,w5,w4,w1],[w15,w2,w3,w58,w0,w5,w1],[w13,w12,w3,w0,w5,w4,w1],[w13,w21,w3,w0,w5,w4,w1],[w47,w224,w2,w3,w0,w5,w4],[w48,w12,w3,w0,w5,w4,w1],[w55,w12,w3,w0,w5,w4,w1],[w60,w12,w3,w0,w5,w4,w1],[w146,w12,w3,w0,w5,w4,w1],[w123,w12,w3,w0,w5,w4,w1],[w309,w12,w3,w0,w5,w4,w1],[w48,w21,w3,w0,w5,w4,w1],[w55,w21,w3,w0,w5,w4,w1],[w60,w21,w3,w0,w5,w4,w1],[w55,w48,w2,w3,w0,w5,w4,w1],[w48,w15,w2,w3,w43,w5,w4,w1],[w15,w2,w3,w0,w244,w5,w4,w1],[w48,w15,w2,w3,w0,w41,w5,w1],[w48,w60,w2,w3,w0,w5,w4,w1],[w55,w15,w2,w3,w73,w5,w4,w1],[w15,w2,w3,w0,w246,w5,w4,w1],[w55,w15,w2,w3,w0,w31,w5,w1],[w55,w60,w2,w3,w0,w5,w4,w1],[w15,w2,w3,w192,w0,w5,w4,w1],[w15,w2,w193,w3,w0,w5,w4,w1],[w60,w15,w2,w3,w5,w67,w4,w1],[w60,w15,w2,w3,w0,w81,w5,w1],[w2,w3,w0,w5,w196,w85,w4,w1],[w47,w2,w3,w0,w5,w4,w173,w1],[w2,w324,w3,w0,w14,w5,w4,w1],[w285,w2,w3,w0,w14,w5,w4,w1],[w47,w2,w3,w0,w5,w4,w194,w1],[w2,w3,w0,w5,w85,w67,w4,w1],[w132,w2,w3,w0,w5,w4,w194,w1],[w247,w2,w3,w0,w14,w5,w4,w1],[w247,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w157,w5,w76,w4,w1],[w47,w2,w3,w0,w70,w76,w4,w1],[w2,w3,w0,w14,w5,w118,w4],[w47,w2,w3,w0,w5,w4,w112,w1],[w47,w132,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w157,w5,w4,w1],[w2,w3,w0,w70,w4,w1],[w2,w195,w3,w0,w14,w5,w4,w1],[w364,w2,w3,w0,w14,w5,w4,w1],[w2,w195,w3,w0,w5,w67,w4,w1],[w2,w3,w0,w5,w67,w248,w4,w1],[w249,w2,w3,w0,w5,w4,w112,w1],[w364,w2,w3,w0,w5,w67,w4,w1],[w2,w3,w121,w0,w5,w76,w4,w1],[w2,w121,w0,w5,w76,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_11 : LevelN true s22_T 7 s22_d_7_11 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 935 [4652954122535891935,17730503203507056435,11988853141572829757,189176226112451002,5899540961129621215,8544159584411841191,10829415817811728213,5899446316912284009,16073649241968946680,5837210661121029363,17870426146391196414,6802696230836510241,10809379108924033032,11989125632934191126,16075304063183221353,6926548441042462451,16076957726671761670,20105609682812006,12684964016667226847,11580194976935489536,9155604702608425776,2234684678467972604,13059860439389494482,31756228480782349,12478896172243561975,3387606184750118623,4463596039833612799,18387948819242749893,12734069649073889136,16081406618943800384,3173642744580191606,15649441708747131692,717162803386524127,4463277503465321439,16086291568386706901,681978468605189616,17298312833107484478,16072517334982459469,16108581951531512068,1081118370148700742,17511367358083960583,22603697882094653,2291713331051908592,3459702770982927874,3494879007530312671,6372027073343905539,7196471096093499221,7926289022963170802,16082357934407081876,3675095960361425603,5106994351257439731,6270382220821454039,61992610438250542,4464489605478016479,9718675903109979910,14781359553930002490,5061470992926384077,1010177463934902285,17924590734465299423,17299697744911226429,8212066729538359629,4463103849347778271,17781300958116905135,366162941297758064,1832392337837475551,5617505919861576672,1504001537205329761,8214335961398444040,9225624429389870879,5619353101884324352,2311718589938340080,1503921402655720185,1229501724942917546,12776132178870806941,18164389075527097841,351034631004291149,17579360514297908721,16077936409092943880,7624736666793551124,5616838518927913480,5616431414038028129,17370417996728950592,5619250847281631565,10871417259810938704,6947106849821683883,17534049599815475027,16083292634413520157,857074472725716626,17433801350854551345,16078653957835253021,2471901627777351318,16069461730749451051,6265253508938859556,4663233181938754783,15462006587176461535,16089793514092567841,11052436165164888161,804784288451701206,440774515357785378,2656987407405048287,12731977271642050040,1900286093621833906,16130044482919201375,3899539823780819553,14924682422978056927,16136959449208320706,17434224841878009766,16339255997626502943,5616779418076508656,12687284622484304002,1287821414008938256,2656936814086845457,16306956740049367227,14055167298923858732,1227844380344145751,1262117672765702465,3101574944349186454,17308141818031967019,5184908839704780615,1886432646443459039,16077396297067339308,3199277521237964385,80550764719038254,7571679154762901796,16080567421960118043,1451530309339123764,4548975232948905183,17815982849633751223,16080172814345309037,1287784589899541796,3310853768119790369,17293893230697575150,17888039394566266755,9507908620742759693,0]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_12 : List (List Nat) := [[w2,w185,w3,w0,w14,w5,w4,w1],[w2,w185,w0,w14,w5,w4,w1],[w2,w3,w0,w14,w5,w617,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_12 : LevelN true s22_T 7 s22_d_7_12 := levelStep_fast (nl := 637) (nx := s22_x_6) (decHints s22_P 62 [5930661718149635569,16075000862109200849,4630218707268605731,17426786369002394336,2122917198765786653,7922859648666695136,5278464323625213882,17344874362602446912,6845481607832662101,5]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7 : List (List Nat) := (((s22_d_7_0 ++ (s22_d_7_1 ++ s22_d_7_2)) ++ (s22_d_7_3 ++ (s22_d_7_4 ++ s22_d_7_5))) ++ ((s22_d_7_6 ++ (s22_d_7_7 ++ s22_d_7_8)) ++ ((s22_d_7_9 ++ s22_d_7_10) ++ (s22_d_7_11 ++ s22_d_7_12))))
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := (LevelN_append (LevelN_append (LevelN_append s22_l_7_0 (LevelN_append s22_l_7_1 s22_l_7_2)) (LevelN_append s22_l_7_3 (LevelN_append s22_l_7_4 s22_l_7_5))) (LevelN_append (LevelN_append s22_l_7_6 (LevelN_append s22_l_7_7 s22_l_7_8)) (LevelN_append (LevelN_append s22_l_7_9 s22_l_7_10) (LevelN_append s22_l_7_11 s22_l_7_12))))
def s22_x_7 := toC16 s22_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_7 : 751 = s22_d_7.length := by decide +kernel
def s22_d_8_0 : List (List Nat) := [[w35,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w103,w5,w4,w1],[w198,w2,w3,w0,w5,w4,w1],[w32,w3,w33,w0,w5,w4,w1],[w32,w2,w3,w0,w6,w5,w4,w1],[w7,w32,w2,w3,w0,w5,w4,w1],[w13,w32,w2,w3,w0,w5,w4,w1],[w35,w3,w33,w0,w5,w4,w1],[w2,w33,w0,w6,w5,w4,w1],[w8,w2,w3,w33,w0,w5,w4,w1],[w8,w2,w33,w0,w5,w4,w1],[w2,w10,w3,w33,w0,w5,w4,w1],[w2,w18,w3,w33,w0,w5,w4,w1],[w2,w3,w0,w262,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_0 : LevelN true s22_T 8 s22_d_8_0 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 884 [2185740628222142295,11791324760780395844,8606578085580854579,1288959783629618805,2177499224038473758,76824969588369935,7052377553528492049,17408116739428945689,3315180518835190349,232562322387306758,16077341252953223179,2159864009713383729,7284424484897022870,8387497456285325673,7112985033453024119,111166144574961195,1089043254397179409,15055566773298656877,2178122838263976176,16213519932093592951,3829507899560894005,1725061304799089182,4297805184397935075,7052538189204021022,4720073752504049147,10011953974560755972,1340469537684914433,2387225635846553617,3470655919695667489,1085973749874089763,2382446461618443642,1090563765090544435,12761214600040041981,1953179815730649368,1301841632065301775,17831620081904514738,17831727875841068061,1306456231281292600,17825195580224047679,10404441348371189621,941000650693959833,4539639694318502271,16542820547773275658,3882420738437567288,3668232831431421459,4043922531817832067,2460971455643550264,4767069199367930407,10314412075521294818,3324699820574649893,9935645027533357096,8455235656377759744,6637727357607092497,1246175423489999665,1302123111337049618,12837779578111005202,2386667786297419815,1004621712721975409,2157647539864465687,589409775558455798,12647277788781882888,13033285518333847594,9802135201001252903,2157629800222423040,1546265744301416438,1856009825006379297,2256050202965381648,2572137106476505871,17495121772793964431,1143113851527175088,1735261427488486267,17434825252746157328,9367824986044357453,2534024876953570290,16287266208454980831,16177070978468303441,11927033289105571970,9606940152776971685,2260728632178688]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_1 : List (List Nat) := [[w136,w2,w3,w0,w5,w4,w1],[w2,w3,w105,w33,w0,w5,w4,w1],[w2,w3,w105,w0,w5,w4,w1],[w618,w2,w3,w0,w5,w4,w1],[w2,w3,w212,w0,w5,w4,w1],[w619,w2,w3,w0,w5,w4,w1],[w13,w2,w3,w33,w0,w5,w4,w1],[w2,w3,w33,w0,w14,w5,w4,w1],[w2,w3,w33,w0,w5,w4,w1],[w2,w3,w0,w213,w5,w4,w1],[w2,w3,w330,w0,w5,w4,w1],[w2,w3,w109,w0,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_1 : LevelN true s22_T 8 s22_d_8_1 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 854 [6054851261860275568,11574401025160276053,5767847475293501576,5787213827125104722,16079978372924461136,16080864289889988032,9259401385785434225,15856595334424692864,2668392520436707807,9390692903943624533,9455400912669760802,6366032683892800271,17703920089009872158,5935422220101649840,7302120982244119958,10834270212343748693,12621607950913541746,1092158914925045290,5072910213786046251,6972943771220993365,7412192760808483686,15937793845812473478,6390881310170602854,6153417191402525230,3121753968850871717,16285858829673892693,16743932512227222145,4180464405050969649,17476485022122195511,17490659280375916317,10982098191150888733,3135270650190719128,16393243510906028216,3971597017301851633,9603114994194608607,6004254421344929109,2328329170145586005,9231853545587615774,8133252678055748480,9660820938519622123,4345402538432288134,18397117582894172381,9224190079932239860,10995090200947664888,15024485248861735017,9476475068167522317,1143106308326438711,14186204159237195782,11063486682729565684,578742357863934518,5761505866194040968,16695122947835408639,2887406603545704275,6148629628830556449,4193754335879255128,9247345044099912506,2223967016992236416,4621258504349315555,16369123539479052370,8607037623991291379,2157226295980379904,11759849226008387671,793390183112258467,6277449224319529443,16687938425661045455,12173798418034548751,2245078628795032162,8594669763881748008,13126698115266130743,136065019999030114,7651446571902371871,17438468834153587558,17461285599334018333,5976450646762761293,5745552921461795824,356442395385]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_2 : List (List Nat) := [[w77,w35,w3,w0,w5,w4,w1],[w8,w77,w2,w3,w0,w5,w4,w1],[w77,w2,w10,w3,w0,w5,w4,w1],[w13,w77,w2,w3,w0,w5,w4,w1],[w35,w2,w3,w40,w5,w4,w1],[w2,w3,w0,w40,w5,w4,w1],[w2,w3,w40,w5,w4,w1],[w620,w2,w3,w0,w5,w4,w1],[w35,w2,w83,w3,w5,w4,w1],[w2,w83,w3,w5,w4,w1],[w621,w2,w3,w0,w5,w4,w1],[w35,w2,w102,w3,w0,w5,w4,w1],[w2,w102,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_2 : LevelN true s22_T 8 s22_d_8_2 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 854 [1514333680197890423,16235848167400477009,16070938997918080566,5616137297983323601,17830278239871951820,8656233182265313053,15122834863202309973,2145084615349515038,3066713517827850529,1293286387103173634,2387227627807854066,12834117725954642209,17569154285280074019,6293641879341939997,3540112968730730785,1301865881293231059,2279652365800968721,7125221284654315368,11741203187145076832,17847619054383346144,691590889801252993,12694503859627753574,62238886490927537,17429109709610349503,6148685974984077185,6149759117945035791,5968640963866744152,18296100088966959422,5845263365411966770,8094499417795952720,1247585402656673877,4643572343112836856,17402191938877243633,1119150371328881073,578721377769457676,9643578477502236680,9838687367677446534,17870424849898453003,1189104300664295218,13904023777618232309,8004499578612450693,1736104529739323418,9715635603723837919,10024782465284934671,18162886103617033439,11334992981502201650,6147278600100426232,6366500345809033557,1166402665307253589,9225765136269082846,6122694616698449055,16275821406989930837,5935556671774414171,1269541748096687957,613299374138593560,17739508473559376264,5787440258530815781,5756814529561382992,16073378826521292560,2160554500805303777,2735425934347665646,3337209040316790319,4908466067602756689,3122499061737150037,16249286728421692085,2199417286696535660,6178803798218175829,2187077428329963397,16534244818030647384,4059159986890560785,1729647578866257795,10832730096676079633,6220990084425666901,7427844212700579205,6081662418531326313,7353900963295815253,17506018489434596022,1252308899469541149,1085384097122949142,16573519311682412128,1116909891532267762,128]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_3 : List (List Nat) := [[w622,w2,w3,w0,w5,w4,w1],[w2,w176,w3,w0,w5,w4,w1],[w35,w2,w3,w0,w6,w5,w4,w1],[w35,w2,w0,w6,w5,w4,w1],[w8,w35,w2,w0,w5,w4,w1],[w7,w35,w2,w3,w0,w5,w4,w1],[w22,w35,w2,w3,w0,w5,w4,w1],[w13,w35,w2,w3,w0,w5,w4,w1],[w35,w2,w3,w0,w14,w5,w4,w1],[w2,w3,w93,w0,w5,w4,w1],[w2,w93,w0,w5,w4,w1],[w52,w2,w3,w0,w5,w4,w1],[w52,w2,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_3 : LevelN true s22_T 8 s22_d_8_3 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 816 [6265034320387367763,6004254421344928798,1175407665538739029,4037479132323701121,2223949123546021918,11777088825618309859,9909753173801726883,9419326452491695753,17426430204193571083,1193699169170325277,9259434059875411167,1008087096123847139,1445973369126248201,17409526519592756984,5616342715814981405,16237543223438942494,2387225703656530210,2537824634623090449,9818161791055160543,2159502963654281217,5618267479757324607,9261409023276646446,578713726799241344,9428301155281668142,9432540872157557250,2161025094830127104,8593167708315508711,13697717451753603441,1509232739145880600,589412882763880494,589417431819628040,1299297421363773576,3094499752467069503,1509315987608117520,1304888163498598735,10020929313020436254,2157693810033615327,1302121938016121215,17298221670013669665,2317140728275481504,16078219156710697487,1792959872114040292,6853899590163357441,3545710453425519267,10372316974640468259,6149794313743106783,621761877301592799,1086758731724108672,5226112767789893760,1983836213958239876,2201646548696174363,69955371007610876,10007525622256208399,2318782433008410376,11067708682607461087,3463016443458238056,17443031257200161592,11597675622310444960,3688464677438685427,16434196272503650831,3612818334132920101,2503141721816035934,4193750830377477604,16438749017871688506,3817872935521033785,5777539858591281635,14926324304134157554,14930830583821624363,16434836318768542971,4195722310291362068,8063425832739868947,17370716097124320320,1231140144102314276,16401624910458328943,2175888942263407345,1319295498568614375,5616400988273902303,5733911235511838591,129693087474]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_4 : List (List Nat) := [[w54,w2,w3,w0,w5,w4,w1],[w54,w2,w3,w0,w4,w1],[w87,w2,w3,w0,w5,w1],[w39,w2,w3,w6,w5,w4,w1],[w39,w2,w10,w3,w0,w5,w4,w1],[w7,w39,w2,w3,w0,w5,w4,w1],[w26,w3,w0,w16,w5,w4,w1],[w11,w3,w0,w16,w5,w4,w1],[w2,w3,w0,w16,w6,w5,w4,w1],[w8,w2,w3,w0,w16,w5,w4,w1],[w2,w253,w3,w0,w5,w4,w1],[w623,w2,w3,w0,w5,w4,w1],[w2,w10,w3,w0,w16,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_4 : LevelN true s22_T 8 s22_d_8_4 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 910 [1596004995886978935,4193756663403287620,16648508982056870714,1222182999338926191,7341956192236856166,16653802414274580326,2182560127977185121,5613649171999121891,16117447107856687902,3996724156600044788,5253242151347807262,3310496556192554782,5617272178898952176,4560159876201178351,17600523730814235713,612639083170365741,4542091364929994840,14609621065706536960,632982657681722873,13908768216873224384,3022484757888310777,13837530623958376348,14947974500138744008,17411161801357265097,12721552675135551261,16091693468343542003,17454563557180667410,1109807115686527021,1066010863107545489,16265535990362225979,17102234589121397680,17586821595588791867,17722864872701508539,11527520440200450319,17560584702552505039,4256177396834569744,13600720425193520443,17831839063547653622,1085639599419932973,3940948697970084673,1359822079306417843,7715246067370818253,7410311459845354018,12352084490629779727,13459798047595391758,10046352289679454433,17922284034694323819,17358767193728290805,6847569776132205584,11458655949451116145,157047102123810295,1006731400119710179,2175766898833481610,5787189542814503648,1004726987331072483,3760000386782584714,16390694591371885108,18275853423618629121,16077341248989420045,6772183347441299477,16514140058098824977,9940322147106436401,1008138771290255843,2176107093505925050,6365652287032935424,2315166873347376128,16068969012186505028,11475241138585990421,577891708522819705,13599888108698480136,2265695373773841119,8094473178054615542,6130897139135018055,2512934635456821104,7058864175156572939,4612886703379191263,3310148002719746463,16118767826929639362,304025908773145621,6274735941562009608,361700864195384596,1663820654425998597,1880834580988629268,1157718754120634640,2178350228801720478,4779822393069085152,2477703901344854642,12838393311219851938,361695688759858464,4476611173953111301,16149424607447768608,13174083151637869937,17352171227984132595,1539987939026838061,14969057995820228437,7058864363135693630,2387402780141871037,17086933907958337212,14640347627346124732,15837983075869118411,11]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_5 : List (List Nat) := [[w7,w2,w3,w0,w16,w5,w4,w1],[w2,w18,w3,w0,w16,w5,w4,w1],[w22,w2,w3,w0,w16,w5,w4,w1],[w13,w2,w3,w0,w16,w5,w4,w1],[w2,w3,w0,w624,w5,w4,w1],[w625,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w124,w5,w4,w1],[w149,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w16,w14,w5,w4,w1],[w2,w3,w626,w0,w5,w4,w1],[w2,w627,w3,w0,w5,w4,w1],[w2,w3,w0,w16,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_5 : LevelN true s22_T 8 s22_d_8_5 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 801 [16101263621941392727,3312717344550025266,17677285276348728483,3708709673617113901,16072891854485267935,7749406272524115762,16135254122554944907,14731029335296046882,7608386409897644267,1998953898100998879,8321468881354865947,302597633975976931,14915927812736090432,16085625609261927374,14458535482093861,3727277566996848897,8302245726308761728,383462935151772723,4296289990432227072,6007228092630443487,2386908902873826019,4225362163423485728,2512857981889511552,13579300626065493242,308911457198241636,309576429681233971,13565737013670184004,475421569427686404,363608289283087150,6153141278426334469,1593716837252924758,2214959585241208358,16169717505312847510,13143199875353433429,16149451066104490850,6221025044652506705,5959717327449250389,585011138839700747,7496292165448809856,4873813614387529822,3238652190154165219,3549645025874117087,12744987993784573726,16173450403869056500,6007960852737568305,2175432318795123459,17631838110708302303,2690080487235606557,3916259573978305877,18316338882191643957,2159337342147616772,1005751732002316152,3593893796916551515,2159618816608428062,352257265936424824,17332112646240417539,14375370567413063660,9612403457268099579,3934186083266658309,13635706942534648746,15837967141566543391,2176050617444728443,10561612113931027170,3107679677744100130,9259434059875099314,18334685278542623203,1446026380743622927,1385483826995206417,16249287669785373457,9231877893198519861,8206436803460326272,2180277917618500734,7057671812211205397,6166999528433481502,13054616684049179443,531196121331026]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_6 : List (List Nat) := [[w2,w3,w0,w628,w5,w4,w1],[w20,w2,w3,w0,w6,w5,w4,w1],[w20,w2,w3,w6,w5,w4,w1],[w20,w8,w2,w3,w0,w5,w4,w1],[w20,w80,w2,w3,w5,w4,w1],[w20,w2,w10,w3,w0,w5,w4,w1],[w20,w7,w2,w3,w0,w5,w4,w1],[w20,w13,w2,w3,w0,w5,w4,w1],[w2,w3,w96,w0,w5,w4,w1],[w79,w2,w3,w0,w5,w4,w1],[w2,w250,w3,w0,w5,w4,w1],[w2,w151,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_6 : LevelN true s22_T 8 s22_d_8_6 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 944 [6955822713780279527,3598907296884810337,7379260511525180958,11791324837594005987,2175438917475919411,9296029969679266278,9261660499153983296,4901117063432691840,4818644895387834119,59723256539590219,12983302420711552479,17583184223231340788,2377692657366201564,3881824908596867599,307638259557581822,8036679586677262465,9259544734613918970,3311694216512440328,630503964751724565,1095832629376469000,632971607858278655,17457604809140521152,5971549209060298716,13837530602708922613,5538580708405934280,18289101553267376268,2848534559824317680,4616473850421727575,397873128113471616,3310215318594339959,17308192838738120549,452013370464228445,17603237095126876224,8385122004069483821,4536860932589023,16430242928058294288,17640229209253340168,5518138736867318541,18123011695537979871,16184545055457909517,10039332290662822833,7768376351506595543,1959615442267854489,13753663088349093659,5971564263661362899,7290763003678764540,15136323667057591775,2288950383985546035,16083812205700548339,445276791899879506,4401756203461505823,7124561737934835517,2382675447922472834,12370098902747867922,8455281739549581163,5971551201913795087,7724635575086669632,5056962854070121247,7749303437709144863,16088315809622871147,17357452433054550354,17518757294529257265,4924221750218549024,16169622064959881344,16102345063748710834,6769001359383328338,17518724581333012325,17429005342732992451,1099457846966543405,1094920080627614786,4996503367809389858,5787213827045080862,16081835724502393936,8367168407471008098,3310746688987230948,12838391112207082150,1004315236190011938,1006695232965214203,16533005048781070331,1806250413081380625,2045442483979097625,6130895575734889233,4973386882617770468,3310956986080878910,3312930537243599334,9583606702202093814,6440293637314969551,7302057127613651301,2748909156756901973,7378097357039367190,13126698167269550698,3311954553236360034,16437664692188413975,17316611952909037163,5636872167753396304,144679297188377316,651058249512666945,793390183112262726,2160744716934443492,17466612050648293320,16444434395179207693,16125171440442875451,2077826610368]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_7 : List (List Nat) := [[w23,w2,w10,w3,w0,w5,w4,w1],[w7,w23,w2,w3,w0,w5,w4,w1],[w23,w2,w18,w3,w0,w5,w4,w1],[w22,w23,w2,w3,w0,w5,w4,w1],[w23,w2,w3,w0,w14,w5,w4,w1],[w2,w3,w337,w0,w5,w4,w1],[w338,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w339,w5,w4,w1],[w56,w2,w3,w0,w6,w5,w4,w1],[w8,w56,w2,w3,w0,w5,w4,w1],[w78,w2,w3,w252,w0,w5,w4,w1],[w2,w3,w252,w0,w5,w4,w1],[w78,w62,w2,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_7 : LevelN true s22_T 8 s22_d_8_7 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 937 [16093382318153317435,17454563557130323570,15425096665609176621,16126206346708883862,8463687683809538930,15812057974715954101,10335000232223000278,4599289091503027003,17635830528114118909,4778590593806045008,12865425755548888564,8277428495682860104,17923889870272911229,17786051129512818477,1103646297752274989,16091628112496743413,1779522783626703477,10045725443429851871,1953243874224745387,6865166670662907151,17658348526531819700,3489534307339525968,317554306215511060,1225707172676047108,264077897592131635,3978745789158387885,4612845115732275230,3580212367592971151,7448387809321641439,10965689232474190592,6018854202429156848,15024816772902778675,7340640548416255702,85752415042655231,418891829051720226,6768994918073529055,3682519536223073046,4567458212103521027,5585272538750010947,12265096847859015744,9471967445735119619,18126763194551858037,7856580120870381613,3950554075770421983,15218596614442841359,16687938425664370390,16312636615469965375,1814372453865102897,11791324679125492290,15952350978722804275,4484194394148299616,12891320226525572566,4688573964367263602,3720997158213751057,359848926470386001,3319684324824112913,17343893233146589195,1509074259315568660,16030975712566567691,72621644730724832,8583505877279751266,459895057334404711,793541980988991753,7765962986281960112,16073384591188157372,8246689535023399557,3316907198093221360,11170463582718198815,700784733112365536,475525116168877488,8579363550889619507,8074982250473099999,11051966723774698871,1154242781312463622,16068915007979708192,80833930281878674,545743696087220299,6795937011795998640,9621124241715463647,6161475703738303845,9261765150645786519,12806020188876674824,10768763277781008881,6366453071137510770,7125290924285370200,17447585845970072290,17470187062203435309,3107679604712855853,2246881192163025586,7651451043773423496,9646526242094185007,9620222721614079273,10939513772704105829,9455441107254007161,7377711825157209359,26760]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_8 : List (List Nat) := [[w251,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w169,w5,w4,w1],[w629,w2,w3,w0,w5,w4,w1],[w630,w2,w3,w0,w5,w4,w1],[w78,w2,w3,w0,w6,w5,w4,w1],[w8,w78,w2,w3,w0,w5,w4,w1],[w78,w2,w18,w3,w0,w5,w4,w1],[w22,w78,w2,w3,w0,w5,w4,w1],[w13,w78,w2,w3,w0,w4,w1],[w2,w3,w631,w0,w5,w4,w1],[w632,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w153,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_8 : LevelN true s22_T 8 s22_d_8_8 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 890 [1447156799815988593,1808495503250199263,1665916105435779350,9621185604848103723,5815701303601778933,12889594801109948255,6848601249547095936,10164353183073727991,795859464473006328,6126391173977961976,5787213853975680368,1765554689975275600,604061934264260648,7352238908314427264,10419208032205406336,3134708237599803510,17735446388072481464,6148070257677830176,6139846877108524113,9224777421913019061,7522734089597740552,3595594578503263078,9403949447285258798,10995653114824229250,3977438419112645480,2175776414492526334,16393243431364407051,3389836370578538673,1767696048254071547,9811705283570968616,10799496825997198660,4753690178541411826,9921571091709330872,13094367347194502128,13273100520232959877,9701562103838650805,528457552507675359,13022214975734193136,4720478371254153649,5440664493824672904,13236230758402654344,17893174640326785159,1231831640093723181,3497046313975078696,16389570774673107507,3312003215855444865,3690844762563396522,10061850074344497887,3977651917389865695,14099132120595204099,1738996470431986101,9487451848543536607,3312541803331569741,5077376774191657898,12819102241272292982,5051400453323592161,9259469121754907366,13258738624614217184,8621269978061865441,16370065805393520551,2965097159460138531,12829386696486498857,576992368325176098,12042117354086145592,1445963429934768871,1385483826995206417,1184419261765987089,4037479132860572033,2192423926154428446,16203523162901475811,2161062475407040530,17430032466135080952,16086028784869820765,7124762994440371605,12696671695824523408,2157755332916423424,9358265681029750537,7743]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_9 : List (List Nat) := [[w633,w2,w3,w0,w5,w4,w1],[w26,w2,w3,w0,w6,w5,w4,w1],[w8,w26,w2,w3,w0,w5,w4,w1],[w26,w2,w10,w3,w0,w5,w4,w1],[w7,w26,w2,w3,w0,w5,w4,w1],[w13,w26,w2,w3,w0,w5,w4,w1],[w11,w2,w3,w0,w6,w5,w4,w1],[w8,w11,w2,w3,w0,w5,w4,w1],[w11,w2,w10,w3,w0,w5,w4,w1],[w7,w11,w2,w3,w0,w5,w4,w1],[w11,w2,w18,w3,w0,w5,w1],[w13,w11,w2,w3,w0,w5,w4,w1],[w15,w11,w2,w3,w0,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_9 : LevelN true s22_T 8 s22_d_8_9 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 959 [1596004996692285351,4121699069395895878,16648508982056870713,10516436324494868591,4037479142124971550,153686437302232638,515418095938962561,17573187033252266120,17293903880892405507,16139034025126726445,5905661026302361765,18099714418197269375,1159686211554893746,18154091393194489712,17341679580952524063,334919707120319069,577586931654205456,17295123763939508232,6511624552104028973,3312522306486969823,4256500956997187723,14904268670512243423,17687176286073229822,5905661589382229369,18064746314068602352,3437083380593380177,2263953749500203515,2274873201210028261,17830474356698590709,16102469501752757037,5905661084128796082,18064746295820234224,3427794705825049425,18040849598069469419,13736787464392125355,1986649040067586230,1057056194653921051,18064746775481524075,17663024907008544337,8097586515584294801,13254589445588866423,2236778149762414047,9259401460858204921,12682248742083379204,369219500540723633,1153011635017614623,6070861918490468392,36172847308284760,4469107366794657920,6642234143243502031,6768918773484667615,3310147714766200635,17342286798875585676,4574353134751235117,17351294010578166782,6355444597456419677,15865601069372888437,14041957276128898284,4603801102164074671,1738425808782581246,9081517444820385796,12813549137520755151,16139596975033212685,3196975456057295045,6770374597517556912,14933156888482755900,2003066089236947891,13750577901166119963,3311784956468838636,12020050075905945820,14763923553422912203,9155514633840542431,10173067288862571964,2372483235538198475,6173641186737351509,14900008413378194935,17061869995485749006,16117218881024207787,15194880040132988357,1306514122075929807,17777565245600918411,13168173243826949201,17425235495250619062,14756802716995873991,16347974203253586620,12298429871013416643,14857988935249246003,3508161410320490295,7939272072877484686,1006220106533101531,15820633083685624781,15411278329792611807,14042061107728571894,14775744885586525623,15851841646676336603,16347799263612294623,10950737647971131145,7841013229206425823,17822280122068316245,15411138682503027757,778610298088066762,9226976510378557610,475421569422737536,17045330703012273024,17360283712306668255,4841594916830240301,17326248281336148855,14856795361416117293,16405102579272250080,2164792215396868930,17478996996491170527,16077303081882037805,3318578843356099040,185174379874914783]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_10 : List (List Nat) := [[w11,w2,w3,w0,w14,w5,w1],[w2,w3,w137,w0,w5,w4,w1],[w8,w2,w3,w0,w5,w4,w1],[w345,w2,w3,w0,w5,w4,w1],[w182,w2,w3,w0,w5,w4,w1],[w2,w49,w3,w6,w5,w4,w1],[w7,w2,w49,w3,w0,w5,w4,w1],[w22,w2,w49,w3,w0,w5,w4,w1],[w2,w49,w3,w0,w14,w5,w4,w1],[w138,w2,w3,w0,w6,w5,w4,w1],[w89,w2,w3,w0,w6,w5,w4,w1],[w89,w2,w3,w0,w5,w4,w1],[w8,w2,w3,w0,w6,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_10 : LevelN true s22_T 8 s22_d_8_10 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 910 [3690481339170962090,16084357822721964345,16126314877176725218,16140388652614943698,16082051749264621525,3310975715694658530,1067002153500786751,12298416665080815596,16507360370632703692,6157853238350933569,17500728194218845301,16563984209074458644,6438272062275929155,5959682143110713429,17456478950772725035,16156978088635218205,1243308262776182545,1207423888265417105,1231753237341743889,4920191586698527204,16216387037574546497,14044387510208172530,6996172032343804928,7362903019823896937,7112985148248204966,7522733492226012715,1252304043515240550,1086228526364823574,13975486314362355267,8093056972402656015,4946258903020118033,12685237467143508064,16149416782332963586,9164246113106083403,6769383089815752721,2158141072978207854,4746874400360423241,9259433964735577886,17500746539725783776,716881161105821256,6421552534532988400,641164095817515487,1331677916798386655,3019064454308702388,16564011771175617778,2412540814609800986,1952296003527862673,17442742696309624603,2318262203437797165,3179299582897078560,16564006672861623007,6706441216525938748,16074702813580439025,16154465817043539429,16136166499885778871,6960753468453703666,3311006760139008518,17500919922414321823,5706325443672555596,13978081428363003132,4902186079745090319,278952354815152384,2175209891052858880,1004428551426142944,2170770329552552190,2315120547133981663,2535579233072317407,1738989587098891743,4936410252872794696,9225676879390541600,3351208290808250872,1006592059647283935,17429496720747169807,17474599176884076605,17438643708302086205,6277546104400793437,2185740628272829524,6510610040672048471,2442370822773101912,9431961547181491429,4463773142624367333,6769475947512853088,3316909934201664095,17356724658530977800,1189092073663106544,1658414389243691032,17716901582878269200,2451282206750884134,9880321580647673416,4464361484567199220,16109197697518269600,17438712079425678083,8891051869]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_11 : List (List Nat) := [[w8,w2,w3,w6,w5,w4,w1],[w2,w10,w3,w0,w6,w5,w4,w1],[w2,w10,w0,w6,w5,w4,w1],[w7,w2,w0,w6,w5,w4,w1],[w2,w18,w3,w0,w6,w5,w4,w1],[w2,w18,w0,w6,w5,w4,w1],[w22,w2,w0,w6,w5,w4,w1],[w13,w2,w3,w0,w6,w5,w4,w1],[w15,w2,w3,w0,w6,w5,w4,w1],[w2,w3,w0,w37,w6,w5,w4,w1],[w2,w3,w0,w37,w5,w4,w1],[w99,w2,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_11 : LevelN true s22_T 8 s22_d_8_11 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 942 [1237330547945239265,16107438491425512993,16111942078381684881,12186167221568731537,3320353907178901983,15005425382810856978,17911343041754993119,16116445694958490893,2159917886743640209,17375469038835195817,1252068806786314188,16073366963603380660,2387718533755641333,1302123111086363169,2461667063853087153,2427921453646091231,1183875030005668763,4818678075929607041,17447230688715943420,2805939239212761149,11187256326833959535,3489717767712490417,7922156053563642402,13092346038512443216,17561808596211798293,3004435009497938726,2806482805233130386,13108207968076543410,16303561174600235445,3004509295498904130,495214875304714030,15289148039150041275,11465772255166091999,2187443396445943541,17920789985541957554,2964092179999084861,11232327088279280446,1189265153306876718,16139637878317388321,11173467242778138306,7922185723433795057,1234304199049798112,3251638371933561122,1345783570214072242,2522169725304705160,3310162974840719410,1128078554202236,17375977058669247985,1005436171962163773,1229789320306356703,1005112173249178352,12620251497044504799,17451850919881931554,12670032783342755597,2376510488497294834,2495629998547919490,3436850301635537482,2345250107317215022,2884606173359780387,442442447971090956,3048414777937325870,12614019262977335970,1134890472074899679,2460975162343293179,1606017150505984991,4464274063151764113,2252351468258394274,9802100269348586932,17311261117996987464,3620324251528322971,5261294280193221599,11068605900395594907,13095944207138438646,11194712763483402673,1386528143145037824,11718665572475609601,4655325789009519136,3476779195538959860,17601369431622025264,9254316748274897213,17600148724255557343,4463968691169338173,7922018705867665475,13772613349704474386,4465327849496062456,12763829324086190624,17429664079320009145,4463429743776252477,2491224802455040688,2259507862374331359,16078459464723415540,2716333767946872883,4291681895859575707,6230233054442955487,18127515621265921654,2572089443911448861,2756931134635574239,3139535744387719778,7617441137962408795,10511185366352290153,7071247741707219899,3127301507421727334,6586067726455497398,2473218631880831518,3071985332044096119,2173873987081073194,14010118663696427819,12705463317695082978,4746675388766166632,2172350074634067193,3737859684015059430,13381010997043652019,485]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_12 : List (List Nat) := [[w2,w3,w0,w31,w6,w5,w4,w1],[w2,w3,w0,w31,w5,w4,w1],[w55,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w6,w14,w5,w4,w1],[w8,w2,w95,w3,w0,w5,w4,w1],[w2,w95,w3,w0,w5,w4,w1],[w8,w94,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w6,w5,w4,w1],[w100,w2,w3,w0,w5,w4,w1],[w8,w2,w3,w0,w36,w5,w4,w1],[w2,w3,w0,w36,w5,w4,w1],[w48,w2,w3,w0,w5,w4,w1],[w8,w2,w3,w0,w41,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_12 : LevelN true s22_T 8 s22_d_8_12 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 1029 [18123083586776894594,1512078155180589791,2175153550641996836,13852493353488811743,7151146799808249778,5939669763824262043,9456993135944135711,8245512720659698418,963765728932189682,398287693350176802,3310162974840718727,18098845259353063612,15200213057929872426,6858971096205635506,2248386521503342637,70651122136699632,18164951395567219679,4465832475942585405,15416031698162427412,18089556099022544683,18243963331142160304,963765900999995349,8584514155333362290,12836993044509147874,135683182420501039,589417431694049420,16204582514326560296,18086732980431119858,18155125414836343263,9260389898480258992,11470101739894145152,4465617066922098160,6987820473429135953,13093582321898217371,4464250571335941623,7377808780590816162,3953953137349639666,17985577433740570101,1953255999858763360,4752457985095827547,5900097710710627163,2288073905163141381,1374124655766946783,4749064602125809375,10681962731520727064,2272126345562064824,17402371021079646593,9720322589643346797,9607714321248633829,11936092990043678069,1735384169490462037,1160595954567536400,579335833796075288,11753823283672788488,10358524545001832671,4540720271401685120,3682893220654669584,4691403768738209552,17328448527868696592,4890627723568927805,1229513720267349774,1161721854211199456,4548151916409796319,16177070953108501056,1340686084834885762,2388067865139851554,2461543915222996034,12838391112207082235,18090874944921121314,1268658396707755792,1233765154766328086,3311185731158978859,18428481613832839074,5466294619113253149,10511185057031315742,16480331429219857342,1232935023456542481,16247598881806156767,1491013899606560241,12759120506960076619,8871554393686753608,8873352700787768817,16068937194983936991,4464387877634356550,16094772091308178293,10077643243392802513,6570173402998789750,13745794444533399775,10827087910140842468,4039149840105576001,5425452942402862577,7379067048261301910,5446327462747234187,5106917507678146846,12891003501985621609,17659019988825747047,2284135862538188093,3103280039720458513,578763137722553009,16249129276143567040,8011354341502627597,2157435331153420045,864915634297516019,11535974702108383248,16213258985161213425,9230149898733690353,868090904643178880,5106818927365012977,4467100097844612172,7922147664613571413,4018573566615364]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_13 : List (List Nat) := [[w2,w3,w0,w41,w5,w4,w1],[w8,w80,w2,w3,w5,w4,w1],[w8,w2,w10,w0,w5,w4,w1],[w8,w7,w2,w3,w0,w5,w4,w1],[w8,w7,w2,w0,w5,w4,w1],[w8,w2,w18,w0,w5,w4,w1],[w8,w22,w2,w3,w0,w5,w4,w1],[w8,w22,w2,w0,w5,w4,w1],[w8,w13,w2,w3,w0,w5,w4,w1],[w8,w15,w2,w3,w0,w5,w4,w1],[w8,w2,w3,w0,w14,w5,w4,w1],[w2,w199,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_13 : LevelN true s22_T 8 s22_d_8_13 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 938 [9248265359992033409,108154498509365376,16076829335285243969,11609700448558190691,16113892715111149041,10764153437299043,725606220636815372,17998062267403425503,6259740794702133701,13407742944138358963,16072221221907164658,920416653542817329,207604485367005376,2170141369553523780,4465848447582371968,16082950153670951014,7922994886953792545,1843166386782597205,10239242789039707161,18168329291548856651,17776516001194280237,4692270381744684967,7308764820538475233,4289183808595735265,8871611424623016575,2026374771339119454,7606897604300587999,5411949134424775345,2315153844202504834,12835574574920324831,2387489522031357428,16078168570861789457,16129147249572166755,4463529291656855139,5699227372550759156,13020270783691480852,2338458383379848996,1674760791624722356,12837068675959694415,7923156054212026596,10057995908036922182,17604365299063135867,5731708464897137965,16103498201796835508,16479207274807015283,4729248280185213713,1262663354919549713,3310146550885789185,17501343162172473389,8533743917320996669,17501154444238265840,864704899964784141,2160849169917279887,1375902604466326546,14601097968000766481,1297743079208471824,1272053531412799684,1230082578198958578,2382722035309682978,17375488801749598241,14562953673240027677,9405805509549010704,16075385505589543968,1281060769200284193,11992507786432274209,589417432457373407,3318435902092599048,17347866642530370735,13988707430572351463,2995343981108268032,13135034045656760358,14212786909815478679,338246836674617088,3419321932709826696,9502388813479052255,1292848975408132097,13818249837658892363,17974956259212148215,4464271970313951037,11649124492022348600,5333351867693080618,12249955079865095599,5106860142123892218,17293968176817570288,144493686095366205,4646309106460659970,18014475550944756,16111132836387610432,17683066751084922483,9814743394994373690,4463456027542417411,7922263019248410472,11067515159919325575,13020129314600342495,17347874595226825137,460457672407268653,8869626099950293457,898254784910581627,4464378114676050700,13238243158822714136,13236087777488998900,4984997849428411575,5139263958784421460,6166999526926534446,13054616684619736325,11664089405298984274,11664088249950806048,2157965151117632545,135119112545361674]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_14 : List (List Nat) := [[w2,w3,w92,w0,w5,w4,w1],[w2,w3,w92,w0,w4,w1],[w2,w3,w230,w0,w5,w4,w1],[w80,w2,w10,w3,w0,w5,w4,w1],[w80,w2,w18,w3,w0,w5,w4,w1],[w80,w2,w3,w0,w14,w5,w4,w1],[w2,w10,w3,w114,w0,w5,w4,w1],[w2,w3,w114,w0,w5,w4,w1],[w186,w2,w53,w3,w0,w5,w4,w1],[w2,w10,w3,w0,w28,w5,w4,w1],[w2,w3,w0,w28,w5,w4,w1],[w187,w2,w53,w3,w0,w5,w4,w1],[w7,w2,w10,w3,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_14 : LevelN true s22_T 8 s22_d_8_14 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 917 [7053857982625776160,2983643746901452902,2870519635021801826,4786243118700183026,17773075937257670980,4662962167155705709,9036023872897836766,7503560393122895462,9018036603450181128,8565600400435002946,17829177005967567918,10655338874615588550,505818230300896258,2495032319455272517,160473662904726500,5340690988588474402,651058236627764290,793390183112262726,4187773304106257380,16078378684904677855,1268628177281690499,10655284388111685922,2270904292625986083,1446697894365344008,7788481958683545618,9023943859341693217,1295650187350508396,4466589924819021090,16078604578778161896,16150207338822630262,6430561362464751889,1234347409914720545,5062056633488838945,6935622126584544752,12682323495042519142,16113318195563856097,4631406296898274915,7810356931046396640,1579937833816674304,4463488142106041877,17404281643998478729,1230572422100480432,18384502076344439137,13516392276376135997,17415906908130114748,16530995787439988144,15098344695062164890,6561492933744793117,6150044993468257620,3121756552002427480,15458190580257424981,3121282549690195309,17320765474213931793,17320705566958952306,6847143102016790277,8174229804250852851,4463367444830752863,17523930499342467561,1738126815659077941,17369111562176893195,3313452084398885181,17959791123339668933,1895758244292572641,1268631571517114079,1231190865179423121,7609283600344027483,1832398510774017826,13969909425630813019,17352151608107802105,4196778426538906925,4465118292176682487,5736229087582315882,12759231788407039226,1457918650208203033,12788602199935639963,13381990069953041845,13304723171446077033,4463746297697296869,18060835992149155738,13092163934060783981,7617446659411326386,11808163284488140443,3117037893078446845,13912378672517420847,10871527266419062470,3357116257166914301,17368150520180684351,1670628827108401010,1203550785632300062,1228100345355497739,16288222363528871691,1967547143633915537,7124631935642374750,16080680789873740784,7933540573183996576,13033735165861606367,1005042547489108961,6466957467434]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_15 : List (List Nat) := [[w2,w98,w3,w0,w5,w4,w1],[w27,w2,w53,w3,w0,w5,w4,w1],[w27,w2,w3,w0,w5,w4,w1],[w22,w2,w10,w3,w0,w5,w4,w1],[w13,w2,w10,w3,w0,w4,w1],[w2,w10,w3,w59,w0,w5,w4,w1],[w15,w2,w10,w3,w0,w5,w4,w1],[w7,w2,w34,w3,w0,w5,w4,w1],[w2,w34,w3,w0,w5,w4,w1],[w7,w115,w2,w3,w0,w5,w4,w1],[w7,w2,w3,w0,w17,w5,w4,w1],[w2,w3,w0,w17,w5,w4,w1],[w7,w2,w188,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_15 : LevelN true s22_T 8 s22_d_8_15 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 997 [17074221377955910001,14325720389612441405,1231087843852292579,3103737783191167252,15451535110602559665,15268924830209762914,7727596826966845026,1349419758897124063,3043860119746179761,3107789139516704559,2167180957469182763,13933029711905072095,12024341754017681685,1202761662610882033,17813408749030782161,1672512883746245437,12961125644567715627,12961301719671889738,14293385851827797501,5557636628455447701,6916105207515139371,7778665654817873683,13030269084445384284,4463473216769482512,17372003738877943670,16071962599478858145,5551564646561202598,15038053306492455694,13030269079271813348,5697877203558015152,7607207736788328747,1301883570820854289,14675562196065574673,1234286606615844049,4496217312019307809,10836331845317190756,14296261830680635033,4840793179441539071,9286346762697663199,10511886221089181173,18103893147878049433,9312879996579888667,6345008666112155644,1005344923781947388,4050391602091211608,4412186150311949240,4277361865381772831,4270612775133692895,14675766272033944635,4260758131386283023,2250457452713067487,14645974334464454894,12949647427352262347,4314998263714103548,16135624500128190155,4394039751619770563,14114224323843310559,18354102585903743261,1306344108387670381,2016991664166849483,16126050225138957595,6555169437049805266,18287898503596948980,4465622358257954847,16131846259270917526,18274779128974294521,16078456960830493154,2437537186869420243,15266922301729210610,7405938672905690658,10023202687396197087,16076045869647787215,12686549088317650131,7071485110838686129,2658708136155029519,6300069884775520341,6220694108815972697,816658251513157977,2749597279318659765,2310100383334672911,7642441890266638470,2789824210860411407,7724559705368354622,7925507561451491106,13246176580110197340,17778727772908755126,3312030482574285776,2451996633520105175,17484089362452647778,2933499550191717693,17497032226128667787,16089991800489671789,17779774682940963014,1331695682156718924,2645339392687413545,10866409627715593762,15883627140761247513,8033128392987188043,17884602861273084454,17811165550661833517,15483182983560549343,16098037386761723760,5462072488254111410,13340940976389262110,2861951918290670151,12847445019172529119,13143676031462427428,6790857304302304760,8905787319713719263,15130093497186382185,13391136340561285626,6968391012611043508,13021731142539928543,12826957755331607399,171667348588210104,2463736242504560114,13755083341020656399,13373757452075268278,12370134087025982232,2526267719578280927,10044754567870188322,3412248963904479]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_16 : List (List Nat) := [[w150,w2,w3,w0,w5,w4,w1],[w7,w2,w3,w84,w0,w5,w4,w1],[w2,w24,w3,w0,w5,w4,w1],[w7,w2,w3,w19,w0,w5,w4],[w2,w9,w3,w0,w4,w1],[w7,w2,w18,w3,w0,w5,w4,w1],[w7,w2,w3,w59,w0,w5,w4,w1],[w15,w7,w2,w3,w0,w5,w4,w1],[w7,w2,w3,w0,w14,w4,w1],[w2,w18,w3,w90,w0,w5,w4,w1],[w2,w3,w90,w0,w5,w4,w1],[w2,w18,w3,w0,w43,w5,w4,w1],[w2,w3,w0,w43,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_16 : LevelN true s22_T 8 s22_d_8_16 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 996 [4463702621513994866,2173745647012946463,2192673241476246315,6954366427280617954,4463597325723282206,2187657239293780503,7719684191589938662,7922531506162676258,4340394901790417597,5709991150813658146,10510607660252061547,4333133690310619793,7547407213220722866,1953220981893544209,15468490788818902844,4465192964454316242,16108741577511851407,10168631083197324850,17090589771138457485,12838402085463371019,18083042437539801298,16117888273038163773,7190344885457407206,804927361514517026,4466185304687173387,12476028956295028646,2178663401358789922,16108687500850405855,841518969924744865,12469917258795916860,2462692681404058541,17447555452133731826,12834077435219840109,2514942779611619873,350999630964842270,17522939982663142897,16077317579142882015,2016818722031992754,1955039732307190334,17583424243720380974,2169435079902711661,9245310794545431775,17379130347783921179,351106918008987725,16078689725778456059,3310219255440342257,16999694609938571094,7855649278712144607,2012948465737135839,4466466779680661278,16942564746806419382,16135248549539602866,2157544352096825876,11678117775098909306,7922889658790455994,18064520207422845439,1779275130800774701,4331085231149357329,12370017158956130578,4819412486308703548,10026724570734611956,4465525549196134578,13597409471470734158,7924847652857621178,5616237427912085470,1504038450422353808,12765648954406254263,4268841493969587704,7690657291295583775,1088493700838373017,2252075493554711220,17339225734120558078,2350155517287964797,5619670861281621682,2656960989311492065,13309994432417833488,15696038933998714842,16419946386743877449,4464264546796912118,2305277498028182347,12756410749959401696,18236164705586165430,16127647365373847357,7377857024600225983,12267361061453601171,6781126529878726310,12247175795547633334,16081979466410286955,17730618054219510754,1114427587014156605,16263037798450618726,13373753670280879715,9444912511543293921,108493087116751331,17379692562980543985,4195729780931413021,2656851651342833715,9075378504638934402,3329623939198146577,9310974763486334517,3552761711841839128,5910938348404281827,3844201984254563668,3121756551966767667,2177499224038473813,18177055810611659231,14465580729471595549,423723391606339640,18091844668802143233,1233899580327806705,12817527226106641178,2656891977581068223,18075992153886732213,630513568835518845,18086597392247838832,2283632908807888640,2269554770752282881,17385849472119215327,2656859343325048957,16070091483532819206,17868585634420880663,13405544556896865785,8010574361869672239,18086732130087203508,18156249184505913567,4016]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_17 : List (List Nat) := [[w190,w2,w18,w3,w0,w5,w4,w1],[w38,w2,w18,w3,w0,w5,w4,w1],[w38,w2,w3,w0,w5,w4,w1],[w22,w2,w18,w3,w0,w5,w1],[w2,w18,w3,w139,w0,w5,w4,w1],[w13,w2,w18,w3,w0,w5,w4,w1],[w22,w2,w165,w3,w0,w5,w4,w1],[w2,w165,w3,w0,w5,w4,w1],[w22,w2,w3,w0,w73,w5,w4,w1],[w2,w3,w0,w73,w5,w4,w1],[w22,w2,w242,w3,w0,w5,w4,w1],[w22,w2,w46,w3,w0,w5,w4,w1],[w2,w46,w3,w0,w5,w4,w1],[w22,w2,w3,w139,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_17 : LevelN true s22_T 8 s22_d_8_17 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 1017 [11610193025104359427,10542346197661647130,782166186575668447,1225006688969522672,5899467092088918752,1392139020102065937,3459063710102460383,2656853376139187080,4371774922277670396,9075823232326479164,12351985554559988177,16074232035498517215,4330969572352006948,12761708074339529665,1685865130234202810,8008771659741358442,7689498985409614950,9074953784230882078,4912854010405777905,16081979466460618603,4467311204173596898,6995660184445907234,7188092565607618065,7688460531406908190,2392782643971960110,1374616217366211122,17517581680583586099,11105300168406436381,10237453924707163635,17915846576957437151,16112223538464633677,2160216951006034337,3738139552064331658,16070027503889211440,11052959678606611764,1423614342806588918,16081793587501915906,779134418601116212,16073737981634203708,16098456477597824820,15069626107388978468,16116879001039930066,15768170092468173620,16105145496251139018,14212786637275924962,3696882006896308164,17520092424647162973,5615997596620068669,15258996047175929907,2892216078777332530,17522719858176941856,14014624496627094349,4225399973424079651,1095746386952249096,9075784833145259231,3689906264172976370,4225284887029313077,4977689216207308119,3720997158012687717,9836430388915556533,16083010806396763634,11664093953667248436,2177499224038473771,18132019131438637535,2332337013763822877,2360489071887315520,2898121341026643327,3029809955828010018,6716078640737689634,4025965869682450269,16177528216996861138,9430678908441745522,4668583555281068160,147528686915280802,10304766839507086834,54043247156453120,17754401342306061695,13890917978910292232,17344830971086244352,820638038626347991,9153845114304200716,144680340274546941,8439167229798523404,17503835826990370290,768463107793318781,11643016631407485121,2315457378851803146,15149314426649182238,9533542223953666709,6639927403267609122,4962687144347665283,6686625066589113850,12890066560174804301,6655699900087268828,15032771728024950390,14636254048835960051,5086431648348527646,7017208855163850230,13126694074449619305,8349482660189384176,3220678612651294202,7378539282457543371,15450921123022905035,16088023214370547301,4917966176184634692,13096506534150104064,1297617441786282417,16150838381916683760,6702975057367008723,0]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_18 : List (List Nat) := [[w13,w22,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w634,w5,w4,w1],[w2,w3,w0,w166,w5,w4,w1],[w361,w2,w3,w0,w5,w4,w1],[w635,w2,w3,w0,w5,w4,w1],[w13,w2,w106,w3,w0,w5,w4,w1],[w2,w106,w3,w0,w5,w4,w1],[w13,w175,w2,w3,w0,w5,w4,w1],[w13,w2,w3,w42,w0,w5,w4,w1],[w2,w3,w42,w0,w5,w4,w1],[w13,w2,w131,w3,w0,w5,w4,w1],[w2,w66,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_18 : LevelN true s22_T 8 s22_d_8_18 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 922 [5616363527151153702,2464962091158468133,1080966564886427779,9249352729371933352,5630589512321335304,5617795528744605142,9799934060651097395,15187228483973948383,15014157286508809717,7944883406802616565,16507133294740170085,4750120993803716130,10778633151095326537,3121193921223656789,848572701926052533,2820703768138670622,7092685663124195429,2172339080674538210,2965943799560553620,802250044111904546,11198682085892760242,1519145808321427894,1806245485093789255,1461381907304486425,1231753237341743889,794897557842559460,17603993567904011236,813744482984964833,797682539242320159,1161963958837465200,10416931677154198196,12875838616616846432,3234771331055792,2236914633586893835,2236914684928918000,16576354948330750448,16097647236565304657,7282153885725648724,7379262923727070479,10703179308464398216,1116901797510349897,7522707266324246965,6162583711489582445,6148070248740838998,6077987390890793303,3121756552002427480,9225736909568376917,7496292183203505423,5791770437409925216,9076605367662020470,12423960239154792100,10724563784150413414,9290926325094745161,775095984203886592,17726280697443844831,5617696234046252560,9075353473322448485,17755016440353519332,9253884335034857066,8349517844620672384,15655748814122083950,3840989945994889623,9036047581219330924,2158674636918630358,8043956039411355642,7707540347856256381,8349478141681132255,2605659097196274223,2760128514381915202,2500108162571608738,17775701260851051874,7268635967347810154,9036427325339428820,9076571076713933949,5178877212937287332,7517034884051705454,577322095367968735,17961591823334294008,7268529024986814913,9384924444714807542,2262614744917640159,8165432677281953388,17889106337937350993,16077341556920514093,3313050496874181314,4747088422899747774,7030559996595868337,12772601609798656273,16003862191811930898,5899556142562086667,14191045169229270522,18180762445015989327,3312812680743876]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_19 : List (List Nat) := [[w60,w2,w3,w0,w5,w4,w1],[w13,w2,w3,w0,w81,w5,w4,w1],[w2,w3,w58,w0,w5,w4,w1],[w13,w15,w2,w3,w0,w5,w4,w1],[w13,w2,w3,w0,w14,w4,w1],[w2,w3,w0,w130,w5,w4,w1],[w2,w3,w0,w354,w5,w4,w1],[w189,w2,w3,w0,w5,w4,w1],[w636,w2,w3,w0,w5,w4,w1],[w15,w12,w3,w0,w5,w4,w1],[w2,w12,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_19 : LevelN true s22_T 8 s22_d_8_19 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 890 [8603659341690922614,3341758223385765398,9226576796150294543,17296090862100537472,16114510519842426413,15568662990657290627,16644477196208857583,16095979831911547125,11560211809338089572,9241657194160980710,16115654053616117888,3810012257351236452,17874611439752478971,7370589457848125005,9291460672849294351,6372690712944763382,17343503666467865312,16536640477738423885,4466202896186691057,5619174978801954856,843613470449402051,17488092667461169711,1122539129555397410,3398814870867808148,18278560208827058,3389828768033624543,3389874544130853634,795768173584130802,3459767932645185030,9075654707863483823,7268715927842364789,14996707482391797516,8421449838756823055,7206008159453134323,122089583350421904,4944189139795783172,3919880577855013892,5073755120259620710,1974448720259229354,461203766788522046,135598245899436272,16077393514433815519,2169469413924758375,10511878582606128710,3333559009708743577,14114038124499586019,8164446346234502644,2160955823238279651,5352328365016080340,3689953709935813687,6137089854754994746,2157419793301238243,16465971806913814484,9259491484836710593,2865379146073146080,4747475077172493102,2491214496686294090,2500072984508247986,12821308313014313515,2181735724809779983,1231199143584214602,12766318120416320026,16177070728943862032,1735257145439715458,14547876382561602606,54056519656849408,1596004995865925238,7594868067588674724,820418379652796265,3316450902958964864,9292863310189709320,3345017966842875648,9291067860198516751,16068849469974065968,33581216274843252,14771813820972007632,17861329130104239072,3678337943884106813,794849934262889968,2445510870374232894,3689911751757647117,3689888683457327925,5860646795204703029,8334530837508084309,4873918731339011429,16077293572544221365,17430005115536857539,2165114178670267245,14775503275253694947,123661]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_20 : List (List Nat) := [[w12,w3,w0,w5,w4,w1],[w15,w21,w3,w0,w5,w4,w1],[w21,w3,w0,w5,w4,w1],[w48,w15,w2,w3,w0,w5,w4,w1],[w2,w3,w637,w0,w5,w4,w1],[w55,w15,w2,w3,w0,w5,w4,w1],[w2,w638,w3,w0,w5,w4,w1],[w60,w15,w2,w3,w0,w5,w4,w1],[w2,w3,w639,w0,w5,w4,w1],[w2,w3,w0,w14,w5,w196,w4,w1],[w2,w3,w0,w5,w196,w4,w1],[w2,w3,w0,w14,w5,w85,w4,w1],[w2,w3,w0,w5,w85,w4,w1],[w47,w2,w3,w0,w5,w76,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_20 : LevelN true s22_T 8 s22_d_8_20 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 876 [230626364424221919,3676359352976888159,233607037204200949,17352609899053614047,13177275168958964045,16069073064343428313,1620716204185551476,15911448514454040927,98850712795158000,3462270714668348639,31789083794468915,513128935825801987,1133849315245489712,13177284290991321335,3594119334263222778,8142278458041445936,17295228234110138143,18213646532796683069,7922362818558889840,1085094691490701243,17325893253973991175,8212049981648086653,590550396261250831,18424497989683982344,5616134831287950397,143190357973004312,6290948141432565791,16667241681834078208,54870201378799888,3325592588615384560,351844811896464679,7080400382037459938,12845007904992039570,12817207165273123616,590268921284526562,17347927672021528584,5617260731194773837,141872044017840216,7443869642834964511,2454027351433801728,17294090782970344160,1519708552299566973,1449613790430500119,1447371925697600026,797894882526239258,2161129815940141073,578775266455723748,5618105157175604016,17793889588372561809,18433347482479288064,537299446922223361,5616033050760896256,15059193167248351336,7052732082718944783,2162397846260146206,12008450516269793766,13143270175107311254,6775214867003878242,7125683200334365414,7990194009760210485,5412753595122287839,607569095350046198,16096822872639014534,4155032096024259921,12295836657020973881,7942127749221448088,6955818297408704053,3337543679483359711,6955917296382451250,9259434061155619928,16096678241419633571,4195728901334328497,7053575085951880025,4051919592274756831,16097676938282999288,2158040475584835191,9074916936356323163,16070043995534063112,13039643271295820436,7680343370085324534,11144556741674727066,12966393665226388847,5723656073743254239,12967313742607332603,2751177584060755758,5743486309023997790,16084973247017402987,8024040126033425841,7732514715018600933,3038007043740887887,16078461047682050346,9490198984110896561,9502394337863600952,14237249573703396361,3107694320289349106,13447942975036992426,7718590036555877872,5616282385477858015,7718596580194782200,5618122746170649611,805066859336174473,805030576003943212,14]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_21 : List (List Nat) := [[w47,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w14,w5,w67,w4,w1],[w2,w3,w0,w5,w67,w4,w1],[w132,w2,w3,w0,w5,w76,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_21 : LevelN true s22_T 8 s22_d_8_21 := levelStep_fast (nl := 751) (nx := s22_x_7) (decHints s22_P 333 [5616342646832320881,6996651610436866457,1347035477145457887,17429399023614341402,14952759887367692260,5722700729603650018,12881069754749543678,3173716221793119760,2161252715994406686,14156184767307713387,13885372467087716834,17886099134887277250,9074916936310251510,4890831464838788712,6946358861926723060,7419398289123987230,12051464649763152902,357579227306460409,522165886522075798,8095343890067752968,9241155469461880920,17729127877774798976,10727325362659806980,8007581415661625134,357580866261020687,17363329300307127904,10423177059365023859,5693946330070971910,17345402378884522128,8001616649247468403,11880214548236431119,9075483183141244401,6192464996762061625,13448512918677395423,12682341750000496802,5616433895990931456,793771806872767369,6869662753952038926,49733157382385845,3595]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8 : List (List Nat) := ((((s22_d_8_0 ++ s22_d_8_1) ++ (s22_d_8_2 ++ (s22_d_8_3 ++ s22_d_8_4))) ++ ((s22_d_8_5 ++ (s22_d_8_6 ++ s22_d_8_7)) ++ (s22_d_8_8 ++ (s22_d_8_9 ++ s22_d_8_10)))) ++ (((s22_d_8_11 ++ s22_d_8_12) ++ (s22_d_8_13 ++ (s22_d_8_14 ++ s22_d_8_15))) ++ ((s22_d_8_16 ++ (s22_d_8_17 ++ s22_d_8_18)) ++ (s22_d_8_19 ++ (s22_d_8_20 ++ s22_d_8_21)))))
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_8_0 s22_l_8_1) (LevelN_append s22_l_8_2 (LevelN_append s22_l_8_3 s22_l_8_4))) (LevelN_append (LevelN_append s22_l_8_5 (LevelN_append s22_l_8_6 s22_l_8_7)) (LevelN_append s22_l_8_8 (LevelN_append s22_l_8_9 s22_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append s22_l_8_11 s22_l_8_12) (LevelN_append s22_l_8_13 (LevelN_append s22_l_8_14 s22_l_8_15))) (LevelN_append (LevelN_append s22_l_8_16 (LevelN_append s22_l_8_17 s22_l_8_18)) (LevelN_append s22_l_8_19 (LevelN_append s22_l_8_20 s22_l_8_21)))))
def s22_x_8 := toC16 s22_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_8 : 271 = s22_d_8.length := by decide +kernel
def s22_d_9_0 : List (List Nat) := [[w32,w2,w3,w0,w5,w4,w1],[w2,w3,w33,w0,w5,w4,w1],[w77,w2,w3,w0,w5,w4,w1],[w35,w2,w3,w0,w5,w4,w1],[w39,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w16,w5,w4,w1],[w20,w2,w3,w0,w5,w4,w1],[w23,w2,w3,w0,w5,w4,w1],[w56,w2,w3,w0,w5,w4,w1],[w78,w2,w3,w0,w5,w4,w1],[w26,w2,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_9_0 : LevelN true s22_T 9 s22_d_9_0 := levelStep_fast (nl := 271) (nx := s22_x_8) (decHints s22_P 931 [5149612150059496167,12080755401547028343,10101001305242171191,115669735612919671,1684086651740070897,2178527303306035935,15056065495359845872,12643607714387589695,6297990850025576312,8599437908150540119,14623401157806912135,2536584179430340850,6410109012660048607,8943571132185583096,4161853317407432085,6665148425676216890,17932637516263804715,12478903873538570360,16091323745860532367,9164389787644014077,8752592457305126770,17543675222542040953,17090587926921181080,2157802457740997607,16086350594449994285,2157403373852107490,3738795864764834637,16402945126562275102,16106094336666922833,9984288781514962385,15122905931174236639,6760429895619813627,6904545488511357407,3310907872710943455,17831562196168138686,3978744828444220701,16073876893961639767,17523888718420738785,11599072714657427878,17876186063410437624,1126167323885915949,3887415310710448368,16275866245468205391,8623863295534636664,18150033678017306228,16084459261297937949,17830515270748110305,9111976648154001197,16088070500894658163,17429911258124058593,5760913138188807981,11461936762303955822,8594967561142210815,3977225887995491044,17578076310019961311,6165240912210579229,13582607947629791887,17428705759217180604,279049411636510202,4849235365145638775,17428660094694203200,4193026099042126172,3124095023091670874,3674987856354300592,17311269371036614076,8606663520730440179,10914245195938792159,4010358123816417175,16659164628415330167,17654918963390768967,3312400683923332889,2178056527140753296,10465798459879855071,3693854050663801076,3598907858914427892,16088016969235952143,16088067344093692674,3311434990548909314,4967520917747156192,6293729068293243572,1581737041462772855,1359838896161232375,16569652049478080208,161563612236682207,17786139265053882852,11042051350260051411,2584916055845468025,8617519652894898037,3106123707588257703,16263315460377221915,12818122572377071361,10633528349334344161,18145529949566409566,13920057654326255563,9177793841835287519,17916343486816687237,1957688334756868669,8280282805931824923,11019179912251683699,16797893939443052318,13108041293953014258,8602488779118911969,8611495978369953271,8832172360650422087,8661512192155940730,3347276570706435902,2512739361504767472,17431976402518757884,879292312078758717,17344189129294808351,12895247819734700861,2008351]) s22_cfg s22_l_8 s22_n_8 rfl (by decide +kernel)
def s22_d_9_1 : List (List Nat) := [[w11,w2,w3,w0,w5,w4,w1],[w2,w49,w3,w0,w5,w4,w1],[w2,w3,w0,w6,w5,w4,w1],[w8,w2,w3,w0,w5,w4,w1],[w80,w2,w3,w0,w5,w4,w1],[w2,w10,w3,w0,w5,w4,w1],[w7,w2,w3,w0,w5,w4,w1],[w2,w18,w3,w0,w5,w4,w1],[w22,w2,w3,w0,w5,w4,w1],[w2,w3,w139,w0,w5,w4,w1],[w13,w2,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_9_1 : LevelN true s22_T 9 s22_d_9_1 := levelStep_fast (nl := 271) (nx := s22_x_8) (decHints s22_P 989 [4588942890215881386,11471864458883839027,16302454127474587959,16084385304398213811,8280565242441986801,17294717567857787763,11759707518923500742,4467078128619216670,14929050353177378836,11803832660261748482,4890819921206627358,4932694133089509029,589417431716597889,17623873851470246984,11758323190102004525,17619275761087329348,2031931693770925132,5423423688963227408,17514430712641675166,5696283732004851649,17563809512767991564,17578077034401504797,17473741013680869421,11462837461502095960,13815393151776045491,2252353022115065343,11508373034163715572,3004668360154623562,17508632244016445391,17457427645865104429,9452487579791127105,5743395942088526495,17965948822186836703,17481207032661918765,11674788183389758509,16119858547929328379,6043587381966875731,2277514762065250045,2284486074254096820,18054671777316285943,16116689128108021037,5971651711825024594,18021731062091427320,17754279468767098157,7196600737998121745,1356111025530855192,8083386225869906399,12839198211067082228,2270445264003075084,11508372983695479281,8927592350739521354,7124431152373640689,17381130330947129537,4467117690114266685,17585505836418446582,16084392712659555885,1294702118930200162,8362078333922697083,5971566897072057844,17898113354767617606,11974495972215789101,8349467186761478628,3310678448636640759,3334924517864113280,17473169832920568543,7202002638613956141,15476567400393973314,450092179570648055,8349662911570042737,1828242584646840703,17943149602454626783,14685044512559530285,8277406767963552879,4792920559894081009,12444979447835602425,1016520756223532961,4912847867253300011,16840698426933844895,16265751832574766579,14685014825826725523,16265061622213622927,12622871636034320161,8277407867576200698,9430507030722391551,12863088854104406337,1961667228778603178,9430286016690465566,6625394832657215925,14770121087117031359,13749396941839397353,5971629013015065057,3356433926851014143,2203352800206226143,2169494968756515247,1954159485935693305,8342968867959567134,1383662674925919729,11578529051697187827,2539453690120691502,2198565687687125674,15380600958579769007,18021485895179276690,1349624701199722797,10155909896094342955,14280335400413709023,10583246538520072913,15245493331706359058,3043854911724712658,3259513918487244205,16093945283102780845,16087608454225536658,16074804964675680146,17953983816640121234,11714671508740614445,4463826079724420594,4210640403015393178,9940391325003870687,2846049830689386986,2549845694118183647,3360409761171188623,6757983234545910751,15826738838364151645,15408434914277586132,3311399721278285268,16263026151346435305,5738675883059659841,10583177894927919422,11863682721359454652,3106123707585347060,16797893545660324635,11736145530863083957,18279942980816437091,3314159903058354075,3311997435092655994,4466061061948706714,1953202259081698219,6781845796124425135,17503603902468005364,4840797919964614553,4927746838535347739,17874585907737750521,3356468021032050560,17950815719913718004,2169361256629787181]) s22_cfg s22_l_8 s22_n_8 rfl (by decide +kernel)
def s22_d_9_2 : List (List Nat) := [[w2,w3,w59,w0,w5,w4,w1],[w15,w2,w3,w0,w5,w4,w1],[w2,w3,w0,w14,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_9_2 : LevelN true s22_T 9 s22_d_9_2 := levelStep_fast (nl := 271) (nx := s22_x_8) (decHints s22_P 254 [16462040021041709955,4936933784222708787,3311240887714204148,16077465496542125991,12283917569011939715,4946260394307568714,11665462395025441460,3450307135318189118,13255957406462697970,8481086514025926591,16072977063718859487,16069216065769306290,11109812601468136114,16115195250884582800,3099024858671872707,4841427338878795248,17619070396280767363,15698579929281049645,2281141320495410681,3311444561068229104,12961148755606391498,2209525926415113899,12934028226431219,16946479917559917043,14929047837843519091,3312520547450085811,3311679404939337574,15266935821492740091,12286628124539674465,5489309393371405086,17503690948948055007,2205235366089906733,16797049107161746971,2106978462113]) s22_cfg s22_l_8 s22_n_8 rfl (by decide +kernel)
def s22_d_9 : List (List Nat) := (s22_d_9_0 ++ (s22_d_9_1 ++ s22_d_9_2))
theorem s22_l_9 : LevelN true s22_T 9 s22_d_9 := (LevelN_append s22_l_9_0 (LevelN_append s22_l_9_1 s22_l_9_2))
def s22_x_9 := toC16 s22_d_9
theorem s22_n_9 : 25 = s22_d_9.length := rfl
def s22_d_10 : List (List Nat) := [[w2,w3,w0,w5,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_10 : LevelN true s22_T 10 s22_d_10 := levelStep_fast (nl := 25) (nx := s22_x_9) (decHints s22_P 60 [17991751801897547087,17987291009804644119,13443026062014352413,6409679860836201138,17985056801136427487,12952347007837659050,9870086699300549298,17488245291470201471,10572511950896324125,698783162847]) s22_cfg s22_l_9 s22_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 11 := lowSearch s22_B s22_l_10 (by decide +kernel)

def T_raw : Nat := 17267918039242831861
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s22_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 11) (by decide +kernel) (by decide +kernel) s22_B (by change LowN true s22_R s22_T 11; exact s22_L) h hlt

end PEqualNP.Outside.V_meta_128081__k13

theorem PEqualNP.Outside.V_meta_128081__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17267918039242831861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17267918039242831861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128081__k13.upper, PEqualNP.Outside.V_meta_128081__k13.lower⟩
