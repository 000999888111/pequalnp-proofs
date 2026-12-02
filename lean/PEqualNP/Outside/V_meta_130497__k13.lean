import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130497__k13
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
def w1 : Nat := 18374966859414961920
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18446744069414584320
def w5 : Nat := 14757395255531667456
def w6 : Nat := 14757395258967641292
def w7 : Nat := 71777214277877760
def w8 : Nat := 18446742978492890880
def w9 : Nat := 71776119077928960
def w10 : Nat := 281470681743360
def w11 : Nat := 11574427654092267680
def w12 : Nat := 2459565878785256106
def w13 : Nat := 9838263503687778304
def w14 : Nat := 3038287261355125418
def w15 : Nat := 12249977906276641280
def w16 : Nat := 18374967950353367040
def w17 : Nat := 13889313181676863488
def w18 : Nat := 18389322083243917056
def w19 : Nat := 17294086455919964160
def w20 : Nat := 18085043209519168250
def w21 : Nat := 14699973484109365248
def w22 : Nat := 1152657617521213440
def w23 : Nat := 12297829379609722880
def w24 : Nat := 3674993375305596672
def w25 : Nat := 723401728380766730
def w26 : Nat := 3472328299461538032
def w27 : Nat := 3689292524041469952
def w28 : Nat := 12249978636421081770
def w29 : Nat := 14468034564246732800
def w30 : Nat := 18446650250148948650
def w31 : Nat := 2314885532974358688
def w32 : Nat := 17361641477096079360
def w33 : Nat := 18432388630837264128
def w34 : Nat := 12249977906287782570
def w35 : Nat := 18374967954631622400
def w36 : Nat := 17940362863708270832
def w37 : Nat := 723401731075648170
def w38 : Nat := 6148820867675914240
def w39 : Nat := 1152640029898506240
def w40 : Nat := 17216961134316923562
def w41 : Nat := 11574427651397386240
def w42 : Nat := 922126094231669964
def w43 : Nat := 14699973487531969536
def w44 : Nat := 47851476196393130
def w45 : Nat := 13889313184910721216
def w46 : Nat := 12297828652328593920
def w47 : Nat := 14771750479360622592
def w48 : Nat := 17207390839068731904
def w49 : Nat := 4539697697900265216
def w50 : Nat := 57421771435671756
def w51 : Nat := 12153149036662136992
def w52 : Nat := 57421771422302208
def w53 : Nat := 17072280788506026144
def w54 : Nat := 17361640450346250240
def w55 : Nat := 922126094016970752
def w56 : Nat := 6917353101485670400
def w57 : Nat := 9982943849498675722
def w58 : Nat := 12297641735351828480
def w59 : Nat := 6124988953138320640
def w60 : Nat := 11574426966897500160
def w61 : Nat := 723578337436019370
def w62 : Nat := 17294086455935693040
def w63 : Nat := 18446649520004508160
def w64 : Nat := 868082073854803968
def w65 : Nat := 768437724664957450
def w66 : Nat := 9838263505978427528
def w67 : Nat := 3617008645272435450
def w68 : Nat := 11529391657808076960
def w69 : Nat := 768438411859724970
def w70 : Nat := 187647121205930
def w71 : Nat := 18446744073709486080
def w72 : Nat := 1012762419665701386
def w73 : Nat := 17294087486712115440
def w74 : Nat := 723402415575534250
def w75 : Nat := 18374966855136706560
def w76 : Nat := 6845575888801652480
def w77 : Nat := 18062524867600773120
def w78 : Nat := 9259542121117908992
def w79 : Nat := 18446462598732840960
def w80 : Nat := 12259548201524832938
def w81 : Nat := 17361376567555522560
def w82 : Nat := 3746769494383525632
def w83 : Nat := 16204198714651222176
def w84 : Nat := 17063273451801845760
def w85 : Nat := 14771750698387243008
def w86 : Nat := 9838301033112054442
def w87 : Nat := 1152656586729062400
def w88 : Nat := 14757394382794312704
def w89 : Nat := 12252792698994076170
def w90 : Nat := 5533882481188536320
def w91 : Nat := 12288259087224842752
def w92 : Nat := 1085367505901322240
def w93 : Nat := 14699974360282693632
def w94 : Nat := 11529390970613309440
def w95 : Nat := 18374686483949813760
def w96 : Nat := 14757170082422194176
def w97 : Nat := 14612714910057630218
def w98 : Nat := 11574251045037015040
def w99 : Nat := 16915778313610373632
def w100 : Nat := 5497853134413758464
def w101 : Nat := 3746770585305219072
def w102 : Nat := 5533882482476993740
def w103 : Nat := 14450019894080618496
def w104 : Nat := 18446726485818470400
def w105 : Nat := 18413248040363163392
def w106 : Nat := 4557361352217133056
def w107 : Nat := 14771525302815227904
def w108 : Nat := 9847833798935969962
def w109 : Nat := 768438411849239050
def w110 : Nat := 12249978633568911360
def w111 : Nat := 2449995583537064448
def w112 : Nat := 12321754752646840320
def w113 : Nat := 4919131752989213764
def w114 : Nat := 5787213827046133840
def w115 : Nat := 18226345803934399728
def w116 : Nat := 16782920097221091488
def w117 : Nat := 16927600443031988906
def w118 : Nat := 18229723554993205488
def w119 : Nat := 768438411680808960
def w120 : Nat := 14757170078986272768
def w121 : Nat := 11529390970623795360
def w122 : Nat := 1152656522572926720
def w123 : Nat := 72057589742960640
def w124 : Nat := 18384537154663153578
def w125 : Nat := 18422818335600213760
def w126 : Nat := 17197820544983690922
def w127 : Nat := 3526372316402430192
def w128 : Nat := 6872493027072409600
def w129 : Nat := 18014673391583296000
def w130 : Nat := 17063273589240799392
def w131 : Nat := 18014674465325120250
def w132 : Nat := 18062525211198157040
def w133 : Nat := 11538398307317489824
def w134 : Nat := 18216212549936934912
def w135 : Nat := 8102099360020492528
def w136 : Nat := 17216923604892647424
def w137 : Nat := 14700029559202447104
def w138 : Nat := 9871759025933058048
def w139 : Nat := 2449995729565952682
def w140 : Nat := 17207390985097620138
def w141 : Nat := 9847833652907081728
def w142 : Nat := 14738254668480171008
def w143 : Nat := 5533881932721179724
def w144 : Nat := 15924971275877897472
def w145 : Nat := 14916149565009694464
def w146 : Nat := 1085086039514480640
def w147 : Nat := 47851476185251840
def w148 : Nat := 18229723555195321596
def w149 : Nat := 1080880403494997760
def w150 : Nat := 264913582878960
def w151 : Nat := 9857404096456984780
def w152 : Nat := 13835269164735971328
def w153 : Nat := 54044020174749888
def w154 : Nat := 14703351238792891404
def w155 : Nat := 3472328296227680304
def w156 : Nat := 3978709273239617280
def w157 : Nat := 1095216660480
def w158 : Nat := 12321754025354570240
def w159 : Nat := 5533882482468605004
def w160 : Nat := 3074316608129903274
def w161 : Nat := 8574984536675385088
def w162 : Nat := 18429010879577128704
def w163 : Nat := 3732415146727898880
def w164 : Nat := 578721384860518536
def w165 : Nat := 10127624195174829068
def w166 : Nat := 868082077290777804
def w167 : Nat := 12295014589745113600
def w168 : Nat := 11529390970792225450
def w169 : Nat := 9570295248191658
def w170 : Nat := 3746713419290443776
def w171 : Nat := 12297652773417781770
def w172 : Nat := 12249977903424471040
def w173 : Nat := 17216961135462248174
def w174 : Nat := 868082074056920076
def w175 : Nat := 12297917687000660730
def w176 : Nat := 14757320200119158920
def w177 : Nat := 18374873400926579200
def w178 : Nat := 11574515958619894000
def w179 : Nat := 18062524867779689130
def w180 : Nat := 12316969972951591662
def w181 : Nat := 18422818335611355050
def w182 : Nat := 3746713415867891712
def w183 : Nat := 3038287080966498816
def w184 : Nat := 10344644099508735744
def w185 : Nat := 14450020168958525632
def w186 : Nat := 18070969245918886400
def w187 : Nat := 18028747355183577850
def w188 : Nat := 14468089754576550650
def w189 : Nat := 18014673391599680250
def w190 : Nat := 4611473816978194176
def w191 : Nat := 12321754025348999680
def w192 : Nat := 17348130476082130944
def w193 : Nat := 18446568151849041920
def w194 : Nat := 105548821299200
def w195 : Nat := 18446744073692839680
def w196 : Nat := 11565420317388087296
def w197 : Nat := 2315026820218527904
def w198 : Nat := 9259577442928992416
def w199 : Nat := 14699973487545339084
def w200 : Nat := 9259542123273814144
def w201 : Nat := 12912862137981861888
def w202 : Nat := 153687682515077802
def w203 : Nat := 12144141699957956608
def w204 : Nat := 2521772794962771968
def w205 : Nat := 17207953797612743178
def w206 : Nat := 14902110923153648298
def w207 : Nat := 144715667621980842
def w208 : Nat := 12153113714851053568
def w209 : Nat := 16927554083154952192
def w210 : Nat := 3026465131933510144
def w211 : Nat := 17303093792624144544
def w212 : Nat := 11822129421615274
def w213 : Nat := 3038240901478088704
def w214 : Nat := 18446744069431296000
def w215 : Nat := 9871759537017454592
def w216 : Nat := 18384537008634265344
def w217 : Nat := 17159539362894621354
def w218 : Nat := 12321755120565660330
def w219 : Nat := 14699974579326025728
def w220 : Nat := 732409065084947114
def w221 : Nat := 3038251939544041994
def w222 : Nat := 17149970089848646314
def w223 : Nat := 936480493212205056
def w224 : Nat := 792363097690933770
def w225 : Nat := 11601168182206791680
def w226 : Nat := 18420003542883434240
def w227 : Nat := 5497853137849732300
def w228 : Nat := 11601167774201610240
def w229 : Nat := 17365863601763450880
def w230 : Nat := 6917352414290903040
def w231 : Nat := 9799982322739576832
def w232 : Nat := 12321755120554519040
def w233 : Nat := 14766965550779859114
def w234 : Nat := 792363100375329450
def w235 : Nat := 15046755948164042832
def w236 : Nat := 2459528349360979968
def w237 : Nat := 17307597460976234736
def w238 : Nat := 2521771848643881642
def w239 : Nat := 2497847059733457578
def w240 : Nat := 759431075155544586
def w241 : Nat := 18446518678120824576
def w242 : Nat := 3746770589583474432
def w243 : Nat := 2459715996482185898
def w244 : Nat := 2497846475617905322
def w245 : Nat := 12614494247442186240
def w246 : Nat := 12252792699004562090
def w247 : Nat := 12295013902560832000
def w248 : Nat := 18084954904823070720
def w249 : Nat := 1080880407521591040
def w250 : Nat := 280375465148160
def w251 : Nat := 18446742978492825600
def w252 : Nat := 71776123356119040
def w253 : Nat := 11719107999768421026
def w254 : Nat := 16204198715729174752
def w255 : Nat := 15914838024376868060
def w256 : Nat := 2459565876494606882
def w257 : Nat := 17940362863843014904
def w258 : Nat := 5497853135693827148
def w259 : Nat := 14468034567615334600
def w260 : Nat := 1012762419733073422
def w261 : Nat := 17149969068787297792
def w262 : Nat := 14916149568230969088
def w263 : Nat := 12658122850304700330
def w264 : Nat := 18374742559042843392
def w265 : Nat := 18216212550151634124
def w266 : Nat := 225176545447116
def w267 : Nat := 6172840429334713770
def w268 : Nat := 5479838462302243852
def w269 : Nat := 11596945995831746800
def w270 : Nat := 12605204747216924398
def w271 : Nat := 18413248040372076424
def w272 : Nat := 14738254668489084040
def w273 : Nat := 14771525306237779968
def w274 : Nat := 3689292520605548544
def w275 : Nat := 432070682025656320
def w276 : Nat := 14468033705253273600
def w277 : Nat := 3746770589600186112
def w278 : Nat := 71777214294589440
def w279 : Nat := 6510792164482153210
def w280 : Nat := 18446744073709551360
def w281 : Nat := 4340410373316342000
def w282 : Nat := 3036035427181701802
def w283 : Nat := 18374966859431673600
def w284 : Nat := 14757254521479233536
def w285 : Nat := 5534023218676944076
def w286 : Nat := 5533881934868696268
def w287 : Nat := 5533881931432722432
def w288 : Nat := 5787390436101386480
def w289 : Nat := 1013009672343038634
def w290 : Nat := 12587011257089523712
def w291 : Nat := 13906834174360092672
def w292 : Nat := 15420043650582642688
def w293 : Nat := 3098195071523028992
def w294 : Nat := 3098242343359217664
def w295 : Nat := 3038522369296564224
def w296 : Nat := 13513256878993374976
def w297 : Nat := 3074316058374089386
def w298 : Nat := 14929660570065965040
def w299 : Nat := 2449995583548205738
def w300 : Nat := 17654379923751630080
def w301 : Nat := 12649678472143220480
def w302 : Nat := 18067028536131779322
def w303 : Nat := 12114867855713935520
def w304 : Nat := 13889366164393488624
def w305 : Nat := 4268016114224531978
def w306 : Nat := 14973571336431996672
def w307 : Nat := 9857404094161879040
def w308 : Nat := 2464351026403781290
def w309 : Nat := 17149969067657570986
def w310 : Nat := 936481536872546304
def w311 : Nat := 792364149941864970
def w312 : Nat := 14902075601342564874
def w313 : Nat := 10127624194972712960
def w314 : Nat := 13474976501204057856
def w315 : Nat := 5533881931634838540
def w316 : Nat := 4294901760
def w317 : Nat := 6917247552664371200
def w318 : Nat := 11529215050363371520
def w319 : Nat := 16126510434567085824
def w320 : Nat := 14736002834306747392
def w321 : Nat := 11529391655123681280
def w322 : Nat := 922126094219086860
def w323 : Nat := 5533882482333860932
def w324 : Nat := 5533882481390652428
def w325 : Nat := 11683078653128387242
def w326 : Nat := 13416428009468001008
def w327 : Nat := 768437681715284480
def w328 : Nat := 6149102336926023680
def w329 : Nat := 11718966712658995882
def w330 : Nat := 13455119823650091248
def w331 : Nat := 14754017507694136320
def w332 : Nat := 720586981297400490
def w333 : Nat := 1148435432724299520
def w334 : Nat := 11577242401175633920
def w335 : Nat := 768437727349353130
def w336 : Nat := 17294087482685521920
def w337 : Nat := 768437724486041600
def w338 : Nat := 18386788988836577194
def w339 : Nat := 15348501727481451776
def w340 : Nat := 15408221701549654016
def w341 : Nat := 9871608908236128256
def w342 : Nat := 9799982906855129088
def w343 : Nat := 15996504402886066176
def w344 : Nat := 2521734319219605504
def w345 : Nat := 15925008659273285376
def w346 : Nat := 14771749603187294208
def w347 : Nat := 18082791375345744634
def w348 : Nat := 721149894207343114
def w349 : Nat := 9982802562254506506
def w350 : Nat := 922125269383249920
def w351 : Nat := 11529391657986992810
def w352 : Nat := 14736002834315136128
def w353 : Nat := 14757253971723439180
def w354 : Nat := 6872211560685568000
def w355 : Nat := 18062513142518968320
def w356 : Nat := 12250066897999035120
def w357 : Nat := 1130139275786977280
def w358 : Nat := 14703351235369500672
def w359 : Nat := 723578337267548160
def w360 : Nat := 17723165732147036160
def w361 : Nat := 12659353634660679680
def w362 : Nat := 14738254084373531648
def w363 : Nat := 868294004721057792
def w364 : Nat := 12249978593471408800
def w365 : Nat := 18442521884617670400
def w366 : Nat := 5787213829741015280
def w367 : Nat := 17361376563513262080
def w368 : Nat := 18377781652142882730
def w369 : Nat := 17723071910018088960
def w370 : Nat := 1152640033925038080
def w371 : Nat := 6124988955990490880
def w372 : Nat := 12321567105525678080
def w373 : Nat := 723578340130859690
def w374 : Nat := 11574438689463380650
def w375 : Nat := 15986934253666762752
def w376 : Nat := 18446686903399809024
def w377 : Nat := 72056494543077120
def w378 : Nat := 723578337435978250
def w379 : Nat := 12249978636421081600
def w380 : Nat := 18420003542893920160
def w381 : Nat := 45036683478958240
def w382 : Nat := 176609055252640
def w383 : Nat := 6872316418017198080
def w384 : Nat := 18379189044211875840
def w385 : Nat := 18422817605466914560
def w386 : Nat := 1081144286285725440
def w387 : Nat := 18374967589559402410
def w388 : Nat := 18374702976624234240
def w389 : Nat := 12297641732488560640
def w390 : Nat := 48038393173158570
def w391 : Nat := 1085102528146640640
def w392 : Nat := 12297642465496268970
def w393 : Nat := 47851479048563370
def w394 : Nat := 12297641735351872170
def w395 : Nat := 18374686483949879040

def s0_T : Nat := 13744632839234567870
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,128]
def s0_QM : List Nat := [1,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w113,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w6,w20],[w113,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64]
def s1_QM : List Nat := [1,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,3,1]]
def s1_d_1 : List (List Nat) := [[w253,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w11,w2,w6],[w25,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w6,w254],[w255,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w6,w173,w0],[w256,w6,w0],[w11,w6,w0],[w114,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 16782920098433788136
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,128]
def s3_QM : List Nat := [1,2,4,16]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w2,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 16765468383585691818
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[1,3,5,7,11,13,14,15],[0,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,128,2048,8192,16384,32768]
def s4_QM : List Nat := [1,4,16,64,256,512,1024,4096]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,7,1,10,11,5,6,12,16,2,4,8,9,3,14]]
def s4_d_3 : List (List Nat) := [[w2,w6,w257,w1],[w258,w2,w0,w1],[w76,w2,w6,w0],[w2,w259,w0,w1],[w260,w2,w6,w1],[w2,w6,w261,w0],[w2,w45,w148,w1],[w2,w6,w262,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 8 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w66,w2,w6,w0,w1],[w2,w6,w173,w0,w1],[w25,w2,w6,w0,w1],[w113,w2,w6,w0,w1],[w2,w45,w6,w0,w1],[w2,w6,w0,w148,w1],[w174,w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 8) (nx := s4_x_3) (decHints s4_P 12 [140810609180722]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 7 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 7) (nx := s4_x_4) (decHints s4_P 16 [7286265830315893650,10355633]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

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
def s5_d_2 : List (List Nat) := [[w2,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 12159904539318724800
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[1],[]],[6,7,11,13,15],[0,1,2,3,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [64,128,2048,8192,32768]
def s6_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,7,8,3,4,5,6,9,10]]
def s6_d_2 : List (List Nat) := [[w42,w15,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w15,w43,w6,w0],[w50,w15,w6,w0],[w42,w2,w0,w1],[w89,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 1) (nx := s6_x_2) (decHints s6_P 2 [101]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 4 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w15,w6,w0,w1],[w2,w45,w6,w0,w1],[w2,w43,w6,w0,w1],[w50,w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 4) (nx := s6_x_3) (decHints s6_P 13 [1267127850189568]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 4 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 4) (nx := s6_x_4) (decHints s6_P 17 [8187985169561433824,642]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 12463902152801692920
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1)]),(1,[]),(2,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,64,128,1024,2048,8192,32768]
def s7_QM : List Nat := [1,2,4,256,512,4096,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,0,1,4,5,3,6]]
def s7_d_3 : List (List Nat) := [[w42,w2,w0,w1],[w263,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w174,w2,w0,w1],[w2,w6,w19,w0,w1],[w149,w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 8 [70328849]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 11 [28521529513745376]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 12298392341016521388
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s8_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 9838263952655026416
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[4,7,11,19],[0,3,8,9,12,20])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,128,2048,524288]
def s9_QM : List Nat := [1,8,256,512,4096,1048576]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 4 6 64 266305 16777215 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 3083886901221665484
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,64,128,512,2048,8192]
def s10_QM : List Nat := [1,2,16,32,256,1024,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1504]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 16918593107414149834
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s11_QM : List Nat := [1,4,16,32,256,1024,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 3327647950551526958
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32]
def s12_QM : List Nat := [1,16,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_2 : List (List Nat) := [[w2,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 255020220199601034
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,128,256,512]
def s13_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,1]]
def s13_d_3 : List (List Nat) := [[w44,w6,w0,w1],[w2,w6,w148,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 4 [12816]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12451517064844979404
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 13762647512626151166
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s15_QM : List Nat := [1,256,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 7 13 3 8 78536544841 549755813887 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2016]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9262356915991249034
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,8,128,32768]
def s16_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12451600679268317400
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (281470681808895,4,[2,1,0,3],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (4919131752989213764,4,[2,4,3],false) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (17361641481138401520,5,[4,3,1,0],true) := mkSlice (w := 4) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (3472328296227680304,3,[4,0,3],true) := mkSlice (w := 4) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (71777214294589695,4,[1,2,0,4],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (18374686483949813760,3,[0,1,2],false) := mkSlice (w := 24) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (1095216660735,3,[1,2,0],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (14757395258967641292,5,[0,2,4,3],false) := mkSlice (w := 2) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (3689348814741910323,4,[2,3,0,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(23925738098196565,3,[1,2,4],false),(17361376567555522560,3,[0,1,3],false),(6148914691236517205,5,[1,2,3,4],false),(6124988953138320640,4,[1,2,4],false),(281470681808895,4,[2,1,0,3],false),(4919131752989213764,4,[2,4,3],false),(17361641481138401520,5,[4,3,1,0],true),(18374966859414961920,6,[0,1,2,4],false),(3472328296227680304,3,[4,0,3],true),(18446462603027742720,4,[0,1,2,3],false),(71777214294589695,4,[1,2,0,4],false),(18374686483949813760,3,[0,1,2],false),(1095216660735,3,[1,2,0],false),(14699973487531969536,4,[0,2,4],false),(14757395258967641292,5,[0,2,4,3],false),(3689348814741910323,4,[2,3,0,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(6,[(2,0,3)]),(15,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,6,7,11,12,13,14,18,22,23,26,27,29,31],[0,1,2,5,9,10,16,20,21,25,28,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,64,128,2048,4096,8192,16384,262144,4194304,8388608,67108864,134217728,536870912,2147483648]
def s17_QM : List Nat := [1,2,4,32,512,1024,65536,1048576,2097152,33554432,268435456,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 17 17 4095 15 12 4096 (ofL [281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[3,2,5,6,1,7,14,0,9,4,8,13,12,10,16,17],[18,19,23,26,20,21,22,24,25,15,27,28,32,11,29,30],[31,33]]
def s17_d_4 : List (List Nat) := [[w114,w6,w19,w30],[w2,w175,w6,w19,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 7 [71779447]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 2 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w114,w6,w0,w1,w30],[w114,w2,w6,w19,w3],[w38,w6,w0,w1,w30],[w2,w176,w0,w1,w3],[w2,w6,w0,w177,w3],[w2,w176,w0,w1,w30],[w2,w6,w19,w0,w30],[w2,w6,w0,w177,w30],[w178,w2,w6,w0,w1,w3],[w150,w38,w2,w6,w0,w1],[w38,w178,w2,w6,w0,w1],[w38,w2,w6,w19,w0],[w2,w6,w0,w264,w3],[w2,w19,w0,w265,w3],[w42,w2,w19,w0,w3],[w150,w2,w6,w19,w3],[w2,w175,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 2) (nx := s17_x_4) (decHints s17_P 165 [21115176493842449,4613832558611989572,299508068150345803,4805350331357766152,9819045827723805184,308342663046760200,322156937070527600,1953159378508035088,3132864285193469959,16263255485903319527,13405821009918996656,5377546119151961521,5969947]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 17 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w114,w2,w6,w0,w1,w3],[w2,w6,w0,w1,w3,w30],[w2,w6,w0,w1,w30],[w38,w2,w6,w0,w1,w3],[w38,w2,w6,w0,w1],[w2,w45,w6,w0,w1,w3],[w2,w96,w6,w0,w1,w3],[w266,w2,w6,w0,w1,w3],[w2,w6,w19,w0,w3],[w2,w6,w81,w0,w1,w3],[w150,w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 17) (nx := s17_x_5) (decHints s17_P 318 [10991322207017656851,226043421210521889,10478629353582310235,9817924317338108642,5787225268263551812,7937226076337780961,326583405376561851,15795129285465989323,12817826643156469072,2408038082092644609,16329508956883826974,7363985801708833797,3920730387394154678,4279459947782214454,11978201034629626419,11759943416818018571,2766266474209544971,11532320757227348914,12716828733172002928,16360271934030786753,12876964879985675169,7185855031015120433,4481843945992263227,12939886693661983033,13957652001957524818,53711665]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 11 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 11) (nx := s17_x_6) (decHints s17_P 36 [13092278940841615713,8871623109043264278,4590165407758118070,485]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 615006262862082288
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,23,31),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s18_B s10_B s10_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[4,23,27],[0,11,20,21,22,25,26,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,8388608,134217728]
def s18_QM : List Nat := [1,2048,1048576,2097152,4194304,33554432,67108864,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 3 8 256 65793 16777215 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [3808]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 644024573749102832
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,64,128,2048]
def s19_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2784]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 264027556895392682
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s20_B s12_B s12_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,128,256,512]
def s20_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12159997722929200512
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (1085102592571150095,4,[3,1,0,4],false) := mkSlice (w := 0) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (281470681808895,6,[3,1,2,0],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (18374966859414961920,4,[4,1,2,0],true) := mkSlice (w := 8) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (1080880403494997760,3,[4,0,1],true) := mkSlice (w := 8) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_12 : SliceProp true s21_R s21_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_13 : SliceProp true s21_R s21_T (3674993371882992384,3,[4,0,2],true) := mkSlice (w := 8) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_14 : SliceProp true s21_R s21_T (3689348814741910323,4,[3,2,0,4],false) := mkSlice (w := 0) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_15 : SliceProp true s21_R s21_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(13889313184910721216,4,[0,3,4],false),(4919131752989213764,4,[2,3,4],false),(5787213827046133840,4,[1,3,4],false),(1085102592571150095,4,[3,1,0,4],false),(187647121205930,4,[1,2,3],false),(6148914691236517205,5,[1,2,3,4],false),(281470681808895,6,[3,1,2,0],false),(18446462603027742720,6,[0,1,2,3],false),(18374966859414961920,4,[4,1,2,0],true),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(1080880403494997760,3,[4,0,1],true),(12297641735351828480,4,[1,2,3],false),(3674993371882992384,3,[4,0,2],true),(3689348814741910323,4,[3,2,0,4],false),(17361376567555522560,3,[0,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_15
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,1),(1,0,2)]),(2,[]),(3,[]),(2,[(2,0,1)]),(1,[(2,0,1)]),(4,[]),(5,[]),(6,[]),(7,[(0,2,3),(3,4,1)]),(6,[(0,0,2),(3,4,1)]),(8,[]),(9,[]),(10,[]),(7,[]),(11,[]),(12,[]),(13,[]),(14,[]),(7,[(0,0,3)]),(0,[(3,0,1)]),(7,[(0,1,2)]),(0,[(1,0,2)]),(7,[(0,1,3)]),(7,[(2,1,3)]),(6,[(0,1,2)]),(0,[(3,0,2)]),(6,[(0,0,1)]),(6,[(3,0,1)]),(10,[(2,1,2)]),(9,[(2,1,2)]),(15,[]),(6,[(0,0,1),(1,4,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[1],[]],[7,8,10,11,12,13,14,22,23,27,29,31],[0,1,2,3,4,5,6,9,18,19,20,21,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [128,256,1024,2048,4096,8192,16384,4194304,8388608,134217728,536870912,2147483648]
def s21_QM : List Nat := [1,2,4,8,16,32,64,512,262144,524288,1048576,2097152,16777216,33554432,67108864,268435456,1073741824]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 34 34 131071 12 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,128]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,16777215]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[1,8,13,7,3,0,9,15,14,19,18,4,5,16,24,25],[10,12,17,22,28,29,6,74,85,11,20,26,38,71,73,81],[82,83,30,93,67,68,72,79,84,86,91,36,39,64,35,69],[43,75,47,48,50,53,31,76,87,88,70,89,80,90,2,34],[37,21,23,46,27,57,62,92,77,78,44,51,54,66,40,58],[59,60,32,33,41,94,61,63,99,100,45,49,52,55]]
def s21_d_4 : List (List Nat) := [[w42,w59,w0,w1,w30],[w38,w6,w126,w115,w1],[w42,w38,w0,w179,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w267,w6,w0,w1,w3],[w268,w269,w2,w6,w1,w3],[w151,w2,w19,w0,w1,w3],[w59,w45,w6,w0,w1,w30],[w59,w43,w6,w0,w1,w30],[w50,w59,w6,w0,w1,w30],[w42,w59,w2,w0,w1,w3],[w2,w152,w6,w0,w1,w30],[w153,w2,w6,w0,w1,w30],[w2,w45,w43,w0,w1,w30],[w50,w2,w43,w0,w1,w30],[w2,w43,w6,w115,w1,w30],[w42,w2,w19,w0,w1,w30],[w42,w2,w6,w0,w1,w30],[w42,w2,w0,w1,w30],[w50,w180,w6,w0,w1,w30],[w2,w154,w6,w0,w1,w30],[w38,w2,w152,w6,w0,w1],[w153,w38,w2,w6,w0,w1],[w38,w2,w45,w43,w0,w1],[w38,w43,w6,w126,w0,w1],[w50,w38,w2,w43,w0,w1],[w38,w2,w43,w6,w115,w1],[w42,w38,w2,w19,w0,w1],[w42,w38,w2,w6,w0,w1],[w42,w38,w2,w0,w1],[w38,w2,w154,w6,w0,w1],[w2,w6,w126,w115,w1,w3],[w42,w2,w0,w179,w1,w3],[w42,w2,w270,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 66 [2162870489418239749,4907537913288388789,1088564181536453046,1951108748318978485,1947258303134309307,1971199073468920860,363416204168391659]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 30 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w2,w6,w0,w1,w271,w3],[w76,w2,w6,w0,w1,w3],[w59,w66,w6,w0,w1,w3],[w50,w66,w2,w0,w1,w3],[w113,w2,w6,w19,w0,w1,w3],[w15,w6,w0,w1,w181,w3],[w15,w6,w0,w1,w30],[w2,w272,w6,w0,w1,w3],[w44,w59,w6,w0,w1,w3],[w151,w2,w6,w0,w1,w3],[w151,w2,w0,w1,w3],[w59,w6,w0,w1,w30],[w59,w2,w45,w6,w0,w1,w3],[w59,w2,w43,w6,w0,w1,w3],[w50,w59,w2,w6,w0,w1,w3],[w2,w45,w6,w0,w1,w30],[w2,w43,w6,w0,w1,w30],[w50,w2,w6,w0,w1,w30],[w38,w2,w45,w6,w0,w1],[w38,w2,w43,w6,w0,w1],[w50,w38,w2,w6,w0,w1],[w2,w152,w6,w0,w1,w3],[w153,w2,w6,w0,w1,w3],[w2,w45,w43,w0,w1,w3],[w2,w43,w6,w126,w0,w1,w3],[w50,w2,w43,w0,w1,w3],[w2,w43,w6,w115,w1,w3],[w42,w2,w6,w19,w0,w1,w3],[w42,w2,w19,w0,w1,w3],[w42,w2,w6,w0,w1,w3],[w42,w2,w0,w1,w3],[w2,w43,w6,w19,w0,w1,w3],[w50,w2,w180,w6,w0,w1,w3],[w2,w154,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 30) (nx := s21_x_5) (decHints s21_P 822 [78444799373783313,8602183461916246528,4807738013201731974,4918458687895855379,1157727758267192107,261213251515258548,3684537750441165577,3472286307988669730,1459167459630324000,18117435604168741681,12916237853346644448,13297162674159755311,1168966224527364384,78728413024621267,831072675674788675,10416988530125705761,15644256279322439824,3472328295926370307,7940332823501800240,7138507999293943856,3480449907861250867,4846774924242780931,13853935263640933859,15389382805428330745,6422995099156398384,10018754213172271659,10047807601035182084,15027108705894173559,12948038044959935301,10195446918045051916,914230983051918080,1225032751706779707,13219384362502176971,57169127223918596,14270887470610187440,18823708068285440,288240337733874880,16840818694212472940,14177572424324595728,13836499798394356814,6381202040356870,337776703413423537,1153162413617506992,6617362102350955283,7301906821711034213,8959168997601154679,6371533672453724501,2492892294908356760,10530173491261223002,10771583209301877291,10936321847025714210,2186532353018780629,12850353812522709593,13681039229827615648,13429365433265639600,9378836544360755536,2188429527948552054,6420893684301650265,5818291571695898805,16210057871354867893,5815566934997986075,829368605986436363,3554099442406853266,2690216945830443825,3338987438816875922,1449]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 34 = s21_d_6.length := rfl
def s21_d_7 : List (List Nat) := [[w66,w2,w6,w0,w1,w3],[w113,w2,w6,w0,w1,w3],[w15,w2,w6,w0,w1,w3],[w2,w6,w0,w1,w181,w3],[w44,w2,w6,w0,w1,w3],[w59,w2,w6,w0,w1,w3],[w2,w6,w0,w1,w30],[w38,w2,w6,w0,w1],[w2,w45,w6,w0,w1,w3],[w2,w43,w6,w0,w1,w3],[w50,w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 34) (nx := s21_x_6) (decHints s21_P 626 [1230635089823666658,1663922926972375468,4773287667116680801,12924840420359456226,578715859541964727,506380080222569216,3463269217274306854,4848771279269924865,1229502567832216387,8176022757647325208,4328314251063158289,6794207932801070305,1243346444702169011,4657620535061188924,3603779131718152352,4055807249422135344,8314457524572272707,9300215947344307059,1663922926959804801,16473608755322164833,3603481151458212661,4055635789274403059,3978708380187424211,1387461427405585686,3683033219576435505,3472376488177701107,80559242163865552,7407349623859265793,15269188114879612614,1866309284225097545,292385512534315024,5837810759552127197,137368714183135491,3368904093694234378,6134172437915704872,13988887301442598245,10061259170469404207,5773090878075760906,11172801412533453248,9845419644937618141,2459770375169056645,6786856922778123113,4276649044961649292,257798029065300405,14031061748544605217,14009211451322475049,414448825010232866,2484894280988023627,3121756964275020428,28801678005]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 11 = s21_d_7.length := rfl
def s21_d_8 : List (List Nat) := [[w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 11) (nx := s21_x_7) (decHints s21_P 42 [15265096139095027487,17757727925022685399,7071480523822116114,8540943167330308722,103]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 155939516545892906
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,3,5,9],[0,2,4,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,512]
def s22_QM : List Nat := [1,4,16,64,128,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [992]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 3381691970726276846
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s23_B s12_B s12_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s23_QM : List Nat := [1,16,256,4096,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w2,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 234058168450124458
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (6148820867675914240,4,[1,2,3],true) := mkSlice (w := 16) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (12297829382473034410,6,[4,2,3,1],true) := mkSlice (w := 1) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (6148914691236517205,5,[4,1,2,3],false) := mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (71777214294589695,4,[0,4,1,2],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (67555025218437360,3,[0,4,1],false) := mkSlice (w := 4) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (57421771435671756,3,[0,4,2],false) := mkSlice (w := 2) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (12297641735351828480,4,[1,2,3],true) := mkSlice (w := 17) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(6148820867675914240,4,[1,2,3],true),(17361641481138401520,5,[0,1,3,4],false),(12297829382473034410,6,[4,2,3,1],true),(868082074056920076,3,[0,4,3],false),(6148914691236517205,5,[4,1,2,3],false),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,4,[0,4,1,3],false),(71777214294589695,4,[0,4,1,2],false),(67555025218437360,3,[0,4,1],false),(57421771435671756,3,[0,4,2],false),(12297641735351828480,4,[1,2,3],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,3)]),(1,[]),(2,[(2,0,3)]),(3,[(0,2,3),(3,4,1)]),(4,[]),(3,[]),(5,[]),(3,[(0,1,3),(0,0,3)]),(2,[]),(3,[(2,2,3),(3,4,0)]),(3,[(2,1,3),(0,0,3)]),(3,[(0,1,3)]),(6,[]),(7,[]),(0,[]),(8,[]),(9,[]),(3,[(2,1,3)]),(10,[]),(11,[]),(3,[(0,0,3)]),(3,[(0,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[2]],[1,5,7,9,11,15,16,18,19,20,24,25],[0,2,4,8,13,14,22,23,26,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,32,128,512,2048,32768,65536,262144,524288,1048576,16777216,33554432]
def s24_QM : List Nat := [1,4,16,256,8192,16384,4194304,8388608,67108864,134217728,268435456,536870912,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 22 22 8191 12 13 8192 (ofL [4504149450301441,144132782409646112,8389632]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,8,5,6,12,14,13,15,4,22,24,2,0,27,23,29],[19,26,25,31,35,18,30,3,7,9,10,32,11,34,16,37],[17,20,36,38,21,28]]
def s24_d_3 : List (List Nat) := [[w127,w96,w1,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w70,w127,w6,w1,w3],[w70,w182,w6,w0,w1],[w70,w39,w6,w0,w1],[w127,w2,w96,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (decHints s24_P 1 [9]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 4 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w70,w45,w6,w0,w1,w3],[w70,w155,w6,w0,w1,w3],[w70,w6,w19,w0,w1,w3],[w127,w2,w6,w1,w3],[w182,w2,w6,w0,w1,w3],[w2,w45,w96,w0,w1,w3],[w2,w6,w273,w0,w1,w3],[w155,w2,w96,w0,w1,w3],[w39,w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 4) (nx := s24_x_4) (decHints s24_P 25 [8907188475987520283,13741363494542095144,41775]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 9 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w70,w6,w0,w1,w3],[w2,w45,w6,w0,w1,w3],[w155,w2,w6,w0,w1,w3],[w2,w96,w6,w0,w1,w3],[w274,w2,w6,w0,w1,w3],[w2,w6,w19,w0,w1,w3],[w2,w6,w81,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 9) (nx := s24_x_5) (decHints s24_P 206 [13309175596876704227,50015384291557809,6224327736104788830,14128101749846472277,4702060523530234755,1230673865777104725,3628532503805211819,8507688787594052144,2471447439099733,6995216340292361012,19328624914363732,6275282599120351792,1591196853960315157,6917812908644311895,1252307826853155972,257]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 7 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 7) (nx := s24_x_6) (decHints s24_P 28 [10040137244786990562,1160452408366268539,329115]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 12159930927597797568
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,26,27),(1,4,6),(2,2,6),(3,19,27),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[6,14,22,27,29],[2,4,11,13,19,21,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [64,16384,4194304,134217728,536870912]
def s25_QM : List Nat := [4,16,2048,8192,524288,2097152,33554432,67108864,268435456,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 1023 5 10 1024 1100586419201 1125899906842623 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [131040]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 16755907331116036336
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,21,29),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (18374966859414961920,6,[2,0,1,4],false) := mkSlice (w := 8) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(18374966859414961920,6,[2,0,1,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[4,15,23,27,29,30],[0,11,20,21,22,25,26,28])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,32768,8388608,134217728,536870912,1073741824]
def s26_QM : List Nat := [1,2048,1048576,2097152,4194304,33554432,67108864,268435456]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 6 8 256 1103823438081 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [126944]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 9223513506635088042
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[4,3,1,2],true) := mkSlice (w := 1) s27_B s23_B s23_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[4,3,1,2],true)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[1,7,15,31],[0,9,11,17,23,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,128,32768,2147483648]
def s27_QM : List Nat := [1,512,2048,131072,8388608,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 4 6 64 266305 16777215 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w2,w6,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 16726625200663207936
def s28_R : List Nat := [0,1,2,3,4,5]
def s28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,41,43),(2,9,13),(3,5,13),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (9259542123273814144,4,[3,4,5],false) := mkSlice (w := 7) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (45036683478958240,4,[4,5,1],false) := mkSlice (w := 5) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (38281180957114504,4,[2,5,4],false) := mkSlice (w := 3) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (225176545447116,6,[5,0,2,3],false) := mkSlice (w := 2) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (14757170082422194176,6,[3,0,2,5],false) := mkSlice (w := 18) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (9838263505978427528,6,[3,2,5,4],false) := mkSlice (w := 3) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (54044020174749888,4,[0,5,4],false) := mkSlice (w := 6) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (13889313184910721216,6,[3,0,5,4],false) := mkSlice (w := 6) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (3689348814741910323,5,[0,2,5,3,4],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (18446462598732840960,6,[3,0,2,1],false) := mkSlice (w := 48) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (12297829382473034410,8,[3,2,5,1,4],false) := mkSlice (w := 1) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (224300372118528,4,[0,2,5],false) := mkSlice (w := 10) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (17361641481138401520,8,[3,0,5,1,4],false) := mkSlice (w := 4) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (71777214294589695,6,[0,2,5,1,4],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_14 : SliceProp true s28_R s28_T (14757395258967641292,9,[3,0,2,5,4],false) := mkSlice (w := 2) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_15 : SliceProp true s28_R s28_T (18446744069414584320,8,[4,1,0,2,3],true) := mkSlice (w := 32) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_16 : SliceProp true s28_R s28_T (18446462603027742720,7,[3,0,2,1,5],false) := mkSlice (w := 16) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_17 : SliceProp true s28_R s28_T (281470681808895,7,[0,2,5,1,3],false) := mkSlice (w := 0) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_18 : SliceProp true s28_R s28_T (280375465082880,4,[0,1,2],false) := mkSlice (w := 40) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_19 : SliceProp true s28_R s28_T (18374686479671623680,4,[0,1,2],false) := mkSlice (w := 56) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_20 : SliceProp true s28_R s28_T (14699749187159851008,4,[0,2,5],false) := mkSlice (w := 26) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_21 : SliceProp true s28_R s28_T (6148914691236517205,5,[5,1,2,3,4],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_22 : SliceProp true s28_R s28_T (1085102592571150095,5,[5,0,1,3,4],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(9259542123273814144,4,[3,4,5],false),(45036683478958240,4,[4,5,1],false),(38281180957114504,4,[2,5,4],false),(225176545447116,6,[5,0,2,3],false),(14757170082422194176,6,[3,0,2,5],false),(9838263505978427528,6,[3,2,5,4],false),(54044020174749888,4,[0,5,4],false),(13889313184910721216,6,[3,0,5,4],false),(3689348814741910323,5,[0,2,5,3,4],false),(18446462598732840960,6,[3,0,2,1],false),(12297829382473034410,8,[3,2,5,1,4],false),(224300372118528,4,[0,2,5],false),(17361641481138401520,8,[3,0,5,1,4],false),(71777214294589695,6,[0,2,5,1,4],false),(14757395258967641292,9,[3,0,2,5,4],false),(18446744069414584320,8,[4,1,0,2,3],true),(18446462603027742720,7,[3,0,2,1,5],false),(281470681808895,7,[0,2,5,1,3],false),(280375465082880,4,[0,1,2],false),(18374686479671623680,4,[0,1,2],false),(14699749187159851008,4,[0,2,5],false),(6148914691236517205,5,[5,1,2,3,4],false),(1085102592571150095,5,[5,0,1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_22
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(2,[]),(3,[(0,0,2),(3,4,1)]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[]),(8,[(0,0,1)]),(9,[(0,2,3),(3,4,1)]),(9,[(0,1,3),(3,4,2)]),(5,[(1,2,3)]),(10,[(2,2,4),(0,2,3)]),(8,[(0,0,1),(1,3,4)]),(0,[(3,0,2),(1,0,1)]),(9,[(1,1,2),(0,1,2)]),(9,[]),(11,[]),(12,[(0,2,3),(3,5,1)]),(8,[(1,3,4)]),(9,[(0,1,3),(1,4,2)]),(9,[(0,0,3)]),(3,[]),(9,[(1,2,3),(0,4,1)]),(9,[(1,1,3),(2,4,2)]),(9,[(1,1,2),(0,4,3)]),(9,[(1,1,2),(2,4,3)]),(8,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(15,[(0,3,4),(0,5,2)]),(15,[(0,2,3),(3,5,4)]),(18,[]),(6,[(2,0,1)]),(2,[(2,0,1)]),(9,[(0,1,2)]),(10,[]),(15,[(0,2,3),(3,2,4)]),(12,[(2,2,4),(0,2,3)]),(12,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(15,[(0,1,3),(3,5,2)]),(15,[(0,1,2),(3,5,3)]),(10,[(0,2,3),(3,5,1)]),(10,[(0,2,3),(0,5,1)]),(12,[(0,2,3),(0,5,1)]),(0,[(3,0,2)]),(1,[(0,0,2)]),(3,[(0,1,2)]),(15,[(0,2,4),(2,5,3)]),(19,[]),(20,[]),(15,[(0,3,4),(1,5,1)]),(12,[(0,2,3),(3,0,2)]),(15,[(1,1,2),(3,5,4)]),(15,[(3,1,2),(3,5,4)]),(15,[(0,2,4),(1,5,1)]),(10,[(3,0,4),(0,2,3)]),(10,[(1,0,4),(0,2,3)]),(10,[(0,2,3),(1,0,2)]),(15,[(3,1,2),(3,2,4)]),(9,[(0,1,3)]),(9,[(2,1,3)]),(15,[(0,3,4),(2,5,2)]),(12,[(1,0,4),(0,5,1)]),(3,[(0,0,2)]),(9,[(2,1,2)]),(7,[(2,1,2)]),(14,[(0,2,3),(3,5,1)]),(9,[(0,2,3)]),(15,[(0,1,4),(0,5,3)]),(9,[(0,1,3),(0,0,3)]),(3,[(2,0,1)]),(4,[(3,1,3)]),(9,[(2,2,3),(3,4,0)]),(9,[(2,1,3),(0,0,3)]),(9,[(2,1,3),(3,4,0)]),(10,[(0,2,3),(3,0,2)]),(10,[(0,2,3),(2,5,0)]),(15,[(0,1,4),(0,5,2)]),(9,[(1,1,3)]),(9,[(3,2,3)]),(9,[(1,1,2)]),(21,[]),(22,[]),(10,[(0,1,4),(3,5,2)]),(12,[(0,2,3),(2,1,4)]),(10,[(0,2,3),(2,1,4)]),(15,[(0,2,3)]),(12,[(0,1,4),(0,2,3)]),(12,[(2,2,4),(2,1,4)]),(10,[(2,2,4),(2,1,4)]),(10,[(2,2,4),(0,1,4)]),(10,[(2,1,4),(3,5,3)]),(15,[(2,2,3),(0,2,3)]),(15,[(2,0,4),(0,2,3)]),(15,[(0,3,4),(0,2,3)]),(15,[(0,2,3),(0,2,4)]),(12,[(0,2,4)]),(12,[(2,2,4)]),(10,[(0,1,2),(3,5,4)]),(15,[(0,1,2),(0,5,3)]),(10,[(0,2,3),(1,5,1)]),(15,[(0,2,3),(1,5,1)]),(15,[(3,1,2),(0,5,3)]),(14,[(0,2,3),(0,5,1)]),(15,[(0,2,3),(3,5,1)]),(15,[(0,1,2),(0,2,3)]),(10,[(0,2,3),(1,5,0)]),(10,[(0,2,3),(0,5,4)]),(4,[(0,1,2)]),(10,[(0,2,3),(3,5,4)]),(15,[(2,2,3)]),(10,[(1,0,4),(0,5,3)]),(17,[(0,0,1)]),(10,[(3,0,4),(1,0,4)]),(10,[(3,0,2),(1,0,4)]),(10,[(3,0,4),(3,5,2)]),(10,[(2,2,4),(3,0,4)]),(10,[(2,2,4),(1,5,0)]),(15,[(0,3,4),(3,5,2)]),(12,[(3,0,4),(0,2,3)]),(15,[(0,3,4)]),(14,[(0,0,2),(3,5,3)]),(14,[(0,0,1),(3,5,3)]),(14,[(0,0,1),(1,5,3)]),(15,[(3,1,2),(0,5,4)]),(12,[(0,2,3),(1,5,0)]),(15,[(0,3,4),(3,5,1)]),(12,[(0,2,3),(2,5,0)]),(15,[(3,1,2),(0,2,4)]),(15,[(3,2,4)]),(15,[(0,2,4)]),(14,[(3,0,3),(0,0,1)]),(15,[(0,3,4),(1,5,2)]),(12,[(1,0,4)]),(10,[(2,1,4),(3,5,2)]),(12,[(0,1,2),(0,5,4)]),(10,[(0,1,4),(0,2,3)]),(10,[(0,2,3),(1,5,4)]),(12,[(0,2,3),(2,5,4)]),(12,[(0,1,2),(1,5,4)]),(9,[(3,1,2)]),(15,[(2,0,4),(2,2,3)]),(15,[(3,2,3),(0,2,4)]),(15,[(2,2,3),(0,3,4)]),(10,[(1,0,2),(0,5,3)]),(10,[(3,0,4),(1,5,2)]),(3,[(0,0,1)]),(10,[(3,0,4),(0,5,2)]),(15,[(3,1,2),(0,1,2)]),(15,[(0,1,2),(1,5,3)]),(15,[(0,1,3),(3,5,4)]),(7,[(3,2,3)]),(15,[(0,1,2),(0,1,3)]),(15,[(3,1,2),(0,1,3)]),(14,[(0,1,3),(3,0,3)]),(15,[(0,1,2),(0,1,4)]),(15,[(3,1,4),(0,1,2)]),(12,[(0,2,3),(3,5,4)]),(5,[(3,2,3)]),(14,[(3,0,4),(0,1,3)]),(12,[(0,2,3),(1,0,4)]),(15,[(2,0,4),(0,1,2)]),(14,[(1,0,4),(0,1,3)]),(15,[(3,1,2)]),(15,[(3,1,3),(3,5,2)]),(14,[(2,1,3),(3,0,3)]),(15,[(3,1,3),(3,5,4)]),(4,[(2,1,3)]),(15,[(3,1,2),(3,1,3)]),(15,[(3,1,2),(0,1,4)]),(15,[(3,1,2),(3,1,4)]),(15,[(2,0,4),(3,1,2)]),(15,[(0,1,2)]),(15,[(0,1,4),(3,5,2)]),(14,[(2,0,3),(3,0,3)]),(15,[(3,1,4),(0,1,4)]),(14,[(1,0,4),(3,0,3)]),(15,[(3,1,4)]),(14,[(1,0,4),(0,0,3)]),(15,[(3,1,4),(3,5,2)]),(15,[(0,1,4)]),(14,[(3,0,3),(3,5,1)]),(4,[(2,1,2)]),(10,[(1,0,4)]),(10,[(1,0,4),(0,5,1)]),(3,[(2,1,2)]),(12,[(3,0,2),(0,5,4)]),(3,[(2,0,2)]),(12,[(3,0,4),(0,5,2)]),(12,[(2,1,4)]),(10,[(2,1,4)]),(12,[(0,1,4)]),(10,[(0,1,4)]),(12,[(2,1,2)]),(10,[(2,1,2)]),(12,[(0,1,2)]),(14,[(0,1,2),(0,1,3)]),(10,[(0,2,3)]),(12,[(0,2,3)]),(14,[(1,0,4),(0,1,2)]),(10,[(3,0,4)]),(14,[(3,0,4),(0,1,2)]),(14,[(0,1,2),(3,0,3)]),(10,[(3,0,2)]),(10,[(0,2,4)]),(10,[(2,2,4)]),(12,[(3,0,4)]),(12,[(3,0,2)]),(10,[(1,0,2)]),(14,[(0,0,1)]),(14,[(3,0,1),(0,2,3)]),(10,[(0,1,2)]),(14,[(0,1,3),(0,5,2)]),(14,[(0,1,3),(1,5,0)]),(14,[(0,1,3),(2,5,0)]),(15,[(3,3,4)]),(12,[(3,2,4)]),(15,[(2,0,4)]),(14,[(0,1,3)]),(14,[(2,0,3)]),(14,[(3,0,3)]),(14,[(0,0,3)]),(12,[(0,2,3),(0,5,4)]),(14,[(3,0,4)]),(12,[(1,0,4),(0,5,3)]),(12,[(3,0,4),(1,0,4)]),(12,[(3,0,2),(1,0,4)]),(12,[(3,0,4),(3,5,2)]),(12,[(2,2,4),(3,0,4)]),(12,[(2,2,4),(1,5,0)]),(14,[(0,1,2)]),(14,[(3,0,1)]),(14,[(1,0,4)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[],[0,1,0]],[13,15,21,23,31,32,33,34,35,36,37,38,39,43,45,46,53,59,61,62,63],[0,1,2,4,5,7,8,9,11,12,14,17,19,20,22,27,30,40,41,42,44,48,49,50,51,52,54,55,57,58,60])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8192,32768,2097152,8388608,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,8796093022208,35184372088832,70368744177664,9007199254740992,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def s28_QM : List Nat := [1,2,4,16,32,128,256,512,2048,4096,16384,131072,524288,1048576,4194304,134217728,1073741824,1099511627776,2199023255552,4398046511104,17592186044416,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,36028797018963968,144115188075855872,288230376151711744,1152921504606846976]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 240 240 2147483647 21 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,18,8,17,23,29,36,33,32,0,4,6,5,31,40,56],[43,39,30,1,88,7,28,93,19,55,10,67,71,66,89,204],[115,13,137,22,119,50,42,190,62,73,82,207,20,53,212,49],[224,240,69,117,48,211,104,202,205,241,243,274,9,259,260,282],[100,113,189,242,254,256,257,275,317,46,102,153,200,245,265,34],[63,80,122,140,213,230,244,247,250,255,263,293,304,316,321,83],[126,214,246,249,251,267,271,279,283,301,306,310,318,320,58,347],[356,70,76,507,103,210,225,239,248,252,253,11,258,261,262,264],[272,280,285,291,294,298,311,319,322,37,287,341,346,72,510,118],[125,184,237,273,278,284,288,289,292,297,300,305,394,21,396,313],[314,389,392,403,328,329,336,344,348,361,364,431,79,506,508,509],[542,85,87,127,128,169,192,227,270,331,266,277,374,295,299,309],[404,397,303,330,332,333,335,342,345,349,358,427,495,86,116,121],[166,196,198,216,16,276,281,368,286,290,296,302,312,388,367,315],[406,405,395,410,411,24,25,26,27,35,323,334,338,340,343,350],[351,61,354,355,359,362,399,401,409,418,419,443,444,472,480,482],[488,489,491,499,503,515,520,110,135,170,183]]
def s28_d_2 : List (List Nat) := [[w10,w116,w18],[w156,w11,w16],[w156,w11,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 3 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w116,w18,w3,w4],[w10,w53,w20,w18],[w10,w27,w116,w1],[w7,w31,w29,w8],[w275,w31,w5,w8],[w10,w11,w29,w18],[w7,w60,w29,w8],[w7,w11,w276,w8],[w7,w156,w11,w8],[w11,w29,w16,w8],[w11,w29,w35,w8],[w157,w183,w21,w0],[w82,w184,w2,w4],[w157,w14,w21,w54],[w14,w277,w0,w8],[w7,w12,w97,w8],[w10,w117,w118,w18],[w10,w13,w83,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 3) (nx := s28_x_2) (decHints s28_P 6 [1925073328741997]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 18 = s28_d_3.length := rfl
def s28_d_4_0 : List (List Nat) := [[w278,w2,w84,w0,w3],[w128,w11,w29,w1,w3],[w10,w279,w11,w5,w1],[w10,w98,w11,w29,w1],[w7,w11,w5,w99,w3],[w7,w11,w5,w77,w3],[w9,w11,w185,w1,w4],[w53,w20,w18,w3,w4],[w10,w2,w53,w0,w18],[w27,w116,w1,w3,w4],[w10,w27,w53,w20,w1],[w10,w5,w116,w1,w3],[w31,w29,w1,w8,w4],[w31,w5,w129,w8,w4],[w7,w31,w5,w20,w8],[w9,w31,w29,w1,w4],[w7,w31,w29,w1,w3],[w7,w31,w5,w129,w3],[w10,w31,w29,w1,w3],[w10,w100,w2,w0,w18],[w7,w13,w11,w17,w8],[w7,w11,w29,w33,w3],[w7,w11,w5,w186,w3],[w11,w5,w187,w8,w4],[w11,w29,w18,w3,w4],[w10,w11,w5,w20,w18],[w10,w11,w188,w5,w1],[w10,w27,w11,w29,w1],[w7,w11,w5,w189,w8],[w7,w11,w29,w5,w8],[w7,w11,w29,w8],[w10,w2,w130,w0,w1],[w11,w29,w1,w16,w3],[w10,w11,w5,w131,w1],[w10,w9,w11,w29,w1],[w2,w130,w0,w1,w16],[w11,w5,w131,w1,w16],[w9,w11,w29,w1,w16],[w11,w29,w1,w35,w3],[w7,w12,w99,w0,w3],[w7,w12,w158,w5,w0],[w10,w61,w5,w83,w1],[w7,w12,w5,w36,w8],[w14,w101,w0,w8,w4],[w14,w21,w0,w8,w71],[w10,w14,w21,w0,w8],[w183,w21,w0,w8,w4],[w184,w2,w21,w8,w4],[w14,w82,w0,w8,w4],[w14,w21,w54,w8,w4],[w14,w21,w0,w8,w280],[w157,w14,w21,w0,w8],[w10,w14,w5,w0,w18],[w7,w14,w85,w0,w8],[w10,w14,w47,w0,w1],[w14,w47,w0,w1,w16],[w190,w2,w5,w0,w16],[w12,w97,w1,w8,w4],[w7,w25,w12,w17,w8],[w9,w12,w97,w1,w4],[w7,w12,w97,w1,w3],[w10,w12,w97,w1,w3],[w7,w13,w83,w33,w3],[w117,w118,w18,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_0 : LevelN true s28_T 4 s28_d_4_0 := levelStep_fast (nl := 18) (nx := s28_x_3) (decHints s28_P 53 [1147715288828865901,18280665865331937176,15140940918343850379,10087372126313980414,9438770496372420605,18266569273026672687,62928345763622925,7893419135709713139,2575]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4_1 : List (List Nat) := [[w10,w2,w5,w36,w18],[w13,w83,w18,w3,w4],[w10,w13,w40,w0,w18],[w10,w27,w117,w118,w1],[w10,w27,w13,w83,w1],[w7,w281,w2,w5,w8],[w7,w13,w5,w83,w8],[w7,w2,w97,w5,w8],[w12,w26,w129,w8,w4],[w7,w12,w26,w20,w8],[w7,w12,w26,w129,w3],[w7,w12,w191,w5,w0],[w7,w12,w29,w0,w8],[w7,w51,w5,w192,w3],[w10,w86,w5,w83,w1],[w10,w51,w5,w0,w18],[w10,w72,w2,w5,w18],[w10,w2,w29,w0,w18],[w10,w67,w2,w0,w18],[w7,w282,w5,w0,w8],[w7,w51,w5,w62,w8],[w10,w51,w5,w73,w1],[w51,w5,w73,w1,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_1 : LevelN true s28_T 4 s28_d_4_1 := levelStep_fast (nl := 18) (nx := s28_x_3) (decHints s28_P 16 [1130667456654135311,18311507995995898106,597863740350341]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4 : List (List Nat) := (s28_d_4_0 ++ s28_d_4_1)
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := (LevelN_append s28_l_4_0 s28_l_4_1)
def s28_x_4 := toC16 s28_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_4 : 87 = s28_d_4.length := by decide +kernel
def s28_d_5_0 : List (List Nat) := [[w90,w2,w0,w1,w3,w71],[w10,w90,w2,w0,w1,w3],[w102,w2,w0,w283,w3,w4],[w90,w2,w0,w1,w3,w193],[w194,w90,w2,w0,w1,w3],[w56,w2,w284,w0,w1,w3],[w285,w56,w2,w0,w1,w3],[w7,w2,w5,w84,w0,w3],[w7,w2,w84,w0,w3,w4],[w7,w2,w84,w0,w3],[w2,w84,w0,w1,w3,w71],[w10,w2,w84,w0,w1,w3],[w76,w2,w5,w0,w35,w3],[w128,w11,w5,w20,w1,w3],[w10,w61,w11,w5,w0,w1],[w10,w98,w11,w5,w20,w1],[w9,w286,w2,w0,w1,w4],[w119,w22,w11,w5,w1,w3],[w22,w31,w2,w5,w1,w3],[w22,w13,w11,w5,w1,w3],[w7,w31,w15,w5,w0,w3],[w11,w5,w99,w1,w3,w4],[w7,w13,w11,w5,w19,w3],[w7,w11,w15,w5,w62,w3],[w11,w23,w103,w1,w3,w4],[w11,w103,w77,w1,w3,w4],[w11,w103,w1,w3,w4],[w11,w5,w77,w1,w3,w4],[w7,w11,w6,w77,w3,w4],[w13,w11,w45,w1,w8,w4],[w11,w6,w132,w1,w3,w4],[w11,w28,w6,w32,w1,w16],[w9,w11,w6,w132,w1,w4],[w9,w13,w11,w45,w1,w4],[w7,w78,w2,w5,w0,w8],[w9,w14,w5,w0,w1,w4],[w120,w53,w20,w1,w3,w4],[w2,w53,w0,w18,w3,w4],[w27,w53,w20,w1,w3,w4],[w10,w27,w2,w53,w0,w1],[w10,w5,w53,w20,w1,w3],[w31,w5,w20,w1,w8,w4],[w7,w31,w2,w5,w0,w8],[w9,w31,w5,w20,w1,w4],[w7,w31,w5,w20,w1,w3],[w10,w31,w5,w20,w1,w3],[w100,w2,w0,w18,w3,w4],[w10,w27,w100,w2,w0,w1],[w13,w11,w17,w1,w8,w4],[w9,w13,w11,w17,w1,w4],[w13,w11,w17,w1,w3,w195],[w7,w13,w11,w17,w1,w3],[w13,w11,w17,w1,w3,w71],[w10,w13,w11,w17,w1,w3],[w7,w13,w11,w5,w0,w8],[w7,w196,w2,w5,w0,w3],[w7,w11,w91,w5,w0,w3],[w7,w11,w5,w20,w33,w3],[w133,w5,w20,w1,w3,w4],[w52,w11,w5,w20,w8,w4],[w197,w5,w20,w1,w3,w4],[w10,w198,w2,w5,w0,w1],[w10,w86,w11,w5,w0,w1],[w11,w5,w20,w18,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 87) (nx := s28_x_4) (decHints s28_P 81 [12324975580834355821,7630507361378219,2823494123522236187,18248517456211804080,15131320335825304001,18392573214458892793,18090855223269068688,220397170764894096,14699994585025282059,5702956463776903350,18302874673980838131,54925379893776]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1 : List (List Nat) := [[w10,w11,w2,w5,w0,w18],[w10,w27,w11,w5,w20,w1],[w7,w121,w2,w5,w0,w8],[w7,w11,w34,w5,w0,w8],[w7,w11,w5,w20,w8],[w2,w130,w0,w1,w3,w4],[w10,w68,w2,w5,w0,w1],[w10,w11,w28,w5,w0,w1],[w11,w5,w20,w1,w16,w3],[w10,w9,w11,w5,w20,w1],[w68,w2,w5,w0,w1,w16],[w9,w2,w130,w0,w1,w4],[w9,w287,w2,w0,w1,w4],[w11,w28,w5,w0,w1,w16],[w9,w11,w5,w20,w1,w16],[w11,w5,w20,w1,w35,w3],[w7,w159,w2,w0,w8,w4],[w11,w34,w6,w62,w8,w4],[w66,w11,w199,w0,w8,w4],[w7,w200,w2,w5,w0,w8],[w7,w66,w11,w45,w8,w4],[w7,w66,w11,w5,w0,w8],[w2,w201,w0,w1,w3,w4],[w9,w2,w201,w0,w1,w4],[w7,w202,w2,w5,w0,w3],[w7,w69,w12,w5,w0,w3],[w7,w69,w34,w5,w0,w3],[w22,w26,w2,w5,w1,w104],[w7,w2,w5,w48,w0,w63],[w7,w55,w2,w5,w0,w104],[w7,w12,w15,w5,w0,w63],[w7,w39,w2,w5,w0,w134],[w39,w22,w26,w2,w5,w1],[w7,w39,w26,w2,w5,w19],[w39,w135,w2,w5,w1,w4],[w22,w26,w2,w134,w1,w3],[w22,w135,w2,w5,w1,w3],[w25,w22,w12,w5,w1,w3],[w22,w57,w2,w5,w1,w3],[w22,w26,w2,w5,w1,w8],[w9,w22,w26,w2,w5,w1],[w160,w5,w0,w1,w3,w71],[w10,w160,w5,w0,w1,w3],[w7,w12,w15,w48,w0,w3],[w7,w203,w2,w5,w0,w3],[w7,w2,w5,w48,w0,w8],[w9,w7,w2,w5,w48,w0],[w7,w2,w85,w48,w0,w3],[w7,w13,w2,w48,w0,w3],[w7,w12,w2,w48,w0,w3],[w7,w55,w26,w2,w19,w3],[w7,w55,w2,w5,w0,w8],[w7,w57,w2,w5,w19,w3],[w12,w204,w15,w5,w0,w3],[w12,w99,w0,w1,w3,w4],[w7,w12,w15,w17,w0,w3],[w7,w12,w26,w15,w0,w3],[w7,w12,w15,w5,w0,w8],[w9,w7,w12,w15,w5,w0],[w7,w12,w15,w85,w0,w3],[w7,w2,w5,w99,w0,w3],[w7,w14,w15,w5,w0,w3],[w7,w25,w12,w5,w19,w3],[w7,w2,w158,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 87) (nx := s28_x_4) (decHints s28_P 65 [17518993699065888063,49734140974215121,11092519336978153951,11092380721543765899,17987188874554830862,11505003867686309765,845086243883257,17420763587696134929,7273315578737864548,11]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_2 : List (List Nat) := [[w122,w60,w46,w6,w1,w4],[w7,w2,w5,w205,w0,w3],[w7,w12,w89,w5,w0,w3],[w44,w7,w14,w5,w0,w3],[w10,w2,w5,w206,w0,w1],[w10,w207,w2,w5,w0,w1],[w10,w61,w12,w5,w0,w1],[w10,w61,w5,w40,w0,w1],[w10,w25,w288,w2,w5,w1],[w92,w135,w2,w5,w1,w3],[w92,w2,w5,w83,w1,w3],[w10,w208,w2,w5,w0,w1],[w10,w13,w2,w136,w0,w1],[w10,w12,w2,w136,w0,w1],[w10,w2,w5,w209,w0,w1],[w10,w14,w58,w5,w0,w1],[w10,w289,w2,w5,w0,w1],[w10,w51,w58,w5,w0,w1],[w10,w2,w290,w5,w0,w1],[w9,w2,w185,w0,w1,w4],[w12,w57,w17,w1,w3,w4],[w9,w12,w161,w5,w0,w4],[w7,w12,w161,w5,w0,w3],[w12,w5,w36,w1,w8,w4],[w7,w12,w13,w5,w0,w8],[w9,w12,w5,w36,w1,w4],[w7,w12,w5,w36,w1,w3],[w10,w12,w5,w36,w1,w3],[w9,w2,w5,w36,w105,w4],[w7,w2,w5,w36,w105,w3],[w10,w106,w5,w117,w0,w1],[w7,w13,w2,w5,w36,w8],[w9,w14,w5,w0,w162,w4],[w7,w14,w5,w0,w162,w3],[w14,w291,w5,w0,w1,w4],[w9,w14,w49,w5,w0,w4],[w7,w14,w49,w5,w0,w3],[w10,w14,w106,w5,w0,w1],[w7,w14,w17,w5,w0,w8],[w7,w14,w2,w5,w0,w8],[w14,w5,w292,w0,w1,w4],[w7,w210,w14,w5,w0,w3],[w14,w5,w211,w1,w3,w4],[w212,w7,w14,w5,w0,w3],[w14,w293,w5,w0,w1,w4],[w14,w294,w5,w0,w1,w3],[w10,w213,w14,w5,w0,w1],[w14,w295,w5,w0,w1,w3],[w14,w101,w0,w1,w3,w4],[w14,w21,w0,w3,w8,w4],[w14,w21,w0,w8,w4],[w14,w21,w0,w1,w3,w71],[w10,w14,w21,w0,w1,w3],[w7,w14,w5,w0,w33,w3],[w14,w5,w107,w0,w1,w4],[w7,w14,w24,w5,w0,w3],[w7,w14,w24,w0,w3,w4],[w14,w24,w0,w1,w3,w71],[w10,w14,w24,w0,w1,w3],[w14,w5,w0,w18,w3,w4],[w14,w137,w5,w0,w3,w4],[w10,w14,w27,w5,w0,w1],[w123,w14,w5,w0,w1,w3],[w7,w14,w5,w0,w1,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_2 : LevelN true s28_T 5 s28_d_5_2 := levelStep_fast (nl := 87) (nx := s28_x_4) (decHints s28_P 37 [1120230219242781170,12704444490813017908,15706109799813872399,14266611471679533455,18119382488978464651,628460367327199455]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_3 : List (List Nat) := [[w7,w14,w5,w0,w8],[w14,w47,w0,w1,w3,w4],[w14,w5,w0,w1,w16,w3],[w9,w14,w5,w0,w1,w71],[w10,w9,w14,w5,w0,w1],[w9,w14,w47,w0,w1,w4],[w9,w14,w93,w0,w1,w4],[w9,w14,w5,w0,w1,w214],[w9,w14,w5,w0,w1,w16],[w9,w14,w5,w0,w1,w195],[w9,w7,w14,w5,w0,w1],[w7,w14,w85,w0,w1,w3],[w7,w14,w5,w19,w0,w3],[w44,w7,w135,w2,w5,w3],[w14,w5,w0,w1,w35,w3],[w10,w14,w5,w81,w0,w1],[w49,w2,w5,w0,w16,w3],[w9,w49,w2,w5,w0,w71],[w10,w9,w49,w2,w5,w0],[w9,w190,w2,w5,w0,w4],[w9,w49,w2,w5,w0,w214],[w9,w49,w2,w5,w0,w16],[w49,w2,w5,w0,w35,w3],[w7,w13,w2,w17,w0,w8],[w25,w12,w17,w1,w8,w4],[w7,w12,w2,w17,w0,w8],[w9,w25,w12,w17,w1,w4],[w7,w25,w12,w17,w1,w3],[w10,w25,w12,w17,w1,w3],[w7,w2,w5,w36,w33,w3],[w7,w13,w40,w0,w33,w3],[w7,w2,w296,w5,w0,w3],[w2,w5,w36,w18,w3,w4],[w13,w40,w0,w18,w3,w4],[w10,w13,w2,w5,w0,w18],[w10,w27,w2,w5,w36,w1],[w10,w27,w13,w40,w0,w1],[w7,w215,w2,w5,w0,w8],[w7,w13,w2,w85,w0,w8],[w7,w2,w5,w36,w8],[w7,w13,w5,w40,w0,w8],[w7,w25,w2,w17,w5,w8],[w10,w138,w2,w5,w0,w1],[w10,w13,w2,w47,w0,w1],[w2,w5,w36,w1,w16,w3],[w10,w9,w2,w5,w36,w1],[w138,w2,w5,w0,w1,w16],[w9,w297,w5,w0,w1,w4],[w13,w2,w47,w0,w1,w16],[w9,w2,w5,w36,w1,w16],[w2,w5,w36,w1,w35,w3],[w7,w57,w2,w5,w0,w8],[w7,w12,w108,w5,w0,w3],[w2,w5,w298,w0,w3,w4],[w7,w12,w91,w5,w0,w3],[w12,w204,w2,w5,w0,w8],[w10,w12,w86,w5,w0,w1],[w10,w12,w2,w5,w0,w216],[w12,w26,w20,w1,w8,w4],[w7,w12,w26,w2,w0,w8],[w9,w12,w26,w20,w1,w4],[w7,w12,w26,w20,w1,w3],[w10,w12,w26,w20,w1,w3],[w2,w5,w217,w0,w8,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_3 : LevelN true s28_T 5 s28_d_5_3 := levelStep_fast (nl := 87) (nx := s28_x_4) (decHints s28_P 89 [5763363923570503727,17924255815584000249,17343256585916119810,256605057250647856,12649357785378584057,8027699257507585520,18388117142805410544,4836287037985353490,8001501536632730079,8001504723363477682,2160125881266469043,17469214954018205655,1945096577537298214,17550290382006191215,3095221263352674333,122415]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_4 : List (List Nat) := [[w12,w101,w2,w5,w0,w8],[w12,w2,w217,w0,w8,w4],[w10,w12,w2,w5,w0,w18],[w7,w25,w12,w5,w0,w8],[w7,w149,w26,w2,w5,w8],[w7,w299,w2,w5,w0,w8],[w7,w12,w218,w5,w0,w8],[w7,w12,w34,w5,w0,w8],[w7,w12,w2,w85,w0,w8],[w7,w64,w26,w2,w5,w8],[w7,w12,w5,w0,w20,w8],[w10,w139,w2,w5,w0,w1],[w10,w12,w28,w5,w0,w1],[w10,w12,w2,w47,w0,w1],[w139,w2,w5,w0,w1,w16],[w12,w28,w5,w0,w1,w16],[w12,w2,w47,w0,w1,w16],[w12,w34,w85,w0,w1,w3],[w7,w12,w5,w0,w300,w3],[w82,w101,w2,w5,w0],[w82,w2,w219,w5,w0,w1],[w7,w82,w2,w5,w0],[w82,w2,w21,w219,w5,w0],[w7,w220,w2,w5,w0,w3],[w7,w91,w5,w40,w0,w3],[w7,w25,w2,w5,w192,w3],[w7,w51,w5,w0,w33,w3],[w7,w72,w2,w5,w33,w3],[w7,w2,w29,w0,w33,w3],[w7,w67,w2,w0,w33,w3],[w7,w2,w5,w0,w186,w3],[w7,w2,w301,w5,w0,w3],[w133,w5,w302,w1,w3,w4],[w303,w5,w0,w1,w3,w4],[w163,w2,w5,w85,w0,w3],[w52,w51,w5,w0,w8,w4],[w52,w72,w2,w5,w8,w4],[w2,w5,w0,w187,w8,w4],[w52,w67,w2,w0,w8,w4],[w7,w108,w34,w5,w0,w3],[w10,w221,w2,w5,w0,w1],[w10,w86,w5,w40,w0,w1],[w10,w25,w2,w304,w5,w1],[w51,w5,w0,w18,w3,w4],[w72,w2,w5,w18,w3,w4],[w10,w2,w5,w40,w0,w18],[w10,w64,w2,w5,w0,w18],[w2,w29,w0,w18,w3,w4],[w67,w2,w0,w18,w3,w4],[w10,w2,w5,w0,w20,w18],[w10,w25,w2,w5,w0,w18],[w10,w27,w51,w5,w0,w1],[w10,w72,w27,w2,w5,w1],[w10,w2,w188,w5,w0,w1],[w10,w27,w2,w29,w0,w1],[w10,w67,w27,w2,w0,w1],[w10,w305,w2,w5,w0,w1],[w7,w2,w5,w306,w0,w8],[w7,w307,w2,w5,w0,w8],[w7,w308,w2,w5,w0,w8],[w7,w2,w191,w5,w0],[w7,w109,w2,w5,w0,w8],[w7,w34,w5,w40,w0,w8],[w7,w25,w2,w5,w62,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_4 : LevelN true s28_T 5 s28_d_5_4 := levelStep_fast (nl := 87) (nx := s28_x_4) (decHints s28_P 70 [17299644736479427357,2518761134332907336,111536160601348288,17532272543680361871,17433680508028522256,18387955370148950335,2293725494584164186,8862045487693247219,959164411018736191,10037098606651551499,39664]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_5 : List (List Nat) := [[w7,w2,w5,w309,w0,w8],[w7,w51,w5,w0,w8],[w7,w72,w2,w5,w8],[w7,w310,w2,w5,w0,w8],[w7,w2,w5,w0,w189,w8],[w7,w2,w29,w5,w0,w8],[w7,w2,w29,w0,w8],[w7,w67,w2,w5,w0,w8],[w7,w67,w2,w0,w8],[w7,w311,w2,w5,w0,w8],[w7,w2,w5,w312,w0,w8],[w7,w313,w2,w5,w0,w8],[w10,w2,w5,w140,w0,w1],[w10,w65,w2,w5,w0,w1],[w10,w28,w5,w40,w0,w1],[w10,w25,w2,w5,w73,w1],[w10,w141,w2,w5,w0,w1],[w51,w5,w0,w1,w16,w3],[w72,w2,w5,w1,w16,w3],[w2,w29,w0,w1,w16,w3],[w67,w2,w0,w1,w16,w3],[w10,w2,w5,w222,w0,w1],[w10,w9,w51,w5,w0,w1],[w10,w9,w72,w2,w5,w1],[w10,w223,w2,w5,w0,w1],[w10,w2,w5,w0,w131,w1],[w10,w9,w2,w29,w0,w1],[w10,w9,w67,w2,w0,w1],[w10,w224,w2,w5,w0,w1],[w2,w5,w140,w0,w1,w16],[w65,w2,w5,w0,w1,w16],[w28,w5,w40,w0,w1,w16],[w25,w2,w5,w73,w1,w16],[w141,w2,w5,w0,w1,w16],[w2,w5,w222,w0,w1,w16],[w9,w51,w5,w0,w1,w16],[w9,w72,w2,w5,w1,w16],[w223,w2,w5,w0,w1,w16],[w2,w5,w0,w131,w1,w16],[w9,w2,w29,w0,w1,w16],[w9,w67,w2,w0,w1,w16],[w224,w2,w5,w0,w1,w16],[w51,w5,w0,w1,w35,w3],[w72,w2,w5,w1,w35,w3],[w2,w314,w5,w0,w1,w3],[w2,w29,w0,w1,w35,w3],[w67,w2,w0,w1,w35,w3],[w9,w315,w2,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_5 : LevelN true s28_T 5 s28_d_5_5 := levelStep_fast (nl := 87) (nx := s28_x_4) (decHints s28_P 70 [10064129755134942987,795745886509512335,2160513663691848623,795958586196820160,17297621429057947759,17343622403631132874,16070233304073244378,18207865258442947729,2157241289530269658,11509787428904628697,13473274590105946874,58783889759]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := ((s28_d_5_0 ++ (s28_d_5_1 ++ s28_d_5_2)) ++ (s28_d_5_3 ++ (s28_d_5_4 ++ s28_d_5_5)))
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append (LevelN_append s28_l_5_0 (LevelN_append s28_l_5_1 s28_l_5_2)) (LevelN_append s28_l_5_3 (LevelN_append s28_l_5_4 s28_l_5_5)))
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 368 = s28_d_5.length := by decide +kernel
def s28_d_6_0 : List (List Nat) := [[w90,w2,w0,w1,w3,w4],[w102,w2,w0,w1,w79,w3,w4],[w102,w2,w0,w1,w3,w4,w71],[w316,w102,w2,w0,w1,w3,w4],[w10,w102,w2,w0,w1,w3,w4],[w90,w56,w2,w0,w1,w3,w4],[w56,w2,w5,w0,w1,w3],[w56,w2,w6,w0,w1,w79,w3],[w10,w56,w2,w6,w0,w1,w3],[w90,w56,w2,w0,w1,w3],[w317,w56,w2,w6,w0,w1,w3],[w56,w2,w6,w0,w1,w3,w193],[w194,w56,w2,w6,w0,w1,w3],[w56,w318,w2,w6,w0,w1,w3],[w2,w5,w84,w0,w1,w3,w4],[w2,w84,w0,w1,w3,w4],[w7,w94,w2,w5,w0,w3],[w10,w94,w2,w5,w0,w1,w3],[w225,w2,w5,w0,w1,w3],[w2,w5,w319,w0,w1,w3,w4],[w10,w76,w2,w5,w0,w1,w3],[w76,w2,w6,w0,w35,w3,w4],[w128,w11,w2,w5,w0,w1,w3],[w10,w98,w11,w2,w5,w0,w1],[w37,w41,w6,w0,w1,w8,w4],[w9,w37,w41,w6,w0,w1,w4],[w41,w2,w320,w0,w1,w3,w4],[w9,w41,w2,w6,w0,w226,w4],[w78,w2,w6,w0,w1,w8,w4],[w227,w2,w6,w0,w1,w8,w4],[w50,w41,w2,w6,w0,w8,w4],[w228,w2,w6,w0,w1,w3,w4],[w41,w2,w6,w0,w1,w16,w3],[w9,w228,w2,w6,w0,w1,w4],[w9,w321,w2,w6,w0,w1,w4],[w9,w41,w2,w6,w0,w1,w16],[w9,w78,w2,w6,w0,w1,w4],[w9,w227,w2,w6,w0,w1,w4],[w119,w22,w11,w6,w1,w3,w4],[w22,w11,w2,w5,w1,w3],[w31,w15,w5,w0,w1,w3,w4],[w55,w11,w2,w5,w1,w3,w4],[w13,w11,w5,w19,w1,w3,w4],[w7,w11,w15,w5,w0,w3],[w10,w11,w15,w5,w0,w1,w3],[w11,w23,w6,w77,w1,w3,w4],[w11,w6,w77,w1,w3,w4],[w7,w11,w15,w6,w62,w3,w4],[w164,w11,w6,w32,w1,w3,w4],[w165,w11,w23,w6,w1,w3,w4],[w37,w166,w11,w6,w1,w3,w4],[w37,w11,w6,w32,w1,w8,w4],[w9,w37,w11,w6,w32,w1,w4],[w11,w23,w142,w0,w1,w3,w4],[w11,w167,w6,w32,w1,w3,w4],[w13,w11,w6,w0,w1,w8,w4],[w166,w11,w2,w6,w1,w8,w4],[w66,w11,w6,w32,w1,w8,w4],[w50,w11,w23,w6,w0,w8,w4],[w11,w2,w6,w229,w1,w3,w4],[w11,w28,w6,w32,w1,w3,w4],[w11,w23,w6,w0,w1,w16,w3],[w9,w11,w2,w6,w229,w1,w4],[w9,w11,w110,w6,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_0 : LevelN true s28_T 6 s28_d_6_0 := levelStep_fast (nl := 368) (nx := s28_x_5) (decHints s28_P 218 [18136008579471561696,3133106418391897472,18433762060329331243,3389837238513500337,557355067750302199,18239441040072116144,36868957550849938,12599153822610423984,8614272875083700,18320507693093518123,8638465260884392691,15284525963623157541,1636365837814642545,1081907442144503031,2373765937031590139,13344432271094649568,1083493040350333697,17433628466718127346,16190739740705360651,10686967222165253617,733806329220497961,13843484713391184731,17559833305894993695,13619412068770119696,3311186013756190728,35679207]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_1 : List (List Nat) := [[w9,w11,w28,w6,w32,w1,w4],[w9,w11,w23,w6,w0,w1,w16],[w9,w13,w11,w6,w0,w1,w4],[w9,w166,w11,w2,w6,w1,w4],[w9,w66,w11,w6,w32,w1,w4],[w78,w2,w5,w0,w1,w8,w4],[w9,w78,w2,w5,w0,w1,w4],[w7,w78,w2,w5,w0,w1,w3],[w10,w78,w2,w5,w0,w1,w3],[w13,w5,w53,w0,w1,w3,w4],[w2,w120,w53,w0,w1,w3,w4],[w27,w2,w53,w0,w1,w3,w4],[w10,w2,w5,w53,w0,w1,w3],[w31,w57,w5,w0,w1,w3,w4],[w31,w13,w5,w0,w1,w3,w4],[w31,w2,w5,w0,w1,w8,w4],[w9,w31,w2,w5,w0,w1,w4],[w7,w31,w2,w5,w0,w1,w3],[w10,w31,w2,w5,w0,w1,w3],[w27,w100,w2,w0,w1,w3,w4],[w10,w100,w2,w5,w0,w1,w3],[w14,w11,w17,w5,w1,w3,w4],[w13,w11,w17,w1,w3,w4],[w13,w11,w5,w0,w1,w8,w4],[w9,w13,w11,w5,w0,w1,w4],[w7,w13,w11,w5,w0,w1,w3],[w10,w13,w11,w5,w0,w1,w3],[w196,w2,w5,w0,w1,w3,w4],[w11,w91,w5,w0,w1,w3,w4],[w7,w11,w2,w5,w0,w33,w3],[w133,w2,w5,w0,w1,w3,w4],[w11,w80,w5,w0,w1,w3,w4],[w52,w11,w2,w5,w0,w8,w4],[w197,w2,w5,w0,w1,w3,w4],[w198,w2,w5,w0,w1,w3,w4],[w86,w11,w5,w0,w1,w3,w4],[w11,w2,w5,w0,w18,w3,w4],[w10,w27,w11,w2,w5,w0,w1],[w7,w11,w2,w5,w0,w8],[w68,w2,w5,w0,w1,w3,w4],[w11,w28,w5,w0,w1,w3,w4],[w11,w2,w5,w0,w1,w16,w3],[w10,w9,w11,w2,w5,w0,w1],[w9,w68,w2,w5,w0,w1,w4],[w9,w11,w28,w5,w0,w1,w4],[w9,w11,w2,w5,w0,w1,w16],[w7,w121,w2,w5,w0,w1,w3],[w7,w11,w34,w5,w0,w1,w3],[w11,w2,w5,w0,w1,w35,w3],[w74,w60,w6,w0,w1,w8,w4],[w74,w11,w6,w54,w1,w8,w4],[w7,w121,w2,w6,w0,w8,w4],[w7,w11,w34,w6,w0,w8,w4],[w52,w11,w2,w6,w0,w8,w4],[w11,w2,w199,w6,w0,w8,w4],[w7,w200,w2,w6,w0,w8,w4],[w7,w66,w11,w6,w0,w8,w4],[w7,w11,w2,w5,w6,w0,w8],[w143,w2,w0,w1,w3,w4],[w230,w2,w6,w0,w1,w3,w4],[w10,w68,w2,w6,w0,w1,w4],[w87,w11,w2,w6,w1,w3,w4],[w10,w11,w28,w6,w0,w1,w4],[w68,w2,w6,w0,w1,w16,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_1 : LevelN true s28_T 6 s28_d_6_1 := levelStep_fast (nl := 368) (nx := s28_x_5) (decHints s28_P 311 [2792076596233501487,5763226733730356994,16123150615546301936,16211157461152830338,5763380472086208735,647016352147166368,14048503759121651193,1223250304976004204,1197165032047877889,11835728594937641567,17629803588389304143,18066958228904418292,795760180878580496,17982875172067941273,3446934111933718453,834565314606837936,5696502789728235534,12682976353303082232,10086358624771411858,10583452520256016267,10019026723120238344,13456245166899957643,1366719178136816378,17379365870566892276,13776256933755310018,12732699652503313912,3940659243397087472,4836286215912486579,7749403229954682891,18066946641049718558,13037990494098896052,3407805926340010719,16127660123789512946,12683034710276226466,8587784706140664562,7765606665307763167,3455093460300859431,130757235031613987,62823700820331855,16088016685726956287,4746665368598226241,2160523536783837365,4550812325219721060,373455909808]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_2 : List (List Nat) := [[w9,w65,w68,w6,w0,w1,w4],[w9,w143,w68,w2,w0,w1,w4],[w9,w143,w2,w0,w1,w4],[w9,w230,w2,w6,w0,w1,w4],[w11,w28,w6,w0,w1,w16,w4],[w9,w65,w11,w6,w73,w1,w4],[w9,w87,w11,w2,w6,w1,w4],[w7,w159,w2,w0,w1,w3,w4],[w159,w2,w0,w1,w3,w4],[w11,w34,w6,w62,w1,w3,w4],[w322,w11,w2,w6,w1,w3,w4],[w66,w11,w6,w62,w1,w3,w4],[w202,w2,w5,w0,w1,w3,w4],[w69,w12,w5,w0,w1,w3,w4],[w7,w69,w2,w5,w0,w3],[w10,w69,w2,w5,w0,w1,w3],[w7,w69,w34,w6,w0,w3,w4],[w22,w2,w5,w0,w1,w104],[w2,w5,w48,w0,w1,w63,w4],[w55,w2,w5,w0,w1,w104,w4],[w12,w15,w5,w0,w1,w63,w4],[w7,w15,w2,w5,w0,w63],[w39,w2,w5,w0,w134,w1,w4],[w55,w39,w2,w5,w0,w1,w4],[w39,w26,w2,w5,w19,w1,w4],[w39,w22,w2,w5,w0,w1],[w7,w39,w2,w5,w19,w0],[w39,w13,w2,w5,w0,w1,w4],[w39,w12,w2,w5,w0,w1,w4],[w22,w2,w5,w0,w134,w1,w3],[w22,w26,w2,w5,w19,w1,w3],[w119,w22,w2,w5,w0,w1,w3],[w22,w323,w2,w0,w1,w3,w4],[w22,w168,w2,w5,w0,w1,w3],[w324,w2,w0,w1,w3,w4],[w22,w13,w2,w5,w0,w1,w3],[w22,w12,w2,w5,w0,w1,w3],[w22,w26,w2,w5,w1,w3],[w22,w2,w5,w0,w1,w8],[w9,w22,w2,w5,w0,w1],[w160,w5,w0,w1,w3,w4],[w10,w231,w2,w5,w0,w1,w3],[w12,w15,w48,w0,w1,w3,w4],[w7,w15,w2,w5,w48,w0,w3],[w203,w2,w5,w0,w1,w3,w4],[w2,w5,w48,w0,w1,w8,w4],[w9,w2,w5,w48,w0,w1,w4],[w7,w2,w5,w48,w0,w1,w3],[w7,w2,w5,w48,w0,w3],[w10,w2,w5,w48,w0,w1,w3],[w7,w111,w2,w5,w0,w3],[w10,w111,w2,w5,w0,w1,w3],[w55,w26,w2,w19,w1,w3,w4],[w7,w55,w2,w5,w19,w0,w3],[w325,w2,w5,w0,w1,w3,w4],[w55,w2,w5,w0,w1,w8,w4],[w9,w55,w2,w5,w0,w1,w4],[w7,w55,w2,w5,w0,w1,w3],[w10,w55,w2,w5,w0,w1,w3],[w12,w80,w5,w0,w1,w3,w4],[w57,w2,w5,w19,w1,w3,w4],[w12,w15,w5,w0,w124,w3,w4],[w12,w15,w5,w144,w0,w3,w4],[w12,w15,w17,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_2 : LevelN true s28_T 6 s28_d_6_2 := levelStep_fast (nl := 368) (nx := s28_x_5) (decHints s28_P 305 [4746550964459089223,4539640724386489079,12948745031350005762,12029280566791317680,10876193688248323568,9870272501881254657,9154411398576156842,13371085039281569982,12736104077280841476,796489380122271236,21111382372057264,7012632071613036788,123550686561697867,17343565513989231361,3098507264201331997,4542783051984330619,12752909811840048995,3166225021419959008,1508810376369779215,309744777633512591,4319145977075872611,4620235869700974176,15633085876579337012,16089861932232360287,18099396870051984322,968022319274460223,553947973691175985,1004403823653482752,76950279150235827,4085573880015532208,13771458114589719299,8931944694065138438,1200481700685623519,17298616096228372481,2158701728724264075,2617216854]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_3 : List (List Nat) := [[w12,w26,w15,w0,w1,w3,w4],[w12,w15,w5,w0,w1,w8,w4],[w9,w12,w15,w5,w0,w1,w4],[w7,w12,w15,w5,w0,w1,w3],[w7,w12,w15,w5,w0,w3],[w10,w12,w15,w5,w0,w1,w3],[w2,w5,w99,w0,w1,w3,w4],[w14,w15,w5,w0,w1,w3,w4],[w7,w13,w2,w5,w19,w0,w3],[w2,w326,w5,w0,w1,w3,w4],[w7,w12,w2,w5,w19,w0,w3],[w7,w15,w2,w5,w0,w8],[w9,w7,w15,w2,w5,w0],[w7,w15,w2,w232,w5,w0,w3],[w7,w15,w2,w5,w62,w0,w3],[w23,w2,w103,w0,w1,w3,w4],[w2,w103,w0,w77,w1,w3,w4],[w2,w103,w0,w1,w3,w4],[w60,w15,w6,w54,w1,w3,w4],[w122,w46,w6,w0,w1,w4],[w122,w2,w88,w0,w1,w4],[w122,w2,w6,w54,w1,w4],[w327,w46,w6,w0,w1,w8,w4],[w60,w15,w6,w54,w1,w8,w4],[w2,w5,w205,w0,w1,w3,w4],[w12,w89,w5,w0,w1,w3,w4],[w7,w89,w2,w5,w0,w3],[w7,w2,w5,w233,w0,w3],[w44,w14,w5,w0,w1,w3,w4],[w44,w7,w2,w17,w5,w0,w3],[w44,w7,w26,w2,w5,w0,w3],[w2,w5,w206,w0,w1,w3,w4],[w207,w2,w5,w0,w1,w3,w4],[w61,w12,w5,w0,w1,w3,w4],[w10,w61,w2,w5,w0,w1],[w92,w13,w2,w5,w0,w1,w3],[w92,w2,w5,w40,w0,w1,w3],[w92,w12,w2,w5,w0,w1,w3],[w64,w328,w2,w5,w0,w1,w3],[w208,w2,w5,w0,w1,w3,w4],[w10,w2,w5,w136,w0,w1],[w329,w2,w5,w0,w1,w3,w4],[w2,w5,w209,w0,w1,w3,w4],[w14,w58,w5,w0,w1,w3,w4],[w10,w13,w2,w5,w81,w0,w1],[w2,w330,w5,w0,w1,w3,w4],[w10,w12,w2,w5,w81,w0,w1],[w10,w58,w2,w5,w0,w118,w1],[w10,w64,w58,w2,w5,w0,w1],[w41,w2,w142,w0,w1,w3,w4],[w37,w2,w331,w0,w1,w3,w4],[w164,w2,w6,w0,w1,w8,w4],[w165,w2,w6,w0,w1,w8,w4],[w50,w37,w2,w6,w0,w8,w4],[w234,w2,w6,w0,w1,w3,w4],[w37,w2,w6,w0,w1,w16,w3],[w9,w234,w2,w6,w0,w1,w4],[w9,w332,w2,w6,w0,w1,w4],[w9,w37,w2,w6,w0,w1,w16],[w9,w164,w2,w6,w0,w1,w4],[w9,w165,w2,w6,w0,w1,w4],[w333,w2,w6,w0,w3,w4],[w2,w6,w0,w132,w1,w3,w4],[w110,w2,w112,w6,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_3 : LevelN true s28_T 6 s28_d_6_3 := levelStep_fast (nl := 368) (nx := s28_x_5) (decHints s28_P 316 [559255440142229467,18068314358983818863,18068414148787241997,1204182868085904397,4895717165848653825,11236976808500056799,12848519017922060767,3183481651438727866,15195099091920150523,15194921932540545804,13002700913547875015,904429670758328048,793709814811139585,1225261391527608496,282827624091825,12754399474226300095,17634603962911813652,17868225564758003697,9016488045401848576,2163465734129721600,9367511416468870209,819851817633546882,1021745172066672161,12765204590117122482,12685258192784658608,1228087586023060272,12696501326794723344,3971594398845500344,16088861117729922817,16088002591057724785,8205296469396026481,1974421814751729911,13593866957435681819,5436371533002662900,12310341076519948574,1251488306321900646,16139685493719378715,13569032178865404386,16075868739325649631,7789008476241348578,2051589882568147423,13528108542625636124,119]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_4 : List (List Nat) := [[w23,w2,w112,w6,w0,w1,w16],[w9,w334,w2,w6,w0,w1,w4],[w9,w335,w2,w6,w0,w1,w4],[w9,w87,w2,w6,w336,w0,w1],[w28,w2,w6,w32,w0,w1,w16],[w9,w2,w6,w0,w132,w1,w4],[w9,w337,w2,w6,w0,w1,w4],[w13,w5,w235,w0,w1,w3,w4],[w12,w161,w5,w0,w1,w3,w4],[w12,w26,w13,w0,w1,w3,w4],[w12,w24,w13,w0,w1,w3,w4],[w12,w13,w5,w0,w1,w8,w4],[w9,w12,w13,w5,w0,w1,w4],[w7,w12,w13,w5,w0,w1,w3],[w10,w12,w13,w5,w0,w1,w3],[w2,w5,w36,w1,w105,w3,w4],[w106,w5,w117,w0,w1,w3,w4],[w13,w2,w5,w36,w1,w8,w4],[w9,w13,w2,w5,w36,w1,w4],[w7,w13,w2,w5,w36,w1,w3],[w10,w13,w2,w5,w36,w1,w3],[w31,w14,w17,w5,w1,w3,w4],[w14,w5,w0,w1,w162,w3,w4],[w14,w49,w5,w0,w1,w3,w4],[w14,w106,w5,w0,w1,w3,w4],[w14,w24,w17,w0,w1,w3,w4],[w14,w17,w5,w0,w1,w8,w4],[w9,w14,w17,w5,w0,w1,w4],[w7,w14,w17,w5,w0,w1,w3],[w10,w14,w17,w5,w0,w1,w3],[w14,w2,w5,w0,w1,w8,w4],[w9,w14,w2,w5,w0,w1,w4],[w7,w14,w2,w5,w0,w1,w3],[w10,w14,w2,w5,w0,w1,w3],[w210,w14,w5,w0,w1,w3,w4],[w14,w5,w0,w1,w338,w3,w4],[w212,w14,w5,w0,w1,w3,w4],[w14,w5,w339,w0,w1,w3,w4],[w213,w14,w5,w0,w1,w3,w4],[w14,w5,w340,w0,w1,w3,w4],[w14,w21,w0,w1,w3,w4],[w14,w5,w0,w1,w33,w3,w4],[w14,w24,w5,w0,w1,w3,w4],[w14,w24,w0,w1,w3,w4],[w14,w27,w5,w0,w1,w3,w4],[w14,w5,w0,w95,w1,w3,w4],[w14,w5,w0,w1,w8,w4],[w9,w14,w5,w0,w1,w3,w4],[w9,w14,w5,w0,w1,w4],[w7,w14,w5,w0,w1,w3],[w10,w14,w5,w0,w1,w3],[w9,w13,w2,w5,w0,w105,w4],[w7,w13,w2,w5,w0,w105,w3],[w13,w341,w2,w5,w0,w1,w4],[w9,w49,w2,w17,w5,w0,w4],[w7,w49,w2,w17,w5,w0,w3],[w9,w49,w2,w5,w0,w3,w4],[w9,w49,w2,w5,w0,w4],[w7,w49,w2,w5,w0,w3],[w10,w49,w2,w5,w0,w1,w3],[w10,w106,w2,w17,w5,w0,w1],[w13,w2,w17,w0,w1,w8,w4],[w9,w13,w2,w17,w0,w1,w4],[w7,w13,w2,w17,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_4 : LevelN true s28_T 6 s28_d_6_4 := levelStep_fast (nl := 368) (nx := s28_x_5) (decHints s28_P 334 [12986162464964147025,17757413732425637297,5238176426475087901,9358277093253153247,16075302764949825273,17541405852235658881,16725799194387352424,17923236759260856799,12929614825314705339,2368637190303518192,5727164323475450111,18282878216309778160,18143860033103575845,12853268015554214073,14316703520627066619,656945394061561614,14695505697528150127,12680848551712585103,15428752921430194358,8205457886192824799,17464954446298464191,18138456100147411931,15644929908732328858,10511205718931169275,10018853241623198655,18428481786531127775,18131410331661715997,8799466043899027935,14900362474204937147,17987904170995411134,17076464642045225501,13736506610824356319,18125614024609619903,13551326863078346747,13812735632692736239,12876319081897860607,6565672876567633407,16103497876863627743,2161252716028410033,13397342532010106779,2159680186284634040,2584816565692260186,2161640624174598141,16073061107370683563,13448275471728885393,18428658970909089279,10304236213500857117,1161996807816887798,4674473311883724528,11583785385179057930,270742833192878559,17344453276178104799,72069967285083949,17500718771666616496,11727900415383960086,13970084613318410719,16106262707511954183,1985]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_5 : List (List Nat) := [[w10,w13,w2,w17,w0,w1,w3],[w31,w12,w2,w17,w1,w3,w4],[w12,w2,w17,w0,w1,w8,w4],[w9,w12,w2,w17,w0,w1,w4],[w7,w12,w2,w17,w0,w1,w3],[w10,w12,w2,w17,w0,w1,w3],[w13,w2,w21,w0,w8,w4],[w10,w13,w2,w21,w0,w1,w3],[w7,w13,w2,w5,w0,w33,w3],[w13,w2,w5,w107,w0,w1,w4],[w7,w24,w13,w2,w5,w0,w3],[w10,w24,w13,w2,w0,w1,w3],[w13,w2,w5,w0,w18,w3,w4],[w13,w2,w137,w5,w0,w3,w4],[w10,w27,w13,w2,w5,w0,w1],[w123,w13,w2,w5,w0,w1,w3],[w7,w13,w2,w5,w0,w1,w8],[w7,w13,w2,w5,w0,w8],[w138,w2,w5,w0,w1,w3,w4],[w13,w2,w47,w0,w1,w3,w4],[w13,w2,w5,w0,w1,w16,w3],[w10,w9,w13,w2,w5,w0,w1],[w9,w138,w2,w5,w0,w1,w4],[w9,w342,w2,w5,w0,w1,w4],[w9,w13,w2,w47,w0,w1,w4],[w9,w13,w2,w93,w0,w1,w4],[w9,w13,w2,w5,w0,w1,w16],[w9,w7,w13,w2,w5,w0,w1],[w7,w215,w2,w5,w0,w1,w3],[w13,w2,w5,w0,w1,w35,w3],[w12,w57,w5,w0,w1,w3,w4],[w12,w26,w57,w0,w1,w3,w4],[w57,w2,w5,w0,w1,w8,w4],[w9,w57,w2,w5,w0,w1,w4],[w7,w57,w2,w5,w0,w1,w3],[w10,w57,w2,w5,w0,w1,w3],[w12,w108,w5,w0,w1,w3,w4],[w12,w2,w5,w343,w0,w1,w4],[w111,w2,w5,w0,w124,w3,w4],[w7,w111,w12,w2,w5,w0,w3],[w12,w24,w2,w0,w124,w3,w4],[w12,w2,w5,w211,w1,w3,w4],[w12,w2,w5,w0,w124,w8,w4],[w12,w91,w5,w0,w1,w3,w4],[w169,w2,w5,w144,w0,w3,w4],[w169,w7,w12,w2,w5,w0,w3],[w12,w344,w2,w5,w0,w1,w4],[w12,w2,w5,w144,w0,w8,w4],[w2,w5,w145,w0,w33,w3,w4],[w2,w5,w145,w0,w8,w4],[w10,w2,w5,w145,w0,w1,w3],[w12,w86,w5,w0,w1,w3,w4],[w12,w2,w5,w0,w216,w3,w4],[w12,w2,w5,w345,w0,w3,w4],[w10,w236,w12,w2,w5,w0,w1],[w12,w26,w2,w0,w1,w8,w4],[w9,w12,w26,w2,w0,w1,w4],[w7,w12,w26,w2,w0,w1,w3],[w10,w12,w26,w2,w0,w1,w3],[w12,w170,w2,w5,w0,w1,w4],[w12,w2,w21,w5,w0,w8,w4],[w12,w2,w21,w0,w8,w4],[w10,w12,w2,w21,w0,w1,w3],[w7,w12,w2,w5,w0,w33,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_5 : LevelN true s28_T 6 s28_d_6_5 := levelStep_fast (nl := 368) (nx := s28_x_5) (decHints s28_P 318 [13389499776508112748,2157395874051907328,2159968310977925292,10016007618929061020,4572264213879922059,522136579755154951,1185562979223205695,15861105314437010399,4463276970603779039,1431875494363394145,4463297986869583623,15122838088373559217,16133035092833333426,2160905245731713745,16149367162482137933,16073348242363773105,898169527151363537,13245613220564045568,161556757659794928,5694642492631954220,17852795778692824569,2157702183157273405,15123014010030776237,1953158427968683516,15122888338994113603,3737728360053022203,4890639832338734578,5926160758630903983,15122807595191268337,2584817825109757774,792636559235211032,17713184012062303199,11530960929305124684,359640010669404865,1006897761710366603,11551519867618132466,1492191070096586676,8863097355796537823,16069218670058004251,9151340701693314785,1724878760118784001,1725299817882652672,17603265787412302502,12712814513680611948,14852291565713481472,10173060232551210480,131061709224200143,10016552986359165407,7059589092689190795,7058863577100214768,16073454759443832715,1761]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_6 : List (List Nat) := [[w12,w2,w5,w237,w1,w3,w4],[w52,w12,w2,w5,w0,w8,w4],[w12,w2,w5,w107,w0,w1,w4],[w7,w12,w24,w2,w5,w0,w3],[w10,w12,w24,w2,w0,w1,w3],[w12,w2,w5,w0,w18,w3,w4],[w12,w2,w137,w5,w0,w3,w4],[w10,w12,w27,w2,w5,w0,w1],[w123,w12,w2,w5,w0,w1,w3],[w25,w12,w5,w0,w1,w8,w4],[w7,w12,w2,w5,w0,w1,w8],[w7,w12,w2,w5,w0,w8],[w238,w2,w5,w0,w1,w3,w4],[w139,w2,w5,w0,w1,w3,w4],[w12,w28,w5,w0,w1,w3,w4],[w12,w2,w47,w0,w1,w3,w4],[w12,w2,w93,w0,w1,w3,w4],[w12,w2,w5,w0,w1,w16,w3],[w10,w9,w12,w2,w5,w0,w1],[w9,w238,w2,w5,w0,w1,w4],[w9,w139,w2,w5,w0,w1,w4],[w9,w12,w28,w5,w0,w1,w4],[w9,w12,w2,w47,w0,w1,w4],[w9,w12,w2,w93,w0,w1,w4],[w9,w12,w2,w5,w0,w1,w16],[w9,w25,w12,w5,w0,w1,w4],[w9,w7,w12,w2,w5,w0,w1],[w7,w12,w34,w5,w0,w1,w3],[w7,w25,w12,w5,w0,w1,w3],[w12,w2,w5,w0,w1,w35,w3],[w10,w25,w12,w5,w0,w1,w3],[w10,w239,w2,w5,w0,w1,w3],[w10,w24,w2,w21,w5,w0,w3],[w101,w2,w21,w5,w0,w8],[w163,w2,w5,w0,w3,w4],[w82,w2,w5,w0,w1,w4],[w7,w2,w21,w5,w0,w8],[w82,w2,w21,w5,w0,w4],[w2,w5,w346,w0,w1,w4],[w220,w2,w5,w0,w1,w3,w4],[w7,w91,w2,w5,w0,w3],[w7,w2,w5,w40,w0,w33,w3],[w7,w64,w2,w5,w0,w33,w3],[w7,w2,w5,w0,w20,w33,w3],[w7,w25,w2,w5,w0,w33,w3],[w240,w2,w5,w0,w1,w3,w4],[w25,w80,w5,w0,w1,w3,w4],[w133,w80,w5,w0,w1,w3,w4],[w80,w5,w0,w347,w1,w3,w4],[w348,w80,w5,w0,w1,w3,w4],[w240,w2,w5,w237,w1,w3,w4],[w80,w5,w0,w118,w1,w3,w4],[w24,w163,w2,w5,w0,w3,w4],[w52,w2,w5,w40,w0,w8,w4],[w52,w2,w5,w0,w20,w8,w4],[w52,w25,w2,w5,w0,w8,w4],[w7,w108,w2,w5,w0,w3],[w10,w108,w2,w5,w0,w1,w3],[w7,w24,w2,w5,w0,w241],[w7,w24,w2,w5,w107,w0],[w7,w24,w2,w5,w0,w8],[w9,w7,w24,w2,w5,w0],[w7,w24,w242,w2,w5,w0,w3],[w24,w242,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_6 : LevelN true s28_T 6 s28_d_6_6 := levelStep_fast (nl := 368) (nx := s28_x_5) (decHints s28_P 364 [4949755903246012896,12894332798567117279,76570881157766655,17428666676311621231,17334106449536556533,4463261518116433014,4463075404251597877,13969897817170411414,17587979261892656377,3774566789467862147,5827455553982690316,4612494502834157041,207164611984573983,1153144438638309568,13389197367411866303,16121793691347050737,13970160600795119201,77370529973733964,14920437663060197694,5404320699887169722,16158965976187429195,2161921336794984625,1432163570792017398,5777538882242019584,10127575630453213963,17924327299390767839,49734629829839788,1159398585873613854,3995782661333053712,8349667072914996467,12051065048351502617,6913937960051868383,16153845627233512958,10020949173109776145,3439351802548707259,17397048793136967156,4052661115793973549,15244408842282603231,16070058289079070193,2157280333932791570,1360241039398439758,3531136572748136624,12685234072646062256,16069143684663218432,93186565691413762,2353725697]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_7 : List (List Nat) := [[w7,w24,w34,w2,w5,w0,w3],[w349,w2,w5,w0,w1,w3,w4],[w25,w243,w5,w0,w1,w3,w4],[w221,w2,w5,w0,w1,w3,w4],[w10,w86,w2,w5,w0,w1],[w2,w5,w40,w0,w18,w3,w4],[w64,w2,w5,w0,w18,w3,w4],[w2,w5,w0,w20,w18,w3,w4],[w25,w2,w5,w0,w18,w3,w4],[w10,w2,w5,w0,w18],[w10,w27,w2,w5,w40,w0,w1],[w10,w64,w27,w2,w5,w0,w1],[w10,w27,w2,w5,w0,w20,w1],[w10,w25,w27,w2,w5,w0,w1],[w7,w149,w2,w5,w0,w8],[w7,w2,w218,w5,w0,w8],[w7,w34,w2,w5,w0,w8],[w7,w2,w5,w40,w0,w8],[w7,w64,w2,w5,w0,w8],[w7,w2,w5,w0,w20,w8],[w7,w25,w2,w5,w0,w8],[w2,w5,w140,w0,w1,w3,w4],[w65,w2,w5,w0,w1,w3,w4],[w10,w28,w2,w5,w0,w1],[w141,w2,w5,w0,w1,w3,w4],[w10,w2,w5,w47,w0,w1],[w244,w2,w5,w0,w1,w3,w4],[w2,w5,w40,w0,w1,w16,w3],[w64,w2,w5,w0,w1,w16,w3],[w2,w5,w0,w20,w1,w16,w3],[w25,w2,w5,w0,w1,w16,w3],[w10,w9,w2,w5,w40,w0,w1],[w10,w9,w64,w2,w5,w0,w1],[w10,w9,w2,w5,w0,w20,w1],[w10,w9,w25,w2,w5,w0,w1],[w28,w2,w5,w0,w1,w16],[w9,w2,w5,w140,w0,w1,w4],[w9,w350,w2,w5,w0,w1,w4],[w9,w65,w2,w5,w0,w1,w4],[w2,w93,w5,w47,w0,w1,w4],[w2,w5,w47,w0,w1,w16],[w9,w141,w2,w5,w0,w1,w4],[w9,w244,w2,w5,w0,w1,w4],[w9,w2,w5,w40,w0,w1,w16],[w9,w64,w2,w5,w0,w1,w16],[w9,w2,w5,w0,w20,w1,w16],[w9,w25,w2,w5,w0,w1,w16],[w7,w109,w2,w5,w0,w1,w3],[w2,w5,w40,w0,w1,w35,w3],[w64,w2,w5,w0,w1,w35,w3],[w2,w5,w0,w20,w1,w35,w3],[w25,w2,w5,w0,w1,w35,w3],[w9,w60,w46,w6,w0,w1,w4],[w9,w74,w2,w6,w54,w1,w4],[w74,w60,w6,w54,w1,w8,w4],[w34,w2,w6,w62,w0,w8,w4],[w7,w109,w2,w6,w0,w8,w4],[w2,w245,w6,w0,w1,w3,w4],[w10,w65,w2,w6,w0,w1,w4],[w65,w2,w6,w0,w1,w16,w4],[w87,w2,w6,w73,w0,w1,w16],[w9,w143,w28,w2,w0,w1,w4],[w9,w2,w245,w6,w0,w1,w4],[w9,w351,w2,w6,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_7 : LevelN true s28_T 6 s28_d_6_7 := levelStep_fast (nl := 368) (nx := s28_x_5) (decHints s28_P 478 [17601394535353880048,16355565596129526061,17712535485975921631,16077039188968726282,15072972585051224963,16136729481130276415,16479272327980118050,2158545702119743041,9502365544621465389,16078464133361505022,4464391803280601747,12854363330453954340,17632913131471705268,5556875772748402989,18032658383323239391,500219376166630487,5197962601429344991,16086296165325869791,16073359210143746338,1247248541388115922,8006821657178017969,12839182692049227915,270829440706742448,4786178412646451,12735950211037655519,18312444308375551472,279778696342134684,14915977899212153567,7489499402366299650,17343363968345507455,10045261597450969901,13308137655116160779,12871062395466026480,17428661227154436280,3310146873111212217,16159792807520235587,3665831406664185841,17326242700343828229,8642420294805324589,1815758838175334155,17345245349834328843,3508316908171273005,2020708907415548355,17343610382871289739,4688780188322874157,11808161112745258484,16119776696863685293,16430307856662732707,301165579574571281,2117782215020791871,4466070425923436017,7202495998558658331,3311063677044694851,16370006045608588356,8371618534758034932,8040101761970790308,14136231070024347124,3890339179819904500,17594985280412972399,6994305587357938143,4818680029492670742,1526139743874380878,1185536340535821151,4845420058999911489,4818574529006530836,17565128609215209295,4558380892944287021,3310496985560309574,3311435650696404853,12411354474315062277,14717184586196669151,3313896021849972506,81629674496565733,16128003738056140834,70999816140619058]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6 : List (List Nat) := (((s28_d_6_0 ++ s28_d_6_1) ++ (s28_d_6_2 ++ s28_d_6_3)) ++ ((s28_d_6_4 ++ s28_d_6_5) ++ (s28_d_6_6 ++ s28_d_6_7)))
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := (LevelN_append (LevelN_append (LevelN_append s28_l_6_0 s28_l_6_1) (LevelN_append s28_l_6_2 s28_l_6_3)) (LevelN_append (LevelN_append s28_l_6_4 s28_l_6_5) (LevelN_append s28_l_6_6 s28_l_6_7)))
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 512 = s28_d_6.length := by decide +kernel
def s28_d_7_0 : List (List Nat) := [[w102,w2,w0,w1,w3,w4],[w56,w2,w6,w0,w1,w3,w4],[w56,w2,w6,w0,w1,w3],[w94,w2,w5,w0,w1,w3,w4],[w7,w94,w2,w6,w0,w3,w4],[w94,w2,w6,w0,w1,w79,w3,w4],[w10,w94,w2,w6,w0,w1,w3,w4],[w2,w352,w0,w1,w3,w4],[w225,w2,w6,w0,w1,w3,w4],[w76,w2,w5,w0,w1,w3,w4],[w76,w2,w6,w0,w1,w79,w3,w4],[w10,w76,w2,w6,w0,w1,w3,w4],[w128,w11,w2,w6,w0,w1,w3,w4],[w98,w11,w2,w5,w0,w1,w3,w4],[w10,w98,w11,w2,w6,w0,w1,w4],[w11,w2,w353,w0,w1,w3,w4],[w37,w41,w6,w0,w1,w3,w4],[w41,w2,w6,w0,w1,w226,w3,w4],[w354,w41,w2,w6,w0,w1,w3,w4],[w41,w2,w6,w0,w1,w8,w4],[w9,w41,w2,w6,w0,w1,w3,w4],[w9,w41,w2,w6,w0,w1,w4],[w22,w11,w2,w6,w1,w3,w4],[w11,w15,w5,w0,w1,w3,w4],[w11,w15,w6,w32,w1,w3,w4],[w7,w11,w15,w6,w0,w3,w4],[w11,w15,w6,w0,w1,w79,w3,w4],[w10,w11,w15,w6,w0,w1,w3,w4],[w37,w11,w6,w32,w1,w3,w4],[w11,w23,w6,w0,w1,w125,w3,w4],[w146,w11,w2,w6,w32,w1,w3,w4],[w11,w23,w6,w0,w1,w8,w4],[w9,w11,w23,w6,w0,w1,w3,w4],[w9,w11,w23,w6,w0,w1,w4],[w78,w11,w2,w5,w0,w1,w3,w4],[w78,w2,w5,w0,w1,w3,w4],[w2,w5,w53,w0,w1,w3,w4],[w31,w11,w2,w5,w0,w1,w3,w4],[w31,w2,w5,w0,w1,w3,w4],[w100,w2,w5,w0,w1,w3,w4],[w13,w11,w5,w0,w1,w3,w4],[w11,w2,w5,w0,w1,w33,w3,w4],[w52,w11,w2,w5,w0,w1,w3,w4],[w11,w2,w120,w5,w0,w1,w3,w4],[w27,w11,w2,w5,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_0 : LevelN true s28_T 7 s28_d_7_0 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 968 [7867227682282408336,651061524875350496,15557001646043176537,17310494511696019710,6566384025046798369,384926329980277339,16509671631383437102,3318378052943069683,18239330352908601391,16149439738451738514,4490618923315633749,494182158832824800,3098551356223691019,2246743809042018318,2188379643493458164,5828420236718789968,8302365297383260656,10024807739728800632,10813141172278784695,10511718327641055454,6583024035965778747,11048833504416312153,13452785992613559983,12329654640858280369,11044122243638041515,16158512285482552875,9693865377981786865,13155779981953279221,13425476134304465849,5827575514478163193,17437463727161277628,1004409231908927641,11212162801069924118,11210367366478927033,11077055840565197209,17778307609413466428,11041871469911556877,3599589095756751071,17994002773326112018,18231098252946436676,2790128081679056957,7719783751985800882,1535669866603706034,12686491026734942325,5377055099391905574,1342905195417241844,6888626118491002146,25714279432520633,17501082769854308866,12325133088210245133,833642802616969995,12325104500446664971,18378959229556558606,122072978159530301,1140254096608719088,2443549398947046911,10533378430475301387,860452170738115113,2368781189153724672,5629781155234771497,17343570178607198731,6898689349352755952,13371508212377171386,18347449508989088291,9581850362854192653,7079079928301497695,7710201264702807865,2173026261577904930,4463074612430971871,2787730259822191250,11219097751497941611,17776339054187658745,2787785202876801597,3683946914094970127,2584817847676957426,5833585540491845124,14526815640660283136,710103889358015418,11064143177864331281,16119784260231230607,13378955648140245600,11196194524310974906,4465841970201204921,10713877664788748691,1801926632527305625,11004460695159089737,18185780617606357215,15824973832829844258,1214796787640618255,4574297312276947969,16113146065933154769,10055372362078608736,15840864122688495513,16083195811795827791,13378816923695119712,12267965440046313915,13526757098531901332,18401953399719983867,12804084547833316381,795822384172677825,1953314564354936347,10064608813265895695,508338052936702859,17325593605980676012,9190592884845371302,4890658064124842398,862880352185154236,13308405445916593947,17587996876314985211,13783624835963796310,17533603700707029425,11527795229130984235,1523]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_1 : List (List Nat) := [[w11,w2,w5,w0,w1,w8,w4],[w9,w11,w2,w5,w0,w1,w3,w4],[w9,w11,w2,w5,w0,w1,w4],[w7,w11,w2,w5,w0,w1,w3],[w10,w11,w2,w5,w0,w1,w3],[w60,w2,w6,w0,w1,w3,w4],[w11,w46,w6,w0,w1,w3,w4],[w11,w2,w88,w0,w1,w3,w4],[w9,w11,w2,w6,w0,w8,w4],[w60,w2,w6,w0,w1,w8,w4],[w11,w46,w6,w0,w1,w8,w4],[w11,w2,w88,w0,w1,w8,w4],[w7,w11,w2,w6,w0,w8,w4],[w68,w2,w6,w0,w1,w3,w4],[w11,w28,w6,w0,w1,w3,w4],[w11,w2,w6,w0,w1,w16,w3,w4],[w10,w9,w11,w2,w6,w0,w1,w4],[w9,w68,w2,w6,w0,w1,w4],[w9,w11,w28,w6,w0,w1,w4],[w9,w11,w2,w6,w0,w1,w16,w4],[w7,w121,w2,w6,w0,w1,w3,w4],[w121,w2,w6,w0,w1,w3,w4],[w7,w11,w34,w6,w0,w1,w3,w4],[w11,w34,w6,w0,w1,w3,w4],[w11,w2,w6,w0,w1,w35,w3,w4],[w119,w2,w6,w0,w1,w3,w4],[w69,w2,w5,w0,w1,w3,w4],[w7,w69,w2,w6,w0,w3,w4],[w69,w2,w6,w0,w1,w79,w3,w4],[w10,w69,w2,w6,w0,w1,w3,w4],[w39,w2,w6,w0,w1,w104,w4],[w15,w58,w6,w0,w1,w63,w4],[w15,w46,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_1 : LevelN true s28_T 7 s28_d_7_1 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 1096 [39341594222988043,7724635896035344656,50981103035957727,13310181849283889931,12819128966789707512,7740501346552440504,4466089165875573908,17779583139653340037,8037592677560180560,17658450774557849789,10026130631312477160,10878641940379799552,1083972233124163723,5832689882245232821,6627245584521694859,13599955341705681691,12911692265942988470,1157859523248566280,53973585041486131,10681958567431310219,13480363338201993099,12009049327359724296,14684948683987988918,2160970407710002620,2247561312583052356,2192277703035167823,4464957045499456700,13601220452237950116,8906758529842113468,9836553691478080379,15141835781761112946,2480193821130563111,6594881398789759548,1162491665267238328,2722903384437958786,7753793636874784347,7718649348828344924,1153127846563744526,6655312217934169089,13164215980953825456,7710280669476537798,14538354562494947086,6638987118466835913,13993646288972808772,7721052298912145445,7052398088210294210,8440136987645860897,15141766512666944087,6638970121969409575,2788333667039190635,192067237505539691,3941250592062579200,16151665222704978979,136996684143441585,12747071968527460016,12686921650154094768,415957013621028998,2191857785530244875,2191846105002548828,2936102938054242527,7196523022232974655,144286652297558468,17447564198025574064,12856372077875332637,13722304697604497190,7740322930754308342,18138723483511272091,8586256130891750315,3259475153107233691,411898452208753698,1034458857887396384,15952840162430106523,13989013803755138850,6121369813020712441,4384533716062138867,17827543134354267995,8133472605989625846,11473757614918211067,3249098591124139308,17692481327182541279,2822987254297735936,8205448749384859687,16297732250578417444,7439374353044028913,17807566079415218733,1111060064496639802,17327871279831655968,1386531382536081158,5473328387289374473,11173003633806129343,5959024447757344699,3005398671700621447,2572138275431117855,4464684758913872351,2163330201054167025,12051062721393402146,4463634251126990258,2517776139182731959,8133361914403245842,7735842781908941244,2717273696404244912,563467620384859,1208967944741979487,12270815511623768859,13650937137353938420,8205371547730903048,446101620537644542,3110636051821003231,3706478375566962690,16210458336720619639,6163266834798807714,6134012662130291477,13120522235442303269,81647399306546020,765629852590933550,3675236949391581216,16168960617074397734,307473]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_2 : List (List Nat) := [[w22,w2,w6,w0,w1,w104,w4],[w15,w46,w6,w0,w1,w63,w4],[w15,w2,w5,w0,w1,w63,w4],[w7,w15,w2,w6,w0,w63,w4],[w39,w2,w5,w19,w0,w1,w4],[w39,w22,w2,w6,w0,w1,w4],[w7,w39,w2,w6,w19,w0,w4],[w39,w23,w2,w6,w0,w1,w4],[w39,w2,w5,w0,w1,w4],[w22,w2,w5,w19,w0,w1,w3],[w119,w22,w2,w6,w0,w1,w3,w4],[w22,w168,w2,w6,w0,w1,w3,w4],[w168,w2,w6,w0,w1,w3,w4],[w22,w2,w5,w0,w1,w3],[w22,w2,w6,w0,w1,w8,w4],[w9,w22,w2,w6,w0,w1,w4],[w61,w2,w6,w19,w1,w3,w4],[w231,w2,w5,w0,w1,w3,w4],[w15,w2,w5,w48,w0,w1,w3,w4],[w2,w5,w48,w0,w1,w3,w4],[w111,w2,w5,w0,w1,w3,w4],[w55,w2,w5,w19,w0,w1,w3,w4],[w55,w2,w5,w0,w1,w3,w4],[w12,w15,w5,w0,w1,w3,w4],[w13,w2,w5,w19,w0,w1,w3,w4],[w12,w2,w5,w19,w0,w1,w3,w4],[w15,w2,w5,w0,w1,w8,w4],[w9,w15,w2,w5,w0,w1,w4],[w7,w15,w2,w5,w0,w1,w3],[w7,w15,w2,w5,w0,w3],[w10,w15,w2,w5,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_2 : LevelN true s28_T 7 s28_d_7_2 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 1051 [4518048460834513632,16135040690583798099,12962804686458454401,565151828869358,16946487611175940113,9358198571078562272,193561350102786,109177016451006534,18353823157112058543,5787219323341654886,5405141108438225488,49997405163088640,8655345096533608032,7358319597092008112,8026505301305718272,307054454736909937,685074234098995682,2392842219570942496,7446179716219149829,5900283134840550247,13709063231151015168,12721265347843288650,17343561378572938752,6920637365333594194,7690653996251395595,5425579643240448688,9358210686119376096,6788379184204558,3201778054602230,11185740779230003259,701645670168256256,12837860316399172352,394213756650202549,296956142126381883,10950924482810461952,6955792791255887995,8028488421351798315,4542738047468670728,4542781758961495555,16960668375572541619,858792661074249451,4818984770875010912,9828318263529124356,27109560310302038,16529655555313130230,4818964122574480993,7124788426362270212,12889888525956649439,437181394899310005,4463260807769144064,1004377529496371337,12731689044388405016,13475011927467834880,17474212193006420447,11164898541387634749,792663297305409039,16117164572291489803,17849078422296444019,2159396513127278605,2159123541924110297,2159123121544019961,52559612371533850,1020918211289980992,9286226721533048752,9286417979919035379,9358280043140246196,16111616125795048947,29869271437522337,12761713067918277553,7497925615732173386,11664074573193612987,11105302190020500983,1612464219594522847,16125769543851908027,12662734474504641953,1953396600181767672,16131047033120092847,16071083810759704195,16076476218734543025,14932561965428306609,17319469767925112317,17977030484495657789,3205141058448982080,16112540195183523951,2157710996257311857,3958875951231720407,2157224956452507404,3096982708941017,7583487841162812512,7349983306267172336,17726174733454213126,459472805822861580,795065512648367872,8736409345771569328,1283358630781591024,4786290541727216,49709186727615984,12816964233609732107,12682435622152831155,2085448158032167088,1171181678559605215,12731958343341538304,11164442176034381296,17319223481342140895,17631846794372582304,13906174733406188390,12741519731842744271,10033440547287464960,1246172299957046027,13424006065856137995,17371708335273914596,18060525203869523931,4951372936922315952,17704177266267433547,1492404979922332837,239822411]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_3 : List (List Nat) := [[w2,w6,w0,w355,w1,w3,w4],[w356,w2,w6,w0,w1,w3,w4],[w15,w171,w6,w0,w1,w3,w4],[w23,w2,w6,w0,w77,w1,w3,w4],[w2,w6,w0,w77,w1,w3,w4],[w15,w2,w88,w0,w1,w3,w4],[w15,w2,w6,w54,w1,w3,w4],[w9,w15,w2,w6,w0,w8,w4],[w122,w2,w6,w0,w1,w8,w4],[w15,w46,w6,w0,w1,w8,w4],[w15,w2,w88,w0,w1,w8,w4],[w15,w2,w6,w54,w1,w8,w4],[w7,w15,w2,w6,w0,w8,w4],[w9,w2,w158,w6,w0,w1,w4],[w9,w7,w15,w2,w6,w0,w4],[w7,w15,w2,w232,w6,w0,w3,w4],[w7,w15,w2,w6,w62,w0,w3,w4],[w357,w2,w6,w0,w1,w3,w4],[w89,w2,w5,w0,w1,w3,w4],[w7,w89,w2,w6,w0,w3,w4],[w246,w2,w6,w0,w1,w3,w4],[w2,w5,w233,w0,w1,w3,w4],[w2,w358,w5,w0,w1,w3,w4],[w44,w2,w17,w5,w0,w1,w3,w4],[w44,w26,w2,w5,w0,w1,w3,w4],[w44,w7,w2,w5,w0,w3],[w359,w2,w6,w0,w1,w3,w4],[w61,w2,w6,w0,w360,w1,w3,w4],[w2,w361,w6,w0,w1,w3,w4],[w61,w2,w5,w0,w1,w3,w4],[w61,w2,w6,w0,w1,w8,w4],[w10,w61,w2,w6,w0,w1,w4],[w2,w362,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_3 : LevelN true s28_T 7 s28_d_7_3 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 1039 [8865251067643017216,8480861230975750662,12877545092340233655,802682737316069474,9816569236104641403,12879933686113052475,5470499298358734514,12835971600086108290,12835905361642463780,13813067225463307956,4263566528120222209,554437392868438016,12851901936512249979,12876837556300285365,4899929042704139186,4650107627637836545,1585268365926478596,2891065471751294976,17740559720625857084,1360662553270823965,6202954371514569905,2752633211263665232,3315038623192178704,6300911329742360644,13969902182793950805,3315988389442170371,3325277063712428550,2308833749931267349,2752550136072634400,72640336812630034,49551696065462625,16144106348328382720,49833171411337234,17474514161087160577,3685004282968566845,12757327833961602550,5842877435650116448,5787213848533672416,4521355883139666,3314931973801118966,1756792330676985941,2324989170262505592,1515007409670001950,6124984626701792542,5765117009271661829,17600312937273038001,12748316152586504253,2717273696404243379,2333955840179634267,12734141110097588226,1993875392680368907,2159676317846162084,3317746207905680284,5103156856626678,801959777452369186,13236397111142784502,9744419856143594007,7066677857857286776,1153396609594302818,13454697405379819696,3133180034029826058,13023215912652667691,1204919272303866036,12267994135897225904,12961554417914548404,2157712098389398708,10055131700534311372,3099017632096182187,2000124906998596273,1369565143717908737,18184989945624592643,16069126082267910080,7341408481061682625,6366783153859180982,16112588321053848849,12914976396486273616,13239384990306274803,6590192696619137975,12990182584798660443,1993881675494071803,7688121454274087451,17424954689752279851,5072775339107661069,2181838790205916177,7148945998686289928,8584180049882915106,1263293166457853458,7274736163311528747,5039545671385010655,16214654235434829296,1225508381494689345,73258347740405312,7745]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_4 : List (List Nat) := [[w247,w2,w6,w0,w1,w3,w4],[w247,w6,w0,w1,w3,w4],[w92,w2,w5,w0,w1,w3],[w2,w5,w136,w0,w1,w3,w4],[w363,w2,w5,w0,w1,w3,w4],[w13,w2,w5,w81,w0,w1,w3,w4],[w12,w2,w5,w81,w0,w1,w3,w4],[w10,w58,w2,w5,w0,w1],[w23,w2,w6,w0,w248,w1,w3,w4],[w2,w6,w0,w248,w1,w3,w4],[w9,w171,w2,w6,w0,w1,w4],[w364,w2,w6,w0,w1,w3,w4],[w41,w2,w6,w0,w1,w125,w3,w4],[w146,w41,w2,w6,w0,w1,w3,w4],[w41,w23,w2,w6,w0,w1,w8,w4],[w9,w41,w23,w2,w6,w0,w1,w4],[w37,w2,w6,w0,w1,w365,w3,w4],[w147,w366,w2,w6,w0,w1,w3,w4],[w37,w2,w6,w367,w0,w1,w3,w4],[w37,w146,w2,w6,w0,w1,w3,w4],[w37,w2,w6,w32,w0,w1,w8,w4],[w9,w37,w2,w6,w32,w0,w1,w4],[w37,w2,w6,w0,w1,w368,w3,w4],[w37,w2,w6,w0,w369,w1,w3,w4],[w37,w2,w6,w0,w1,w8,w4],[w9,w37,w2,w6,w0,w1,w3,w4],[w9,w37,w2,w6,w0,w1,w4],[w370,w2,w6,w32,w0,w1,w4],[w172,w2,w6,w0,w125,w3,w4],[w23,w2,w142,w0,w1,w3,w4],[w167,w2,w6,w32,w0,w1,w3,w4],[w2,w142,w0,w1,w3,w4],[w167,w2,w6,w0,w1,w3,w4],[w246,w2,w6,w32,w0,w1,w3,w4],[w147,w371,w2,w6,w0,w3,w4],[w23,w2,w372,w6,w0,w1,w4],[w373,w2,w6,w32,w0,w1,w3,w4],[w374,w2,w6,w32,w0,w1,w3,w4],[w23,w2,w112,w6,w0,w1,w3,w4],[w2,w112,w6,w0,w1,w3,w4],[w110,w2,w6,w0,w1,w3,w4],[w28,w2,w6,w32,w0,w1,w3,w4],[w23,w2,w6,w0,w1,w16,w3],[w9,w23,w2,w112,w6,w0,w1,w4],[w9,w2,w112,w6,w0,w1,w4],[w9,w110,w23,w2,w6,w0,w1,w4],[w9,w110,w2,w6,w0,w1,w4],[w9,w28,w2,w6,w32,w0,w1,w4],[w9,w23,w2,w6,w0,w1,w16],[w12,w13,w5,w0,w1,w3,w4],[w13,w2,w5,w36,w1,w3,w4],[w14,w2,w17,w5,w0,w1,w3,w4],[w14,w17,w5,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_4 : LevelN true s28_T 7 s28_d_7_4 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 1057 [4262012398882763041,3110693391410084727,7089336593267429910,15143830803195178529,1289755884273144103,1305505329111441698,2383009098038841890,4908471371914371601,4927467277861237883,5556865597964465195,1593918495512711647,2181450181772436577,652446094804148502,4487381530676596959,1156648826387813343,4675497803995421441,12884627302440663931,13455142278325711291,12989695536658452650,4918234678736522747,11228564222767715295,4464418659159367468,13966189227597225949,16882392816454278640,4946160385098653249,4950655368140047055,15267033486727212100,1652044755690659324,10439107601229747809,13526486386302235314,9634626037691942503,2818800035933959608,8810352052585935399,1887538338213287680,9489747811784948498,7111947384468435896,16078496160907661794,16078444558746096097,4463665796976945155,10722958258239512976,8303374887248530930,2524354608506276281,10849417042082079519,17601160117197183864,9807804408178888253,13987092909416198684,2027233481643127329,16108702377072095682,14949082625712093153,2282794997363188166,3459835704237346595,16078665348289810981,7442495203260179600,4662363754925798247,10729193953452214,6944662775824375648,17922270300787973046,5828171854261821,1953161874812825647,1160045906762213734,6944568298667968688,4981754059300368,76594599400902683,2412657343667900433,10919104505500031835,2456258541156641579,4335195899989046546,8097580846067998470,22523625085339494,10644264755302629378,17561849677808884531,12948606403745650189,10439258440419423154,6574335695085366120,8713206846439373915,13238812580072074043,8469111207892728759,7430828788536477931,6855544879492078366,16419936156705223487,17826218980876202263,16385049504312139746,247963920020956002,3977212945129606646,4900471170670935543,6477266026734940191,17759410726553191816,4900463840136177933,9823181876922216479,17755194660319346165,17784538173134556957,7381665731239178045,17302634282717505311,8606398327966928641,12804209167843657456,12804219514635006391,1985838881278115259,1956809339161262862,5186898684238380827,11086696504813654239,13528797745919143099,2202265576748284848,13527348433887280059,1004868823929452952,12971175931396411337,5601259554051308209,5592825606797245371,13669835404440443835,16121585041716130027,6898315043687610114,206900307890480626,18087264932532767673,937557829840199648]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_5 : List (List Nat) := [[w14,w2,w5,w0,w1,w3,w4],[w14,w5,w0,w1,w3,w4],[w13,w2,w5,w0,w1,w105,w3,w4],[w49,w2,w17,w5,w0,w1,w3,w4],[w49,w2,w5,w0,w1,w3,w4],[w106,w2,w17,w5,w0,w1,w3,w4],[w13,w2,w17,w0,w1,w3,w4],[w12,w2,w17,w5,w0,w1,w3,w4],[w12,w2,w17,w0,w1,w3,w4],[w13,w2,w21,w0,w1,w3,w4],[w13,w2,w5,w0,w1,w33,w3,w4],[w24,w13,w2,w5,w0,w1,w3,w4],[w24,w13,w2,w0,w1,w3,w4],[w27,w13,w2,w5,w0,w1,w3,w4],[w13,w2,w5,w0,w95,w1,w3,w4],[w13,w2,w5,w0,w1,w8,w4],[w9,w13,w2,w5,w0,w1,w3,w4],[w9,w13,w2,w5,w0,w1,w4],[w7,w13,w2,w5,w0,w1,w3],[w10,w13,w2,w5,w0,w1,w3],[w31,w12,w2,w5,w0,w1,w3,w4],[w12,w2,w5,w235,w0,w1,w3,w4],[w57,w2,w5,w0,w1,w3,w4],[w111,w12,w2,w5,w0,w1,w3,w4],[w12,w2,w5,w0,w1,w124,w3,w4],[w169,w12,w2,w5,w0,w1,w3,w4],[w12,w2,w5,w144,w0,w1,w3,w4],[w2,w5,w145,w0,w1,w3,w4],[w236,w12,w2,w5,w0,w1,w3,w4],[w12,w2,w5,w375,w0,w1,w3,w4],[w12,w26,w2,w5,w0,w1,w3,w4],[w12,w26,w2,w0,w1,w3,w4],[w12,w2,w21,w5,w0,w1,w3,w4],[w12,w2,w21,w0,w1,w3,w4],[w12,w2,w5,w0,w1,w33,w3,w4],[w52,w12,w2,w5,w0,w1,w3,w4],[w12,w24,w2,w5,w0,w1,w3,w4],[w12,w24,w2,w0,w1,w3,w4],[w12,w2,w120,w5,w0,w1,w3,w4],[w12,w27,w2,w5,w0,w1,w3,w4],[w12,w2,w5,w0,w95,w1,w3,w4],[w12,w2,w5,w0,w1,w8,w4],[w9,w12,w2,w5,w0,w1,w3,w4],[w9,w12,w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_5 : LevelN true s28_T 7 s28_d_7_5 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 1089 [2007386191840394171,3146690832901397275,2223577391613848363,16090741472698544607,18108377019056446417,3314089535168285517,3314102873532272624,16077529319643921169,3311292375836258834,8155455699096362833,13536619680029266527,13515634500207360987,13545626673901867743,13746654781794685663,18425774169979220205,1151761451705168173,18428642963566428094,18383115485596875744,17301628002613200095,12326830210558145069,13695255486721482507,13524467177293537034,1947563706681258160,840953817827291163,16334744157197829120,10321670567772269312,9380417481857829808,3313964188267258591,16211465719270924194,1007597665221009323,13452742175945318377,12734977682495879857,18069798209155348880,11025001809858815005,18415465038845125343,17943235916044694061,13392504466652783421,3665817653288582653,13455261109816507057,17432788545544762577,11474596602499255559,3687869970199937243,17339104045002957023,12803763434688303917,1153127668640166123,12684583720414457857,3312185327180787208,17812544847919308899,17321108088662476813,3310926444253446957,9154152140780547219,122078840627584770,2878277006367252619,1504074252464732336,11592052172908466187,652453716950650355,16076492580350341855,4176421112337265824,13021262555316630239,18389005610087612740,797187662438993027,351175552569680095,3218433266799431166,17816766827369460192,2543967690749127761,198932566008262685,4818585709960151744,3311320193852895936,16081434202217362468,2656876479678444610,3312574406307654216,16101545095432369236,1007257296112056386,4539870557369458570,5616187948985757168,3310148260131561392,10542346607749325106,16130933923809968608,9947873097167011362,122085660312683231,13839028503673051931,14966851408056807906,5619371791063707834,1230646939371233025,86441563513103583,3310409378842312700,3312453459360669682,3314020265693671587,12983300212643539972,1953227094982597450,7785657164530270943,16072991103966621548,15848770579156827396,5618990592314105617,9869290448037364930,6002717979638000748,3665697769784816351,13061247250151054846,3737947094584143354,4466086279522418109,4962715065005104083,13482558660858859775,76734558361033644,16113064914022255268,9168760161262292546,18071997386456796076,1526140087479089677,18131737450571866335,17349571404289357101,16070623438503171373,18276133959931656018,5971521353480608521,1203918986978131385,5971493646027739871,865167123003063228,5971713792155734751,18064407604097646607,4611891329438320173,1225228344258243232,17428954944504791216,17537825787470666253,888948504106305805,1949014541462670363,18064424852915134687,11465599789519594573,13452738834424127451,16117164651457748465,12806507510767861572,12686000182458068465,11316171447504581041,16130498851170656479,17898113567794511776,16139227579392457229,17348071492411390562,13574657472179713581,4785673936842507,796556629217751472,7057362777347754752,3310340198445703903,16076462742546805222,121825213494180690,16068969776235454235,3310621134723678578,2878275986063821893,17415449453161275136,1153067937099722791,12817397372067446785,12744906067510669313,16076458626534817281,13410398768275649650,17686444110429402273,5424430578748122925,17888164876322194507,382226185260564647,17362834453145398768,4585566074590467661,16111396722756939784,17452256826162803121,18258401083604825645,13889312360276956973,8277348552300093645,8277418696385806539,3314494156749795773,17349178862883245064,4864696024270056205,9430353099291394783,17487722595921440246,12843985048621254701,4842496667918659760,16111678235019838335,3665890699179311793,16080962226961657331,2690]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_6 : List (List Nat) := [[w7,w12,w2,w5,w0,w1,w3],[w10,w12,w2,w5,w0,w1,w3],[w239,w2,w5,w0,w1,w3,w4],[w24,w2,w21,w5,w0,w3,w4],[w2,w21,w5,w0,w1,w376,w4],[w170,w2,w21,w5,w0,w1,w4],[w170,w2,w5,w0,w1,w4],[w101,w2,w21,w5,w0,w1,w3],[w2,w21,w5,w0,w33,w3,w4],[w2,w21,w5,w0,w1,w8,w4],[w2,w21,w5,w0,w8,w4],[w9,w2,w21,w5,w0,w1,w4],[w7,w2,w21,w5,w0,w1,w3],[w10,w2,w21,w5,w0,w1,w3],[w91,w2,w5,w0,w1,w3,w4],[w7,w2,w5,w0,w33,w3],[w80,w2,w5,w0,w1,w3,w4],[w80,w5,w0,w1,w3,w4],[w52,w24,w2,w5,w0,w3,w4],[w52,w2,w5,w0,w8,w4],[w108,w2,w5,w0,w1,w3,w4],[w24,w2,w5,w0,w1,w241,w4],[w24,w2,w5,w107,w0,w1,w4],[w2,w5,w107,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_6 : LevelN true s28_T 7 s28_d_7_6 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 991 [18123294127306961152,5184171761555196429,16071952008604791007,3310686619084649044,18158592798827221461,16085483478568853500,7124487000367809713,2157284892208193289,16072404986168074155,1973813210183158642,3185717159745740571,3841002909958368364,5071861485981999039,16077406698753100964,16072340382819417730,3314195088496522546,931433646556908615,12689766130622062348,5378425717661547192,16068855568223351473,5408246873281201328,10154216414925259487,12745005585901053152,16098976617516282037,3096981921464466,66158762662757472,5412773485955018416,459376784347629131,797418611974799694,844394886371083787,445294171403281119,1228186232514394886,819855246262027328,77652437498921232,6561164117892858190,4697874151813376,13479555267841556752,7052655806594493942,12686647288617283606,1225985011660884736,12682248726732213003,39512075637489840,3310657961386913270,10019773459211350115,632967268552933552,3312609388262745606,18228532328341998681,14289341834478280477,632973900993357023,13315104186431212544,16070686692388244320,94019689195312786,435453956613779467,7926634488115429710,3675049377412418305,76562297657168131,11845768861395652619,17632913127635203233,8299561059428035803,14525198488572945119,4949617481121397707,5618017193698175563,1606395915081436134,1950422901472512870,5619008812437145103,13122164007963270009,13055361439556632802,1614010509883931023,3160986754883968865,10583321882698787601,16116406783864876537,16076888458679679890,11046758366979168402,16241653671354077919,76896784718843379,5619008753391835931,12875873403341446105,18126912676615404386,12781521694448869186,5409216906515584180,10583383300769823563,3048358204628676095,18136530151002956054,6995885126252706349,5410531114421537558,6995885818571022667,3311917361819595025,1794430400126794,12744929985807772433,10096614505673175045,16077394446498797153,15092370879682828720,16103233954934404849,11880246495780693924,1253708676444582357,12682442289237268065,12803745537693167873,17301469857615356929,5622947200834946349,18064183889952944351,49551710709914157,47854263791388864,13033676123102251787,6922842191218486782,4611985360479587082,7124800166580785156,662838085904891910,16144006849367274207,12734267554256674914,16476106979998649840,1225179258617006854,272]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_7 : List (List Nat) := [[w24,w2,w5,w0,w1,w8,w4],[w9,w24,w2,w5,w0,w1,w4],[w7,w24,w2,w5,w0,w1,w3],[w7,w24,w2,w5,w0,w3],[w10,w24,w2,w5,w0,w1,w3],[w243,w2,w5,w0,w1,w3,w4],[w86,w2,w5,w0,w1,w3,w4],[w2,w5,w0,w18,w3,w4],[w2,w137,w5,w0,w3,w4],[w10,w27,w2,w5,w0,w1],[w123,w2,w5,w0,w1,w3],[w7,w2,w5,w0,w1,w8],[w7,w2,w5,w0,w8],[w28,w2,w5,w0,w1,w3,w4],[w2,w5,w47,w0,w1,w3,w4],[w2,w93,w5,w0,w1,w3,w4],[w2,w5,w0,w1,w16,w3],[w10,w9,w2,w5,w0,w1],[w9,w28,w2,w5,w0,w1,w4],[w9,w2,w5,w47,w0,w1,w4],[w9,w2,w93,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_7 : LevelN true s28_T 7 s28_d_7_7 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 1003 [6956935571636753120,6920519919121896159,819662143178715312,17321157127701528672,12687449829049186605,16160044880557509376,2161921336794984625,2165018517736926710,16143998045470593281,1156030090284380977,17365880922008781072,11736339044802546221,16068878254856670718,16071951858656022706,3310146739463131316,792829951308009866,232677410683266271,3310325144007925523,16070162953315856439,13020248805594937908,5422634395937845524,17632913127635203252,4463376893024693499,661459206816971834,12911244291088888907,5619143093722051295,1606396706185994055,16114356355272166246,76591215398269265,13527584794250162612,16592499262780240095,1993435601819690049,76626399770358207,11464804740542607796,4916228001214377459,12889130902068020326,6281947203858804212,3312312722539328735,2181537818381442955,3311751974148239846,2181537818326916971,16581768260826031339,5638812472397030465,17353264306067287542,440860229663483693,5063183978653028358,12735393453941264452,4662927009325207024,12255396426681043534,17502294666834292298,16472810591057365837,8587795710632734193,3313720096785675487,16379017974531809243,7454829278228296927,4949461170502656278,3796728776041908148,17594229711241425587,795079428868731693,17343572398806287072,795731837943056205,725378612240531008,17556054868541616388,795079566307623981,4518481521564241664,12055556419202899774,4369299787670433264,17298520832674230334,2284133234078116653,1482492555069276895,16077341341874369759,5619211262650872130,17636904540298841900,14186079676277148749,4944454814045842929,13815872874285817787,1993435937043561139,14279554753147640580,4630014655801535997,17853077494581773854,1985012110930687021,16083565880717177567,14186132456062656372,16432123037001366200,13237220783798111921,13518730717189706855,589403867016519451,12252822201151765316,1227316641942268736,4904776838445682356,17402717909430846175,14042184253250194509,3595049397079789054,14712692380667235828,12990549863205799135,2180558131971765319,4486503615866483523,16437756715374166707,8948075098584202915,5171503868185599812,9430533419055636388,16077056759487614450,16089973108291531474,5616220594783515972,309360014484654888,4887214167387554820,5201082331212033524,15338990998859928799,6354013676996961030,16088055324121877871,17745385706041067474,16098167412332924205,4962760100551789010,13390573075522145784,1577389756429234352,4920132974350098241,12478894524291369158,5617193262660201968,4657578349022612340,4904833745473036100,17]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_8 : List (List Nat) := [[w9,w2,w5,w0,w1,w16],[w9,w7,w2,w5,w0,w1],[w7,w34,w2,w5,w0,w1,w3],[w2,w5,w0,w1,w35,w3],[w377,w2,w6,w0,w1,w4],[w74,w2,w6,w54,w0,w1,w3,w4],[w74,w2,w6,w0,w1,w3,w4],[w9,w46,w2,w6,w0,w1,w4],[w60,w46,w6,w0,w1,w3,w4],[w74,w2,w6,w54,w1,w3,w4],[w9,w46,w6,w0,w1,w4],[w9,w2,w88,w0,w1,w4],[w28,w2,w6,w0,w1,w8,w4],[w60,w46,w2,w6,w0,w1,w8,w4],[w74,w2,w6,w54,w0,w1,w8,w4],[w74,w2,w6,w0,w1,w8,w4],[w60,w46,w6,w0,w1,w8,w4],[w74,w2,w6,w54,w1,w8,w4],[w7,w2,w6,w0,w75,w8],[w34,w2,w6,w0,w1,w8,w4],[w7,w34,w2,w6,w0,w8,w4],[w65,w2,w6,w73,w0,w1,w3,w4],[w65,w2,w6,w0,w1,w3,w4],[w87,w2,w6,w73,w0,w1,w3,w4],[w87,w2,w6,w0,w1,w3,w4],[w10,w28,w2,w6,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_8 : LevelN true s28_T 7 s28_d_7_8 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 885 [5247502000017240804,16083554061002268510,5618384432607918658,18361984771795357645,18033784198188690765,1623633413932039501,11759201980896240737,795797997628895505,12755324515949551153,3310343835564052656,1153430578675626152,757975875839086064,13597456949621752081,14631614716175192240,11114317223286554128,13870239463586706623,18429067294713516727,16090824699784706093,877622561670557874,9430271735422443281,3327580002842463741,11647963668975706847,16347800900502609694,7931659209032617457,1885779791586322970,4747707091024495072,4858893491701407774,11205563058299725086,8897876092185199554,2475722620465260731,2029764003316128603,2432543864808075746,16146820080646102046,5900459101828384786,144711818681546609,12836167333125873486,11173449400921213609,6673045142269733000,13380928015805436571,9019652283552875974,14105809172475874923,2454780823055528179,17564640811808833928,2027114757534191472,919035460345585422,11809432736099330560,1179465854813921054,11776528074215911441,5641389961707135006,12701010706781063304,11791519069602262528,2181842162313900062,5802893963312583138,1459166360338051941,2027007991899882596,214780765251297058,1006483191837458984,1100128394040701691,9810285126825804423,8138598392352944578,2027114758071062306,14602290813301038114,12835823058294820341,17473165928367043382,12818870402350739021,16077405906458767846,1111102876704748770,17906911430149470887,17448883254172261505,16267537381121129229,16268658676822973985,2185899820607233538,16518698765496746979,5900283134753459761,23420802431988529,2307532958686326274,17370666341552361505,13767505233398824493,7148641087082328616,6994483920724377361,14022845000146010847,4286221470095547171,13212254492879599419,3310676370634486457,13466571816926150508,13381236528055607922,3870662853224019899,7052465249367848371,339571231510236669,17430919896585947904,2157983677137870838,8948078794148732902,68]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_9 : List (List Nat) := [[w28,w2,w6,w0,w1,w16,w4],[w9,w68,w28,w2,w6,w0,w1,w4],[w9,w65,w2,w6,w73,w0,w1,w4],[w9,w65,w2,w6,w0,w1,w4],[w9,w110,w28,w2,w6,w0,w1,w4],[w9,w87,w2,w6,w73,w0,w1,w4],[w9,w87,w2,w6,w0,w1,w4],[w9,w34,w2,w6,w0,w1,w4],[w34,w2,w6,w62,w0,w1,w3,w4],[w7,w109,w2,w6,w0,w1,w3,w4],[w109,w2,w6,w62,w0,w1,w3,w4],[w109,w2,w6,w0,w1,w3,w4],[w378,w2,w6,w0,w1,w3,w4],[w379,w2,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_9 : LevelN true s28_T 7 s28_d_7_9 := levelStep_fast (nl := 512) (nx := s28_x_6) (decHints s28_P 274 [3688504987261054839,2253803110531019616,3311912031156044055,2842300663518413885,521840167912519666,2821319477709894256,13703885764767496178,8072623116951432351,17171648371545297445,9875826082604511714,4387314346670028387,8006821683336276175,16088032207513509632,17765844230924890816,8519699946964836120,2324983380913951089,563307330352414,11169985060994680326,6573883807386661343,13322456926206106034,13238808959431324179,8480882495720205239,1032997910336964488,4290725069723165218,6585872914507192379,13236379876917360219,4289743775487204119,11196708120348361911,6211236179767519]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7 : List (List Nat) := (((s28_d_7_0 ++ s28_d_7_1) ++ (s28_d_7_2 ++ (s28_d_7_3 ++ s28_d_7_4))) ++ ((s28_d_7_5 ++ s28_d_7_6) ++ (s28_d_7_7 ++ (s28_d_7_8 ++ s28_d_7_9))))
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := (LevelN_append (LevelN_append (LevelN_append s28_l_7_0 s28_l_7_1) (LevelN_append s28_l_7_2 (LevelN_append s28_l_7_3 s28_l_7_4))) (LevelN_append (LevelN_append s28_l_7_5 s28_l_7_6) (LevelN_append s28_l_7_7 (LevelN_append s28_l_7_8 s28_l_7_9))))
def s28_x_7 := toC16 s28_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_7 : 324 = s28_d_7.length := by decide +kernel
def s28_d_8_0 : List (List Nat) := [[w94,w2,w6,w0,w1,w3,w4],[w2,w6,w0,w1,w380,w3,w4],[w381,w2,w6,w0,w1,w3,w4],[w76,w2,w6,w0,w1,w3,w4],[w98,w11,w2,w6,w0,w1,w3,w4],[w382,w11,w2,w6,w0,w1,w3,w4],[w41,w11,w2,w6,w0,w1,w3,w4],[w41,w2,w6,w0,w1,w3,w4],[w383,w2,w6,w0,w1,w3,w4],[w11,w15,w6,w0,w1,w3,w4],[w11,w23,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_0 : LevelN true s28_T 8 s28_d_8_0 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 854 [384975835114655829,6365984682505557357,15371547675180554101,10416984398072742142,719741449740299920,10257274883073500425,10893998540382665503,13347426543974912638,10932982807758715797,10393910116875860889,6598821681999461182,10520974016524134377,10572529526017398935,2484746440549735961,1329268336807743488,10417395386920149682,1803976326179793186,2347096692225349913,2450556477797640489,13059123582877229344,13059129777732670805,6378600235005205333,4562908570199749976,10512983270401334941,6815514024341942062,13344142600514435045,13338285055124551833,13382886243507953561,10563637444809587132,3357039585549557394,11475059261078869919,8762756902358170770,17985985048536021403,11025410554938891233,11068345510616877979,3718734797747229330,13373891622394786537,11076241209876583062,11209936355930512171,11199215331826208249,16833217052765841820,11068601698465257905,11599498205449067705,14950710212250153247,17666728821945847036,11206846600483287472,13374444676561966328,11299410718941092761,13387966651667553487,4365053725866797356,12836652084234251049,10644604708509895468,10644707950372428123,6456237004040812891,2299592944778840441,138690068872076465,1953319485773129145,10460052286838203321,793110387609903762,1025451116906001040,11830377887115117088,12803763434719129785,800499374863987120,17479193671818545947,153159779855444292,11745123880958636530,6598540594089671067,11210183012305187257,11037085923364542905,13550752599489175451,13356370058502979807,13619412085353872597,4261863172911772201,2431056612015601934,1998487666533916443,14635514734314199915,14815959699408825842,3416873918787271865,3371837891280195371]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_1 : List (List Nat) := [[w11,w2,w5,w0,w1,w3,w4],[w11,w2,w6,w0,w1,w3,w8,w4],[w11,w2,w6,w0,w1,w8,w4],[w9,w11,w2,w6,w0,w1,w3,w4],[w9,w11,w2,w6,w0,w1,w4],[w7,w11,w2,w6,w0,w1,w3,w4],[w11,w2,w6,w0,w1,w79,w3,w4],[w10,w11,w2,w6,w0,w1,w3,w4],[w44,w15,w6,w0,w1,w3,w4],[w69,w2,w6,w0,w1,w3,w4],[w15,w2,w6,w0,w1,w3,w63,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_1 : LevelN true s28_T 8 s28_d_8_1 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 1038 [10352079825544351403,18269711825756591600,13444639034883607401,10573522536216873382,13024890341412523211,13957142031257743793,1967030817378791924,14635514734314199884,13681331738579754973,7740512350180981240,12372564644448025183,14676067540948331485,5722821458381220811,13110801771651528375,10209799431990987,8586256210870817317,13342345078755686066,2459014608319161142,12842898036890476576,481986710911854259,13164504060283284316,7124530981373392561,2314892770291688887,16622793588817801116,1063094832651353266,17460488900081492996,3616989675065082516,13979208431690444834,184403493174379052,13897864367261557250,13901501474262753806,1008455430700071413,66443420742668268,3310957948153495586,16569308315561222709,3010541559963131499,14091527667496135247,3008657104334598585,14685002534487024351,5919137440988278623,3679290436457342834,2315448483756256547,11457949771001648368,2316067226611876573,3430706049781346204,2314886145116350254,8277385367184328591,1367340632718192419,16150541857545122274,2531905138830991953,945758120784748290,2343545400371183650,16081793656067846688,940672127620935888,135764594596520448,2337255135451943426,17452325901440266031,1004779569151951645,16079947296893772317,44028206292711538,2256866500735459106,16335342150437904939,3044187202736038432,2093596356063130144,3223657453394398706,6875627511432359408,4817401616582509102,13627629835086648020,8775115661508843385,15902969757801409415,13465621794349247186,15905793432983548857,14684861156810331122,6574229871793160927,11242867909117344063,11249652793512533099,11198682650268567992,4349381144716458811,13596485236043832155,15403513333023553996,8615660067711284179,6686485538858895032,12746271266822757949,14683420017850436796,13599939501861560267,8867089651070722806,64090395881091504,1025464268565601793,123034602483419109,2184275513437171739,13330748711476549090,16769446941064087,9254997649243477429,12106379002146944,10400229175319929577,10416914539769532560,10561592677169214704,17316346066140238482,384764607999536922,17390794981285104293,5765429078724572973,13623190127515734101,12803763625058646787,4274956070869459470,16954903933469674325,308811]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_2 : List (List Nat) := [[w15,w2,w6,w0,w1,w63,w4],[w2,w6,w0,w1,w63,w4],[w39,w2,w6,w19,w0,w1,w3,w4],[w39,w2,w6,w19,w0,w1,w4],[w39,w2,w6,w0,w1,w4],[w172,w2,w6,w0,w1,w3,w4],[w22,w2,w6,w19,w0,w1,w3,w4],[w22,w2,w6,w0,w1,w3,w4],[w15,w58,w6,w0,w1,w3,w4],[w15,w2,w5,w0,w1,w3,w4],[w15,w2,w6,w81,w0,w1,w3,w4],[w70,w2,w6,w19,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_2 : LevelN true s28_T 8 s28_d_8_2 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 894 [5932736433123315797,3843117988377940565,5899753857997468981,16149444135708798544,10256352346256712690,152740576360313647,9649558359884432642,16365664478360648222,43067768424574593,6567850389114235819,6203168994608132699,5792157162419389696,6205490447519274322,1238018078477210918,16290229359143159318,5788622920202927697,4995932355127280976,16200837772571854085,2736769470677984593,16664477450240926437,5766017106038810507,7214193637331386847,5859854444184883684,6126438484742047057,9823883391166797237,16150718038318470533,559255724708863569,10384852025587393822,13092574715266641929,13127806200109708581,2163135562457500437,5766650276185395205,6894840954166648402,16510801331789059669,4252436004284097267,554109852008905327,6567851441698471803,5959998872706283055,384343698569918043,5766021697391358494,49546195251555078,9189578456886674690,9795478680405772281,2751526692813427237,6525546092725166838,9261882367241770341,1025448661996384273,12781321370764193552,1164512492333896113,1955040392931643438,1972887874564719024,2748921048209559985,6945923921335091472,13763371957510442758,863856130432511473,1016607548842356907,9430372708576652096,12877979895543816006,3312339813909932802,13956760026520177912,1953238542429450740,7043262264135235078,795915773954890620,13180887533691310815,858792661074247905,10331476305064102780,4574555467938167821,13452853343561434724,5931701263194869946,9836558205635471218,2572183282023343986,800245597602390587,1592467917890434587,6211287903277606,3039349530697968555,17459064165012670472,13021678494432967213,1945723333084461838,614749703385297328,590440406659191,4975435]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_3 : List (List Nat) := [[w15,w2,w6,w32,w0,w1,w3,w4],[w15,w2,w6,w0,w1,w3,w8,w4],[w15,w2,w6,w0,w1,w8,w4],[w9,w15,w2,w6,w0,w1,w3,w4],[w9,w15,w2,w6,w0,w1,w4],[w15,w2,w6,w0,w75,w3,w4],[w7,w15,w2,w6,w0,w1,w3,w4],[w7,w15,w2,w6,w0,w3,w4],[w15,w2,w6,w0,w1,w79,w3,w4],[w10,w15,w2,w6,w0,w1,w3,w4],[w89,w2,w6,w0,w1,w3,w4],[w147,w2,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_3 : LevelN true s28_T 8 s28_d_8_3 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 971 [3310799182754394658,3311203809927290698,2536409056297726631,4262589645085748726,2779329147203363762,2676839656175901451,2492225181250269522,6148066946011125698,5823531955477054839,1432163396102399539,1432236697873267983,16307641659703801791,4544665435644673811,7017929055388389717,2690062147497821521,6128724190060422485,16150717543734392117,2187026453851164753,5899934258308051024,17678284977968665118,14722572944470631763,1953155117788410113,5788838651908757792,6378635655577227332,384213507280172424,6048709362416279569,14243747949307827541,7013581615622127884,6147506212546041185,10583269266336929106,6774228599659703809,2171268412608545253,5939773287606121189,6148457113983300533,16164874071704941875,6934169396140171298,16509641817551952352,16091676374622101025,2313472521392555984,361701208208249497,3121299326369080613,22541178159244843,17389895855029745157,6130900708409562598,12688840133618564975,2157823524092001027,5787214651763843542,3407919191475694367,5960048475983008563,4540194806590110763,49645681866637594,17855225370010255618,8945470574948016195,17385039242128462434,1935829719425040161,16967154586395522933,16104699312205142152,1230536802191610138,11437191839964926443,1491220758654967473,5441676999263617302,5433112524965497685,13047304811862235931,15505694798750028980,9563195062988176347,4441382847812957832,17747301528873275723,12775411303393741782,50238437431584276,10786748937881074581,2460979874301720923,10533517875411595819,2491213149708550809,13333910246155020585,660058870059186928,2315415497343144594,8940009287561376258,12851903213947301905,1736163074331827989,432628336318107143,1180225681926258950,1163659477451415568,197837984001]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_4 : List (List Nat) := [[w2,w6,w0,w1,w384,w3,w4],[w44,w2,w5,w0,w1,w3,w4],[w44,w2,w6,w32,w0,w1,w3,w4],[w44,w2,w6,w0,w1,w8,w4],[w44,w9,w2,w6,w0,w1,w4],[w44,w2,w6,w0,w75,w3,w4],[w44,w7,w2,w6,w0,w3,w4],[w61,w2,w6,w0,w1,w3,w4],[w2,w6,w0,w1,w385,w3,w4],[w386,w2,w6,w0,w1,w3,w4],[w92,w2,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_4 : LevelN true s28_T 8 s28_d_8_4 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 881 [12691111018557062370,2164932763175750439,13322310849934807778,9402076053141347106,17727488969205248642,3310252546751226249,4264329039867568507,12709510686338780699,5484060651382909714,1951780591437040667,13002418907891768139,13020189167397501112,1492011994688920340,1225284788921893350,2471151372845783286,99644346720762550,13124393770478318082,2995494339552092850,7357647099455459551,2997449793293395238,289356298965885590,578720515020030464,360381969894408448,3314936427222794501,423921458323201542,9223495379999261968,144119603302585712,94015953661985280,6151356206930846238,16168010646242526464,6129487075762045009,3098479856896323077,16157596302546174640,5766047909808504921,12775323588597143010,265759741617352724,5417249947330152385,12123971139080961,2382405376395161857,6922050357512121874,10331556681340686432,16223696631379267841,11188202922192435057,2167683231174441880,11194668529573279570,9736204833671049695,17985523105556968159,16471521685117506153,13772540541888896629,10851035305383793296,16650391076723613559,14699784513681563122,582002847123509249,11403220253996970299,13005063423729802737,16073384461607378551,12831137022506635970,8160085341716830997,8678845187021168686,16650136656650779422,4918022830938215602,6175942898937738363,13092500160214933112,16149417137279817045,2195474160898481745,2171270835251307620,17734736826388141943,12989619630505359133,9465218086966950727,3130766294415171926,1252541458099434935,3765545155476790902,3595949575371784671,16653809457233519549,3]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_5 : List (List Nat) := [[w58,w2,w5,w0,w1,w3,w4],[w58,w2,w6,w32,w0,w1,w3,w4],[w58,w2,w6,w0,w1,w8,w4],[w10,w58,w2,w6,w0,w1,w4],[w171,w2,w6,w0,w1,w3,w4],[w2,w6,w0,w1,w387,w3,w4],[w2,w6,w0,w388,w1,w3,w4],[w70,w9,w2,w6,w0,w1,w4],[w41,w23,w2,w6,w0,w1,w3,w4],[w37,w2,w6,w32,w0,w1,w3,w4],[w37,w2,w6,w0,w1,w3,w4],[w172,w23,w2,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_5 : LevelN true s28_T 8 s28_d_8_5 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 898 [16088055794926635588,12889102798385596098,2179990392593073230,14178139992466139947,7040465099575050676,1964767568960623030,1006487305230332699,6995933200334774245,16365595136364753380,17532022066101105729,7451034037033251686,4352561622799794911,2765839484232381151,4295092207384441657,4581061761192087775,8075237681780748726,8680463309522311048,16102464850067158135,8612981968234577842,72092923972777783,3726794147949478144,2450490585304785950,9476668143068987008,1794749888429786910,8125302343285504136,15124339579646014647,4027377185681990115,9837518967184180847,4294071926242392746,2399033994788860857,3689495222971546501,11059144269967307563,6633231782218201593,16877836114031686632,8011483599608555809,144711818763836983,12714008124563914960,12297000623226760835,17366478429060458619,3596224500111432749,9491485206613911582,3687096465176860731,4275413444286605368,16869976127187432709,4187927547598251956,2185852709806494186,6595646896037161042,12910469070075574363,8678973173360657202,9811241633332103198,9824752226064412152,10264749441738639416,16370023903659241080,10800478668334526017,17415905437596366265,7148908471333403917,11222141212006398361,8008599563933555929,11512009456130664881,18211635071966566841,14608198089342095158,1294136948613691806,6585166618629462875,14537279645647842091,1007347123883712755,10177029032011316397,17359364373999177951,16078926953756619281,1295235469059145873,11599505102840134029,17072156179044277195,2499813608909253531,9351613928178800885,13381242720881408155,17049168998133600755,13342231790665932697,1007007072484170649,11441936495034886573,2275041898627960205,14020021823141388177,2923363344426621681,1947243983422411405,17727068762246021147,16297971402806451501,16999792612857547185,8522825736198]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_6 : List (List Nat) := [[w23,w2,w6,w0,w1,w125,w3,w4],[w2,w6,w0,w1,w125,w3,w4],[w147,w23,w2,w6,w0,w1,w3,w4],[w249,w2,w6,w32,w0,w1,w3,w4],[w249,w2,w6,w0,w1,w3,w4],[w389,w23,w2,w6,w0,w1,w3,w4],[w146,w2,w6,w32,w0,w1,w3,w4],[w23,w2,w6,w0,w95,w1,w3,w4],[w23,w2,w6,w0,w1,w8,w4],[w9,w23,w2,w6,w0,w1,w3,w4],[w9,w23,w2,w6,w0,w1,w4],[w13,w2,w5,w0,w1,w3,w4],[w12,w2,w5,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_6 : LevelN true s28_T 8 s28_d_8_6 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 987 [8056110633094012774,1624375164889068065,2157225644404310017,3115131300312309712,13380032662291767355,7570038559880911713,266471812893986409,72195092852638238,72403951764046513,2157524585786967558,1159590570928615641,16347802910609966608,7089248647825677090,1225366199770026258,12694261627508326769,7478709110970596098,16347953869312957211,43740771680216675,1252207345165783263,5828172006158491,2995490101532442523,6582902654370495154,13106283478460260907,50137868298007221,2689253760157216779,16316188190214844988,6031821752562213475,13043967512383128891,6156954139876481874,13054622182743049608,2187025514993048402,5917256986903048928,3683503388618544610,17984564299530908472,3692166875176791597,11234244636528559259,13219786973761557215,7364293257509837625,9454814474259120025,6572482909269875499,13805237065200905003,4610856975915683324,8603583250260442950,1004834210467148259,8078930258010792957,393788650326527671,4252435996617508688,10560997317269259059,3467264506211414067,18050216477964533555,7867210077603852199,3689856987518653151,805900105087662136,2353113892556688386,2350369553378868992,16097949253461664514,16112585785439286433,17415902011848353441,3688504986724570625,140518281264369195,6616596140503605060,537766981822539025,3892010591863002355,16102178670738027267,2157399553519516065,2477013881538479818,16096811980520813279,4629799328409665185,17429534149262833055,99471772530736429,2161956659242618373,15195180713398973187,3701116806791116245,1016489737957290754,15972872726789230523,16100137727237794747,2160478481978095602,13775942756233623131,13028682801919214779,5484006692238967777,13957997481368335951,1996204818501517748,18139032214988069708,16077001571637915437,13813067733035367857,10308206335954236107,14087787041554037452,12406480443136459466,16081276876571656671,17493019850738365377,6637729366797990669,2158001317205716012,16072814579779849324,16117217222645381057,2016136950217308353,13970004149059437023,14559099389472751101,3106211724983918496,16262638220897692492,13960513177074844865,1967030817378731508,13957994170393828172,2161091963303697908,15122873272570601245,9015633410321620468,15122819322048541391,13381003575567638970,14825515563070728957,14758822699675286960,931399400316280304,13893554135144386255,4187795287280]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_7 : List (List Nat) := [[w2,w21,w5,w0,w1,w3,w4],[w2,w5,w0,w1,w33,w3,w4],[w52,w2,w5,w0,w1,w3,w4],[w24,w2,w5,w0,w1,w3,w4],[w2,w120,w5,w0,w1,w3,w4],[w27,w2,w5,w0,w1,w3,w4],[w2,w5,w0,w95,w1,w3,w4],[w2,w5,w0,w1,w8,w4],[w9,w2,w5,w0,w1,w3,w4],[w9,w2,w5,w0,w1,w4],[w7,w2,w5,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_7 : LevelN true s28_T 8 s28_d_8_7 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 991 [1946084861923080432,5556865597960212411,16072978058843982000,12939649897963326384,14917368781615073968,11808965899429219828,17717687895992527363,13582794864338123533,17803818990447902203,14917723507565953341,795762772137653860,6970359320310123360,7548152791199342603,14943149232252183007,18222091199635650151,17730492641244601117,1253706348415553465,1276314313499467622,1004588448702614347,2159072766651850568,5410562639760070270,1239579951928303947,2189113679821562283,1252306799019759201,13132955702357007862,8897724366837690647,1974372462658630833,6985609799629123916,12816588570773818870,7355561125133284970,5624422428703826241,17586481147233447867,12781521694313471810,13504058857343030452,7057667720621986783,13020294745326662833,7002848889612133908,5410147724972594785,10155646853784006731,12324857628447409766,5624420679671865099,16098683824956762944,7347195111859504625,16203720621743418155,1130931182359787442,16144006842001379807,278948326354628706,18092049366602759666,2242219108738318653,795762772137653862,819855651519531872,7345528351085940576,9180018232694695414,1964774774578476642,16079836369218975732,1004989773476772305,16365595136390913886,4464381467971331137,13448562556577006596,1615969692938014203,3595105151247140449,13178679176905049118,12341070536027413313,3888328593941416628,4934571145423708644,2159396531188542251,11958077001479462668,5048926193052414879,17627334408538284830,5071359317431503373,2175771200630702894,16083730939020329796,12735368238374711298,1967708116409649928,815219641660883424,5671416509383302923,12344002277319643396,5351435456850473136,4806514166502924100,1360982378784415540,14780239066332787684,2268140708780373279,4484075827556173557,17843507438955135967,17428761701113594429,3313147614759984370,5636997342925121225,4237660762296695327,16087337373146981290,16088059647512298498,4890709860175595010,4912093153884152904,2161098633652481523,1647282813740768477,4463598587773994081,1252321613462187888,4927243855272821830,4846792673757246516,3595100871409722179,3311430153080163279,4464284341512303776,13847995208991716308,5754735136940016095,15980580792414961103,5977736308246041397,17428761980959859679,6724708144093545544,2090478794911931699,12789035408510808572,3108959223937072375,18430350214045511950,18173150170323942685,3683875840426504543,2584841830970441201,11465586231362026739,10583434032873411199,1239355486632800543,3310484019000389107,208]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_8 : List (List Nat) := [[w10,w2,w5,w0,w1,w3],[w390,w2,w6,w0,w1,w3,w4],[w123,w2,w6,w0,w1,w3,w4],[w2,w6,w0,w95,w1,w8,w4],[w46,w2,w6,w0,w1,w3,w4],[w46,w6,w0,w1,w3,w4],[w2,w88,w0,w1,w3,w4],[w9,w2,w6,w0,w1,w8,w4],[w9,w2,w6,w0,w8,w4],[w46,w2,w6,w0,w1,w8,w4],[w46,w6,w0,w1,w8,w4],[w391,w2,w6,w1,w8,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_8 : LevelN true s28_T 8 s28_d_8_8 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 753 [206952984046187498,17782113342478592687,15489792023080168508,16089859977898642251,16275800412325136899,3311459249589367996,16090170374047850240,8921431482001172930,12691219046204720247,9600271087350864645,3099796469682780023,5766104920939823792,16952084864417414773,536458451073651172,12703329768034031479,5166890205668129539,9467892094277563572,3130766414905553587,16667827727081816807,3311065048665038385,8206436434435040272,2180840761505015607,16725902206535430624,5148868330352025139,2821354663432153150,8612978033189578103,8590465894335983096,12086108522843487799,6043649442428090810,4253393746405965301,12910469053881942968,9019795830950765362,16774783816073940160,4187931945151023109,3351209317878596074,2207300620647600863,1122871816786023135,6818981776909451549,15066690157566730728,3896422018469535367,5043291742894831678,5039835568284360927,12262884262601961960,9083181103000264355,16388931040277574120,9308368095443099265,17831764642850359159,2442137883112883517,8133308516879257632,3352387723809972104,3312477370478431616,16091893856773269617,16107371317034035362,2270428333795673939,5109202078660075065,16069672382820221927,4505975532647479408,16725880025036767715,18060741458480602675,18326236629335773485,4037565512489694525,563737214738360926,4507188502327783628,11791523880032783488,3312430734215618590,16077465738507335729,2274060792252324882,4505827367730318529,16752565748940007994,4052738704714243635,9365268556127543784,2176338261065735736,9880758950473663466,1999843]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_9 : List (List Nat) := [[w2,w88,w0,w1,w8,w4],[w2,w6,w0,w75,w1,w8,w4],[w2,w6,w0,w75,w8,w4],[w7,w2,w6,w0,w1,w8,w4],[w7,w2,w6,w0,w8,w4],[w392,w2,w6,w0,w1,w3,w4],[w250,w9,w2,w6,w0,w1,w4],[w28,w2,w6,w0,w1,w3,w4],[w2,w6,w0,w1,w16,w3,w4],[w10,w9,w2,w6,w0,w1,w4],[w9,w28,w2,w6,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_9 : LevelN true s28_T 8 s28_d_8_9 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 740 [6880952623902093802,11665236198071311348,1991399307938932862,3312430734223740401,384316705494415473,2163948100270613765,6126308731895760213,5931854590303885795,5635466941863149109,5773651968752189237,12744993569043789056,5919311238320222217,77374110500772067,16231043502848209182,9471601313443814945,17654675817173824387,51759827521638630,17515874530354009346,2390746057255624749,17533412261209628497,1162736933476557655,1864735573442371535,14930979976088151007,16203751341171536159,11389025101482772985,287732088001482289,147114357223499912,6030384803642454107,12910469053925571463,9606183854391862066,2207786261733827390,16357892012947034117,614742646074056323,2920664108519393416,8325048533605886088,3595312870996211902,8494666659220874270,5736253846661121143,7196565553676442410,12715759274828053254,13144351420702997363,16466917220268583778,72339124883001121,8494921435836778359,8080022761297015838,1359936618246561566,5921656159282952056,2282777416167715300,7366594460918354279,16395950324841345974,4908492260007185985,16097573034519440883,8295196989924797154,3114294886234205683,8580169960019687299,8659986120407722807,5226507118269958280,6379375846318680200,10826080552645162471,3395229421017725047,13190475826882612734,13615364919922463051,8104049634878730980,16081923341844115575,12642217638105675298,5824911322266934816,14564071797668479249,16431169932586071606,72339124883263265,2182278653088391181,1157467081665348128]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_10 : List (List Nat) := [[w9,w2,w6,w0,w1,w16,w4],[w9,w2,w6,w0,w75,w1,w4],[w9,w7,w2,w6,w0,w1,w4],[w393,w2,w6,w0,w1,w3,w4],[w2,w6,w0,w75,w1,w251,w4],[w2,w6,w0,w1,w251,w4],[w252,w2,w6,w0,w75,w1,w4],[w252,w2,w6,w0,w1,w4],[w7,w2,w6,w0,w75,w1,w3],[w7,w34,w2,w6,w0,w1,w3,w4],[w34,w2,w6,w0,w1,w3,w4],[w394,w2,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_10 : LevelN true s28_T 8 s28_d_8_10 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 865 [11979002057520444135,16462753919751631735,7430849285188424433,6946345494954075665,17726447711596487135,17500818901844672557,7148042599832904288,8147877489099740518,446724853247369335,3676348952984507742,6926065980931396320,2676234551291084851,6139309203035206195,1153220578269925745,16149366286422577697,2167361723502354193,384269630700458466,5836865356853019166,6995497940324909878,18027334332825010911,6004199168971002146,12691144278340010069,6030384783861766917,265730453393141803,445299254401425467,23046188388320606,16574659502507646501,3820148718667390465,2187148917950505054,16380223317989480931,16380686231997215577,3596212284894092961,2473015206281079326,16725866738987769477,16514198676145593857,16502602273776874257,5788345235515049219,2676639012891926100,3554803771578328037,2181404186893431605,7944406218549035522,3828963297715151965,3133113544118493203,3481386234881978638,5778965929449041411,3833986236212728414,12683635414791435605,17447244028160512275,17365898923622916653,3133475937717264902,7111945855607943857,7197170723116408593,1275326912367818262,1231172652209725201,1006467084280979355,2716500679684317131,1418729806227562331,9563476758414668075,35039491629535345,11812977295230107905,14533402626747334912,3315226229501330951,2452140042764419329,3310429823106855440,5409105783379923185,12284596828749989041,6226013138167641702,13270845554718716235,16893911720436906882,7256625439571171761,11790960792606817926,16725860940292339230,511828834]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_11 : List (List Nat) := [[w2,w6,w0,w1,w35,w3,w4],[w2,w6,w0,w395,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_11 : LevelN true s28_T 8 s28_d_8_11 := levelStep_fast (nl := 324) (nx := s28_x_7) (decHints s28_P 154 [14847801108223029738,4256802006927962335,10277745544797597969,3311177199150344827,6563842384303680240,10268738345542988049,8179302370370928177,9448137720093947703,4274008084656816618,12284498865790288357,6133519658304579514,16365660917990577589,6353315403447869057,6118266723154228087,1999843]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8 : List (List Nat) := (((s28_d_8_0 ++ (s28_d_8_1 ++ s28_d_8_2)) ++ (s28_d_8_3 ++ (s28_d_8_4 ++ s28_d_8_5))) ++ ((s28_d_8_6 ++ (s28_d_8_7 ++ s28_d_8_8)) ++ (s28_d_8_9 ++ (s28_d_8_10 ++ s28_d_8_11))))
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := (LevelN_append (LevelN_append (LevelN_append s28_l_8_0 (LevelN_append s28_l_8_1 s28_l_8_2)) (LevelN_append s28_l_8_3 (LevelN_append s28_l_8_4 s28_l_8_5))) (LevelN_append (LevelN_append s28_l_8_6 (LevelN_append s28_l_8_7 s28_l_8_8)) (LevelN_append s28_l_8_9 (LevelN_append s28_l_8_10 s28_l_8_11))))
def s28_x_8 := toC16 s28_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_8 : 130 = s28_d_8.length := by decide +kernel
def s28_d_9_0 : List (List Nat) := [[w11,w2,w6,w0,w1,w3,w4],[w15,w2,w6,w0,w1,w3,w4],[w44,w2,w6,w0,w1,w3,w4],[w58,w2,w6,w0,w1,w3,w4],[w70,w2,w6,w0,w1,w3,w4],[w23,w2,w6,w0,w1,w3,w4],[w2,w5,w0,w1,w3,w4],[w2,w6,w0,w95,w1,w3,w4],[w2,w6,w0,w1,w3,w8,w4],[w2,w6,w0,w1,w8,w4],[w250,w2,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_0 : LevelN true s28_T 9 s28_d_9_0 := levelStep_fast (nl := 130) (nx := s28_x_8) (decHints s28_P 949 [1980206654666005307,17120101992064481659,2447873188233314546,3155663913445685144,13093903343342572537,16410307175513256163,8498769815278056881,17824996043536162587,16094587374362631058,2187560975528737649,12889857452123612146,12776654743581364012,1980206740498227443,2717178172537434235,5702954954947723743,8032080973629693827,9358246184969973587,17718207871784303614,12733333924479908640,17417846497196972833,13303382279765040009,2913588506542836209,17701956953095020559,17748501190969745160,1097702895845117881,12805899498825909170,12851874822935863047,1731371152088096517,16069601218775684872,16117885129172693153,12761795824965500640,13122351314805660433,17459084673457982961,1053579280166052533,13020270587225839695,8594974167969250163,17831855518719374775,8578859873301133204,7943129413475594935,4734477533375085951,13717755450844361755,8619627080104287041,8327005601686769438,13203417156174427767,6595673969804413059,9836054586983417272,13270850814134563295,11653748187518448514,1962013109352774171,9757599124699455930,2175572289728406392,18104254083921115191,12969029349918055347,16094683487516356719,11742064963837883569,12817091687230993551,12817107665153887482,12879700910764079997,12966350681898480563,12804608625213128475,2160846836596274146,1094989466034844618,13997009708971540285,17639989276027138804,5490985210307628210,2161127293473201707,2158422551661727548,8895768094388117332,11519392137999073038,12030124995272102704,3141527795763480819,13220037439290773294,17430988866163097459,8392378152864723746,8206850396202853499,2474084837275163511,8680445558959054453,10336525492084678519,11666314478860595067,13906209788320283204,17927829458857217041,4289823471836861725,5378611091035009976,9462590078203324583,11863671620633135227,16778756310596392623,15122951011155058545,8206503575883897732,8576532833605548911,9836838517165538871,14747815401890524035,18215547343556366143,16126414156928634053,2282269257445210833,12411854579853705128,12032562415381567738,18428591092439185978,17879159254077853569,17491842359475953606,15488780989012926369,17887035145160507023,13297063148322850891,4578057967415876485,3045739029840234636,5340767267326021664,11833903493337623114,9759831974294463908,2384238946402168]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_1 : List (List Nat) := [[w9,w2,w6,w0,w1,w3,w4],[w9,w2,w6,w0,w1,w4],[w2,w6,w0,w75,w1,w3,w4],[w7,w2,w6,w0,w1,w3,w4],[w2,w6,w0,w1,w79,w3,w4],[w10,w2,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_1 : LevelN true s28_T 9 s28_d_9_1 := levelStep_fast (nl := 130) (nx := s28_x_8) (decHints s28_P 532 [8576575488065255287,6590375352654854071,8266123188370885879,10516143788865446367,17802016228493004557,8601383614132746002,2157756973355321159,16102936540633567609,8727750730002690737,3924253139681853303,970454764520699667,2159355037586263031,17824539510326869854,17356344794381164371,5696466324341853585,17627639392872288476,2255880796929914017,2159792170074775370,17715224814860967754,16210977157476900753,11236545985218879521,3703512435113546677,5624420898606015152,5766150502397970352,2716348927777112886,11664079888022460111,2158197625032226389,2159383621610698886,17516173862452014006,8015892035635917635,12770981450917995199,2053393360820248051,18415745664779006331,12750217322651802466,17794486392344482018,11815773769159180075,6850460975756473903,2053393125458682877,3154756906879163519,17373110048873691535,1288787276355037725,3168547543109064435,18076058152094318447,4285028608869641619,16437623463381022519,3107052421994215285,13220197894945103678,8206322895985275765,6785648599879611255,17887035173618639543,13297063148322850874,14553531863075937157,11724873325302642824,13632182480056678980,16336676322672891060,11724990189442213025,5465432551813975851,3132404079942679883,13199535369303394078,738]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9 : List (List Nat) := (s28_d_9_0 ++ s28_d_9_1)
theorem s28_l_9 : LevelN true s28_T 9 s28_d_9 := (LevelN_append s28_l_9_0 s28_l_9_1)
def s28_x_9 := toC16 s28_d_9
theorem s28_n_9 : 17 = s28_d_9.length := rfl
def s28_d_10 : List (List Nat) := [[w2,w6,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_10 : LevelN true s28_T 10 s28_d_10 := levelStep_fast (nl := 17) (nx := s28_x_9) (decHints s28_P 49 [4318172880743243387,2250588099255187471,8895448087069373362,12902631654558879518,17704412866881987829,4581002082772664257,3162082256934925310,659243]) s28_cfg s28_l_9 s28_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 11 := lowSearch s28_B s28_l_10 (by decide +kernel)

def T_raw : Nat := 16726625200663207936
def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s28_T) (V := 13) (p0 := 32) (p1 := 48) (p2 := 53) (p3 := 55) (by decide +kernel) (by decide +kernel) s28_B (by change LowN true s28_R s28_T 11; exact s28_L) h hlt

end PEqualNP.Outside.V_meta_130497__k13

theorem PEqualNP.Outside.V_meta_130497__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16726625200663207936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16726625200663207936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130497__k13.upper, PEqualNP.Outside.V_meta_130497__k13.lower⟩
