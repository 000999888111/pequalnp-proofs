import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128115__k14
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18374966859414961920
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18446744069414584320
def w6 : Nat := 57421771435671756
def w7 : Nat := 18085043209519168250
def w8 : Nat := 47851476196393130
def w9 : Nat := 9838263505978427528
def w10 : Nat := 18442521884633399280
def w11 : Nat := 11574427654092267680
def w12 : Nat := 723401728380766730
def w13 : Nat := 5497853135693827148
def w14 : Nat := 4210752250
def w15 : Nat := 2459565876494606882
def w16 : Nat := 18446744073625336570
def w17 : Nat := 12249977906276641280
def w18 : Nat := 67555025218437360
def w19 : Nat := 70369817935872250
def w20 : Nat := 18084767257870336000
def w21 : Nat := 18229723555195321596
def w22 : Nat := 18446742978492890880
def w23 : Nat := 18085043205308416000
def w24 : Nat := 4294967040
def w25 : Nat := 71776119077928960
def w26 : Nat := 18085042135777344000
def w27 : Nat := 18422818335611355050
def w28 : Nat := 361700864106168320
def w29 : Nat := 3674993371882992384
def w30 : Nat := 3472328296227680304
def w31 : Nat := 17216961135462248174
def w32 : Nat := 2497847057451721386
def w33 : Nat := 18420003542893920160
def w34 : Nat := 38281180957114504
def w35 : Nat := 2814792717434890
def w36 : Nat := 18446744072277895850
def w37 : Nat := 12295014589755599520
def w38 : Nat := 9857404096456984780
def w39 : Nat := 12288259087233755784
def w40 : Nat := 18374686483949813760
def w41 : Nat := 17294086455919964160
def w42 : Nat := 280375465148160
def w43 : Nat := 11719107999768421026
def w44 : Nat := 13889313184910721216
def w45 : Nat := 70644695842880250
def w46 : Nat := 17364456273855836410
def w47 : Nat := 18446744073625272320
def w48 : Nat := 12153149036796881064
def w49 : Nat := 18388477864458649392
def w50 : Nat := 1080880403494997760
def w51 : Nat := 1085102592318504960
def w52 : Nat := 17940362863843014904
def w53 : Nat := 66992066674950382
def w54 : Nat := 768438411859724970
def w55 : Nat := 1085102528146640640
def w56 : Nat := 12259548201515919906
def w57 : Nat := 18446742978408675840
def w58 : Nat := 18085043205308480250
def w59 : Nat := 18085043205308416250
def w60 : Nat := 4294901760
def w61 : Nat := 18446744073692839680
def w62 : Nat := 868082074056920076
def w63 : Nat := 18014673391583296000
def w64 : Nat := 1085102592486935050
def w65 : Nat := 17506321826814554866
def w66 : Nat := 11577242446809702570
def w67 : Nat := 17307597460963651632
def w68 : Nat := 3732415143318664140
def w69 : Nat := 19140590478557252
def w70 : Nat := 18413248040372076424
def w71 : Nat := 18432388630850633676
def w72 : Nat := 18446744073692774400
def w73 : Nat := 18082228416801733360
def w74 : Nat := 17721934948970067440
def w75 : Nat := 17577817561837401072
def w76 : Nat := 9847833801217706154
def w77 : Nat := 54044020174749888
def w78 : Nat := 12316969972951591662
def w79 : Nat := 70368744194048000
def w80 : Nat := 18376093858833694720
def w81 : Nat := 18445335603609009920
def w82 : Nat := 18084768331612160250
def w83 : Nat := 12659530246579202730
def w84 : Nat := 275951648832250
def w85 : Nat := 922126094231669964
def w86 : Nat := 18378344610675883788
def w87 : Nat := 17365019232399323388
def w88 : Nat := 14719114078010526788
def w89 : Nat := 18085043209603383290
def w90 : Nat := 17723342345244569840
def w91 : Nat := 4919131752989213764
def w92 : Nat := 1012762419733073422
def w93 : Nat := 25333134456914010
def w94 : Nat := 2488276762212442760
def w95 : Nat := 14468034567615334600
def w96 : Nat := 14699973487531969536
def w97 : Nat := 18446744069430968570
def w98 : Nat := 18446744073456906480
def w99 : Nat := 1085086035472220160
def w100 : Nat := 778571665642490574
def w101 : Nat := 724527645467740686
def w102 : Nat := 3526372316402430192
def w103 : Nat := 18394107449893519172
def w104 : Nat := 18429010879589711808
def w105 : Nat := 17072280789786094828
def w106 : Nat := 21392424652505164
def w107 : Nat := 3617008641903833650
def w108 : Nat := 56295854348697800
def w109 : Nat := 5787213827046133840
def w110 : Nat := 18085043209502720000
def w111 : Nat := 9982943851654580874
def w112 : Nat := 14703351238792891404
def w113 : Nat := 17348130476094714048
def w114 : Nat := 18226345803934399728
def w115 : Nat := 14754017507706719424
def w116 : Nat := 18377781652132396810
def w117 : Nat := 18445336677350834170
def w118 : Nat := 361700846926298880
def w119 : Nat := 72057589759408890
def w120 : Nat := 361700868316920570
def w121 : Nat := 723401728464981770
def w122 : Nat := 12297829383904690090
def w123 : Nat := 18378925165699399680
def w124 : Nat := 71777214294262010
def w125 : Nat := 18446462602943528960
def w126 : Nat := 18085043209502784000
def w127 : Nat := 1085102592570167040
def w128 : Nat := 12317532931495078640
def w129 : Nat := 8444378152304670000
def w130 : Nat := 11595820078744772844
def w131 : Nat := 759431075163933322
def w132 : Nat := 13310591802206107832
def w133 : Nat := 6124988953138320640
def w134 : Nat := 3038287259199220266
def w135 : Nat := 12252792698994076170
def w136 : Nat := 70932776479359228
def w137 : Nat := 18376374255689464320
def w138 : Nat := 361976815755000570
def w139 : Nat := 18445331179776245760
def w140 : Nat := 18085042135861559040
def w141 : Nat := 18085042131566592000
def w142 : Nat := 18446744073625336320
def w143 : Nat := 4210752000
def w144 : Nat := 361701937847992320
def w145 : Nat := 18085043205308480000
def w146 : Nat := 18085043209502784250
def w147 : Nat := 275951665216250
def w148 : Nat := 18014673391599680000
def w149 : Nat := 17361640450598895360
def w150 : Nat := 12297828653760249600
def w151 : Nat := 3689348814738567936
def w152 : Nat := 8606510212828919664
def w153 : Nat := 16915778314696714944
def w154 : Nat := 16348879061405328098
def w155 : Nat := 1075813776603614958
def w156 : Nat := 2518113565017252594
def w157 : Nat := 18028747355170470450
def w158 : Nat := 11592442327483850976
def w159 : Nat := 14902075604643794638
def w160 : Nat := 18067028536127584954
def w161 : Nat := 8309268101867795280
def w162 : Nat := 913681716079365294
def w163 : Nat := 18206079296368868520
def w164 : Nat := 12258985242972432928
def w165 : Nat := 17341937932116357290
def w166 : Nat := 1084258154755919628
def w167 : Nat := 17941488780929988860
def w168 : Nat := 9259542123273814144
def w169 : Nat := 18384537154654240546
def w170 : Nat := 14766965554206919918
def w171 : Nat := 17316604797659443280
def w172 : Nat := 1083695196212432650
def w173 : Nat := 38844139500601482
def w174 : Nat := 18376099377866342400
def w175 : Nat := 11936128518198436000
def w176 : Nat := 17361641481391046640
def w177 : Nat := 18379188984066604800
def w178 : Nat := 18374966855136706560
def w179 : Nat := 281470681743360
def w180 : Nat := 361695345157406720
def w181 : Nat := 18422537230001766400
def w182 : Nat := 6148914689804861440
def w183 : Nat := 18446650250148948650
def w184 : Nat := 56858812892184778
def w185 : Nat := 18162168529976884236
def w186 : Nat := 21955383195992142
def w187 : Nat := 182961526633267850
def w188 : Nat := 3512861311358742720
def w189 : Nat := 18070969245931993800
def w190 : Nat := 17709549861013353924
def w191 : Nat := 12307399677712313036
def w192 : Nat := 13416428008381659696
def w193 : Nat := 3544386989794013488
def w194 : Nat := 17169109659265855044
def w195 : Nat := 2516987647930278638
def w196 : Nat := 17447774138291909154
def w197 : Nat := 14721365912184474700
def w198 : Nat := 2461817710668554794
def w199 : Nat := 12297266423929547432
def w200 : Nat := 3684000708578784032
def w201 : Nat := 3673304496252531450
def w202 : Nat := 17050888365133589664
def w203 : Nat := 12943542831852598176
def w204 : Nat := 18410996206198128512
def w205 : Nat := 69806859392385272
def w206 : Nat := 3963228146148325120
def w207 : Nat := 14771469222554815742
def w208 : Nat := 17362204439681888498
def w209 : Nat := 18227471721021373684
def w210 : Nat := 633891319966337228
def w211 : Nat := 39407098044088460
def w212 : Nat := 18172301783759649840
def w213 : Nat := 17940925822386501882
def w214 : Nat := 11718545041224934048
def w215 : Nat := 12176793295623334140
def w216 : Nat := 11683078652985254434
def w217 : Nat := 8084084684473004080
def w218 : Nat := 8574984534393648896
def w219 : Nat := 614750729487779976
def w220 : Nat := 17365582190942810366
def w221 : Nat := 3940709804408846
def w222 : Nat := 17651002172490708212
def w223 : Nat := 17508573660988502778
def w224 : Nat := 12150897202622933152
def w225 : Nat := 18084480250975681272
def w226 : Nat := 14738254668489084040
def w227 : Nat := 17654379923751630080
def w228 : Nat := 3688504376926679856
def w229 : Nat := 9570295239278626
def w230 : Nat := 45036683478958240
def w231 : Nat := 6123863036051346684
def w232 : Nat := 9291067801709084912
def w233 : Nat := 12948608694239802112
def w234 : Nat := 6872316419533068890
def w235 : Nat := 71776119077601280
def w236 : Nat := 70644695826432000
def w237 : Nat := 18446744069431032570
def w238 : Nat := 16448250
def w239 : Nat := 18376099373588152320
def w240 : Nat := 12252616777132933120
def w241 : Nat := 18424137771039500970
def w242 : Nat := 45212605340101290
def w243 : Nat := 11574426967065930240
def w244 : Nat := 723401685515308800
def w245 : Nat := 11574427654260697760
def w246 : Nat := 723401728212336650
def w247 : Nat := 5787213827130348880
def w248 : Nat := 18446744073608952320
def w249 : Nat := 430663285767538170
def w250 : Nat := 18445336677334449920
def w251 : Nat := 432070682042040570
def w252 : Nat := 361971296806238970
def w253 : Nat := 18446468121976504320
def w254 : Nat := 18446744069414648570
def w255 : Nat := 361695349368094720
def w256 : Nat := 252645120
def w257 : Nat := 360293467831665920
def w258 : Nat := 18446738554676574970
def w259 : Nat := 361700842715546880
def w260 : Nat := 18446742974197923840
def w261 : Nat := 18446744069414649600
def w262 : Nat := 16711680
def w263 : Nat := 18446742978492825600
def w264 : Nat := 71776123356119040
def w265 : Nat := 361700864190055680
def w266 : Nat := 18446462603011031040
def w267 : Nat := 18085043205324800250
def w268 : Nat := 18374686483966525440
def w269 : Nat := 18446742978476179200
def w270 : Nat := 1085102592571146240
def w271 : Nat := 18085043209519104000
def w272 : Nat := 18085043209603382010
def w273 : Nat := 18374966859431673600
def w274 : Nat := 1085097073538173450
def w275 : Nat := 12659530225188581290
def w276 : Nat := 12659530246663090090
def w277 : Nat := 723401728464980490
def w278 : Nat := 4278255360
def w279 : Nat := 71777214277877760
def w280 : Nat := 18446462598732840960
def w281 : Nat := 18446744073709486080
def w282 : Nat := 4289396650
def w283 : Nat := 12659524727630441130
def w284 : Nat := 18446744069667225600
def w285 : Nat := 71777214289019050
def w286 : Nat := 18446462601596108800
def w287 : Nat := 12297829383904668330
def w288 : Nat := 17922348190451431608
def w289 : Nat := 9998143732328729280
def w290 : Nat := 18282641658283097528
def w291 : Nat := 207731702546694882
def w292 : Nat := 17346441600464253114
def w293 : Nat := 12169474834558003426
def w294 : Nat := 17489996029053432504
def w295 : Nat := 12313029263147182816
def w296 : Nat := 11737122673160004322
def w297 : Nat := 18028184396626983472
def w298 : Nat := 15963252459116748168
def w299 : Nat := 17452277806639804978
def w300 : Nat := 12172289627275438316
def w301 : Nat := 14848031584469044750
def w302 : Nat := 219553831959921420
def w303 : Nat := 17938673988212553970
def w304 : Nat := 720586935663331840
def w305 : Nat := 11720796875398881960
def w306 : Nat := 632765402879363272
def w307 : Nat := 5208492444341520456
def w308 : Nat := 1302123111085380114
def w309 : Nat := 17884629968037804082
def w310 : Nat := 11739937465877439212
def w311 : Nat := 17938111029669066992
def w312 : Nat := 8613265715350763400
def w313 : Nat := 2478706466973164134
def w314 : Nat := 14970193588405718976
def w315 : Nat := 18378907569219370766
def w316 : Nat := 17366145149486297344
def w317 : Nat := 17153909778591706638
def w318 : Nat := 17197820544983690922
def w319 : Nat := 13891565019084669128
def w320 : Nat := 12898506148373639936
def w321 : Nat := 14846905667382070794
def w322 : Nat := 14482108531202509050
def w323 : Nat := 12278688791994477158
def w324 : Nat := 3713274552840106888
def w325 : Nat := 12269118496755198532
def w326 : Nat := 9866974391696263406
def w327 : Nat := 3694133962361549636
def w328 : Nat := 9809552620260591650
def w329 : Nat := 17310975212224573500
def w330 : Nat := 18175679535020571708
def w331 : Nat := 3729037392057742272
def w332 : Nat := 1134924423669747648
def w333 : Nat := 17581195313098322940
def w334 : Nat := 3678371123143914252
def w335 : Nat := 17523773541662651184
def w336 : Nat := 790956753599204090
def w337 : Nat := 1244138381106221380
def w338 : Nat := 6510615555426900570
def w339 : Nat := 758868116620446344
def w340 : Nat := 12008468691120727718
def w341 : Nat := 18376092776501935876
def w342 : Nat := 11721359833942368938
def w343 : Nat := 17319419590376878170
def w344 : Nat := 12605204747216924398
def w345 : Nat := 3691882128187601724
def w346 : Nat := 14756269341880667336
def w347 : Nat := 8138128704647753968
def w348 : Nat := 18444773718807347192
def w349 : Nat := 17363893315312349432
def w350 : Nat := 2251834173947912
def w351 : Nat := 8246779703540740722
def w352 : Nat := 17908837185407744136
def w353 : Nat := 9836011671804479616
def w354 : Nat := 9869789184413698296
def w355 : Nat := 9261793957447762056
def w356 : Nat := 63051356870541536
def w357 : Nat := 17298590124267859984
def w358 : Nat := 17213020425657839328
def w359 : Nat := 16208139425533583598
def w360 : Nat := 18443084843176886258
def w361 : Nat := 68117983761924338
def w362 : Nat := 68680942305411316
def w363 : Nat := 6845575888801652480
def w364 : Nat := 14178673876263027908
def w365 : Nat := 4957412933946328268
def w366 : Nat := 13524516048731159472
def w367 : Nat := 3396328892856938274
def w368 : Nat := 13892690936171643084
def w369 : Nat := 2350914877601620128
def w370 : Nat := 15010726603536781392
def w371 : Nat := 18441395967546425324
def w372 : Nat := 14747824963728362666
def w373 : Nat := 3742548397101429744
def w374 : Nat := 18037191733322775120
def w375 : Nat := 11565420317396476032
def w376 : Nat := 6144129543616877892
def w377 : Nat := 12649678472152395660
def w378 : Nat := 11574990612635754658
def w379 : Nat := 14073963587174450
def w380 : Nat := 14701099404618943492
def w381 : Nat := 18082791375345220338
def w382 : Nat := 55169937261723844
def w383 : Nat := 11576679488266215592
def w384 : Nat := 12295577548299086498
def w385 : Nat := 4254277713131092746
def w386 : Nat := 10127624197330734220
def w387 : Nat := 18397485201154441040
def w388 : Nat := 1138302174930669516
def w389 : Nat := 17653254006664656124
def w390 : Nat := 11822129413226538
def w391 : Nat := 12286007253059807872
def w392 : Nat := 4551519824092217130
def w393 : Nat := 12541590431802895884
def w394 : Nat := 18228597638108347640
def w395 : Nat := 47288517652906152
def w396 : Nat := 17555862178641408930
def w397 : Nat := 12250540864820128258
def w398 : Nat := 17352634144442609872
def w399 : Nat := 45599642022445218
def w400 : Nat := 14766402595663432940
def w401 : Nat := 12252229740450589192
def w402 : Nat := 3511172435728281786
def w403 : Nat := 9277556796665397440
def w404 : Nat := 18427322003959250874
def w405 : Nat := 14911082941339586286
def w406 : Nat := 153687682371944994
def w407 : Nat := 14142644529479861316
def w408 : Nat := 3689067335470166834
def w409 : Nat := 6147507294877799760
def w410 : Nat := 3036035425025272354
def w411 : Nat := 2495595223277773474
def w412 : Nat := 8102099357864587376
def w413 : Nat := 16204198715729174752
def w414 : Nat := 15982393049595305420
def w415 : Nat := 11596945995831746800
def w416 : Nat := 18216212550151634124
def w417 : Nat := 18158790778715962368
def w418 : Nat := 216176080698999552
def w419 : Nat := 14973571339666640844
def w420 : Nat := 17361657973812822000
def w421 : Nat := 18446463333172183210
def w422 : Nat := 187647121205930
def w423 : Nat := 12948890938003947520
def w424 : Nat := 361700846842083840
def w425 : Nat := 18376099373604600570
def w426 : Nat := 361701942058744320
def w427 : Nat := 6872316419533068800
def w428 : Nat := 11936128904745492640
def w429 : Nat := 6510615555511115610
def w430 : Nat := 1127489410081812720
def w431 : Nat := 6510615898940069290
def w432 : Nat := 6510615554163674970
def w433 : Nat := 1085102528062425600
def w434 : Nat := 14757394382726940672
def w435 : Nat := 3689348595681735168
def w436 : Nat := 1085102592486935040
def w437 : Nat := 17723342388194242800
def w438 : Nat := 17361641481139059450
def w439 : Nat := 6126308388566466560
def w440 : Nat := 18085042866005999530
def w441 : Nat := 5787214512893460720
def w442 : Nat := 18085043208171727610
def w443 : Nat := 723401732507303690
def w444 : Nat := 70644695826496250
def w445 : Nat := 18085042135760960000
def w446 : Nat := 18442240478376099840
def w447 : Nat := 18423961161984245760
def w448 : Nat := 12252792657470816000
def w449 : Nat := 1082276804737105920
def w450 : Nat := 18398705680530800640
def w451 : Nat := 18085043166653710320
def w452 : Nat := 723402415407104170
def w453 : Nat := 18445055228143861760
def w454 : Nat := 16384250
def w455 : Nat := 18446468100585882880
def w456 : Nat := 18086174632754216960
def w457 : Nat := 4210688000
def w458 : Nat := 18376374234298842880
def w459 : Nat := 18374966859331074560
def w460 : Nat := 281470681807610
def w461 : Nat := 18376374255773351680
def w462 : Nat := 18084767257954549760
def w463 : Nat := 18445331179792694010
def w464 : Nat := 18445336677266946810
def w465 : Nat := 70369822130240250
def w466 : Nat := 18085043209603055610
def w467 : Nat := 18086450605877558010
def w468 : Nat := 18014673391599680250
def w469 : Nat := 18446738554592361210
def w470 : Nat := 275955859520250
def w471 : Nat := 361700864190382080
def w472 : Nat := 18085048728552143610
def w473 : Nat := 18084767257870400250
def w474 : Nat := 18422818335359037600
def w475 : Nat := 12295014591186927600
def w476 : Nat := 18445242875265067690
def w477 : Nat := 12299236757356915370
def w478 : Nat := 1085102592570822410
def w479 : Nat := 12297829383904362490
def w480 : Nat := 1085102592402392320
def w481 : Nat := 12321755120402473200
def w482 : Nat := 6849798077709047040
def w483 : Nat := 18446650249896304800
def w484 : Nat := 12297818345838735600
def w485 : Nat := 12297829383904688890
def w486 : Nat := 1082287778378878720
def w487 : Nat := 18398892232440938240
def w488 : Nat := 1085102592402718720
def w489 : Nat := 12297829382557248170
def w490 : Nat := 12297923205865206000
def w491 : Nat := 6872228114921226240
def w492 : Nat := 72057589754145450
def w493 : Nat := 18446742977061235200
def w494 : Nat := 18374686483950796800
def w495 : Nat := 12321755120570903290
def w496 : Nat := 18446742978487320320
def w497 : Nat := 18446650250064734890
def w498 : Nat := 1082287799853387520
def w499 : Nat := 18084954905075755690
def w500 : Nat := 1083689698654292490
def w501 : Nat := 1085102592570163200
def w502 : Nat := 1085102527893995520
def w503 : Nat := 18446744069667229440
def w504 : Nat := 17361641541520588800
def w505 : Nat := 723407225938906890
def w506 : Nat := 1085102592318508800
def w507 : Nat := 12297829382478604970
def w508 : Nat := 1083695196128545290
def w509 : Nat := 18446650250143378090
def w510 : Nat := 723401728464654090
def w511 : Nat := 724809124739156490
def w512 : Nat := 18422724877128542890
def w513 : Nat := 1085097073453959690
def w514 : Nat := 1085102528145657600
def w515 : Nat := 12659530246663416490
def w516 : Nat := 1080880403495980800
def w517 : Nat := 723407247413742090
def w518 : Nat := 4222124651642880
def w519 : Nat := 18422818331321958400
def w520 : Nat := 18446744073703980970
def w521 : Nat := 12658122850304700330
def w522 : Nat := 18446744069666246400
def w523 : Nat := 4294945450
def w524 : Nat := 252641280
def w525 : Nat := 17361658034195005440
def w526 : Nat := 18374966857988876800
def w527 : Nat := 281470681787050
def w528 : Nat := 18379189048490131200
def w529 : Nat := 12297641736783462400
def w530 : Nat := 18422724877122972330
def w531 : Nat := 12297922840961417130
def w532 : Nat := 18422818334185269930
def w533 : Nat := 14757395258954271744
def w534 : Nat := 12297829383899119530
def w535 : Nat := 12321755120565660330
def w536 : Nat := 18446650248717314730
def w537 : Nat := 12297923206033615530

def s0_T : Nat := 13599952493558414524
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,16,32,128]
def s0_QM : List Nat := [1,2,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,3,1]]
def s0_d_1 : List (List Nat) := [[w13,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w9,w1,w0],[w91,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_d_1 : List (List Nat) := [[w9,w11],[w12,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w9,w2,w0],[w12,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [4896]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_1 : List (List Nat) := [[w7,w21],[w12,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w0,w21],[w12,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12306]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9114861777597660798
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1],[0,1],[0,1,0],[0],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64]
def s3_QM : List Nat := [1,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 6 2 4 1365 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,4,8,1,5,3,2,11,6,7,14,17]]
def s3_d_2 : List (List Nat) := [[w9,w31,w0],[w2,w1,w65],[w111,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w9,w2,w1,w0],[w2,w1,w31,w0],[w12,w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 4 [8448]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 3 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 12 [205163978892336]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 2304189318492200954
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096]
def s4_QM : List Nat := [1,4,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [53216]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_1 : List (List Nat) := [[w43,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w11,w2,w1],[w12,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 164383894698197576
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[1,0,2],false),(1085102592571150095,4,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[(1,0,2)]),(0,[(2,1,2)]),(2,[(2,0,1)]),(2,[(0,0,2)]),(1,[(2,0,2)]),(1,[]),(1,[(1,1,2)]),(1,[(2,1,2)]),(3,[(0,0,2)]),(0,[]),(0,[(1,1,2)]),(3,[]),(2,[]),(3,[(0,0,1)]),(2,[(0,0,1)]),(0,[(2,0,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(2,[(2,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0,2]],[3,6,9],[0,1,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,64,512]
def s6_QM : List Nat := [1,2,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 20 20 8191 3 13 8192 67117057 549755813887 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[6,10,12,13,5,18,11,15,7,14,9,0,20,17,8,1],[2,160,4,34,32,40,43,53,3,36,44,49,16,591,21,22],[23,26,29,31,48,54,451,24,27,37,25,30,33,35,38,41],[57,65,50,45,66,67,19,77,78,28,81,82,42,46,51,52],[55,56,58,39,60,64,69,71,72,104,302,123,133,148,159,162],[163,161,74,47,62,114,97,111,70,73,94,96,110,125,135,136],[139,140,142,146,147,188,89,59,61,63,68,246,279,278,281,75],[76,83,291,88,92,93,307,101,310,113,116,124,128,131,132,130],[141,144,145,149,151,165,166,169,176,180,186,189,204,202,208,209],[210,218,219,222,224,252,300,84,87,95,108,115,228,227,230,245],[256,262,273,250,79,80,86,90,98,99,102,312,106,107,112,103],[117,120,121,122,328,129,134,137,138,143,157,158,164,168,170,171],[379,173,174,175,381,179,388,182,183,185,187,195,200,386,203,412],[207,181,217,220,477,303,311,100,229,232,233,254,261,264,265,266],[267,268,269,274,270,275,283,293,299,306,109,119,327,329,126,127],[337,339,326,341,150,152,154,156,167,377,172,177,192,404,405,199],[201,409,206,411,415,418,419,421,215,389,221]]
def s6_d_1 : List (List Nat) := [[w288,w73],[w9,w289],[w290,w10],[w8,w291],[w292,w65],[w293,w2],[w0,w294],[w48,w295],[w66,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 9 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w6,w37,w52],[w9,w0,w297],[w100,w9,w10],[w6,w12,w152],[w184,w12,w9],[w9,w67,w73],[w9,w153,w41],[w30,w9,w128],[w30,w298,w10],[w9,w74,w49],[w129,w9,w10],[w8,w154,w41],[w8,w31,w185],[w8,w62,w155],[w8,w85,w92],[w8,w67,w65],[w8,w0,w299],[w186,w12,w62],[w8,w156,w30],[w300,w2,w10],[w8,w1,w301],[w130,w2,w75],[w76,w0,w157],[w68,w158,w2],[w6,w101,w76],[w93,w1,w159],[w69,w94,w0],[w69,w302,w2],[w6,w2,w303],[w77,w94,w0],[w93,w304,w1],[w6,w305,w0],[w68,w0,w160],[w6,w131,w75],[w94,w67,w0],[w8,w100,w62],[w6,w12,w161],[w6,w12,w162],[w6,w43,w46],[w6,w187,w10],[w48,w78,w10],[w8,w306,w12],[w8,w112,w159],[w6,w94,w188],[w93,w12,w307],[w93,w12,w308],[w2,w0,w309],[w310,w2,w0],[w31,w163,w10],[w38,w111,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 9) (nx := s6_x_1) (decHints s6_P 14 [11194924187784068123,260431458061404]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 50 = s6_d_2.length := rfl
def s6_d_3_0 : List (List Nat) := [[w32,w1,w0,w70],[w2,w1,w311,w70],[w312,w2,w1,w0],[w43,w1,w52,w3],[w2,w1,w52,w33],[w6,w2,w52,w10],[w37,w1,w52,w3],[w9,w0,w189,w3],[w9,w0,w190,w3],[w9,w17,w113,w3],[w30,w9,w0,w63],[w6,w313,w0,w3],[w6,w101,w9,w3],[w100,w9,w0,w3],[w6,w12,w9,w10],[w6,w9,w191,w0],[w77,w9,w17,w0],[w9,w17,w67,w0],[w6,w9,w0,w73],[w6,w152,w2,w0],[w6,w9,w37,w0],[w9,w153,w0,w3],[w9,w17,w44,w41],[w17,w132,w0,w3],[w9,w192,w0,w3],[w9,w17,w0,w49],[w18,w30,w9,w17],[w9,w2,w314,w3],[w2,w132,w3,w10],[w30,w9,w74,w3],[w9,w164,w0,w49],[w193,w9,w74,w3],[w129,w9,w0,w3],[w30,w133,w9,w10],[w8,w154,w0,w3],[w18,w1,w194,w0],[w8,w62,w31,w41],[w8,w92,w1,w41],[w8,w18,w92,w1],[w8,w92,w1,w315],[w8,w92,w1,w316],[w8,w85,w31,w0],[w8,w155,w1,w0],[w8,w1,w317,w0],[w8,w18,w31,w21],[w53,w54,w1,w0],[w53,w85,w2,w0],[w53,w2,w112,w0],[w102,w2,w1,w103],[w18,w2,w21,w103],[w8,w6,w0,w65],[w6,w50,w2,w65],[w54,w1,w65,w3],[w15,w0,w27,w104],[w69,w2,w21,w10],[w15,w30,w27,w10],[w15,w1,w165,w0],[w8,w77,w15,w0],[w8,w15,w44,w41],[w8,w6,w195,w0],[w8,w15,w67,w0],[w8,w1,w0,w196],[w8,w85,w15,w0],[w8,w156,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_0 : LevelN true s6_T 3 s6_d_3_0 := levelStep_fast (nl := 50) (nx := s6_x_2) (decHints s6_P 58 [5430299141010561819,13097540632572901151,13240791660780504769,14906032755615774656,6565574857390545101,11177190506445364107,15417150623035087967,1026419547]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_1 : List (List Nat) := [[w69,w62,w50,w2],[w8,w18,w15,w30],[w15,w66,w44,w3],[w186,w12,w1,w0],[w6,w15,w66,w0],[w2,w105,w73,w3],[w2,w105,w27,w10],[w30,w1,w318,w10],[w106,w29,w2,w0],[w32,w13,w0,w3],[w32,w1,w0,w33],[w32,w95,w0,w3],[w19,w32,w1,w0],[w32,w197,w0,w3],[w32,w319,w0,w3],[w106,w2,w320,w0],[w32,w1,w0,w86],[w2,w1,w114,w33],[w39,w1,w0,w33],[w19,w2,w1,w114],[w2,w1,w46,w33],[w198,w1,w0,w33],[w199,w1,w0,w33],[w106,w200,w2,w0],[w8,w102,w1,w31],[w8,w15,w102,w1],[w8,w201,w1,w0],[w8,w1,w321,w0],[w2,w1,w202,w10],[w29,w130,w2,w0],[w130,w2,w1,w10],[w6,w2,w203,w0],[w6,w11,w2,w75],[w8,w107,w41,w0],[w8,w18,w107,w0],[w8,w1,w0,w157],[w48,w1,w0,w63],[w43,w95,w0,w3],[w19,w43,w1,w0],[w108,w29,w2,w0],[w39,w95,w0,w3],[w19,w39,w1,w0],[w39,w1,w0,w204],[w205,w39,w1,w0],[w108,w206,w2,w0],[w39,w115,w0,w3],[w107,w66,w0,w3],[w19,w166,w2,w1],[w29,w2,w0,w157],[w6,w76,w0,w7],[w6,w2,w322,w0],[w19,w37,w1,w0],[w108,w2,w207,w0],[w19,w2,w1,w208],[w19,w2,w1,w209],[w323,w1,w0,w3],[w34,w101,w1,w3],[w6,w324,w2,w0],[w6,w325,w1,w0],[w8,w6,w101,w1],[w6,w29,w158,w2],[w6,w101,w29,w2],[w68,w2,w78,w0],[w6,w76,w78,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_1 : LevelN true s6_T 3 s6_d_3_1 := levelStep_fast (nl := 50) (nx := s6_x_2) (decHints s6_P 20 [15337780077780790333,18139163457130247604,1079307396592]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_2 : List (List Nat) := [[w6,w326,w2,w0],[w6,w327,w2,w0],[w69,w68,w2,w0],[w6,w328,w2,w0],[w6,w76,w56,w0],[w2,w1,w329,w3],[w6,w2,w330,w3],[w6,w331,w2,w0],[w77,w68,w2,w0],[w6,w332,w2,w1],[w6,w2,w87,w75],[w6,w2,w0,w333],[w35,w210,w2,w0],[w6,w334,w2,w0],[w37,w1,w46,w3],[w6,w29,w0,w160],[w8,w210,w12,w0],[w6,w131,w29,w0],[w6,w131,w1,w10],[w68,w2,w67,w0],[w6,w2,w0,w335],[w6,w2,w67,w75],[w8,w100,w1,w0],[w100,w2,w1,w10],[w211,w12,w1,w3],[w6,w12,w76,w0],[w6,w12,w2,w75],[w6,w12,w29,w109],[w8,w6,w12,w62],[w6,w161,w2,w0],[w184,w12,w2,w1],[w6,w2,w73,w21],[w6,w48,w17,w0],[w8,w12,w1,w86],[w6,w162,w2,w0],[w8,w6,w43,w0],[w6,w187,w0,w3],[w6,w2,w212,w10],[w6,w48,w2,w10],[w2,w78,w21,w10],[w8,w12,w336,w1],[w8,w12,w112,w1],[w8,w18,w1,w159],[w6,w94,w68,w0],[w6,w94,w2,w0],[w6,w94,w0],[w6,w337,w68,w0],[w6,w188,w68,w2],[w93,w12,w338,w1],[w93,w12,w1,w3],[w93,w12,w1],[w6,w2,w0,w213],[w6,w214,w2,w0],[w6,w339,w1,w0],[w38,w2,w0,w104],[w18,w48,w17,w1],[w2,w128,w1,w21],[w48,w1,w74,w3],[w31,w21,w27,w10],[w2,w1,w163,w10],[w8,w2,w1,w185],[w38,w2,w21,w10],[w215,w2,w1,w10],[w340,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_2 : LevelN true s6_T 3 s6_d_3_2 := levelStep_fast (nl := 50) (nx := s6_x_2) (decHints s6_P 67 [1137705130263704079,14645970613143926915,17658435334947802939,18171867222780136544,9293476421367184322,13339622041318141866,13983468000370483962,7899593226379545280,18075719507992471505,669796741057]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_3 : List (List Nat) := [[w43,w1,w0,w341],[w43,w1,w46,w3],[w342,w1,w0,w86],[w2,w1,w343,w3],[w8,w85,w344,w0],[w8,w85,w216,w0],[w38,w111,w0,w3],[w38,w2,w0,w49],[w30,w38,w2,w10],[w38,w2,w167,w10],[w217,w38,w2,w10],[w2,w1,w74,w49],[w129,w2,w1,w10],[w345,w2,w0,w3],[w37,w346,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_3 : LevelN true s6_T 3 s6_d_3_3 := levelStep_fast (nl := 50) (nx := s6_x_2) (decHints s6_P 11 [17850878800774936335,3665591216]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3 : List (List Nat) := ((s6_d_3_0 ++ s6_d_3_1) ++ (s6_d_3_2 ++ s6_d_3_3))
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := (LevelN_append (LevelN_append s6_l_3_0 s6_l_3_1) (LevelN_append s6_l_3_2 s6_l_3_3))
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 207 = s6_d_3.length := by decide +kernel
def s6_d_4_0 : List (List Nat) := [[w34,w2,w1,w0,w3],[w134,w9,w1,w0,w3],[w32,w9,w1,w0,w3],[w9,w2,w1,w0,w204],[w347,w9,w2,w1,w3],[w168,w2,w1,w52,w3],[w34,w2,w1,w0,w70],[w6,w9,w2,w0,w70],[w9,w17,w1,w0,w70],[w11,w2,w1,w52,w3],[w6,w2,w1,w0,w70],[w17,w2,w1,w0,w70],[w8,w2,w1,w0,w70],[w39,w1,w0,w3,w70],[w2,w0,w52,w3,w71],[w6,w2,w0,w52,w3],[w2,w1,w0,w70,w10],[w18,w2,w1,w52,w3],[w2,w1,w0,w3,w348],[w205,w2,w1,w0,w3],[w9,w56,w1,w0,w3],[w9,w43,w1,w0,w3],[w34,w218,w2,w1,w0],[w34,w56,w1,w0,w3],[w56,w2,w1,w0,w3],[w34,w2,w88,w0,w3],[w43,w2,w1,w0,w3],[w2,w1,w0,w349,w3],[w350,w2,w1,w0,w3],[w2,w1,w0,w52,w3],[w34,w1,w0,w7,w3],[w34,w12,w1,w0,w3],[w6,w218,w9,w2,w0],[w6,w9,w2,w0,w3],[w9,w2,w1,w0,w33],[w102,w9,w2,w1,w3],[w351,w9,w1,w0,w3],[w9,w0,w7,w3,w71],[w6,w9,w0,w7,w3],[w9,w2,w113,w3],[w6,w9,w17,w1,w0],[w6,w9,w78,w0,w3],[w6,w9,w56,w0,w3],[w6,w12,w9,w0,w3],[w6,w9,w17,w2,w0],[w6,w9,w17,w0],[w8,w6,w9,w2,w0],[w6,w9,w2,w0,w10],[w6,w50,w9,w2,w0],[w9,w2,w0,w3,w104],[w9,w17,w44,w0,w3],[w30,w9,w17,w0,w3],[w18,w9,w17,w1,w0],[w9,w2,w132,w0,w3],[w2,w132,w0,w3],[w9,w2,w0,w3,w49],[w9,w2,w0,w49],[w30,w133,w9,w0,w3],[w30,w9,w2,w3,w10],[w2,w1,w0,w352,w3],[w219,w2,w1,w0,w3],[w54,w9,w1,w0,w3],[w353,w2,w1,w0,w3],[w152,w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 207) (nx := s6_x_3) (decHints s6_P 154 [18275368634101641505,14710710229299064598,18199902697228880657,5502291605956061683,14353255855026302737,34868674216662828,11208334526335402473,8273411657996770679,234591900710005995,1472522299217809404,13524608659019920592,1162208738667460831,8038249962988440320,4679805022179856389,9365741959680192267,9290995453238276555]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := [[w9,w37,w1,w0,w3],[w354,w2,w1,w0,w3],[w355,w2,w1,w0,w3],[w9,w135,w1,w0,w3],[w8,w1,w194,w0,w3],[w2,w154,w0,w3],[w8,w62,w31,w0,w3],[w8,w92,w1,w0,w3],[w8,w92,w1,w3],[w8,w1,w31,w41,w0],[w8,w18,w1,w31,w0],[w2,w1,w0,w220,w3],[w221,w2,w1,w0,w3],[w53,w2,w1,w41,w0],[w53,w2,w1,w0,w10],[w53,w18,w2,w1,w0],[w53,w50,w2,w1,w0],[w356,w53,w2,w1,w0],[w53,w2,w1,w0,w220],[w221,w53,w2,w1,w0],[w53,w2,w1,w357,w0],[w54,w1,w31,w0,w3],[w155,w2,w1,w0,w3],[w2,w1,w358,w0,w3],[w66,w1,w31,w0,w3],[w2,w1,w359,w0,w3],[w11,w2,w1,w65,w3],[w6,w2,w1,w0,w103],[w2,w0,w21,w3,w103],[w8,w1,w0,w65,w3],[w6,w2,w0,w65,w3],[w2,w1,w41,w0,w103],[w18,w2,w1,w0,w103],[w2,w1,w0,w3,w360],[w361,w2,w1,w0,w3],[w17,w2,w1,w0,w169],[w8,w2,w1,w0,w169],[w2,w1,w0,w169,w10],[w18,w2,w1,w222,w3],[w362,w2,w1,w0,w3],[w15,w13,w2,w0,w3],[w15,w2,w1,w0,w33],[w15,w363,w2,w1,w0],[w15,w2,w364,w0,w3],[w6,w91,w17,w1,w0],[w15,w365,w2,w0,w3],[w6,w15,w17,w2,w0],[w15,w44,w0,w3,w27],[w6,w15,w0,w3,w27],[w15,w1,w0,w27,w10],[w18,w91,w2,w21,w3],[w15,w2,w88,w0,w3],[w8,w6,w15,w2,w0],[w8,w15,w88,w0,w3],[w8,w15,w44,w0,w3],[w8,w6,w15,w0,w3],[w8,w6,w15,w0],[w8,w15,w1,w41,w0],[w8,w18,w15,w1,w0],[w15,w2,w0,w3,w104],[w18,w91,w17,w1,w0],[w6,w195,w2,w0,w3],[w34,w6,w15,w0,w3],[w69,w6,w15,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 207) (nx := s6_x_3) (decHints s6_P 175 [13898602208130938560,6988110730909364234,5264640830102507357,6742440664974605748,7859187044048893199,12626876202236967376,11314961481620761859,1307965249624405423,10015355864718742001,1080936112996850419,13906305494659440411,121863542699802387,32682069023719440,3743744604624591943,1949948340737143007,17523808781494567184,15366085251952333974,16101491089904304383,3481560342132290896,5243398576213991903,75]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_2 : List (List Nat) := [[w6,w15,w2,w0,w10],[w6,w50,w15,w2,w0],[w2,w1,w0,w196,w3],[w54,w15,w1,w0,w3],[w54,w91,w1,w0,w3],[w2,w366,w1,w0,w3],[w15,w2,w115,w0,w3],[w156,w2,w1,w0,w3],[w367,w2,w1,w0,w3],[w15,w2,w368,w0,w3],[w15,w66,w1,w0,w3],[w2,w1,w0,w87,w3],[w35,w2,w1,w0,w3],[w8,w6,w2,w1,w0],[w8,w12,w1,w0,w3],[w6,w2,w1,w0,w10],[w17,w2,w105,w0,w3],[w8,w2,w105,w0,w3],[w2,w105,w3,w10],[w2,w1,w0,w223,w3],[w106,w2,w1,w0,w3],[w32,w11,w1,w0,w3],[w32,w1,w0,w7,w3],[w6,w13,w2,w0,w3],[w32,w109,w1,w0,w3],[w34,w32,w1,w0,w3],[w32,w88,w1,w0,w3],[w369,w32,w1,w0,w3],[w32,w1,w0,w223,w3],[w106,w13,w2,w0,w3],[w32,w1,w370,w0,w3],[w32,w44,w1,w0,w3],[w8,w13,w2,w0,w3],[w11,w2,w1,w114,w3],[w2,w1,w0,w33,w71],[w6,w2,w1,w0,w33],[w29,w2,w1,w0,w33],[w224,w2,w1,w0,w3],[w17,w2,w1,w0,w33],[w8,w2,w1,w0,w33],[w37,w2,w1,w0,w3],[w37,w2,w1,w0,w33],[w35,w2,w1,w0,w33],[w224,w2,w1,w114,w3],[w2,w1,w0,w33,w371],[w106,w2,w1,w0,w33],[w200,w2,w1,w0,w33],[w8,w102,w2,w1],[w11,w2,w1,w73,w3],[w11,w2,w1,w46,w3],[w8,w2,w372,w1,w0],[w11,w2,w1,w3,w86],[w35,w2,w96,w1,w0],[w8,w96,w1,w0,w7],[w8,w12,w96,w1,w0],[w2,w1,w202,w0,w3],[w11,w2,w96,w1,w10],[w201,w2,w1,w0,w3],[w11,w39,w1,w0,w3],[w19,w2,w96,w1,w0],[w130,w2,w1,w0,w3],[w6,w29,w11,w2,w0],[w6,w11,w2,w1,w10],[w2,w203,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_2 : LevelN true s6_T 4 s6_d_4_2 := levelStep_fast (nl := 207) (nx := s6_x_3) (decHints s6_P 158 [17451397707812765824,7201838623140000464,369928592290149179,11681770563653283592,11814130665533874664,15776989306732019487,17531791241328587803,2159523574849629954,12736121792118738,17933599927106210111,9210972163463200519,18086279448081278962,13635511954779880239,2522398555611551073,85306792505504639,380536778592288527,16427477654870023969,2488836876640123199,111]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_3 : List (List Nat) := [[w11,w2,w1,w75,w3],[w373,w2,w1,w0,w10],[w11,w2,w115,w1,w3],[w43,w2,w0,w3,w71],[w8,w1,w0,w374,w3],[w8,w107,w0,w3],[w8,w6,w1,w0,w7],[w48,w1,w0,w7,w3],[w39,w1,w0,w3,w27],[w2,w1,w113,w3,w27],[w19,w2,w1,w0,w21],[w43,w1,w0,w7,w3],[w8,w39,w1,w0,w3],[w8,w2,w1,w113,w3],[w8,w166,w2,w1,w3],[w2,w1,w0,w225,w3],[w108,w2,w1,w0,w3],[w39,w1,w0,w7,w3],[w6,w2,w95,w0,w3],[w29,w2,w95,w0,w3],[w375,w39,w1,w0,w3],[w39,w1,w0,w225,w3],[w108,w2,w95,w0,w3],[w206,w2,w95,w0,w3],[w34,w39,w1,w0,w3],[w39,w1,w0,w3,w10],[w18,w39,w1,w0,w3],[w107,w2,w0,w3,w10],[w18,w376,w1,w0,w3],[w19,w2,w1,w0,w71],[w2,w1,w0,w189,w3],[w2,w1,w0,w190,w3],[w6,w29,w2,w0,w7],[w6,w19,w2,w1,w0],[w76,w1,w0,w7,w3],[w2,w377,w1,w0,w3],[w19,w29,w2,w1,w0],[w37,w1,w0,w7,w3],[w19,w2,w1,w0,w10],[w66,w1,w0,w7,w3],[w2,w1,w0,w46,w3],[w18,w166,w2,w1,w3],[w378,w2,w1,w0,w3],[w108,w19,w2,w1,w0],[w19,w2,w1,w207,w0],[w379,w19,w2,w1,w0],[w19,w2,w380,w1,w0],[w19,w2,w1,w0,w46],[w35,w19,w2,w1,w0],[w6,w2,w88,w0,w3],[w34,w78,w1,w0,w3],[w34,w6,w17,w1,w0],[w34,w6,w29,w2,w0],[w8,w6,w78,w1,w0],[w6,w158,w2,w1,w3],[w6,w101,w2,w1,w3],[w6,w29,w2,w78,w0],[w6,w2,w226,w0,w3],[w69,w56,w1,w0,w3],[w69,w6,w17,w1,w0],[w69,w6,w29,w2,w0],[w8,w6,w56,w1,w0],[w6,w29,w56,w2,w0],[w2,w1,w0,w381,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_3 : LevelN true s6_T 4 s6_d_4_3 := levelStep_fast (nl := 207) (nx := s6_x_3) (decHints s6_P 155 [1347072270202257200,13792007731898749252,8642972555992887360,17370432073793214591,8779750520672001,17635937832436236047,13764700854230798100,75930414672188341,17302548825712099025,3539547950231396148,3388147219917999088,4823920432651644691,17307075841513952303,3410052692086814167,16714110510801672966,17820717310137267791,1679672177098043266,13800424226914905863,310885116560569]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_4 : List (List Nat) := [[w382,w2,w1,w0,w3],[w56,w1,w0,w3,w27],[w8,w56,w1,w0,w3],[w6,w2,w112,w0,w3],[w6,w2,w1,w0,w104],[w77,w2,w1,w87,w3],[w77,w6,w2,w21,w3],[w77,w6,w29,w2,w0],[w77,w6,w50,w2,w1],[w35,w2,w1,w0,w116],[w8,w12,w1,w0,w116],[w6,w29,w2,w0,w87],[w6,w2,w1,w87,w10],[w383,w2,w1,w0,w3],[w17,w2,w1,w0,w116],[w8,w2,w1,w0,w116],[w2,w1,w0,w116,w10],[w18,w2,w1,w87,w3],[w6,w2,w115,w0,w3],[w6,w2,w1,w0,w86],[w35,w2,w1,w0,w227],[w35,w12,w109,w1,w3],[w35,w12,w1,w0,w27],[w35,w18,w12,w2,w1],[w35,w37,w1,w0,w3],[w384,w2,w1,w0,w3],[w35,w2,w1,w46,w3],[w35,w6,w2,w1,w0],[w6,w1,w0,w160,w3],[w6,w131,w1,w0,w3],[w8,w12,w1,w0,w227],[w6,w29,w2,w67,w0],[w6,w2,w1,w67,w10],[w100,w2,w1,w0,w3],[w6,w12,w29,w2,w0],[w8,w6,w12,w1,w0],[w6,w12,w2,w1,w10],[w385,w2,w1,w0,w3],[w211,w2,w1,w0,w3],[w6,w386,w2,w0,w3],[w6,w2,w1,w0,w387],[w6,w29,w109,w2,w0],[w6,w2,w191,w1,w0],[w6,w2,w1,w0,w73],[w6,w17,w2,w0,w21],[w8,w12,w44,w1,w3],[w8,w6,w2,w170,w0],[w8,w6,w2,w88,w0],[w6,w2,w1,w0,w46],[w8,w6,w2,w0,w21],[w8,w6,w62,w2,w0],[w6,w50,w2,w44,w1],[w6,w2,w0,w212,w3],[w6,w48,w2,w0,w3],[w6,w2,w0,w21,w10],[w6,w2,w21,w3,w10],[w6,w2,w21,w10],[w6,w18,w2,w21,w3],[w6,w50,w2,w0,w21],[w8,w18,w12,w2,w1],[w6,w43,w2,w0,w3],[w8,w12,w1,w46,w3],[w8,w12,w1,w171,w3],[w8,w12,w1,w3,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_4 : LevelN true s6_T 4 s6_d_4_4 := levelStep_fast (nl := 207) (nx := s6_x_3) (decHints s6_P 181 [13806081459300925719,9168145747770555275,577339300565466079,16633069142085986,2717367250439397855,2233807539658648086,18036695634620309285,10366148454935289780,17921224035798896386,10370650362943189751,10342788739569651460,18156464639793493075,58275830441303857,15754015766343596175,3828874355495971059,18198769017467908315,16072169000550331320,16497542002105071792,10336323610293055311,592431380144530062,1594579600954036669,81]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_5 : List (List Nat) := [[w8,w18,w12,w1,w3],[w8,w18,w12,w1],[w6,w68,w2,w0],[w6,w76,w2,w0],[w6,w2,w0,w75],[w6,w37,w2,w1,w0],[w6,w2,w115,w0,w10],[w6,w228,w2,w0,w10],[w6,w388,w2,w1,w0],[w6,w66,w2,w1,w0],[w2,w1,w0,w213,w3],[w214,w2,w1,w0,w3],[w161,w2,w1,w0,w3],[w2,w1,w0,w389,w3],[w390,w2,w1,w0,w3],[w134,w1,w0,w3,w27],[w8,w134,w1,w0,w3],[w2,w1,w0,w27,w104],[w30,w2,w1,w73,w3],[w391,w2,w1,w0,w3],[w2,w1,w153,w0,w3],[w392,w2,w1,w0,w3],[w48,w17,w1,w0,w3],[w18,w17,w2,w1,w21],[w136,w17,w2,w1,w0],[w2,w393,w1,w0,w3],[w17,w2,w1,w0,w86],[w2,w192,w1,w0,w3],[w38,w2,w44,w0,w3],[w17,w2,w1,w0,w49],[w2,w128,w1,w0],[w66,w2,w44,w1,w3],[w2,w1,w0,w394,w3],[w395,w2,w1,w0,w3],[w30,w2,w226,w0,w3],[w48,w2,w1,w3,w10],[w18,w48,w2,w1,w3],[w2,w1,w21,w27,w10],[w2,w1,w0,w163,w3],[w43,w1,w0,w3,w27],[w2,w1,w0,w396,w3],[w8,w18,w2,w1,w21],[w8,w136,w2,w1,w0],[w38,w2,w0,w21,w3],[w2,w1,w0,w49,w27],[w215,w2,w1,w0,w3],[w30,w2,w1,w27,w10],[w37,w1,w0,w3,w27],[w136,w2,w1,w0,w10],[w37,w1,w0,w27,w10],[w2,w1,w165,w0],[w135,w1,w0,w3,w27],[w18,w172,w2,w1,w3],[w397,w2,w1,w0,w3],[w34,w2,w170,w0,w3],[w8,w2,w1,w208,w3],[w8,w2,w1,w398,w3],[w229,w2,w88,w0,w3],[w2,w1,w0,w209,w3],[w399,w2,w1,w0,w3],[w8,w43,w1,w0,w3],[w8,w135,w1,w0,w3],[w8,w2,w400,w0,w3],[w8,w2,w197,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_5 : LevelN true s6_T 4 s6_d_4_5 := levelStep_fast (nl := 207) (nx := s6_x_3) (decHints s6_P 174 [17320661851195904801,17996246603421182733,1004812869058805707,3598551564345728796,5702106674365698527,17694446054818157305,10318305637665509137,1564716573914098,2157230608990536619,2054168662823885752,14918206689258902735,8893749626320921088,6861795122700373283,3629638495178980305,11628069277695708539,5706704975942498034,11489231578403675951,18018679949139906741,1225060413991747955,10156076614016693599,6148316462519948351,12464133893193005519,2438969475667602383,11471]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_6 : List (List Nat) := [[w230,w2,w1,w46,w3],[w8,w18,w2,w1,w46],[w8,w2,w1,w0,w86],[w401,w2,w1,w0,w3],[w2,w1,w0,w86,w10],[w18,w2,w1,w46,w3],[w8,w37,w1,w0,w3],[w35,w2,w1,w171,w3],[w162,w2,w1,w0,w3],[w8,w62,w2,w1,w41],[w402,w2,w1,w0,w3],[w173,w2,w1,w0,w3],[w8,w111,w1,w0,w3],[w8,w2,w1,w0,w49],[w8,w2,w1,w165,w0],[w8,w85,w2,w1,w0],[w8,w85,w2,w0],[w8,w2,w112,w1,w0],[w2,w1,w0,w167,w3],[w30,w38,w2,w0,w3],[w38,w2,w1,w0,w10],[w403,w38,w2,w0,w3],[w38,w2,w0,w167,w3],[w173,w111,w1,w0,w3],[w217,w38,w2,w0,w3],[w38,w2,w0,w10],[w30,w2,w1,w74,w3],[w164,w2,w1,w0,w3],[w164,w2,w1,w0,w49],[w2,w1,w0,w49,w404],[w173,w2,w1,w0,w49],[w193,w2,w1,w74,w3],[w129,w2,w1,w0,w3],[w30,w133,w2,w1,w10],[w2,w128,w1,w0,w10],[w216,w2,w1,w0,w3],[w219,w54,w1,w0,w3],[w54,w1,w405,w0,w3],[w406,w54,w1,w0,w3],[w54,w407,w1,w0,w3],[w37,w1,w0,w3,w117],[w198,w2,w1,w0,w3],[w199,w1,w0,w3,w10],[w408,w2,w0,w3,w10],[w35,w409,w1,w0,w3],[w410,w2,w1,w0,w3],[w411,w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_6 : LevelN true s6_T 4 s6_d_4_6 := levelStep_fast (nl := 207) (nx := s6_x_3) (decHints s6_P 112 [1486714809656081615,15921384740924290719,1589548540534259407,3463218571873944896,6851478750891996499,6884301193382662448,17392848413961193972,7521008046411571045,4598421141285057310,2157576382869655564,17298611007736831914,17851039529679019840,17472310660211456649,9952377601382601590,2158120521289478623,8776445979]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4 : List (List Nat) := ((s6_d_4_0 ++ (s6_d_4_1 ++ s6_d_4_2)) ++ ((s6_d_4_3 ++ s6_d_4_4) ++ (s6_d_4_5 ++ s6_d_4_6)))
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append (LevelN_append s6_l_4_0 (LevelN_append s6_l_4_1 s6_l_4_2)) (LevelN_append (LevelN_append s6_l_4_3 s6_l_4_4) (LevelN_append s6_l_4_5 s6_l_4_6)))
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 431 = s6_d_4.length := by decide +kernel
def s6_d_5_0 : List (List Nat) := [[w168,w9,w2,w1,w0,w3],[w9,w2,w1,w0,w52,w3],[w2,w1,w0,w52,w3],[w34,w9,w2,w1,w0,w3],[w34,w2,w1,w0,w3],[w412,w9,w2,w1,w0,w3],[w9,w11,w2,w1,w0,w3],[w9,w2,w0,w3,w71],[w6,w9,w2,w1,w0,w3],[w6,w9,w2,w0,w3],[w9,w17,w2,w1,w0,w3],[w9,w17,w1,w0,w3],[w8,w9,w2,w1,w0,w3],[w30,w9,w2,w0,w3],[w9,w2,w1,w41,w0,w3],[w9,w2,w1,w0,w3,w10],[w18,w9,w2,w1,w0,w3],[w8,w1,w31,w0,w3],[w2,w1,w413,w3],[w53,w2,w1,w0,w3],[w53,w2,w1,w0],[w2,w1,w31,w41,w0,w3],[w2,w1,w31,w0,w3,w10],[w18,w2,w1,w31,w0,w3],[w9,w2,w1,w0,w3],[w2,w1,w0,w65,w3],[w2,w1,w0,w222,w3],[w15,w11,w2,w1,w0,w3],[w6,w91,w2,w1,w0,w3],[w15,w17,w2,w1,w0,w3],[w15,w1,w0,w3,w27],[w8,w15,w2,w1,w0,w3],[w8,w15,w1,w0,w3],[w15,w2,w44,w0,w3],[w6,w15,w2,w0,w3],[w15,w2,w1,w41,w0,w3],[w15,w2,w1,w0,w3,w10],[w18,w15,w2,w1,w0,w3],[w18,w91,w2,w1,w0,w3],[w6,w2,w1,w0,w3],[w2,w105,w0,w3],[w32,w2,w1,w0,w3],[w32,w1,w0,w3],[w2,w1,w0,w114,w3],[w2,w1,w0,w33],[w102,w2,w1,w3],[w11,w17,w2,w1,w0,w3],[w8,w11,w2,w1,w0,w3],[w8,w2,w96,w1,w0],[w11,w2,w96,w1,w0,w3],[w11,w2,w1,w0,w3,w71],[w6,w11,w2,w1,w0,w3],[w29,w11,w2,w1,w0,w3],[w11,w2,w1,w3,w10],[w8,w1,w0,w7,w3],[w2,w1,w0,w7,w21,w3],[w8,w2,w1,w0,w3,w71],[w39,w2,w1,w0,w3],[w39,w1,w0,w3],[w107,w2,w0,w3],[w2,w1,w0,w7,w3,w71],[w6,w2,w1,w0,w7,w3],[w29,w2,w1,w0,w7,w3],[w2,w1,w0,w7,w3,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_0 : LevelN true s6_T 5 s6_d_5_0 := levelStep_fast (nl := 431) (nx := s6_x_4) (decHints s6_P 1015 [8943574664737668284,2157958824122692348,13884791284446462380,11439669788593102327,72353491273630175,15122977726325250233,2160236024632786627,11497122204608808077,4675263543837728553,17438220385206204372,13887978185076743453,18070062243497762599,3683414499178147357,538709979902239199,1949126305119801361,3461314294399570705,16184127200695365905,3693230709177971409,15536694660518049551,2157286619248587514,15064664382593110348,17372441077721603710,1114314975448141777,11189424030030496189,4803156384877011,1089468552537456393,15071981797054995676,12843454667617595519,17428759007330307902,16117781755366153714,5777540344106320642,1098629763281049073,4690502169114133661,18109219366104756033,13699703380469035411,2162256815664931296,206890572348122610,14555194014834826762,17618071830547792353,17368979545189245408,3312418275089946125,17510327343892075200,9211817342943790769,17371141523580661522,3680249190138495277,16083123979573857903,5628920160593228001,17379111411404245271,17378812327151788333,72340353713356351,3684752783035075103,2512795370150294911,1205851796253322742,17591868528212979185,5693133709575652097,1232632984100610800,94298248901960415,18050150438941167536,1491593896849772868,12920628642064232927,3464485470138732820,3391513331569197083,17429296142389359668,5976809796647793891,3398820270244689455,18384502004941597451,16080995169621344036,12795555035995242290,17522954331811218098,2261639546228920132,2459773677645890802,2501541643661841649,17889105884567795704,13334578004955887633,16074392908498742018,4818583607659539266,5711740753205692413,3598943429081151478,3310253422635123244,2171263014129238805,17449161621886775695,17481268486938436276,4921309661699956699,11902437189020754655,10338281528517083071,16369192596710348024,11492680706399971569,8515733374941670902,9899720222181367439,3471161932080898783,4478305322309656670,3310676166135734367,2504246704404025318,15145029075079201022,17521869127122809315,5480304554943897368,2244412053973576210,16083291023153800436,3538129955504273088,3899891187488932145,3310200950572578099,2783159634983313285,10072597347631455,17475987394241786591,3310746674551514925,17974674518278991991,1004869862486794053,17549135746057568845,3326840170131354181,17392639416923451955,9016900443247271765,4819288167299842783,6130559515534260721,9430281842074915633,603420974733397003,17408088284524872415,72165289820626445,2157544810203247120,16130196009337821966,8745860697091339666,16111959717817480160,8638041390554380946,16153875224628945119,13826296232200330774,10583210219657571826,16077584532234957316,16073653771503145712,1004363148694712994,3310444810212930383,16083745009947434858,18199854346665945328,12770079005338500621,22]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_1 : List (List Nat) := [[w18,w2,w1,w0,w3,w71],[w2,w1,w113,w3],[w19,w2,w1,w0,w3],[w19,w2,w1,w0],[w34,w6,w2,w1,w0,w3],[w6,w2,w78,w1,w0,w3],[w69,w6,w2,w1,w0,w3],[w6,w56,w2,w1,w0,w3],[w56,w2,w1,w0,w3],[w77,w6,w2,w1,w0,w3],[w6,w2,w1,w0,w87,w3],[w2,w1,w0,w87,w3],[w35,w12,w2,w1,w0,w3],[w35,w2,w1,w0,w3],[w6,w2,w1,w67,w0,w3],[w6,w12,w2,w1,w0,w3],[w6,w109,w2,w1,w0,w3],[w6,w17,w2,w1,w0],[w6,w2,w1,w0,w3,w27],[w8,w6,w2,w1,w0,w3],[w8,w6,w2,w1,w0],[w6,w2,w44,w1,w0,w3],[w6,w2,w0,w21,w3],[w8,w12,w2,w1,w0,w3],[w8,w12,w1,w0,w3],[w6,w29,w2,w0],[w6,w2,w1,w0,w3,w10],[w6,w2,w1,w0,w10],[w6,w18,w2,w1,w0,w3],[w6,w50,w2,w1,w0],[w76,w2,w1,w0,w3],[w2,w1,w0,w75,w3],[w29,w109,w2,w1,w0,w3],[w8,w2,w1,w0,w3],[w134,w2,w1,w0,w3],[w2,w1,w0,w73,w3],[w17,w2,w44,w1,w0,w3],[w17,w2,w1,w0,w21,w3],[w8,w2,w44,w1,w0,w3],[w30,w17,w2,w1,w0,w3],[w18,w17,w2,w1,w0],[w48,w2,w1,w0,w3],[w2,w1,w0,w21,w3,w27],[w8,w2,w1,w0,w21,w3],[w30,w2,w1,w0,w3,w27],[w2,w1,w0,w21,w3,w10],[w2,w1,w0,w27,w10],[w18,w2,w1,w21,w3],[w18,w2,w1,w0,w3,w27],[w136,w2,w1,w0,w3],[w34,w8,w2,w1,w0,w3],[w8,w2,w1,w170,w0,w3],[w229,w8,w2,w1,w0,w3],[w8,w2,w88,w1,w0,w3],[w43,w2,w1,w0,w3],[w230,w8,w2,w1,w0,w3],[w8,w2,w1,w0,w46,w3],[w2,w1,w0,w46,w3],[w35,w8,w2,w1,w0,w3],[w8,w2,w1,w171,w0,w3],[w8,w62,w2,w1,w0,w3],[w8,w30,w2,w1,w0,w3],[w8,w2,w1,w41,w0],[w8,w2,w1,w0,w3,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_1 : LevelN true s6_T 5 s6_d_5_1 := levelStep_fast (nl := 431) (nx := s6_x_4) (decHints s6_P 1019 [16121248324986220016,17356630225471799008,18228233601530212109,16297966429501776095,17499349810940943889,2237714654699875237,3311701490226033775,2158754737635320266,2158070705105788688,5878006230114243904,16105711978396064497,18244076689274107649,13163743925014299450,16110213347544103665,259796666173751041,3583660992258187011,5132717757768465,2590996813891631793,16078764918428483372,16083475847968389649,17374310177894771906,3310447120934248927,3473070118365163836,14624264273647235776,17785523469735370754,16109971768615096605,44089296895539745,15068475218223485663,17679618221053723359,2157279057458098737,16082552120814809107,17587083567936685105,16135603557663456301,6786359694185399009,17368128936850881439,12906736102410260013,15212585471084081631,134851810652205535,17294670713267565343,4969397899997999901,16073614109746000207,8859481306381268241,4544605917841940976,16083216355497825010,4908346633143452225,15371690903315610271,18131322732846264137,15194901889352160285,17294808959635611425,15194909924016196379,4746515551634423593,4746513987717570032,15284650070221528570,16082959764706705887,17590480775822649042,13776496825562505763,17514855266198560245,3310499628179251485,2158750299524849503,17487202826806935365,2160513457522335594,2158034235042226161,17608793103775236213,15195095793527639821,16083396734946640419,17303356585663464993,17446853705560376093,16107862480045244245,16105439477033204289,13844963233916521041,2158665766888320770,3700651833444742100,2158115731616305631,5760936387658580949,16136166559941860344,17442442457395360515,13813344479733021,16082354491305619519,2160569894952630097,2158189599668433397,440773536193380485,1951135189331795728,4688571268971732736,2473428316947956209,16082373011803410876,229107175549431827,17428726177398382370,8948077143882149364,4701180988047956527,1242413372666175967,2383312529392787248,2268444462866702634,2599666743789005373,2157843106991304707,16085558104558530982,17448666774795922529,16129629291642278205,17379661570469343553,2765737049639088445,16114181221994114063,5751364155478323747,1155936494187372454,4463942170341061088,8498486011791269682,370385498935177951,8205408016602693641,8205536465074720952,392340530474778906,10327912779623841264,2161204312379875129,2158543858249564936,4465954407097954407,2260855407439454243,3728749572325860961,2584830885243579638,12817915405660217958,13255140598205070115,2994812516983927263,8655339263780320178,17500757247051895078,9358217616561637405,2157226610350235145,3737909556914806726,17931787663148465927,2602503429497595933,9358400989576502035,17929071837823657980,3755422906431166493,5971510443608166879,2160940429900517933,16096760009513554936,656951116456394704,16098966919336373035,17938842128400380305,6626399174681109199,15194964882722377521,16127739866115027254,17357785491499251011,17721935787762607917,3467192431189259325,18379036124348621329,5899488518314784396,16138682201169219890,1320748757022608947,16124843148646060511,10511134975476889074,1881924797333544190,6154201823217661251,17525002796705053247,6041893314441900988,17779954803987137503,5351709]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_2 : List (List Nat) := [[w8,w18,w2,w1,w0,w3],[w8,w18,w2,w1,w0],[w2,w414,w0,w3],[w38,w2,w1,w0,w3],[w38,w2,w0,w3],[w2,w1,w0,w74,w3],[w2,w1,w0,w49],[w415,w2,w1,w3],[w30,w133,w2,w1,w0,w3],[w30,w2,w1,w3,w10],[w2,w0,w416,w3],[w54,w2,w1,w0,w3],[w54,w1,w0,w3],[w37,w2,w1,w0,w3,w10],[w37,w2,w1,w0,w3],[w2,w1,w0,w3,w10,w117],[w35,w2,w1,w0,w3,w10],[w228,w2,w1,w0,w3,w10],[w135,w2,w1,w0,w3],[w66,w2,w1,w0,w3],[w2,w1,w0,w3,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_2 : LevelN true s6_T 5 s6_d_5_2 := levelStep_fast (nl := 431) (nx := s6_x_4) (decHints s6_P 361 [17406939304993843986,14930300369923949853,17434345443664404051,10343631398009919279,1288977277717119321,229195257879589438,18406738373700215088,11664074784200717373,18059961833752748344,4026532787608593725,16262249709842341363,6043815572790304567,4890643473749384688,16164527585687179534,16076476214442663457,2513045838670721713,17374385854065271070,6043660541666282269,14784932607902478397,4465129773376844255,17682221904244671173,9633726449284092477,2467411720818385438,16069027029338563107,1008756912362169955,17446436856097492886,11177363293039961405,2175769388286390751,2531619141526090210,16135545359984435998,4340553990143153,2451630636914851312,11461090692345229666,12186163905858753247,2160225140382117366,4467484930305028555,2440797332539207475,17519887709374209812,17743602767592207917,1299075118605197090,16129063086189310241,3571881686472993858,13429471803202385651,648341471821672982,17525110802191479007,4418558125265598237,12800060694563070803,3173739073704765462,9179439648]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5 : List (List Nat) := (s6_d_5_0 ++ (s6_d_5_1 ++ s6_d_5_2))
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := (LevelN_append s6_l_5_0 (LevelN_append s6_l_5_1 s6_l_5_2))
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 149 = s6_d_5.length := by decide +kernel
def s6_d_6 : List (List Nat) := [[w9,w2,w1,w0,w3],[w2,w1,w31,w0,w3],[w15,w2,w1,w0,w3],[w11,w2,w1,w0,w3],[w2,w1,w0,w7,w3],[w6,w2,w1,w0,w3],[w29,w2,w1,w0,w3],[w17,w2,w1,w0,w3],[w2,w1,w0,w21,w3],[w8,w2,w1,w0,w3],[w30,w2,w1,w0,w3],[w2,w1,w41,w0,w3],[w2,w1,w0,w3,w10],[w18,w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 149) (nx := s6_x_5) (decHints s6_P 657 [18155351236282486784,5256702679260841615,13911619322894077020,942009744115978006,1031228642377183628,9002093159502382751,14848387663843743920,1360356407149335020,2166336574212619553,5553408385826814195,77118646546837775,2797158117969152,13897853496543215664,12687782753200049173,17714363024618053132,184911596955312729,2171035449294151458,15050803329128255711,15065141160322209478,18090721792529378585,2462940280613769169,2409980921473258737,1360332356372526143,8031599765893288559,2755958012534390746,8006866740630855583,17416260645976921595,4554046593985016262,7999506124577382186,17999410000506650669,8053548607551307200,9153954229542406143,3593928582061053681,4554124119153524655,8015855515043168270,1139676650905141248,4026251323868384752,3472331617563721647,1230101932684752303,12617347136800001037,17834087334517346576,3331607223236292637,16087968706203758671,9155818111749860336,144204377177930743,18050181337750536078,2233788727654937107,17308174268880859137,17461299157502783554,1362333524794101602,12471609971202693905,2167130778100527601,3402275338523215859,17883569686579205119,15776423970119753618,2513239618285928464,2158101682254311904,5693097357441355779,2458404912115971313,1582187669811769215,2788346037766591010,2315452203732770337,2680168599810678927,3324187757187636768,17730408893070324259,3467198042379312141,10589175639676551647,10310181290097240819,4586900939819954673,11494861870184144369,9203665761541755646,2452859825540947712,13038503747799364131,17501765635296854562,8006880134461909800,4057499118170600230,3710902266016976674,13282]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 14 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 14) (nx := s6_x_6) (decHints s6_P 24 [13263044127086099483,13541565397086567882,2133453248206334989,2079]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 499344228072949486
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64,128,512,1024]
def s7_QM : List Nat := [1,16,256,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 17074024013932732
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,7,11,13,21],[0,6,9,10,12,17,23,27,29])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,128,2048,8192,2097152]
def s8_QM : List Nat := [1,64,512,1024,4096,131072,8388608,134217728,536870912]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 511 5 9 512 68853957121 35184372088831 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [736]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 3097397906265352956
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,64,128,512,2048,8192]
def s9_QM : List Nat := [1,2,256,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [36832]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 12154296205382040576
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,8,[1,3,2,4],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,8,[1,3,2,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[10,12,15,18,19,21,23,27],[2,4,7,8,14,17,20,26,28])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1024,4096,32768,262144,524288,2097152,8388608,134217728]
def s10_QM : List Nat := [4,16,128,256,16384,131072,1048576,67108864,268435456]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_8 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [94176]) s10_cfg (LevelN_nil true s10_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 2170205185142300190
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16]
def s11_QM : List Nat := [1,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,3,1,2,5]]
def s11_d_1 : List (List Nat) := [[w31,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w2,w31,w0],[w31,w0],[w15,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 3 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 3) (nx := s11_x_2) (decHints s11_P 5 [274960]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 10272304543006887566
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,128]
def s12_QM : List Nat := [1,16,32,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 3169456599831686140
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(12297829382473034410,5,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[1,2,0],true)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(1,[(0,0,2)]),(2,[]),(1,[(0,0,1)]),(1,[]),(3,[(0,0,2)]),(4,[]),(2,[(1,0,1)]),(3,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[1]],[2,3,4,5,6,7,8,9,11,13],[0,1,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,256,512,2048,8192]
def s13_QM : List Nat := [1,2,1024,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 10 10 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,5,1,7,9,10,8,2,12,11,14,15,0,4,6,18],[13]]
def s13_d_2 : List (List Nat) := [[w231,w44,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [27]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w231,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 1 [5]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w17,w1,w0,w21,w3],[w48,w1,w0,w21,w3],[w50,w2,w1,w21,w3],[w2,w1,w0,w417,w3],[w418,w2,w1,w0,w3],[w2,w1,w419,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 11 [35193250056018]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 6 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w17,w1,w0,w3],[w2,w1,w0,w21,w3],[w50,w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 6) (nx := s13_x_4) (decHints s13_P 60 [7016102132021462498,4747186558703145572,190054674761822529,4936847084023230752,1091]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 3 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 3) (nx := s13_x_5) (decHints s13_P 17 [798003656881362656,33844]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 264493620976659340
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,7,[0,3,4,1],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,7,[0,3,4,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,7,11,13,19,25],[0,5,6,10,12,18,27,29])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,128,2048,8192,524288,33554432]
def s14_QM : List Nat := [1,32,64,1024,4096,262144,134217728,536870912]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 6 8 256 1103823438081 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_7 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [94176]) s14_cfg (LevelN_nil true s14_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 3073753647438899880
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,128,512,2048,8192]
def s15_QM : List Nat := [1,2,4,16,64,256,1024,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [53216]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 7989507649167191776
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,4,[2,3,0],false) := mkSlice (w := 2) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,4,[2,3,0],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,4,[2,3,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[]),(1,[(2,0,2)]),(2,[]),(1,[]),(2,[(0,0,2)]),(3,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[0,1,0,2,1],[1,0,2,1],[2],[1,0,2,1,0],[0,2],[0,1,0,2,1,0],[0]],[5,6,7,9,10,11,13,14],[0,1,2,3,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,64,128,512,1024,2048,8192,16384]
def s16_QM : List Nat := [1,2,4,8,16,256,4096,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 7 7 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[6,4,1,3,7,0,8,5,18,2,16,19,24,29,15,33],[10,14,22,11]]
def s16_d_2 : List (List Nat) := [[w232,w31,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 1 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w232,w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 1) (nx := s16_x_2) (decHints s16_P 1 [4]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w168,w2,w1,w0,w3],[w54,w2,w1,w0,w3],[w32,w2,w1,w0,w3],[w11,w17,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 7 [118724133]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 4 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w9,w2,w1,w0,w3],[w11,w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (decHints s16_P 41 [7655949411287042,3691544504818470944,509329361216753739]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 2 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 2) (nx := s16_x_5) (decHints s16_P 24 [2859838999517069828,1312299362337]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 499599254641110752
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,6,[2,1,3,4],false),(1080880403494997760,4,[0,1,4],false),(18374686483949813760,4,[0,1,2],false),(18374966859414961920,5,[0,1,2,4],false),(1085086035472220160,4,[0,1,3],false),(18446462603027742720,5,[0,1,2,3],false),(1085102592571150095,7,[0,1,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,6,[2,0,3,4],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(1,2,3)]),(1,[(0,2,3),(1,2,3)]),(2,[]),(3,[]),(4,[]),(0,[(2,2,3),(1,4,1)]),(1,[(2,2,3),(1,4,0)]),(5,[]),(6,[]),(0,[(0,2,3)]),(1,[(0,2,3)]),(0,[]),(1,[]),(7,[(0,2,3)]),(8,[]),(9,[]),(7,[]),(0,[(1,2,3)]),(1,[(1,2,3)]),(0,[(2,2,3)]),(1,[(2,2,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[3]],[5,6,9,10,11,13,14,17,18,19,21,22,25,26],[1,2,4,8,27,29,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [32,64,512,1024,2048,8192,16384,131072,262144,524288,2097152,4194304,33554432,67108864]
def s17_QM : List Nat := [2,4,16,256,134217728,536870912,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 21 21 127 14 7 128 (ofL [72624976668147841,2164392968]) (ofL [1152921504606846975,274877906943]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[4,8,2,3,16,7,11,12,14,15,13,9,10,21,0,1],[5,6,17,18,22,19,20,23,26]]
def s17_d_6 : List (List Nat) := [[w2,w1,w0,w40,w22],[w2,w1,w420,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 50 [16149400161791724347,3315179419229953569,3595397917912531714,2167113443388035874,132207141]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 2 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w2,w1,w0,w40,w3,w4],[w2,w1,w0,w3,w4,w22],[w42,w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 2) (nx := s17_x_6) (decHints s17_P 195 [7142904387525614347,11687143604940399475,1382609017705300778,11674177559288037937,1346908345686364946,16149390083340349441,135794498279054865,2164269930810302750,3102982359461659105,1735600094319744480,4747246254756993305,3151037299790197012,226677645373354581,78019223395361072,286]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 3 = s17_d_7.length := rfl
def s17_d_8 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 3) (nx := s17_x_7) (decHints s17_P 30 [5145194793015735926,12877450053582100510,900281]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 656030484812968
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,8,[0,2,3,4],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,8,[0,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[3,5,10,12,17],[1,2,4,8,11,16,19,21,25,28])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,1024,4096,131072]
def s18_QM : List Nat := [2,4,16,256,2048,65536,524288,2097152,33554432,268435456]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 5 10 1024 1100586419201 1125899906842623 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_8 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [114656]) s18_cfg (LevelN_nil true s18_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 615491903404288672
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s19_B s13_B s13_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[5,9,15,23,27],[1,4,21,25,26,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32,512,32768,8388608,134217728]
def s19_QM : List Nat := [2,16,2097152,33554432,67108864,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 5 6 64 17043521 1073741823 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [135136]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 12154274953883855020
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 9871478060044159230
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s21_B s12_B s12_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[1,2,3,4,5,6,7,11,15],[0,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,2048,32768]
def s21_QM : List Nat := [1,256,512,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [992]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 615313688031266954
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s22_B s12_B s12_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,3,7,11],[0,2,4,5,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,128,2048]
def s22_QM : List Nat := [1,4,16,32,64,256,512,1024,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w2,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [992]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12442509728149187756
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,128]
def s23_QM : List Nat := [1,2,16,64]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 15 4 4 16 4369 65535 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_2 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 3 := lowSearch s23_B s23_l_2 (by decide +kernel)

def s24_T : Nat := 47473252786284716
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,5,[3,4,2,0],true) := mkSlice (w := 2) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(14757395258967641292,5,[3,4,2,0],true),(1085102592571150095,5,[1,0,3,4],false),(281470681808895,4,[0,1,2,3],false),(1095216660735,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[3],[]],[2,3,11,13,19,21],[0,4,6,9,10,17,18,20,29])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,2048,8192,524288,2097152]
def s24_QM : List Nat := [1,16,64,512,1024,131072,262144,1048576,536870912]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 5 5 511 6 9 512 35253226045953 18014398509481983 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,2,0,3,5,7,6,8,4]]
def s24_d_4 : List (List Nat) := [[w2,w1,w0,w3,w421]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w2,w1,w0,w3,w27,w4],[w422,w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 1) (nx := s24_x_4) (decHints s24_P 2 [36]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 2 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 2) (nx := s24_x_5) (decHints s24_P 23 [16156456020080464352,55535505694737]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 264493603796790152
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[3,7,8,9,11,13,16,17,19,21,25],[0,1,2,5,10,12,20,27,29])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,128,256,512,2048,8192,65536,131072,524288,2097152,33554432]
def s25_QM : List Nat := [1,2,4,32,1024,4096,1048576,134217728,536870912]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 511 11 9 512 (ofL [18049651735527937,1075843080]) (ofL [1152921504606846975,549755813887]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [102368]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 2953512533266070528
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,26,27),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s26_B s16_B s16_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[10,12,18,20,23,27,29],[2,4,7,8,16,26,28,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [1024,4096,262144,1048576,8388608,134217728,536870912]
def s26_QM : List Nat := [4,16,128,256,65536,67108864,268435456,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 7 8 256 282578800148737 72057594037927935 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_7 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [110560]) s26_cfg (LevelN_nil true s26_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 614928953450736288
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s27_B s9_B s9_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[5,9,15,23,27],[1,4,21,25,26,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [32,512,32768,8388608,134217728]
def s27_QM : List Nat := [2,16,2097152,33554432,67108864,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 5 6 64 17043521 1073741823 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w2,w1,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [135136]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 5498134284197362176
def s28_R : List Nat := [0,1,2,3,4,5]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,25,27),(2,8,12),(3,1,9),(4,1,17),(5,9,41)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (23925373025976320,4,[1,2,5],false) := mkSlice (w := 16) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (286331153,4,[2,3,4],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (144680345676153346,4,[3,4,5],false) := mkSlice (w := 1) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (14757170082422194176,6,[5,3,0,2],false) := mkSlice (w := 18) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (4785147619639313,4,[4,2,5],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (2290649224,4,[3,4,2],false) := mkSlice (w := 3) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (57420895262343168,5,[0,2,5],false) := mkSlice (w := 18) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (1229764173535182848,4,[2,5,3],false) := mkSlice (w := 16) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (224300372118528,5,[0,2,5],false) := mkSlice (w := 10) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (14699973487531969536,6,[5,4,0,2],false) := mkSlice (w := 10) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (1229782938247303441,8,[2,4,5,3],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (12297829382473034410,6,[1,3,4,5,2],false) := mkSlice (w := 1) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (9259542123273814144,4,[3,4,5],false) := mkSlice (w := 7) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (2314885530818453536,4,[3,4,5],false) := mkSlice (w := 5) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_14 : SliceProp true s28_R s28_T (280375465148160,6,[1,0,2,5],false) := mkSlice (w := 8) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_15 : SliceProp true s28_R s28_T (1157442765409226768,4,[3,4,5],false) := mkSlice (w := 4) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_16 : SliceProp true s28_R s28_T (17361641481138401520,6,[1,3,4,5,0],false) := mkSlice (w := 4) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_17 : SliceProp true s28_R s28_T (6148914691236517205,9,[1,2,5,4,3],false) := mkSlice (w := 0) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_18 : SliceProp true s28_R s28_T (1085102592571150095,9,[1,0,5,4,3],false) := mkSlice (w := 0) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_19 : SliceProp true s28_R s28_T (18446462603027742720,8,[1,5,3,0,2],false) := mkSlice (w := 16) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_20 : SliceProp true s28_R s28_T (14757395258967641292,9,[3,4,5,0,2],false) := mkSlice (w := 2) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_21 : SliceProp true s28_R s28_T (217020518514230019,8,[0,4,5,3],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_22 : SliceProp true s28_R s28_T (3689348814741910323,9,[4,0,2,3,5],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_23 : SliceProp true s28_R s28_T (57421771435671756,6,[4,0,2,5],false) := mkSlice (w := 2) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_24 : SliceProp true s28_R s28_T (225176545447116,6,[3,0,2,5],false) := mkSlice (w := 2) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_25 : SliceProp true s28_R s28_T (3435973836,7,[0,2,3,4],false) := mkSlice (w := 2) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_26 : SliceProp true s28_R s28_T (71777214294589695,8,[4,1,0,2,5],false) := mkSlice (w := 0) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_27 : SliceProp true s28_R s28_T (18446744069414584320,7,[1,4,3,0,2],false) := mkSlice (w := 32) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_28 : SliceProp true s28_R s28_T (71776119077928960,7,[1,0,2,5],false) := mkSlice (w := 16) s28_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_29 : SliceProp true s28_R s28_T (18374966859414961920,7,[1,5,4,0,2],false) := mkSlice (w := 8) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_30 : SliceProp true s28_R s28_T (4294967295,8,[1,0,2,3,4],false) := mkSlice (w := 0) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_31 : SliceProp true s28_R s28_T (281470681808895,7,[3,1,0,2,5],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_32 : SliceProp true s28_R s28_T (844437815230467,4,[4,0,5],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_33 : SliceProp true s28_R s28_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_34 : SliceProp true s28_R s28_T (217017207094444032,4,[0,5,3],false) := mkSlice (w := 16) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_35 : SliceProp true s28_R s28_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(23925373025976320,4,[1,2,5],false),(286331153,4,[2,3,4],false),(144680345676153346,4,[3,4,5],false),(14757170082422194176,6,[5,3,0,2],false),(4785147619639313,4,[4,2,5],false),(2290649224,4,[3,4,2],false),(57420895262343168,5,[0,2,5],false),(1229764173535182848,4,[2,5,3],false),(224300372118528,5,[0,2,5],false),(14699973487531969536,6,[5,4,0,2],false),(1229782938247303441,8,[2,4,5,3],false),(12297829382473034410,6,[1,3,4,5,2],false),(9259542123273814144,4,[3,4,5],false),(2314885530818453536,4,[3,4,5],false),(280375465148160,6,[1,0,2,5],false),(1157442765409226768,4,[3,4,5],false),(17361641481138401520,6,[1,3,4,5,0],false),(6148914691236517205,9,[1,2,5,4,3],false),(1085102592571150095,9,[1,0,5,4,3],false),(18446462603027742720,8,[1,5,3,0,2],false),(14757395258967641292,9,[3,4,5,0,2],false),(217020518514230019,8,[0,4,5,3],false),(3689348814741910323,9,[4,0,2,3,5],false),(57421771435671756,6,[4,0,2,5],false),(225176545447116,6,[3,0,2,5],false),(3435973836,7,[0,2,3,4],false),(71777214294589695,8,[4,1,0,2,5],false),(18446744069414584320,7,[1,4,3,0,2],false),(71776119077928960,7,[1,0,2,5],false),(18374966859414961920,7,[1,5,4,0,2],false),(4294967295,8,[1,0,2,3,4],false),(281470681808895,7,[3,1,0,2,5],false),(844437815230467,4,[4,0,5],false),(168430090,4,[1,3,4],false),(217017207094444032,4,[0,5,3],false),(1347440720,4,[1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_35
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,2,3),(0,2,3)]),(4,[]),(5,[]),(6,[(1,0,1),(0,0,1)]),(7,[]),(8,[(0,0,1),(1,0,1)]),(9,[(0,2,3),(1,2,3)]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(13,[(1,1,2)]),(15,[]),(16,[]),(17,[]),(14,[(0,1,2),(1,1,2)]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(9,[]),(23,[]),(24,[]),(25,[]),(26,[]),(13,[(2,1,2)]),(27,[(1,3,4)]),(28,[]),(28,[(1,1,2)]),(29,[(1,3,4)]),(14,[(1,1,2)]),(30,[]),(29,[]),(31,[]),(27,[]),(28,[(3,2,3),(2,4,1)]),(10,[(2,0,3),(0,4,1)]),(28,[(1,1,3),(1,4,2)]),(29,[(2,1,4),(1,5,3)]),(29,[(2,1,3),(1,5,4)]),(28,[(1,1,2),(2,4,3)]),(10,[(2,0,3),(3,4,1)]),(31,[(3,3,4),(1,5,2)]),(31,[(3,2,4),(1,5,3)]),(10,[(0,0,1),(1,4,3)]),(27,[(1,1,2)]),(27,[(2,1,2)]),(19,[(2,1,4),(2,5,3)]),(10,[(2,1,3),(0,0,1)]),(19,[(1,1,3),(1,5,4)]),(14,[(3,2,3),(1,4,1)]),(14,[(3,1,3),(1,4,2)]),(19,[(1,3,4),(0,5,1)]),(28,[(1,1,2),(0,4,3)]),(30,[(0,3,4)]),(30,[(1,3,4)]),(26,[(1,2,3),(3,5,4)]),(24,[(1,1,2)]),(9,[(1,2,3)]),(8,[]),(26,[(1,2,3),(1,5,4)]),(27,[(0,1,2)]),(32,[]),(26,[(1,2,3),(0,5,4)]),(33,[]),(19,[(1,3,4),(2,5,1)]),(28,[(3,2,3),(1,4,1)]),(28,[(3,1,3),(1,4,2)]),(34,[]),(3,[]),(31,[(3,3,4)]),(25,[(0,2,3)]),(26,[(3,3,4),(1,5,2)]),(27,[(3,3,4)]),(25,[(1,2,3)]),(35,[]),(18,[(1,3,4),(2,5,2)]),(27,[(2,3,4)]),(9,[(2,0,2),(1,4,3)]),(17,[(0,1,4),(1,5,2)]),(26,[(1,2,3)]),(17,[(1,2,4),(0,5,1)]),(26,[(1,2,3),(2,5,4)]),(18,[(1,1,4),(0,5,3)]),(17,[(2,3,4),(0,5,1)]),(18,[(2,3,4),(0,5,1)]),(17,[(2,1,4),(3,5,3)]),(18,[(2,1,4),(3,5,3)]),(17,[(2,1,4),(1,5,2)]),(17,[(2,1,2),(2,5,4)]),(17,[(2,1,4),(1,1,2)]),(10,[(2,0,3)]),(17,[(2,1,2),(2,1,4)]),(18,[(2,1,4),(1,1,2)]),(17,[(3,1,4),(1,5,3)]),(19,[(1,3,4)]),(17,[(3,1,4),(3,5,3)]),(17,[(0,1,3),(1,5,4)]),(18,[(0,1,3),(1,5,4)]),(17,[(0,1,3),(1,5,2)]),(17,[(3,2,3),(3,5,1)]),(17,[(2,1,2),(0,5,3)]),(17,[(0,1,3),(1,1,2)]),(10,[(0,0,1)]),(17,[(2,1,2),(0,1,3)]),(18,[(0,1,3),(1,1,2)]),(17,[(0,1,3),(1,3,4)]),(17,[(2,3,4),(0,1,3)]),(18,[(2,3,4),(0,1,3)]),(17,[(2,1,3),(1,5,2)]),(17,[(3,1,3),(1,5,4)]),(17,[(0,1,2),(1,5,4)]),(17,[(0,1,2),(3,5,3)]),(17,[(0,1,2),(0,3,4)]),(17,[(0,1,2),(1,3,4)]),(17,[(3,3,4),(0,1,2)]),(27,[(3,1,2)]),(30,[(2,3,4)]),(17,[(2,3,4),(0,1,2)]),(30,[(3,3,4)]),(18,[(0,3,4),(1,1,2)]),(18,[(0,3,4),(3,1,2)]),(17,[(0,3,4),(3,1,2)]),(18,[(1,3,4),(1,1,2)]),(18,[(1,3,4),(3,1,2)]),(17,[(1,3,4),(3,1,2)]),(18,[(3,3,4),(1,1,2)]),(18,[(3,3,4),(3,1,2)]),(23,[(1,1,2)]),(17,[(3,3,4),(3,1,2)]),(18,[(2,3,4),(1,1,2)]),(18,[(2,3,4),(3,1,2)]),(10,[(2,1,3)]),(17,[(2,3,4),(3,1,2)]),(17,[(1,1,2),(0,5,4)]),(18,[(1,1,2),(2,5,4)]),(18,[(1,1,2),(0,5,3)]),(17,[(1,1,2),(2,5,3)]),(22,[(2,0,3)]),(17,[(2,1,2),(0,3,4)]),(17,[(2,1,2),(1,3,4)]),(17,[(2,1,2),(3,3,4)]),(17,[(2,1,2),(2,3,4)]),(18,[(2,1,2),(0,3,4)]),(10,[(2,0,2)]),(18,[(2,1,2),(1,3,4)]),(18,[(2,1,2),(3,3,4)]),(18,[(2,3,4)]),(18,[(2,1,2),(2,3,4)]),(17,[(3,1,2),(1,5,4)]),(17,[(3,1,2),(3,5,3)]),(17,[(0,3,4),(1,1,2)]),(17,[(1,3,4),(1,1,2)]),(17,[(3,3,4),(1,1,2)]),(17,[(2,3,4),(1,1,2)]),(17,[(0,3,4),(3,5,1)]),(18,[(0,3,4),(3,5,1)]),(17,[(0,3,4),(1,5,2)]),(18,[(0,3,4),(1,5,2)]),(17,[(1,3,4),(0,5,1)]),(18,[(1,3,4),(0,5,1)]),(17,[(1,3,4),(2,5,1)]),(17,[(3,2,3),(1,3,4)]),(17,[(1,3,4),(0,5,2)]),(17,[(1,3,4),(2,5,2)]),(17,[(3,3,4),(3,5,1)]),(17,[(3,3,4),(1,5,2)]),(17,[(1,2,4),(3,5,3)]),(18,[(2,3,4),(2,5,2)]),(28,[(3,1,2)]),(17,[(3,2,3),(2,3,4)]),(18,[(3,2,3),(2,3,4)]),(18,[(0,2,4),(1,5,1)]),(17,[(0,2,4),(3,5,1)]),(17,[(0,2,4),(1,5,3)]),(17,[(0,2,4),(3,5,3)]),(17,[(1,2,4)]),(21,[(1,2,3)]),(10,[(1,2,3)]),(6,[]),(10,[(1,2,3),(0,4,0)]),(17,[(1,2,4),(0,5,3)]),(18,[(1,2,4),(0,5,3)]),(17,[(3,2,4),(3,5,1)]),(17,[(2,2,4),(3,5,3)]),(17,[(0,2,3),(1,5,4)]),(17,[(1,2,3),(0,5,1)]),(10,[(2,1,2),(3,4,0)]),(17,[(3,2,3),(1,5,4)]),(18,[(3,2,3),(1,5,4)]),(18,[(2,2,3),(1,5,1)]),(17,[(2,2,3),(3,5,1)]),(28,[(1,2,3)]),(26,[(3,2,4),(1,5,3)]),(28,[(3,2,3)]),(29,[(2,1,3)]),(26,[(1,3,4)]),(26,[(3,3,4)]),(19,[(2,1,3)]),(28,[(1,1,3)]),(29,[(2,1,4)]),(26,[(1,2,4),(2,5,3)]),(19,[(1,1,3),(2,5,4)]),(29,[(1,1,3)]),(25,[(2,2,3)]),(25,[(3,2,3)]),(28,[(3,1,3)]),(9,[(2,0,2)]),(29,[(3,3,4)]),(14,[(3,1,2)]),(29,[(2,3,4)]),(31,[(2,2,3)]),(14,[(2,1,2)]),(17,[(0,1,4)]),(17,[(2,1,4)]),(18,[(1,1,4)]),(18,[(3,1,4)]),(20,[(1,3,4)]),(17,[(3,1,4)]),(18,[(2,1,4)]),(17,[(1,1,4)]),(17,[(0,1,3)]),(18,[(0,1,3)]),(18,[(1,1,3)]),(18,[(3,1,3)]),(17,[(3,1,3)]),(17,[(2,1,3)]),(17,[(1,1,3)]),(17,[(0,1,2)]),(18,[(1,1,2)]),(18,[(3,1,2)]),(17,[(3,1,2)]),(17,[(2,1,2)]),(18,[(2,1,2)]),(17,[(1,1,2)]),(17,[(0,3,4)]),(10,[(0,1,3)]),(18,[(0,3,4)]),(17,[(3,3,4)]),(17,[(2,3,4)]),(17,[(1,3,4)]),(10,[(1,1,3)]),(18,[(1,3,4)]),(10,[(3,1,3)]),(18,[(3,3,4)]),(17,[(0,2,4)]),(17,[(3,2,4)]),(18,[(1,2,4)]),(22,[(1,3,4)]),(17,[(2,2,4)]),(17,[(0,2,3)]),(17,[(3,2,3)]),(17,[(1,2,3)]),(18,[(1,2,3)]),(10,[(2,1,2)]),(18,[(3,2,3)]),(22,[(2,0,4)]),(17,[(2,2,3)]),(19,[(1,1,3)]),(28,[(2,2,3)]),(21,[(0,1,3)]),(21,[(1,1,3)]),(21,[(3,1,3)]),(21,[(2,1,3)]),(22,[(0,0,3),(1,5,4)]),(18,[(3,2,3),(1,3,4)]),(18,[(1,3,4),(0,5,2)]),(22,[(1,0,3),(2,5,4)]),(18,[(3,3,4),(1,5,2)]),(18,[(0,2,4),(1,5,3)]),(18,[(0,2,4),(3,5,3)]),(18,[(2,2,4),(3,5,3)]),(18,[(0,2,3),(1,5,4)]),(22,[(0,0,3)]),(22,[(1,0,3)]),(22,[(3,0,3)]),(18,[(0,2,4)]),(22,[(2,3,4)]),(18,[(3,2,4)]),(18,[(2,2,4)]),(18,[(0,2,3)]),(22,[(1,0,4)]),(18,[(2,2,3)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[],[0,1,0]],[9,12,14,15,17,19,20,22,23,27,30,42,43,46,48,50,51,54,58,59,62],[0,1,4,6,8,10,16,18,24,25,26,28,31,32,34,35,38,40,41,44,47,49,52,55,56,63])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [512,4096,16384,32768,131072,524288,1048576,4194304,8388608,134217728,1073741824,4398046511104,8796093022208,70368744177664,281474976710656,1125899906842624,2251799813685248,18014398509481984,288230376151711744,576460752303423488,4611686018427387904]
def s28_QM : List Nat := [1,2,16,64,256,1024,65536,262144,16777216,33554432,67108864,268435456,2147483648,4294967296,17179869184,34359738368,274877906944,1099511627776,2199023255552,17592186044416,140737488355328,562949953421312,4503599627370496,36028797018963968,72057594037927936,9223372036854775808]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 288 288 67108863 21 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,18014398777917444,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,63]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[11,2,17,5,39,37,38,16,29,21,32,36,4,14,7,18],[1,20,13,25,28,0,27,80,69,67,22,24,12,10,35,73],[33,100,26,34,85,60,59,23,199,31,124,204,202,50,152,122],[64,51,263,66,74,54,63,65,71,121,256,77,62,137,244,247],[70,87,72,181,240,252,197,206,245,169,219,226,207,243,234,183],[242,58,68,57,211,128,203,249,290,311,42,52,143,236,241,246],[295,297,298,301,61,76,81,299,305,309,310,312,313,325,330,363],[125,131,135,220,228,248,260,289,291,292,296,302,304,308,314,321],[331,338,345,346,40,360,79,163,266,288,9,293,300,303,19,315],[316,317,323,324,334,335,337,342,344,347,354,362,182,272,294,306],[319,320,326,327,329,332,333,336,339,340,45,350,355,356,357,365],[373,374,86,105,130,162,166,379,201,224,227,251,257,307,318,322],[328,341,343,348,349,351,358,361,368,78,375,378,380,383,96,108],[127,134,138,223,230,235,8,352,353,364,366,367,369,372,376,381],[149,385,172,174,390,175,392,186,193,222,253,278,279,280,409,411],[431,359,458,370,371,164,384,386,387,173,391,176,185,187,393,394],[395,194,403,404,212,216,250,254,255,258,259]]
def s28_d_4 : List (List Nat) := [[w233,w3,w4,w5,w16],[w14,w233,w3,w4,w5],[w13,w20,w3,w57,w5],[w28,w423,w7,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 4 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w79,w13,w3,w4,w5,w16],[w14,w79,w13,w3,w4,w5],[w13,w3,w80,w4,w5,w16],[w14,w13,w3,w80,w4,w5],[w14,w19,w13,w3,w4,w97],[w19,w13,w3,w137,w4,w5],[w13,w3,w81,w4,w5,w16],[w14,w13,w3,w81,w4,w5],[w14,w13,w20,w3,w4,w47],[w13,w7,w3,w22,w5,w47],[w25,w13,w7,w3,w5,w47],[w138,w13,w20,w3,w4,w5],[w13,w20,w3,w22,w5,w16],[w11,w1,w20,w3,w57,w5],[w25,w13,w20,w3,w5,w16],[w14,w13,w20,w3,w22,w5],[w14,w25,w13,w20,w3,w5],[w424,w2,w1,w0,w3,w4],[w13,w7,w3,w139,w4,w5],[w118,w13,w7,w3,w4,w5],[w13,w26,w23,w3,w4,w5],[w24,w13,w23,w7,w3,w4],[w45,w13,w3,w4,w5,w16],[w45,w234,w1,w3,w4,w5],[w119,w13,w7,w3,w4,w5],[w13,w26,w3,w4,w5,w16],[w234,w1,w26,w3,w4,w5],[w13,w7,w3,w4,w57,w5],[w13,w82,w3,w4,w5,w16],[w14,w45,w13,w3,w4,w5],[w14,w13,w26,w3,w4,w5],[w14,w13,w82,w3,w4,w5],[w13,w7,w3,w174,w4,w5],[w175,w1,w7,w3,w4,w72],[w28,w13,w7,w3,w4,w72],[w13,w140,w7,w3,w4,w5],[w175,w1,w26,w3,w4,w5],[w28,w13,w26,w3,w4,w5],[w24,w175,w1,w7,w3,w4],[w24,w28,w13,w7,w3,w4],[w2,w1,w0,w3,w425,w4],[w13,w110,w7,w3,w4,w5],[w13,w141,w26,w3,w4,w5],[w426,w2,w1,w0,w3,w4],[w13,w26,w3,w4,w5,w142],[w427,w1,w26,w3,w4,w5],[w143,w13,w26,w3,w4,w5],[w428,w1,w26,w3,w4,w5],[w144,w13,w26,w3,w4,w5],[w13,w58,w7,w3,w22,w5],[w13,w59,w7,w3,w4,w5],[w24,w13,w7,w89,w3,w4],[w24,w429,w1,w7,w3,w4],[w24,w13,w59,w7,w3,w4],[w13,w145,w7,w3,w4,w5],[w13,w146,w7,w3,w4,w5],[w25,w13,w58,w7,w3,w5],[w147,w13,w7,w3,w4,w5],[w13,w148,w7,w3,w4,w5],[w430,w2,w1,w3,w4,w5],[w431,w1,w0,w3,w4,w5],[w24,w432,w2,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 4) (nx := s28_x_4) (decHints s28_P 71 [12347714528642554795,6921455500434209855,3723258435335043761,17415907528465398547,17652632036446378937,13627880320949009311,17416459569310445843,17562560043364858835,13519793964178160569,993113011]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 62 = s28_d_5.length := by decide +kernel
def s28_d_6_0 : List (List Nat) := [[w79,w11,w1,w3,w4,w5,w16],[w14,w79,w11,w1,w3,w4,w5],[w11,w1,w3,w80,w4,w5,w16],[w14,w11,w1,w3,w80,w4,w5],[w14,w19,w11,w1,w3,w4,w97],[w19,w11,w1,w3,w137,w4,w5],[w11,w1,w3,w81,w4,w5,w16],[w14,w11,w1,w3,w81,w4,w5],[w14,w11,w1,w20,w3,w4,w47],[w2,w1,w0,w23,w3,w22,w47],[w25,w2,w1,w0,w23,w3,w47],[w11,w1,w7,w3,w22,w5,w47],[w25,w11,w1,w7,w3,w5,w47],[w118,w2,w1,w0,w20,w3,w5],[w138,w11,w1,w20,w3,w4,w5],[w11,w1,w20,w3,w22,w5,w16],[w2,w1,w0,w20,w3,w57,w5],[w25,w11,w1,w20,w3,w5,w16],[w14,w11,w1,w20,w3,w22,w5],[w14,w25,w11,w1,w20,w3,w5],[w120,w2,w1,w0,w40,w3,w4],[w120,w2,w1,w0,w3,w4,w22],[w42,w120,w2,w1,w0,w3,w4],[w25,w120,w2,w1,w0,w3,w4],[w2,w1,w0,w3,w139,w4,w16],[w118,w2,w1,w0,w3,w4,w16],[w2,w1,w0,w23,w3,w4,w57],[w11,w1,w7,w3,w139,w4,w5],[w118,w11,w1,w7,w3,w4,w5],[w11,w1,w26,w23,w3,w4,w5],[w24,w11,w1,w23,w7,w3,w4],[w45,w11,w1,w3,w4,w5,w16],[w119,w11,w1,w7,w3,w4,w5],[w11,w1,w26,w3,w4,w5,w16],[w64,w2,w1,w26,w3,w4,w5],[w11,w1,w7,w3,w4,w57,w5],[w11,w1,w82,w3,w4,w5,w16],[w235,w119,w2,w1,w0,w3,w5],[w433,w2,w1,w3,w4,w57,w5],[w2,w434,w0,w3,w4,w57,w5],[w435,w2,w0,w3,w4,w57,w5],[w235,w2,w1,w0,w4,w57,w5],[w14,w2,w1,w0,w140,w3,w4],[w14,w45,w11,w1,w3,w4,w5],[w14,w11,w1,w26,w3,w4,w5],[w14,w11,w1,w82,w3,w4,w5],[w11,w1,w7,w3,w174,w4,w5],[w45,w2,w1,w90,w3,w4,w5],[w2,w1,w90,w7,w3,w4,w72],[w28,w11,w1,w7,w3,w4,w72],[w28,w2,w1,w0,w110,w3,w4],[w11,w1,w140,w7,w3,w4,w5],[w2,w1,w90,w26,w3,w4,w5],[w28,w11,w1,w26,w3,w4,w5],[w28,w2,w1,w0,w59,w3,w4],[w24,w2,w1,w90,w7,w3,w4],[w24,w28,w11,w1,w7,w3,w4],[w236,w2,w1,w0,w3,w4,w237],[w238,w2,w1,w0,w3,w239,w4],[w11,w1,w110,w7,w3,w4,w5],[w51,w2,w1,w0,w110,w3,w4],[w11,w1,w141,w26,w3,w4,w5],[w2,w1,w0,w141,w3,w4,w142],[w11,w1,w26,w3,w4,w5,w142]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_0 : LevelN true s28_T 6 s28_d_6_0 := levelStep_fast (nl := 62) (nx := s28_x_5) (decHints s28_P 157 [13455946188154650191,2033076190335456245,3133366185487215451,517687178594050803,3423566584584993839,8873766556651926200,2385799992245833523,4253567060137934127,16353519860948726415,17294771564069388079,18068247345743609603,5424012577912086325,17559539036716805243,2076074519822015317,9924728276560954289,6264985984407302579,13021981870509061743,4292563239439492023,10877758087271249657,13453201188696324939,13506079395773625843,16666343024358643]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_1 : List (List Nat) := [[w436,w2,w1,w26,w3,w4,w5],[w143,w11,w1,w26,w3,w4,w5],[w143,w144,w2,w1,w0,w3,w4],[w2,w1,w437,w26,w3,w4,w5],[w144,w11,w1,w26,w3,w4,w5],[w11,w1,w58,w7,w3,w22,w5],[w11,w1,w59,w7,w3,w4,w5],[w51,w2,w1,w0,w59,w3,w4],[w2,w1,w0,w59,w89,w3,w4],[w24,w11,w1,w7,w89,w3,w4],[w24,w121,w2,w1,w7,w3,w4],[w24,w121,w2,w1,w89,w3,w4],[w24,w11,w1,w59,w7,w3,w4],[w2,w122,w1,w0,w59,w3,w4],[w11,w1,w145,w7,w3,w4,w5],[w11,w1,w146,w7,w3,w4,w5],[w25,w11,w1,w58,w7,w3,w5],[w147,w11,w1,w7,w3,w4,w5],[w11,w1,w148,w7,w3,w4,w5],[w12,w83,w1,w0,w3,w4,w72],[w24,w12,w83,w1,w0,w3,w4],[w240,w1,w0,w3,w241,w4,w5],[w2,w1,w438,w3,w123,w4,w5],[w242,w439,w1,w0,w3,w4,w5],[w243,w1,w0,w440,w3,w4,w5],[w121,w2,w1,w149,w3,w4,w5],[w244,w441,w2,w1,w3,w4,w5],[w150,w1,w0,w442,w3,w4,w5],[w24,w245,w1,w0,w89,w3,w4],[w24,w246,w247,w1,w0,w3,w4],[w24,w12,w247,w1,w0,w3,w4],[w443,w2,w1,w0,w176,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_1 : LevelN true s28_T 6 s28_d_6_1 := levelStep_fast (nl := 62) (nx := s28_x_5) (decHints s28_P 41 [6875654492258265915,2008902282078778298,4316415948635202803,8884327715249229721,17563823009439219039,5473200359589505928,38079]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6 : List (List Nat) := (s28_d_6_0 ++ s28_d_6_1)
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := (LevelN_append s28_l_6_0 s28_l_6_1)
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 96 = s28_d_6.length := by decide +kernel
def s28_d_7_0 : List (List Nat) := [[w2,w1,w0,w23,w3,w4,w248],[w249,w2,w1,w0,w4,w5],[w2,w1,w0,w63,w250,w4,w5],[w251,w2,w1,w0,w3,w4,w5],[w124,w2,w1,w0,w63,w4,w5],[w2,w1,w0,w63,w3,w125,w5],[w2,w1,w0,w3,w137,w4,w5],[w79,w2,w1,w0,w23,w3,w4,w5],[w79,w2,w1,w0,w3,w4,w5,w16],[w14,w79,w2,w1,w0,w3,w4,w5],[w79,w28,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w23,w3,w80,w4,w5],[w2,w1,w0,w3,w80,w4,w5,w16],[w14,w2,w1,w0,w3,w80,w4,w5],[w28,w2,w1,w0,w3,w80,w4,w5],[w19,w2,w1,w0,w23,w3,w4,w97],[w14,w19,w2,w1,w0,w3,w4,w97],[w2,w1,w0,w23,w3,w4,w97],[w19,w249,w2,w1,w0,w4,w5],[w19,w2,w1,w0,w3,w137,w4,w5],[w19,w251,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w23,w3,w81,w4,w5],[w2,w1,w0,w3,w81,w4,w5,w16],[w14,w2,w1,w0,w3,w81,w4,w5],[w28,w2,w1,w0,w3,w81,w4,w5],[w2,w1,w0,w20,w23,w3,w4,w47],[w14,w2,w1,w0,w20,w3,w4,w47],[w2,w1,w0,w23,w3,w4,w47],[w2,w1,w0,w7,w3,w22,w5,w47],[w25,w2,w1,w0,w7,w3,w5,w47],[w252,w2,w1,w0,w20,w3,w5],[w252,w2,w1,w0,w3,w5],[w2,w1,w0,w20,w23,w3,w22,w5],[w25,w2,w1,w0,w20,w23,w3,w5],[w138,w2,w1,w0,w20,w3,w4,w5],[w138,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w20,w3,w22,w5,w16],[w25,w2,w1,w0,w20,w3,w5,w16],[w14,w2,w1,w0,w20,w3,w22,w5],[w14,w25,w2,w1,w0,w20,w3,w5],[w2,w1,w0,w20,w3,w4,w253,w5],[w2,w1,w0,w3,w4,w253,w5],[w28,w2,w1,w0,w20,w3,w22,w5],[w25,w28,w2,w1,w0,w20,w3,w5],[w2,w1,w0,w23,w3,w4,w254],[w84,w255,w2,w1,w0,w3,w5],[w84,w124,w2,w1,w0,w4,w5],[w84,w2,w1,w0,w3,w125,w5],[w120,w2,w1,w0,w3,w4],[w2,w1,w0,w23,w40,w3,w4,w16],[w2,w1,w0,w23,w3,w4,w22,w16],[w42,w2,w1,w0,w23,w3,w4,w16],[w25,w2,w1,w0,w23,w3,w4,w16],[w2,w1,w0,w7,w3,w139,w4,w5],[w45,w2,w1,w0,w23,w3,w4,w5],[w118,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w26,w23,w3,w4,w5],[w24,w2,w1,w0,w23,w7,w3,w4],[w2,w1,w0,w82,w23,w3,w4,w5],[w45,w2,w1,w0,w3,w4,w5,w16],[w119,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w26,w3,w4,w5,w16],[w2,w1,w0,w7,w3,w4,w57,w5],[w2,w1,w0,w82,w3,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_0 : LevelN true s28_T 7 s28_d_7_0 := levelStep_fast (nl := 96) (nx := s28_x_6) (decHints s28_P 789 [3741429885850348544,14608188185656562144,6784075933438451253,3684569866950410723,5404402016401964092,9253527702537501452,2308188845615109381,1175536809558410034,12953411024389190027,13479273869448791090,4350479585815739313,5405638980542936636,7721054529072902336,7608324698669809794,13745185808964093963,13339908270799678128,6575460357487614648,13983108536669961279,13700196159330187000,9995364892161628856,220112473470268995,13065152279490439947,13065540714519801424,16293482355537752754,2449991413672883649,1679843438404517939,7691989374508683675,12793340117087515503,6537738299676842842,2368631451612559700,8840765675887791611,17502689538496731569,7111942628924480499,18171799590312864822,8282505856876752226,3653175770924821357,6655382495252520451,12330330080541795243,1288836543077375068,7130952069119599198,12351878683373054763,12683455985841631990,9705862687778386116,11027920864456411221,6859990416719216651,17522286804365687554,5984717861025753876,8012670520736174011,7865801277902606852,12736262229708529840,18073626068533620943,10606142693553232113,781428271614916966,1008560983710572587,17021806287736741635,12877398485164488735,5765667186492354738,10055151140203740220,14106193430848873137,13527430096657457155,3459823011526746721,2164423564913017668,1288836560247988705,2302181837976756830,2385799985743201278,18387919445221785435,9515756827576655841,4665386448465936447,17879153036060519433,14502629501304810515,4102783399720698046,12804491024017764532,13956953330295582533,7417437429645882307,10312068535968298063,17560600144912532916,15082316222005529461,4251447753637954490,3110610285632796767,59]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_1 : List (List Nat) := [[w119,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w4,w57,w5],[w14,w28,w2,w1,w0,w40,w3,w4],[w14,w28,w2,w1,w0,w3,w4,w22],[w14,w42,w28,w2,w1,w0,w3,w4],[w14,w25,w28,w2,w1,w0,w3,w4],[w14,w45,w2,w1,w0,w3,w4,w5],[w14,w2,w1,w0,w26,w3,w4,w5],[w14,w2,w1,w0,w82,w3,w4,w5],[w2,w1,w0,w7,w3,w174,w4,w5],[w45,w28,w2,w1,w0,w3,w4,w5],[w28,w2,w1,w0,w7,w3,w4,w72],[w2,w1,w0,w140,w7,w3,w4,w5],[w28,w2,w1,w0,w26,w3,w4,w5],[w24,w28,w2,w1,w0,w7,w3,w4],[w28,w2,w1,w0,w82,w3,w4,w5],[w236,w45,w2,w1,w0,w3,w4,w5],[w45,w2,w1,w0,w3,w4,w5,w237],[w238,w45,w2,w1,w0,w3,w4,w5],[w45,w2,w1,w0,w3,w239,w4,w5],[w2,w1,w0,w110,w7,w3,w4,w5],[w2,w1,w0,w110,w3,w4,w5],[w2,w1,w0,w141,w26,w3,w4,w5],[w2,w1,w0,w26,w3,w4,w5,w142],[w143,w2,w1,w0,w26,w3,w4,w5],[w144,w2,w1,w0,w26,w3,w4,w5],[w2,w1,w0,w58,w7,w3,w22,w5],[w2,w1,w0,w58,w3,w22,w5],[w2,w1,w0,w59,w7,w3,w4,w5],[w2,w1,w0,w59,w3,w4,w5],[w24,w2,w1,w0,w7,w89,w3,w4],[w24,w2,w1,w0,w89,w3,w4],[w24,w2,w1,w0,w59,w7,w3,w4],[w24,w2,w1,w0,w59,w3,w4],[w2,w1,w0,w145,w7,w3,w4,w5],[w2,w1,w0,w145,w3,w4,w5],[w2,w1,w0,w146,w7,w3,w4,w5],[w2,w1,w0,w146,w3,w4,w5],[w25,w2,w1,w0,w58,w7,w3,w5],[w25,w2,w1,w0,w58,w3,w5],[w151,w2,w0,w126,w3,w4,w5],[w147,w2,w1,w0,w7,w3,w4,w5],[w147,w2,w1,w0,w3,w4,w5],[w444,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w445,w3,w4,w5],[w2,w1,w0,w148,w7,w3,w4,w5],[w2,w1,w0,w148,w3,w4,w5],[w2,w1,w90,w3,w446,w4,w5],[w2,w1,w0,w3,w447,w4,w5],[w2,w1,w90,w3,w177,w4,w5],[w448,w2,w1,w0,w3,w4,w5],[w2,w83,w1,w0,w3,w4,w72],[w24,w2,w83,w1,w0,w3,w4],[w240,w2,w1,w0,w3,w123,w4,w5],[w2,w1,w0,w3,w123,w241,w4,w5],[w242,w2,w1,w0,w3,w123,w4,w5],[w449,w2,w1,w0,w3,w450,w4,w5],[w256,w2,w1,w149,w3,w4,w5],[w243,w2,w1,w149,w0,w3,w4,w5],[w150,w2,w1,w0,w451,w3,w4,w5],[w244,w150,w2,w1,w0,w3,w4,w5],[w452,w2,w1,w149,w0,w3,w4,w5],[w24,w245,w2,w1,w0,w176,w3,w4],[w24,w2,w122,w1,w0,w89,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_1 : LevelN true s28_T 7 s28_d_7_1 := levelStep_fast (nl := 96) (nx := s28_x_6) (decHints s28_P 797 [7713817317440421963,2591915651120327458,17437049646082526613,16070163209441234381,18090109834462545569,17468098163595261327,6365888105007751030,3255448898947082607,18357557159078959533,2385799989764025570,17704788686813658927,6575671548291822676,9898730885527339444,11958675406083391924,14289840205584183775,13348734332878706430,12530972057996098243,16124574204819502735,17811982636272908209,5138338296804246285,2011714488628943627,812986932147630351,12991595658659362895,17035792939657526977,13168438241525543391,9273114531285218996,821054299047684502,10109936547096819487,12513516205488487339,17562591399134748475,4268441213096460233,18401502534544760587,12862073490416286749,14058940063005326773,10647574422409216995,4272666123971912649,18358559627831697388,5434713408522714141,10428178974410296171,13888080464301830329,17023729169769407742,4290588749143595599,11037097118907436939,17025846202136678187,4955266904312627679,4270455381769796428,5426731085606921562,7780827053597346667,11028049609041341259,12731460900188850955,7731391156599568052,5434520302498151180,10307519138160346456,16400289271681690221,14203317231839559601,11365815092369955921,1942797031220951965,935617377833020235,6455212255709186923,5434555346229957705,7731356108463012620,835711350294152536,3705138042637597756,5434520302498151180,7531851523164789723,7731370763529979915,5434713408522709835,9531983538301717355,17802466692607744768,866010864716292720,6365915814007868667,13143392232792973277,2976644787168833542,5407427947126001438,2480090296185801540,5428327838170568811,17343889531055619260,18343123748576563099,16999793953884281832,18342880838357810831,18108882482693981416,4260085474153062324,11914900928399641483,5429084740955904299,16962806597125080447,5511594446002123952,917379498264783692,2941377719678841775,4299984496200003435,13627312415356954475,12950894435434777676,16134414492344384979,1279524049]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_2 : List (List Nat) := [[w24,w121,w2,w122,w1,w0,w3,w4],[w24,w121,w2,w1,w0,w3,w4],[w24,w246,w2,w1,w0,w176,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_2 : LevelN true s28_T 7 s28_d_7_2 := levelStep_fast (nl := 96) (nx := s28_x_6) (decHints s28_P 38 [4270455733460680524,4270603376987885791,6174087915032513339,18361702376701268666,11465725891668030733,321916948162]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7 : List (List Nat) := (s28_d_7_0 ++ (s28_d_7_1 ++ s28_d_7_2))
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := (LevelN_append s28_l_7_0 (LevelN_append s28_l_7_1 s28_l_7_2))
def s28_x_7 := toC16 s28_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_7 : 131 = s28_d_7.length := by decide +kernel
def s28_d_8_0 : List (List Nat) := [[w2,w1,w0,w7,w3,w4,w5,w248],[w2,w1,w0,w63,w117,w4,w5],[w2,w1,w0,w63,w23,w3,w4,w5],[w2,w1,w0,w63,w3,w4,w5,w16],[w14,w2,w1,w0,w63,w3,w4,w5],[w28,w2,w1,w0,w63,w3,w4,w5],[w2,w1,w0,w7,w3,w453,w4,w5],[w79,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w7,w3,w80,w4,w5],[w19,w2,w1,w0,w7,w3,w4,w5,w97],[w2,w1,w0,w7,w3,w4,w5,w97],[w454,w2,w1,w0,w7,w3,w4,w5],[w19,w257,w2,w1,w0,w4,w5],[w19,w2,w1,w0,w23,w3,w4,w5],[w19,w2,w1,w0,w3,w4,w5,w16],[w14,w19,w2,w1,w0,w3,w4,w5],[w19,w28,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_0 : LevelN true s28_T 8 s28_d_8_0 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 973 [3688927829239208755,1016409459574688587,3178464829886962556,2791588218346259228,4226004398639985259,8646562963832852275,3581235863559091264,14102392948288139312,1288599031889638325,16285581274277732382,12329636540596657157,2175766604111000347,11176158761541109511,3323974426155554753,12935331535193604280,2265864901483298992,795786817590915254,4371368524633836600,558921540752651008,15770708694874439804,15271932128285946364,274225934264436787,13938648558872862815,14137705795137116103,14448546181154364248,1279354376867035811,5833866860753395996,12917526662986790415,17302855915044614965,11565244446664781714,16328673123002155978,13353052980464775171,9587585263877534512,10021089714297418208,7721052267693131952,12330299839263453730,3474070450119017993,3868593066708681136,14034543234625254835,13454139625068216769,10154591712863620266,1006924913283284315,16110798610737638293,16913474939945474640,4562980589655471440,18064236145900741375,14199280882591708429,337853281768001759,2030150437045330191,12332740805112044588,6673378830811114325,14606803851152875676,1946953820046896997,17031308173746373040,15352196878683691836,3675412955323850549,5412831219708277552,2030150607678145712,6688526210569018412,5561720328661707573,9519277046291969091,121651835760216880,10102616042238100227,3658247519846445899,5461576810586967580,3708700602586094350,18280642553918995340,14113026932964844813,3694133342005572952,2441265510957215491,7926866806305414174,16311494566467571202,2385141649409252917,13057514466490496274,17879151935739691185,12732587844424371138,1303987302999027824,3142416555874300642,2441265472050738091,6563427849917628446,17437959124683807556,10032313605378077965,13842713963915839664,12333954960148418649,13266271015102592448,2384859074920909653,12910467403088075538,1232891283109839546,3409494364352676130,12818189244465214904,2171634284322229757,13380509010134978355,211721353185845785,2742111633935478863,4311043897079984,216929981276312837,209440]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_1 : List (List Nat) := [[w19,w2,w1,w0,w178,w4,w5],[w2,w1,w0,w7,w3,w455,w5],[w2,w1,w0,w7,w456,w3,w5],[w2,w1,w0,w7,w3,w81,w4,w5],[w2,w1,w0,w20,w7,w3,w4,w5,w47],[w2,w1,w0,w7,w3,w4,w5,w47],[w457,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w20,w3,w258,w5],[w2,w1,w0,w20,w23,w3,w4,w5],[w2,w1,w0,w20,w3,w4,w5,w16],[w14,w2,w1,w0,w20,w3,w4,w5],[w28,w2,w1,w0,w20,w3,w4,w5],[w2,w1,w0,w20,w7,w3,w22,w5],[w25,w2,w1,w0,w20,w7,w3,w5],[w179,w2,w1,w0,w20,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_1 : LevelN true s28_T 8 s28_d_8_1 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 871 [12819695717126061029,12689766069136726833,3584276734409814498,3110613167235013426,16145473019959108275,16290084992642506531,2350342168943264001,7784482676156702240,1945607816387530896,3725375962098637627,18304142772013109307,13835194399050568193,11574357274602282519,13651721099182176,12818119388550594608,7353809451319761713,6980427749860466911,337852831827889654,14035674778055725196,13452754296454103752,6641316773791909562,14251300951087733931,13454093427838506246,6630422489593687914,122635526407478412,1186805014248328283,1438396177189773596,15789110327314400079,12703470697418612959,17018182957010191108,7727527987187031084,3166578967359679451,4847103773397705515,3500487973731746612,13313119045473885963,4252436194241231041,2030080456770927667,17527001820951161884,16374018538627406727,13491575998554963377,3908058168025138139,16286702917162091332,145771181736222225,256435479607161314,16369177455293773167,3316627377347232513,2387395005101316529,7797631670041846049,3450591979462964790,3773789159597044213,4266785898876678323,3769344594217745260,1303757689669681171,16337664926900940846,6557467505293511940,4577336583762434884,3687043675597834930,8072424619538515462,3690246973704354737,3653187515887358900,12912664995555392310,3687892872378846717,17730440977805218241,4850195380886188001,14503621093077828,1004867572665835743,12333999324007035062,12771648917574235744,8282189615123831577,5707169805215205679,17730096429416104757,16406732191579393083,14101815823164488624,13957140384244482598,12334000018935903939,6874446227889631340,14066649038824896248,12349345170144231478,1221380151379887616,12713906969459208463,1661248205139414522,2210065723771904271,12338849167899345337,17901566576036621099,2214428528810343252,7197515498378699579,12818990234240727910,2189290048903688674,16581745727741779643,8098571843]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_2 : List (List Nat) := [[w2,w1,w0,w7,w3,w4,w5,w254],[w84,w180,w2,w1,w0,w3,w5],[w84,w2,w1,w0,w23,w3,w4,w5],[w84,w2,w1,w0,w3,w4,w5,w16],[w14,w84,w2,w1,w0,w3,w4,w5],[w84,w28,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w7,w3,w458,w4,w5],[w2,w1,w0,w7,w3,w250,w4,w5],[w255,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w23,w3,w4,w16],[w2,w1,w0,w23,w7,w40,w3,w4,w5],[w2,w1,w0,w23,w7,w3,w4,w22,w5],[w42,w2,w1,w0,w23,w7,w3,w4,w5],[w25,w2,w1,w0,w23,w7,w3,w4,w5],[w2,w1,w0,w7,w40,w3,w4,w5,w16],[w2,w1,w0,w7,w3,w4,w22,w5,w16],[w42,w2,w1,w0,w7,w3,w4,w5,w16],[w25,w2,w1,w0,w7,w3,w4,w5,w16],[w2,w1,w0,w7,w459,w4,w5],[w124,w2,w1,w0,w7,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_2 : LevelN true s28_T 8 s28_d_8_2 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 921 [3689488717608336179,11329821972025880651,12856434686320974892,8012811481825163814,3765158816748159818,13959667204519309412,3473879754564026805,16165372259202215984,13453301792832101905,6775032331116952371,2176894888558386691,13335757840970772487,12732682854685220752,12684141518552789488,507511699481526768,3323974958602857991,13183095598611051466,2166759407033523968,6557467204424356322,12687168564167007044,18072982867626756563,14067379380947651313,4148945076151279363,15091570706563187763,3731861461339806169,13961563495195687321,17658604200618238225,3869511568242442336,3401333675975909856,16292257297353629440,12684721515284894449,11673785006756508464,217238829772349500,17437958894038217248,1301622775879841549,2315180142505799819,2163228700452791986,28743455800101035,3874714161463581867,3869495559596520899,12912764917336880563,12746788041805577396,14035682393113343417,15810831363687432897,6710236119589892715,6139902143194412371,807001038550906928,4268386994256370523,14172833181751872571,7162608136656896450,10095812468440852739,12911876964211170188,16551629522912279989,12876848951989746096,3510194117650309938,431788892237316275,12691317626859557346,7999241053417986869,11389163476712666620,1971284649302192351,1007622550737323807,13454718094266140535,17757544843832570819,13458531432742608769,513229055074202869,17416491612973794544,373617953823477206,17567054350119821808,1005780447226371908,16568968815276137447,17294301873436472816,17328197336571845512,10948844240125368333,15442573538312771679,9217799384581454530,7785573332004864,9286170952947089212,14105754377191909877,12684616082555925427,11510392474314961914,12392901113506898935,9286180401920556172,8935425206156131851,9267880407638458368,45212313405997056,12329636537313542192,3191645083819684635,1413332580641809,4268159005648227077,9286176145784658748,2441385342459272716,6126391808168566304,4324655395151982592,8112585868]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_3 : List (List Nat) := [[w124,w2,w1,w0,w7,w4,w5],[w2,w1,w0,w7,w3,w125,w4,w5],[w2,w1,w0,w7,w3,w125,w5],[w460,w2,w1,w0,w7,w3,w5],[w2,w1,w0,w40,w3,w4,w5,w16],[w2,w1,w0,w3,w4,w22,w5,w16],[w42,w2,w1,w0,w3,w4,w5,w16],[w25,w2,w1,w0,w3,w4,w5,w16],[w124,w2,w1,w0,w4,w5],[w2,w1,w0,w3,w125,w5],[w14,w28,w2,w1,w0,w3,w4],[w14,w2,w1,w0,w7,w40,w3,w4,w5],[w14,w2,w1,w0,w7,w3,w4,w22,w5],[w14,w42,w2,w1,w0,w7,w3,w4,w5],[w14,w25,w2,w1,w0,w7,w3,w4,w5],[w14,w2,w1,w0,w40,w3,w4,w5],[w14,w2,w1,w0,w3,w4,w22,w5],[w14,w42,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_3 : LevelN true s28_T 8 s28_d_8_3 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 899 [360293475836367328,1161422691279359551,16290309355249542112,2332328801226916097,3101114272071048736,17437957423838019632,1360169571002144781,2513338526287837970,194415383534053040,7350074742648211040,12701336637820617184,3868594157748598977,9286180401911313331,13475053630545591821,17338330939886645248,17293928122940567557,2178616595695296677,40565527505929699,3727489256062894224,16206218593166230331,11313053053182943532,6629309671872267745,8102506794833686688,1953455861379042800,2412959064540322701,13176651649891254049,15604272714217703637,15914770614607709256,7317602106902109402,12499979194661770893,15072729976030430983,12885275493544303642,1882249294875047875,15770711829412237842,3267458482283403996,10850910254663524053,15399006505088506157,3284323529274290906,1232891283110023897,12989985361820963106,17089898914577444229,13960826512434323243,14838626263233970615,15447018541531311374,8072682461912983918,14784663445103034817,6506108086049332109,15111503647707945556,4574651701306069750,6371901728968464087,10850980640654191960,2200856134302488941,5037471776530694657,2310887250266565406,7344159210678117040,7053796322133009438,16196897199343395870,16151843808779312657,6784075933225443350,1998533849299550047,10305941328847027907,13746028171308797195,2385799982547415987,3244015628244285295,17641078865955402111,9218069152308068448,7132210664816982210,17796096218393177856,13957146446432272237,9821983214308276167,9608579564284633331,16108539171195152790,17929412933978951824,6588028477542189325,6986788712311905092,1980594392010542107,7362687582768675819,11045521476343665369,915655085077516531,1085808273383558919,1086300934383622901,1005108337058065845,7877066293914242921,13046696318439707919,12876785592540779573,2011960162032823106,16941165119876660251,8072682461019407704,17930535536960848321,10439323437512732000,5832414471574650578]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_4 : List (List Nat) := [[w14,w25,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w7,w3,w461,w4,w5],[w2,w1,w0,w462,w7,w3,w4,w5],[w28,w2,w1,w0,w7,w40,w3,w4,w5],[w28,w2,w1,w0,w7,w3,w4,w22,w5],[w42,w28,w2,w1,w0,w7,w3,w4,w5],[w25,w28,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w3,w463,w4,w5],[w45,w2,w1,w0,w7,w3,w4,w5],[w45,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w7,w3,w4,w5,w72],[w55,w2,w1,w7,w3,w4,w5],[w2,w1,w0,w26,w7,w3,w4,w5],[w2,w1,w0,w26,w3,w4,w5],[w259,w2,w1,w0,w3,w4,w5],[w60,w2,w1,w0,w7,w3,w22,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_4 : LevelN true s28_T 8 s28_d_8_4 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 967 [4403206771043874132,12388025421484727275,10869831796210068251,1279516456055041385,6597035625240531489,1006224185941121860,7877066293914242969,5421782618735640941,13919671014224102576,5804056567517151762,23931216470335573,3149049271943856,12924077741694540635,5404523022390400433,12759473089573422256,441918078661139209,14466046903949066246,3115465319883211192,3461972904856543275,1005779753392421899,16649229139046337993,4899740180668156207,4340113076167253851,13909112422542541744,211748279396069905,1962460714729208512,10439172346647450352,12322551500337184478,16101487210484920460,5730845866558152592,431783728817935605,13905709099574747666,6782456352676641536,12329636538659917952,12704813498307293979,13165343199411307520,13021791917837567158,6636898594000582324,16999782291575888896,12749322967303842587,13898584603478782177,14264530298028014025,12806488843750014559,13957976543569820100,12736671988378702064,13164501861114955454,12345993973301877889,4733014759847008953,16266634276697491647,12889793279046041264,16076454349835514298,13740959370667208864,1950324401593037537,13456388169430839567,11592242463011419594,13959411384686653873,13743497095112409529,9155513596505928126,13856173877581555706,1953291320882502414,2084071703342541868,13569182696081398555,11998348861396642598,13599819691159501930,310401204968407727,6564894627865411820,12833881504886754908,3180142504759209508,16306209966842333986,2932532332222103161,3036874386753162018,14637458079732642482,13453294126320366114,14102112678167425772,7731392255968914420,4268020793244150603,13635700358367681580,5421009500669439083,1962162459331079739,13098097973216069040,17982827092935685834,13024660487872479083,5493049508435903411,4281634941941005132,12338643875285126219,4268194135162170939,18139668322939779916,12338557016807902267,7812422354239041083,4272574003233385579,5493049370985913515,12347196673328471884,9490892607733913032,17652123406090815547,4268193138131989562,7798946324989914027,869107845201780795,9225069704367309312,793763835329644552,16290344535297613840,4229922089594953233,4351539627643058990,4281863432850370719,13231821223719881787,13524560055151682755,12017507832317791155,15193674862008347435,3870503833050663618,23404]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_5 : List (List Nat) := [[w2,w1,w0,w7,w3,w4,w260],[w24,w2,w1,w0,w7,w3,w4,w5],[w24,w2,w1,w0,w7,w3,w4],[w2,w1,w0,w82,w7,w3,w4,w5],[w2,w1,w0,w7,w3,w4,w5,w261],[w262,w2,w1,w0,w7,w3,w4,w5],[w60,w25,w2,w1,w0,w7,w3,w5],[w2,w1,w0,w3,w464,w4,w5],[w465,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w7,w3,w263,w5],[w264,w2,w1,w0,w7,w3,w5],[w127,w2,w1,w7,w3,w4,w5,w61],[w127,w2,w1,w7,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_5 : LevelN true s28_T 8 s28_d_8_5 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 1023 [16130551615766901563,3725386386387482784,12914981619438923323,3725525496209552307,4277063102923750299,15797285190361824091,3720909335826215771,12876804207012424491,4268193137125372085,12912729820159499179,12880789451524015283,4629716655877304870,1971552009172656108,13025751198877201331,1097486654779749571,10032765488148313022,3408164145776553019,3141590204258907339,17604223836126627663,7808304268459158777,4314727784392649787,12896953962374937915,5675274295429098572,7830453930196401087,5480382995156974395,16484216689987959611,13025504938304385970,12950307246431323059,16409625785531939795,14101813640936409780,13171528445070191284,12950860176587199410,12253730200507824819,16999799190106925851,6708987045675277083,2169410569707937051,14244950745990300088,12876269290184356814,12656516347135701939,1008438799379319232,1946874775350221754,2030028509423565838,9417792247126760219,14753595860036852011,13851951242986707955,4268105244206021065,631825224520907611,1016841737748581376,13313241434949430412,10110669162051032758,10114113173254865375,8861601751844498268,13829420515233281967,12302348449050516446,13456690058520848981,7189500262614281018,1971516827770662716,12347582017274555307,18063844719819971499,932473318518270890,13455542992820564239,13818968763290823594,16148516222940547770,13838437821387448367,6782334155939183360,362548591362965986,12906097292483429640,4614788879047067057,3797015742154584128,18100179884221838187,12805056913482039219,4042916708618777012,12985057182620399926,12804212088758186165,16263397318649908733,12805336509426375474,12905965102114216753,12807601486266742193,12806743884335264237,1971225729368273338,12745146379948581299,4308588162784014771,12805336509426383643,1989238299698076465,12804779113671406363,15789087421722467123,14689399737876683739,12876683279559504731,13092871469740245889,12329513392197541424,13169434837229089563,17127667883882787251,13455262250054596145,12902279882778817969,16364703680152056241,3580842953598493106,1953325501132249883,16264101023266748851,9346573644873973169,2175438422354375347,13596848524826970971,13099657460216558012,13243902428802629053,14378999345795529596,4912067463128816753,10149929546539160267,10145269159928008411,2459741975137363122,16306209692007576108,11417155700513717881,2462099153701119266,14689488801277682724,241668345027531]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_6 : List (List Nat) := [[w151,w2,w0,w7,w3,w4,w5,w61],[w2,w1,w0,w126,w7,w3,w4,w5,w61],[w2,w1,w0,w126,w7,w3,w4,w5],[w2,w1,w0,w126,w3,w4,w5,w61],[w2,w1,w0,w126,w3,w4,w5],[w265,w2,w1,w0,w3,w4,w5,w61],[w265,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w7,w3,w266,w4,w5],[w2,w1,w0,w466,w3,w4,w5],[w2,w1,w0,w267,w7,w3,w4,w5],[w2,w1,w0,w267,w3,w4,w5],[w2,w1,w0,w467,w3,w4,w5],[w2,w1,w0,w468,w3,w4,w5],[w2,w1,w0,w7,w268,w3,w4,w5],[w2,w1,w0,w3,w4,w469,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_6 : LevelN true s28_T 8 s28_d_8_6 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 953 [17522534403467227619,3586025890224807745,8037824668988719900,14220047416434409921,12878237608623076023,3842075911956051017,4337873277092568149,12955580663372483724,417668303149977404,13020811969935849667,13971128351737689276,7771923359385960898,4090354005162289995,3475718138019296005,7058051255514558491,12804801627111511267,4090144741480051129,13600221844087746444,12878784995762343101,2177705425949997184,12818243910682577980,5461576847365233469,16414280009788470963,18425083818991631794,4339433135360117788,13023485148314952179,13600233972695873213,8211148280289934525,7058895999475955912,17045773516349727225,10102572580800826168,11176583197855265772,11725133774108957595,8610755153437438650,1279897581690556528,10127535852742717970,18090871794260558652,9226469019662418112,578713309651439712,11396887851543027723,1137992213523631164,12622739543922768561,1221266068015361272,3178464412813537551,11914878311914515228,5544990860111799868,5460238913138574944,12347845824711080900,6645936033476938923,18086667339144618044,712133932547244224,434888760526963976,12806743862811840523,1008157282063299002,12913707678340160459,1959542762915414449,1982113477295388339,229784990464613120,13034449993912140571,1975730799350854369,3581236034038838091,18100179877401572123,12905965102325500955,12805067133573864241,13668914962179076534,6017288334001094076,14531878730667767196,1948710553086112613,3688933817427106731,865221118796192939,2315024067403190192,6919786668694700190,289365098081814790,13092867609371132872,3798139065050968885,12923982614478150507,14245830320463239989,6572370006944512816,12928482017923511731,3870260815193355700,4122544310081566131,14107626177191851577,12913427287859839944,3700792371952595765,13094691892108133555,2789335319307207369,418619468036846187,807001310919744102,4259098319468125211,16166616078276216243,1130416725861212255,16285585671251275788,3870008272497009601,6559780968067368371,158605635509043]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_7 : List (List Nat) := [[w470,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w7,w3,w4,w269,w5],[w270,w2,w1,w7,w3,w4,w5],[w2,w1,w0,w271,w7,w3,w4,w5],[w2,w1,w0,w271,w3,w4,w5],[w471,w2,w1,w0,w3,w4,w5],[w60,w2,w1,w0,w272,w3,w4,w5],[w2,w1,w0,w272,w3,w4,w5],[w60,w2,w1,w0,w58,w7,w3,w4,w5],[w60,w2,w1,w0,w58,w3,w4,w5],[w2,w1,w0,w58,w7,w3,w4,w5],[w2,w1,w0,w58,w3,w4,w5],[w2,w1,w0,w7,w3,w273,w4,w5],[w2,w1,w0,w472,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_7 : LevelN true s28_T 8 s28_d_8_7 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 921 [6578452196742089563,3941507688076129036,6004287225331407691,3763139446880560003,12923982599362942388,3869487474119236405,2187401088464171867,6565751669154078427,15806283783983553331,5461541634959126751,11194711784718271664,14059160636261936179,2791588270087452081,7181611195960177259,5820935472644006822,14249586242696009013,4277394537622910389,12806745533602536284,2462383454778706723,2644942439307748034,16653794544833521566,4765532512181168681,13600231730706035266,12948750239182732732,13023482904347086333,3187206253322876086,15810787761698122780,2178417562804243307,16671902156571065,3725522266947760179,3725372148565175342,4281573817214782267,12914973201082823603,18100182130512116531,15795165329261572923,15801789049301879659,12955513881338043339,9994996471527325117,17008748037135382124,12949752985146322630,13169566769861113290,869107845201780787,650216013853884928,18302822813608379913,12950868061423002114,1657451876501568179,14447323034221091868,4295091760725701091,13371391988241521563,14068176251843612848,12685516320670614323,11394142920755907599,651052379198738560,2178628453174128651,4374833566643389923,14685071875817852083,17022536980921070555,7833619282167281206,795898034414336571,2176298287743372185,3941976461073219547,13164552895919303710,10095772100065539764,2234826665578142604,11470167007622806582,13597452758019185392,14644780969489034036,17567202610023972019,868084220047395853,9363894243252371379,13167879608113935075,13600233972830155964,6037183000483675325,10961641694442943804,808937774671661884,14122149078825385020,15974042740060274371,12640753946728266427,15841076358366850296,12809013332530682043,10113578167653808826,1045362384540924501,12423925078571715669,10136296938889063492,12806748265210141867,17455390329787565507,13843538726709378061,146896931031939840,10403323956878117346,793763835329681664,6582911749139938219,242491]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_8 : List (List Nat) := [[w2,w1,w0,w473,w3,w4,w5],[w2,w1,w0,w3,w181,w4,w5,w98],[w2,w1,w0,w3,w474,w4,w5],[w2,w1,w90,w3,w10,w4,w5],[w475,w2,w1,w0,w3,w4,w5],[w51,w2,w1,w0,w3,w181,w4,w5],[w2,w1,w0,w3,w476,w4,w5],[w2,w477,w1,w0,w3,w4,w5],[w478,w2,w1,w0,w3,w4,w5],[w2,w479,w1,w0,w3,w4,w5],[w2,w1,w74,w3,w4,w5,w98]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_8 : LevelN true s28_T 8 s28_d_8_8 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 850 [16130551615766901563,12919485047265506496,4265950339833050038,12948758479740033838,18100182130512116531,6573948335197238075,15801789049301841587,9465215511462361902,7175282296055092051,4299542755853667163,12915016803676826427,12716776763686629619,10022956253423848455,9129051192899842667,12760287273345415147,7233985750543414336,12086089543684160475,13222932931637901281,1707956561054365716,18121090856020656507,8174450140346259377,8174327403058525873,5438224882472808817,7474140948129865243,12901430508801166203,2456457539938762173,1288617831320453664,1663826840331101975,2918528829456787223,17780456663533756594,14685072288194289520,2459162084439356123,1446983534937627403,2285506131579194228,13293336477958582540,8905787429716956855,5439037411838879673,16244890062950594017,1707281075442227123,16965466003329872251,14685072747035089694,13236115786033757147,6172103787512795575,2160391774840512698,7684942492813953801,11226366762003717137,12904978037013715916,12988576066901109630,497117979407018928,917603729886067486,135866564634672059,12817559420840968299,3107032030483131266,49634477713282590,2200946653140812804,10024454107996103136,12685668162897414924,5417360539398048260,288424329549756006,10024557457261136644,7342311193624831262,12738630223118250526,7718695634499846072,3139775486221529829,9544545614457670,16767433705900625922,3116018032393789009,14658659216019153982,1130679487113872864,5800753976387743756,4950688064400818256,5035339161038177605,10092002409470487326,8174439532593026532,8150987706023899505,2358727806721028465,12732382205033188126,2583899868412762110,2390887879362642472]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_9 : List (List Nat) := [[w480,w2,w1,w0,w3,w4,w5],[w2,w481,w1,w0,w3,w4,w5],[w482,w2,w1,w0,w3,w4,w5],[w274,w2,w1,w3,w4,w5,w98],[w2,w1,w0,w3,w4,w483,w5],[w484,w2,w1,w0,w3,w4,w5],[w2,w485,w1,w0,w3,w4,w5],[w486,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w177,w4,w5,w36],[w51,w2,w1,w0,w3,w487,w4,w5],[w488,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_9 : LevelN true s28_T 8 s28_d_8_9 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 924 [18095676930691966130,12829392099720572850,9541797378112497696,8174440014635512964,1663823952912204145,12962518809102655047,8436569617431704030,8174445741299814731,18121354031557341553,8552629746094772417,8892274690383107915,12784447790033639353,12788841617891923990,1663823975285881623,15797923718803404567,5859547551167624155,13977902188505863351,13022077720086407952,13365390345014833335,12790653635544906647,2145703364646100502,1707281240355732247,1663824638378488187,16941956252789315351,16310686942917516061,10531985152646455486,1663823975276222731,8174439528835064343,1102340331655033201,15794865145015687995,8494106832754844635,13213925732383158641,12788841628197549588,8866496640190610199,8174439530864554491,8174327403058525873,6320938076965489423,13149171422005278843,8880462618007336119,1446983215487563705,2285506131579194228,13293336469335093516,7744796609379400535,8905790699086747313,12786125549130342731,1707281075482512247,12822154346310906235,12948898649149519639,13597420322574613946,280382116827513923,30118651353870348,794890853398523936,13012188274308976784,13452784654610636308,2314890556973167539,10086809702912265035,13126703385668609292,2604242435059493762,3107010825951283979,16767434944461346590,16509682428045639253,13243802596716700341,13225798539498668775,16696840167104150200,6519981704377170720,12988576055850007386,13061700421426855088,3310281496335918679,12793472083278934081,6318752246869108663,3314016966889132213,14374102272565749329,11226519272114820893,8868286022378314603,828298151979651377,14000319189038009156,2892511679809256224,7729911067138598181,8174563417511978084,1663818250204574065,12962589177833998103,404980216762]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_10 : List (List Nat) := [[w2,w489,w1,w0,w3,w4,w5],[w2,w490,w1,w0,w3,w4,w5],[w491,w2,w1,w0,w3,w4,w5],[w99,w2,w1,w90,w3,w4,w5],[w64,w2,w1,w0,w40,w3,w4,w5,w36],[w64,w2,w1,w0,w3,w4,w22,w5,w36],[w42,w64,w2,w1,w0,w3,w4,w5,w36],[w25,w64,w2,w1,w0,w3,w4,w5,w36],[w64,w2,w1,w0,w40,w3,w4,w5],[w64,w2,w1,w0,w3,w4,w22,w5],[w42,w64,w2,w1,w0,w3,w4,w5],[w25,w64,w2,w1,w0,w3,w4,w5],[w492,w2,w1,w0,w3,w4,w5],[w55,w2,w1,w3,w4,w5,w98],[w55,w2,w1,w3,w4,w5,w36],[w2,w1,w0,w3,w4,w493,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_10 : LevelN true s28_T 8 s28_d_8_10 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 1014 [2173833573040895590,13545625967602320358,5404882522931510267,13143336277154904107,13495931580965079908,4748516027648829022,10469586991916901918,8176029037644813495,13240503399274190615,7714867421549497375,8410340042665867387,7744796608368973753,12788841623895873201,8174439572146584343,4448908949339599217,13928359421202079291,8552630497719596976,13077142392856581236,8884328252584983431,8175688548609325931,8869755771981754737,8174450140346259377,3700584759470158193,11178532547470441307,2957618285638724018,2459161190716743154,1663823975393911051,1663823975188403991,10531986767939774231,15837976656547476194,10226292770114096091,12786130234205648013,12996030822902141054,13093166669247132741,13093166669247733470,13957143204000618206,13903043233687123911,11054179330151943969,8448570376408121014,15623569924765257840,17705690558028038392,18162836271845885120,1994157970220125969,9608479476752874523,1842703500437514646,17978346739677794591,17370699352797345697,2238782829138919697,13903406799332184602,17374733366875713823,6582875014949506915,3103745576681083380,13961563495916025880,18162828164258210065,1967313392121437089,9608691407619128347,17771181156292323734,2671180950677613923,13938649241847439781,1126446497569771969,18229475470491735036,6371869012619172635,11523334493841233541,1085926128363598839,818330338469941756,18112083637764295515,12851984000421198683,13068132992967990053,6581370233476701057,3322391763191379384,6564941135408208731,6564941054873393947,1971199340019658267,6565908626996403035,1971199683622279966,2453105140209692251,8277186255756890635,10025620467373470434,11681998444326865679,2964127350093161042,8896780692897305131,8874197344866498487,8896776296172562299,3349402463646742455,8626499365361121207,12361109355619907451,6321500399164144443,8879914547966098043,13220202025011739435,12949453896559211235,12733282213973648309,13093006134631314611,12949453896592634805,12736993065700799413,13093019328771768245,13095539400868935091,12818848020092888502,9634707607750161338,4280029586087327067,10787726054785267128,41575505483576761]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_11 : List (List Nat) := [[w2,w1,w0,w494,w3,w4,w5,w98],[w2,w495,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w4,w496,w5,w36],[w2,w1,w0,w3,w4,w497,w5],[w2,w83,w1,w0,w40,w3,w4,w5],[w2,w83,w1,w0,w3,w4,w22,w5],[w42,w2,w83,w1,w0,w3,w4,w5],[w25,w2,w83,w1,w0,w3,w4,w5],[w498,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w499,w3,w4,w5],[w2,w1,w0,w3,w123,w4,w5],[w51,w2,w1,w0,w3,w4,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_11 : LevelN true s28_T 8 s28_d_8_11 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 879 [11226519272121112343,15791505318393777115,10163458721683139390,12752183553228125252,13479186758569969300,15810747880699531101,16502629403117049134,10019536232008377011,1882417794878459,7112508608424012546,289365098652416299,12818755865982134456,13020437268565725666,16550742984103756981,1007032571051487939,8174468023950482189,3340277899651173211,13092443758402427573,12340057273479375717,6362096731812465476,3106922904809748795,6826082658007836190,12739486783793508838,12690688426252156859,3107028412471640070,16581738512301904568,4652251814004417714,4564954780253589568,529726010816943093,13532135822749986831,1969191041604503489,9801804174853081223,16941165121186989400,17640616375382383025,13582007378547309568,1081142980616326076,2279377213318679232,8754854573733576154,8970074986250096752,7518059988375116571,15927428240690214553,1851504045726086336,15934053936040500635,15987723495691583735,15973154120495005940,11457157518346211244,3134649033806022518,67872928407687863,15038879048648363964,4567765610331501780,5570351761306091766,13132475739116698651,12804224907058107777,15926830135711236350,1907925739795601152,70595042281102235,16140052293008231356,11519490927642669776,8970075331203267063,7518067672612674331,15925008321677088409,144760806751195151,13815002656919827634,13045609485725225160,803377492704060086,16509670567267435138,2184783143061545649,16509672740574551691,13143225556125475509,12737001845361107426,7055944054051946427,2335960860446341918,5960561514974158379,7257070728305095979,12818945522790346763,16979408628855235042,2098092399279230955,17323410378512785387,2223664491697764637,13815406537359433404,15919060213968335054,5722719341526105323,14897290415394515788,845707767317253821,16046837701675829483,13572665990785708497,16972878130456599497,1061860999227162296,12989537924541062123,1061842122845240462,13743349589978966854,12813267325630268670,16995581049893416398,5606627231048918236,16046837701737661547,6177233]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_12 : List (List Nat) := [[w150,w2,w1,w0,w3,w4,w5],[w55,w182,w2,w1,w3,w4,w5],[w55,w51,w2,w1,w3,w4,w5],[w24,w51,w2,w1,w0,w3,w4],[w500,w2,w1,w0,w3,w4,w5],[w501,w2,w1,w0,w3,w4,w5],[w2,w275,w1,w0,w3,w4,w5],[w55,w2,w275,w1,w3,w4,w5],[w259,w55,w2,w1,w3,w4,w5],[w502,w55,w2,w1,w3,w4,w5],[w55,w2,w1,w3,w4,w5,w503]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_12 : LevelN true s28_T 8 s28_d_8_12 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 810 [16209776623375556411,5695992823020262111,1359819064254726075,3310929806527035069,12346934328187120386,12734711054281521864,14527239849086596019,13695230829190689978,13459785819207482035,5709355911526138803,12406919630077162427,2282078135357516859,4299563996324017083,4300001597568297787,8897748900101176236,13221292761010386663,10050780355803118455,8910289929133259639,13107493050311605035,8897836860973742967,8896781329811098487,14675888938182997943,2491777169572444974,2823233753478736164,3037441220988249890,12837837439526118693,5538313729888887474,13250799860162747468,18069491489044110918,10064484465860586636,12441972717896108972,5518249550955698885,14180515490325248713,14178156006394016500,16487050198890368452,14181203990108491202,875020492594687428,12862843488994799538,7082795187545721636,1157443843782877362,72340172838019074,3882588736735797761,2644178140093733851,9386698729528996364,7102900514102911154,3324192447936349876,2442180741159601895,6791954568578327646,1130679487309032160,337938199752671244,10416943614579986539,2382597992877852336,12831338157153898002,2572464881898075066,2819660671953085042,2298843686351873831,12058202904084576432,8626494639856775863,13453294126450047863,2460986452405891820,3036874386707100299,2462109048776499755,3134351283580972210,12950858085447901486,4477629934523431603,2821701477190804007,10563511969760224554,12686608037405469474,14178683754337738284,14638712162905091261,12838832542774406322,13221292761005585132,13220237229784791927,8198552921648691127,12810340370029332252,12445077045924455624,3155788255223133643,2238923]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_13 : List (List Nat) := [[w256,w55,w2,w1,w3,w4,w5],[w55,w2,w1,w504,w3,w4,w5],[w2,w122,w1,w0,w3,w4,w5],[w24,w2,w122,w1,w0,w3,w4],[w505,w2,w1,w0,w3,w4,w5],[w506,w2,w1,w0,w3,w4,w5],[w2,w507,w1,w0,w3,w4,w5],[w508,w2,w1,w0,w3,w4,w5],[w2,w276,w1,w0,w3,w4,w5,w61],[w127,w151,w2,w0,w3,w4,w5],[w2,w276,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_13 : LevelN true s28_T 8 s28_d_8_13 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 739 [10027460431353902050,2964127914998801010,8984769092093356841,14677500311657974526,12830416080831935070,14684869265995254572,13238181260559895330,8896781329811078007,8696951676621780919,14347467612885206812,13599405623846087857,5485985490057010354,16430501450462710558,7710374746590809091,577873659217059840,5279538455071723531,5035339161038178708,4880746045270371102,13695215822828356532,4484366126741709043,16085515964903897551,2157963063762141474,12343331035996610314,13483683506185146874,14932577032867648434,13453300055681070009,12824766434135159267,3077000585008855867,13101188833339277387,3135036064488469983,10571270729415469899,12844901702841841963,1577016342171739600,12818887084003938320,2316172500773251042,18112909653411973920,3101620608744819805,13342919608625539851,16561623160951881906,12818882693142617633,16335651503943337442,80503942325558849,13308357573833810917,2305960660325873855,5433140719982958256,13021213448179442870,7054077659728204264,2326990905775612958,12896937976761843848,2644258566927551535,2644188189747127848,2306442247363670603,2310364270016074240,2187445516729180446,1946407194014364467,13282667077549398939,561666498019637922,6705280862898575189,17524088967549161921,15050991940150702848,12891764733296721365,13067675472162578895,5454626413410958258,10024546477632840859,2173864590755095582,6797027218296820196,1130417516696175076,337858277838733563,651058246929371243,16222553753989966598,14992238110713127211,25297748221]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_14 : List (List Nat) := [[w2,w1,w0,w3,w4,w509,w5],[w510,w2,w1,w0,w3,w4,w5],[w511,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w512,w4,w5],[w513,w2,w1,w0,w3,w4,w5],[w514,w2,w1,w0,w3,w4,w5],[w2,w515,w1,w0,w3,w4,w5],[w60,w277,w2,w1,w0,w3,w4,w5],[w277,w2,w1,w0,w3,w4,w5],[w516,w2,w1,w0,w3,w4,w5],[w517,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_14 : LevelN true s28_T 8 s28_d_8_14 := levelStep_fast (nl := 131) (nx := s28_x_7) (decHints s28_P 817 [16171970938208788155,18139105921973218225,2173865037867453627,2166801723709653478,13054671659494191590,2190075800557281762,2884560726301622416,3430145484440139,2965101542745253920,1158747001790866985,1157442765408305184,1306358532133494800,5414412911577773538,3436822817382531248,2676585900464456443,5413522888534942283,9009402590471346,1288593547204821249,17857018542312514206,138404211800989632,7979004179796339486,16644102511245638412,12682254206517767089,13054671645361201670,6968790643944795010,651052377237141067,12829348720669746699,214384092777508,5414648788169151106,75194166964957794,72340172823331329,17445223800129061121,2730794147592085420,13308357577285960267,13072575675687221439,9419326323617499984,16767097686297617963,12819248034874863137,16335652467626627560,16149392997913140771,12752787623998906408,9244492594446076943,7712705761184338000,13696046160299689648,12950859469139612178,15808307263467043507,1657452971722216977,17374238799970769948,17525493710535581552,11212620823573289840,822354032499241787,15829301465793628996,433667442268387087,878117244016675622,5415059741961887744,1491327279109121202,1157442765173301264,1125383003739000848,2583899827005501927,13308357577285960267,16531340189507762367,2750435724953302706,16509670567392322600,12818685497240052401,2174308700196328936,10419394719961495013,878117244016675618,10541563492793065472,12847402709114204818,1297071886198440208,16221438161196158992,2178368221461847593]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8 : List (List Nat) := (((s28_d_8_0 ++ (s28_d_8_1 ++ s28_d_8_2)) ++ ((s28_d_8_3 ++ s28_d_8_4) ++ (s28_d_8_5 ++ s28_d_8_6))) ++ (((s28_d_8_7 ++ s28_d_8_8) ++ (s28_d_8_9 ++ s28_d_8_10)) ++ ((s28_d_8_11 ++ s28_d_8_12) ++ (s28_d_8_13 ++ s28_d_8_14))))
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := (LevelN_append (LevelN_append (LevelN_append s28_l_8_0 (LevelN_append s28_l_8_1 s28_l_8_2)) (LevelN_append (LevelN_append s28_l_8_3 s28_l_8_4) (LevelN_append s28_l_8_5 s28_l_8_6))) (LevelN_append (LevelN_append (LevelN_append s28_l_8_7 s28_l_8_8) (LevelN_append s28_l_8_9 s28_l_8_10)) (LevelN_append (LevelN_append s28_l_8_11 s28_l_8_12) (LevelN_append s28_l_8_13 s28_l_8_14))))
def s28_x_8 := toC16 s28_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_8 : 211 = s28_d_8.length := by decide +kernel
def s28_d_9_0 : List (List Nat) := [[w2,w1,w0,w63,w7,w3,w4,w5],[w2,w1,w0,w7,w3,w117,w4,w5],[w2,w1,w0,w3,w117,w4,w5],[w19,w2,w1,w0,w7,w3,w4,w5],[w19,w2,w1,w0,w3,w4,w5],[w257,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w20,w7,w3,w4,w5],[w2,w1,w0,w20,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_0 : LevelN true s28_T 9 s28_d_9_0 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 898 [1008438744287612593,13216662719417135789,8072421401450015492,1232616422651228272,1950553155835796524,1279334657499531200,12856389082356498716,1306355170307894036,1124945673039454498,13958566994248728671,13960683427162606265,44082461889528633,17535902781319961736,1947227275746603217,3688933817427106731,16178040634563845291,1161402200478256635,13847445022468737200,423878156733906946,26503311209390594,3100778943797280668,13511005762338816,2176867846234108144,844453921175280,16501753215333576707,12713786966594620914,14266085051869319656,4552670731455298384,10766388314658188120,3101665493777733013,13928356772655183646,12847404904394908098,39073205609851668,4353956560235591872,14049198043919761215,17361721741729132851,9219133316197839374,1184570330216595582,10017024892537545631,2022610034083576304,17365615325812101569,11250309770321728033,12952739126919364764,5694853623558593538,14539248804126940976,5997770178833204021,13045895358752142667,5428162923409570655,4975165155110180533,16509898205768496469,16767445735886811378,3163764330198670929,2187956869961514782,72832216891137579,5764640568277740544,319592974852873984,216176080691616798,2386942851753852417,711986555673120798,6889414551826719234,3458817293073538049,3581236550407232256,139974358834737454,7711490737476596238,8106337500595422391,2638845981764288624,14033528821187168754,12775006504040206785,2022610033967176731,2644293667856781761,2455061173041754143,17566789288856396065,3674948040955739172,14250301949817847343,17780217651775941381,17299438213079526403,6875972255260996404,3690070712941659846,7052671233312373868,7053400860480943691,2214396635560411638,2214640034856526022,7738510632049947110,17755151218531022006,12819081094733635319,13143240279805289568,23340147170]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_1 : List (List Nat) := [[w2,w1,w0,w7,w3,w4,w258,w5],[w84,w2,w1,w0,w7,w3,w4,w5],[w180,w2,w1,w0,w7,w3,w4,w5],[w180,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w23,w7,w3,w4,w5],[w2,w1,w0,w7,w3,w4,w5,w16],[w2,w1,w0,w3,w4,w5,w16],[w14,w2,w1,w0,w7,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_1 : LevelN true s28_T 9 s28_d_9_1 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 911 [16069122786125406224,11313325809409590752,3170537162904555520,11092401470851526160,7782396473094308322,851219728826431,16184822927793500163,4265950113624372674,12712259557212028976,12766598705021274998,2264303919825046310,12352313147172600672,14102581793671610524,5493006985648149302,5497774468785234143,12756172168011122439,1418806521803026979,13915016469765276061,2455044622698814481,64669609031242273,4969370386153522890,2589717066440263923,13097414031829646251,4539631978143232826,16077853693370706953,2092370778654944,216176080650698908,2386942852022287873,712055824971730974,16153007444976067074,849164092966497,7376392367534096387,6973537530244000063,16611059205224140278,80707500976136369,16983197829308492546,1289751513836232293,221210873964683794,6569028783559086849,3488887522149578544,1154892312366575731,13915027924263314011,12779819020640698818,2022610033967176729,2644293667856781761,1306361793087626075,3870966146090087202,6409525753753745859,3677240992057995264,8011907055209349439,17676404171301978937,12913427287860015014,17316305597385015557,783958392000615081,16929048780450480172,15271744751148081184,17293880774499823616,3315845634915950709,16408298373850423051,17354325259698871297,3318131507238921190,2310364270559817836,5377067334402863216,2022610033967174177,12973832261265834724,17502150478042102607,5647378655477101617,5228473869102762030,5280829318649300526,13928356772655183684,12847404904394908098,17524522308007586580,231587058457719746,16203910988608581888,506381210604471085,3472577825251291143,2022610033967182128,2387225826347979201,17523756783486771489,3496468074380603429,18054658171414511667,6476642754505]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_2 : List (List Nat) := [[w14,w2,w1,w0,w3,w4,w5],[w28,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w7,w40,w3,w4,w5],[w2,w1,w0,w7,w3,w4,w22,w5],[w42,w2,w1,w0,w7,w3,w4,w5],[w25,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w7,w178,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_2 : LevelN true s28_T 9 s28_d_9_2 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 978 [4666937880909399220,12991555289194935547,10692816913014483780,4446138179917210772,17502180794775155659,12625189805653483021,13668957263270096693,3336250042309459388,10319983698820128991,72831864703835723,4611965354275515392,7782230876341661696,17455390318141960192,12686673277924401186,712133932540952585,387028098597519455,3593884645017665280,13735772088449953919,13740963719388967733,1986367474815119585,12803763750006876955,1993717682068455860,2011731463760886031,12805918672536988443,1953466214625587953,6637086690372229932,7718636716976975643,16999711050053890795,5908358908785453851,11243738438693101547,121790278682657919,6665808606610856840,18141413430386203318,13603388205070901141,1959340486873291803,14606190210788686275,13385183847872837321,13025459837238364609,4310213964764332259,4299595875873606715,5420930651271416622,13623172561834000443,5493049369105780979,4824397227695749947,3183547593218866044,2034268289076243564,12983661409475669868,4272978490463793379,2573442215406488635,1102285655922993979,13068414539077317828,14103368765674581130,11238390644632635798,7784130655322476603,11490083838149063343,13171281488662964220,12352301731337124291,13171272024617429852,17540513650835900099,4268004586774346599,13020381627744039347,12880771854725395137,9346867748823545521,14413800478942546076,1124803880968647353,718820139779867577,12745678090867088411,16941164256105181630,2241450227689986862,1953413365047095730,17415903313288436715,1962192003640556707,16999714322503547455,13555812116052306715,9346548511100617214,15739912237157168748,4896397794032469748,7826318939966413645,4281862683384060955,6650597337144708011,4408086273581689644,17680124619934313323,12300743852623050066,1124962920917809756,4232397784489866697,2374258656489443243,1129184358311111595,17792230996954903507,4404786396369234736,3395986531885969935,6677532425590677745,15126097882955688875,12890387053880718291,4104407273622035594,8027043556046252902,18126977498065797067,11289236375258004713,6677532425588616044,12902279882862600028,12890176364413301169,16262528263824454833,12805336509426375474,1989238299698076465,13957149693696389915,12804608070893289906,7724296448517714357,12821099142683144731,5400664261631783733,3582754360903201587,3114269735197561736,12985057182561313699,7796630014294864053,3871898707371864735,3581377904593514931,100451554276187]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_3 : List (List Nat) := [[w2,w1,w0,w7,w3,w4,w5,w61],[w278,w2,w1,w0,w7,w3,w4,w5],[w279,w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w7,w3,w280,w4,w5],[w2,w1,w0,w7,w3,w4,w5,w281],[w60,w2,w1,w0,w7,w3,w4,w5],[w179,w2,w1,w0,w7,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_3 : LevelN true s28_T 9 s28_d_9_3 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 1100 [16721825017749537011,1117160580193516976,12890370020039408826,237506620379165884,4183803737740169951,12626320920713371595,3874006318966414143,13962051931536105262,1142765306022474440,14689558754477441272,1111222791299124187,7706445576483419834,12954663204944465087,4846729936371042866,11165973647122624691,240312528852238271,14077298456825494447,4338028311215905849,7808335725254264015,1946035189419380636,13957149693696061872,12833900726299312561,6697024412857775805,16125171424469452827,13171544301784644993,1981858481045158337,10370412373672336363,16266648584063136176,3580840108115565362,1953325501132249883,1959544242282019251,13600221878201475507,11264489702471449789,3114990809575621045,1993716994976002227,6643825647313689515,6558847124826250411,14245384467961394608,12908919854973765041,16725788693145630134,4576184107338304347,16083299214546403571,12902350268661084305,12890247008303822261,3739592269925407541,6583025935316114267,12923982600115435955,9454660036001117413,11791315769798899000,13886203162315305651,12942252645187962313,13092824326602076981,3869405011387415989,6578451760769512283,6582912341981738416,13381139366852015539,14245384467961305909,13035021900818007474,12851983825042256365,12910476759101977069,2158071992408193586,12731776378730656537,13093716271109137200,9003599113122755632,6583255967968115139,3690066383560098611,1025497157344637804,3725516545782922060,16407522960703013708,4272536110757002034,13214369911670092720,11183479882065327027,16407522960785750843,14101551923059702578,4317534504860435377,4268246740476091150,13749326776763265995,10157520188513919926,13145060819012893355,12917241871662136211,13155541642970527424,16099246725423405315,3876108026854946705,14102674485894425436,3726384284332051129,237507074335716155,2031619501678381827,12883440322401718223,9880320811819321021,5474848685603109872,4367467826223288799,3718949406159835615,14930347365552801475,4269201193159351743,14644777773780647933,3746146838814503651,12920860263044153823,12890265528039126473,13672011187124953053,12944968052989803964,4137844214450009026,17781830579902417718,6646288518288796759,12948812336139023196,12881338043058553780,3941690652450075075,17308340055549617074,11664097879973951773,3727224793486013360,12902315075699061135,16373746154241635251,12949452994608051122,3725518383743218613,12914973229083999131,17127439752433611491,4194455671362794418,10643535766328881963,12985057182620422971,12913432787532034229,3763250869685]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_4 : List (List Nat) := [[w172,w2,w1,w0,w3,w27,w4,w5],[w172,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w27,w4,w5,w98],[w51,w2,w1,w0,w3,w27,w4,w5],[w2,w1,w0,w3,w181,w4,w5],[w518,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w519,w27,w4,w5],[w2,w1,w0,w3,w4,w5,w520],[w282,w2,w1,w0,w3,w27,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_4 : LevelN true s28_T 9 s28_d_9_4 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 915 [10028543624889238705,13078986772342147964,11593029279671470932,1707164954042481195,4490458268691458225,16509786120416799569,16507070797163944114,6148180835017417397,3122431969908315435,12736825263280927262,7720670646756753336,10561331137958597813,10020704069016561195,6158741839285457291,12865395939467530929,1780567489809569976,1309187541258776971,1968835183958371115,8494311352799285685,8897731539790335479,5435867526835148567,11177021109649465601,1707281075444325569,8177537198740128123,8174351542402855281,8608551211419898641,13669463896815107455,16103561342349769533,8897735242110669217,16072919407650357515,8885958836817826465,3132942624111713077,3310281055018228347,14351868878931820903,8901218958657551479,8867789635913758069,8277350561763864917,10237446914513251191,8626558753483927415,13941763132804395377,8869753270889978652,1303424242963650481,3537497317868380523,12913436146901571447,2145885719814338485,6560359801800063867,1088669942959266611,5451788445868421561,10444332485384006282,13117967474617977787,13514100847326661743,13157035372772977291,1881933245535135334,11869951887542866143,7369590391624584104,6314573707459076278,891631342239173461,6148628132366275050,8896274414943767307,16870074492736026551,80655356791565495,1981666416156325121,7632995774464075,12882742331711356955,13081646062132312008,12759231413549225305,12890739571975854007,5429185770580730545,1020985725989205381,6148172039144055482,16334750141279167787,2173864574352222387,12818685498206671332,6896431945431794152,4747552558524904716,9952380592900715806,5014007860281886949,14462379707360129461,12759481385966094514,6364911508590236135,12878654054417347867,5887613192175834450,121599053463362366,16767716748594112688,1288787825287442006,5959763328260092283,4272249183061]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_5 : List (List Nat) := [[w282,w2,w1,w0,w3,w4,w5],[w2,w521,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w4,w5,w522],[w50,w2,w1,w0,w3,w4,w5,w36],[w50,w182,w2,w1,w0,w3,w4,w5],[w274,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w4,w183,w5,w98],[w51,w2,w1,w0,w3,w4,w183,w5],[w523,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_5 : LevelN true s28_T 9 s28_d_9_5 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 1017 [18104686329643680948,5508710788988948404,7242996927913290564,13310584091073352852,3652900135276065201,1984709786035563291,10042335763243568011,13671436095157547492,6144409980820463170,1187960846523712180,8208441992526529520,8938537545178230256,17388480696606751995,13279853853844746371,5134116196662749862,1290877811610620080,9734268816816849276,14634156476691769950,4919253385831639070,14751481274127217739,5743228817618116231,1093884233288496140,10271038696519396170,12297446743233562731,15505313503525701769,8770527266770237185,8894909961083208091,8866304363211488635,5166059473805489268,16282533490484332564,1692429257846911349,1707281171646755195,13964562595610866043,2238706215439944727,12786125592079834899,12329636537869996566,13264535197725739803,11613512248052144983,8899315274615337649,13236510006049955598,3176364852147613872,1259736253584865719,2268542606050556785,8867789651968723833,12811641159740604795,13048471291153224214,8587093048745439623,12787715054880906775,8869753133742208887,1259724867356006321,8174450525972929183,15788436238372678427,2972117037512117211,2286104275031575318,13360940045690312972,12772843009326271380,4544864238926929168,15176305498248519337,4515370573956193961,10562051538940990441,8174444408395131422,8897731539790335479,16213323078266459927,2072072645259237298,13941763123034505627,8174439848552282994,2408038314540446065,8626382513916469115,8912892788623768443,12948121297018887551,3133281770946641341,7464548929575270263,12732036460253264251,1461338452826779879,13186822607448676281,8895385224988797972,7469135006795540347,1204625727110609275,3310400510299838843,8584695906328699192,8880560904844548017,1851485323959932849,1663824638378619340,8147599625892337431,15545797838297567611,12913436172032768785,4686975468843005813,12998792896018322555,7728393544220806212,3362120415001980404,15695940342615087512,16437736125192461113,10514389989899222994,16797936129635640350,65617569]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_6 : List (List Nat) := [[w99,w2,w283,w1,w0,w3,w4,w5],[w2,w283,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w177,w4,w5],[w99,w2,w1,w0,w3,w4,w5,w284],[w2,w1,w0,w3,w4,w5,w284],[w524,w2,w1,w0,w3,w4,w5],[w99,w2,w1,w0,w525,w3,w4,w5],[w99,w2,w1,w0,w3,w4,w5,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_6 : LevelN true s28_T 9 s28_d_9_6 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 815 [7402622995273250534,3127295526797994934,2214476218888926182,1663867177472695841,2965252895185554619,7401282132299705113,8869689595225925993,7197510780351569595,7053395568372048174,4546734572531593550,533237189324224265,869119685267865863,13054676701208446129,7738511592592408658,13482564570341179575,12784518360719932253,8169941434023131931,3137586942685918833,1099147422748337350,17675314984849941700,12817023597552490541,11666776607421828595,13045907451786472026,12892216570004840111,5485007942295657126,7750314159404008463,13061939801446058634,7407126629243559584,13143416204618525622,13598175670578144866,2189280170063555504,8896715359109478327,13601692973919026043,3342764644375511275,2791301774100444875,13415707749596445881,7594956722266677474,13027712766287713899,13026239838329942764,3311354382606591084,3151215425434111112,18104684788345190075,13171669000150270148,5280106542918821068,6089680758714569835,7585951035800573060,7399941286320837739,896136041646672742,3344034209540554598,2189280170063555508,16335088142659596772,5648046226841804385,13158226968415266403,7112985141142402667,16630492361027627878,8626565333558356913,8626397017015826359,13532207180088785787,13341559517992838718,13176176141342942909,7651100794723086893,2173917448193349227,3176364852147614694,13221296863880903095,1213640622198355895,7425163956726052625,1043538107589924475,1663823976467170015,16247715422361078647,1707281075442227122,17418547602179015035,2238706215439243057,15138481954541213459,13672010091691759568,13600222951899312551,8609047821676953020]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_7 : List (List Nat) := [[w99,w182,w2,w1,w0,w3,w4,w5],[w64,w2,w1,w0,w3,w4,w5,w36],[w64,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w40,w3,w4,w5,w36],[w2,w1,w0,w3,w4,w22,w5,w36],[w42,w2,w1,w0,w3,w4,w5,w36],[w25,w2,w1,w0,w3,w4,w5,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_7 : LevelN true s28_T 9 s28_d_9_7 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 971 [8899921066924378977,93292121589639094,13950878098335774465,8659850026932730738,8866304611686266807,2072073072058807412,17472584132203360699,13409105840609270557,10491054081834685111,8174439549761975931,1707675472726005617,17400527636317843835,11462078252294018985,2283882599064999706,13599953597365009849,3176358298017352477,1707220787256826289,1259619314232818449,12976008816071753908,1157442700716281878,3335444669378150416,16095373922721148481,2160797495706122929,12890528287737177307,2355746699229212229,13977818305933914379,10476077873771988032,7715990296994144658,1663853499067081441,1279323702433355543,1302037551209627932,18352695293164786194,6565155276681378589,1093841838300420932,12803763750013301177,1993717682068455860,1133940573933735707,3670912186193842425,11176575397328006171,3670912186192703003,1980513949785992987,971384514377101083,12741159231726006705,6051651358027733690,12330291424751750635,984918291770159583,4734480373871915791,974387320684481980,17703879762534679565,12357063176488692765,5825436612725381901,984895974760568859,4255369049204955830,4299596037883760430,267046151305182123,4281003463166085947,1129507351674294075,4824397740801577213,17492794293678780219,11185582734023797826,4270243351912749949,8953986962373750587,9023871689293630891,15076779671724478845,3255447548579010487,5489172107135426476,9011047524466405855,13245948158248975675,9994909837509177562,9023995931807429901,13149828898986077565,15552120331840629907,2158833733941310535,10643210811772320604,1946035189270690139,12806462396716855728,8870819668134379961,1116113776476795261,12733035260117299645,9548110883647413121,12835028157255592829,1962192003640533489,2255496310334562075,11813428077773267442,13420475355261251099,12805926437837841393,9014813429059068913,4561563601059265339,12817222469890793142,12357098361085238780,15572124915142982925,4286647623581440848,1016568552902342269,1102162596224256939,3218836924617372354,12329368900041617677,863724592684666749,6175856807777457323,11942045740548377259,12902719684292579243,18066949734281195770,16289515664388914224,12331131422405360305,17852848446925574059,940596446807273248,7885235658240495019,4426446857053880316,12325695892433514975,18206660948763978621,12392869166134122667,980296038733384973,246127286]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_8 : List (List Nat) := [[w2,w1,w0,w526,w3,w4,w5,w36],[w285,w2,w1,w0,w3,w4,w5,w36],[w285,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w286,w4,w5,w36],[w2,w1,w0,w3,w286,w4,w5],[w527,w2,w1,w0,w3,w4,w5,w36],[w2,w83,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w528,w4,w5],[w529,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_8 : LevelN true s28_T 9 s28_d_9_8 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 871 [12731758725929435393,1945584726291711153,3320379148227314096,2024844957509688364,16436782124966351297,1709029299034593218,3334829191327717297,6582885260373189723,5422531920814349181,13452732872910390452,12890528399454259889,12703347522790509125,14533611607950035712,4904734983101094321,11037743131177051572,5022651874135457972,409833819832586264,5022609090021098928,16437032261092754145,8868004456548943282,6570265541019899825,7945833283255016973,816476737292657707,6896694728713785525,7734187521937421580,5428163035427869669,16558429383922977669,10041694952291552498,16093811467873281310,6576481540998323328,1157445669656806885,793959203370020880,4613286931796609883,2022611980458910811,13950775246445462209,12806880842247052305,8897724710843939607,3334267793524751121,13092199106269355611,16454796519562268885,12991553090151662258,5022749886099249984,3155716892868393796,7353081549650441758,6826150009359461839,12819209782430490822,3311952644137530443,6588063526225884873,12819028524333947716,7257070764407567426,12685237945324947049,11176978920527672240,13093003232155865793,801149070339190997,100305425169859764,16611079064977665,3320379148260868155,4264418194821857564,1707171784792068836,13453856155691272113,6578145291122946995,1011988617943692516,505281750180642459,8080292270214378207,11172475466387303920,1442472448380083195,7458056986304381727,813756712050792336,8150965151427398475,2159404682109350257,6776752085661769660,6146057045831261851,16190971387943277749,12738923825249839537,1093901784997019577,16337387463323773786,10765078701773480113,828864690616227221,13143471171521350507,14537542355280513460,7401215368975772512,10427154615993984360,12821697465836157195,11177383859771040226,16190975152620440478,138587427485281]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_9 : List (List Nat) := [[w51,w2,w1,w0,w40,w3,w4,w5],[w51,w2,w1,w0,w3,w4,w22,w5],[w42,w51,w2,w1,w0,w3,w4,w5],[w25,w51,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w530,w4,w5],[w2,w1,w0,w3,w4,w5,w72],[w55,w2,w1,w0,w3,w4,w5],[w55,w2,w1,w3,w4,w5],[w60,w2,w1,w0,w3,w22,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_9 : LevelN true s28_T 9 s28_d_9_9 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 936 [12803992983762115516,17419562494573920702,14684128141612399697,845563732340634075,13095442734989753579,16963874233325632654,16999839676846169886,15542441197297595679,15918849322213174129,11235298197291056158,16995510683257523435,16963911618062511068,13051201832778907314,13743795428743926270,15119107450263523838,12813267888798482099,15860865395947519054,3367825817996238315,12748225728767343532,13026603406641575107,14243912296147206387,5519632262528281690,841060064502139593,12442488144326667340,5752488588929589212,13967003914176087245,9065117974511345101,8925136962621419484,14043562752147120092,14757676691396613325,14536996950588574132,1102327428917021380,14000683268349027524,14178688286270473908,15119726669367886068,14826924117811580353,12415487516561687018,14144692674433403918,10281916711009471946,5588600677312288779,8871386138333590744,13384342738613140459,16946683378169461182,2111152424595406514,13030298302682149903,1030704318771213520,16968522692290145051,6113895712424730395,15658053583886005581,12690575310456810340,2156076065018080235,2183643614609730333,16955466887717482219,16999765791919237965,2156030146492292127,5614667035852021068,13884797746399759437,842109343071141039,9063421440686545931,14761845050423692508,15882855734912576317,863655327597596636,18206923046983288060,1369035673030214111,14110111869003660540,14482555805667148767,8056880345141541999,2178931605202068438,2232693446011575325,2223685150437088829,2093679031701282556,9150430560523181085,72395077476716785,1711651189260461800,13889377761007626364,1290417734707752887,12020634168968343659,9837190382404219166,13449079221383456843,9159935370995171505,15634949588202801098,17502147732612381311,3311354382606682669,8993721405992460202,14043578365116326376,18108890591649860672,12978562630198141416,3452146681987679302,8408933579109265056,12736825652094226911,7757900112083861432,2790412667441296106,10055254548813237003,1115625115353354103,1114561173617450660,2209218740441626804,13108112269165425129,2598518969076957436,9159919126839611871,5744335629041081851,16077448157540694205,2161114155356912593,10514450444766236653,2160460411151548190,15346223877777910333,13126693192770644363,12151475042206006114,15833448828115851434,16103198765673483765,14038523523431837185,15269769734415693274,15763699438665980853,12734372057192252114,11920]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_10 : List (List Nat) := [[w2,w1,w0,w3,w4,w260],[w24,w2,w1,w0,w3,w4,w5],[w24,w2,w1,w0,w3,w4],[w2,w531,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w4,w5,w261],[w262,w2,w1,w0,w3,w4,w5],[w60,w25,w2,w1,w0,w3,w5],[w2,w1,w0,w3,w532,w4,w5],[w2,w1,w0,w3,w263,w5],[w264,w2,w1,w0,w3,w5],[w127,w2,w1,w0,w3,w4,w5,w61],[w127,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_10 : LevelN true s28_T 9 s28_d_9_10 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 744 [11592098283423473307,2164857657942351352,16798041646568136347,12819810847393177777,5423547614073500816,5094710614941188292,9433504562792280799,10055377926939576729,12335325292626244207,11736150066749106462,16798049144467564280,2202799576258342721,11666958692890489588,5624785798466759006,12894996701624333451,2808197494102462954,10514413084296805903,10514369279547305758,14395149864173431326,122698069514917335,13814738770102235163,2170155451980886210,13369018527253031723,4806514029282143892,10513790071056698155,2202797313602903326,8961352462736496561,11591994942215380348,12890461645453729275,8961419086467384388,4666542983857339485,16437736119782655227,16730342601336833714,2158714440017416239,18157199834123425086,3311671095576584117,12820158956776543595,12591918308040307176,11665552984283145310,13441705622401836126,12220951528383094368,16983270913101896094,2206992150516706033,12820093082006285820,16932529018154951147,12744906620712249779,9361211078105263745,11172476280539749150,7715202852395588603,2208138065592994544,16738622543665569291,13020153615043111589,4255323208982508720,2198339218576372383,16798006500850184681,9358675640473215155,9361328427025819998,17631837863699942174,12819550344039161787,16725818291757101536,18210322458337206449,10052312251329371677,9360040832285776654,11725700159891001525,17657286239196556075,7709244134450967968,16437623099308886987,12818685498795906897,3337571225644712424,4891669943254119819,2181120233692001598,17819377329628926645,10019423640412651037,6247149438557195259,11368822050605020427,7767447686598765458,11598788564828600503,12990399443272971607,12878242527126391671,2187077659865429464,5526676204924613298,3122222374860272158,52036]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_11 : List (List Nat) := [[w2,w533,w0,w3,w4,w5,w61],[w151,w2,w0,w3,w4,w5,w61],[w2,w1,w0,w3,w266,w4,w5],[w2,w534,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w4,w5,w61],[w2,w535,w1,w0,w3,w4,w5],[w2,w1,w0,w268,w3,w4,w5],[w2,w1,w0,w3,w4,w536,w5],[w2,w1,w0,w3,w4,w269,w5],[w60,w2,w1,w0,w3,w4,w5],[w270,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_11 : LevelN true s28_T 9 s28_d_9_11 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 796 [2173864582204825227,17666589252258579611,2201023934350920513,16335090190162543771,6684843558068046257,16840465018148245871,6076115544620774467,18284405514500898459,2205389613069070145,12818822536030929397,16081880857944109538,6262735899891488481,10068740046138303931,3241658576991665035,7257144108891464170,13514101524136730278,13117982642305886859,7737723518673690287,13555454888514366966,16864758637896842308,11970191401446648410,4503617290364524680,18121372263998665194,17392040203631262588,9563476858468605469,4991309702301854376,2207300912060386052,8882244062313694273,9360748449615488488,13066432708919552542,2205389985848758100,13815267692302245387,16870079282124796105,1105270137043411121,11144770854943686282,1290757247433480874,6558000476897783824,18130098585810447147,9358205908189707163,16522400173240999710,13126750160806431489,16841223223491890048,12788863375556862137,13105674113323753650,1004463107542479337,13699376445192789979,3358310981316273334,11239747773492075276,7976683522261650270,3362115108328859243,12108931147552121016,1290761645506562878,7327468755506016272,13815267717486665910,3110599624616423625,1809866967995627131,3126026718219802288,815916814852011563,16191766355281733150,16841504698468600722,16135005447981305329,13066432721966507281,14765528431907233620,18130098588990770256,13064561719115512731,2165068266134525270,9991810867930379242,11581019195118946986,13021708611090813112,6974316302466396361,3362120424169404011,11668775961182669720,2203924542855964958,16797875886063492619,2515554583088860066,13220631110337034059,10432583717776854052,7723276134496504473,11357364388182116018,16798055866141831799,10514389083084244081,5527017623060236062,33612046963230]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_12 : List (List Nat) := [[w60,w2,w287,w1,w0,w3,w4,w5],[w2,w287,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w273,w4,w5],[w2,w537,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_12 : LevelN true s28_T 9 s28_d_9_12 := levelStep_fast (nl := 211) (nx := s28_x_8) (decHints s28_P 367 [13503591307816195814,7356179721541629542,13143266118865412790,4495123165197742571,13527049361995576292,16130637252093279675,7651100794875232225,10706194586735646219,16335088142659596468,12999185909917425249,13527430534219046466,15016692974259015696,13815830624896038511,16074401530476498875,5959717549832339697,3510076510839027328,15830639862720271435,4906315257706888117,4711182370516152763,5056210006096701364,12675695601612917558,6103878651955801341,10064494773305393887,13045907451785898526,7733219919043174063,12402528484031116629,805763277990308932,11072832554036529802,2157574534504508042,4509205195580772448,18130361368260066827,16077729581811960987,10716740732161032945,813756574656580398,2207292347117378315,16797875886062875113,1]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9 : List (List Nat) := (((s28_d_9_0 ++ (s28_d_9_1 ++ s28_d_9_2)) ++ (s28_d_9_3 ++ (s28_d_9_4 ++ s28_d_9_5))) ++ ((s28_d_9_6 ++ (s28_d_9_7 ++ s28_d_9_8)) ++ ((s28_d_9_9 ++ s28_d_9_10) ++ (s28_d_9_11 ++ s28_d_9_12))))
theorem s28_l_9 : LevelN true s28_T 9 s28_d_9 := (LevelN_append (LevelN_append (LevelN_append s28_l_9_0 (LevelN_append s28_l_9_1 s28_l_9_2)) (LevelN_append s28_l_9_3 (LevelN_append s28_l_9_4 s28_l_9_5))) (LevelN_append (LevelN_append s28_l_9_6 (LevelN_append s28_l_9_7 s28_l_9_8)) (LevelN_append (LevelN_append s28_l_9_9 s28_l_9_10) (LevelN_append s28_l_9_11 s28_l_9_12))))
def s28_x_9 := toC16 s28_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_9 : 108 = s28_d_9.length := by decide +kernel
def s28_d_10_0 : List (List Nat) := [[w2,w1,w0,w7,w3,w4,w5],[w2,w1,w0,w3,w27,w4,w5],[w50,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w4,w183,w5],[w99,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w4,w5,w36],[w51,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w40,w3,w4,w5],[w2,w1,w0,w3,w4,w22,w5],[w42,w2,w1,w0,w3,w4,w5],[w25,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_10_0 : LevelN true s28_T 10 s28_d_10_0 := levelStep_fast (nl := 108) (nx := s28_x_9) (decHints s28_P 827 [5425548160110702155,3200700469343046507,3241232787629091852,4579685412901899166,8034527168039997948,17811620182552957683,2733772397616390082,5704077685841654095,1436718521012708082,13712165594999419727,895702159398843576,6786074905141902124,7736374192211199320,17888064254810452879,12152979310901739366,13788238258413197400,9725364120555587061,6410957126371553461,13605300535564744840,10991068337767763151,13886999632993101960,9939983269332693484,17060170529854059327,9360373790229456569,5425588574033668702,14966236489325864121,16798041655657808066,17960257429159122610,9915099994387988406,11065540998486240937,17777392659051682399,14969051247179046850,3137438385372450748,819908812937848399,13888080255327337839,11054695701734142444,16626550514209757686,13334713894090435777,7593836618408633574,13885922222055351481,12880509131592617698,17527783235866538495,4663353383970791217,17776839076955156660,9194371936199135092,4773614020466065584,17721862723855174136,13341898236085485951,1011964048237965540,14770624784723921995,13326353656569359116,17345908156667530763,2191879505409948957,3421361267930362415,2164907737382622706,7713415379678928491,811756720760704782,17946576198931386206,10277078801866886982,18329528414415087691,13888956166627778448,2202181106897783943,13293513358809475482,11070947857561411462,9966274624945607162,9803079116558731822,17922282591836855945,12123968438435385115,10716765338201155978,10363059621397713375,13802156225609060600,10432883406049806513,10023886569897773563,13360823952755700159,1083953512362776982,9910391930587192820,2204662275562445208,13771604891545476495,9836617520698203128,13262133027355543627,10585829158156361606,8944695010286631048,2243340511093112700,2448145248407854732,9782591880636584415,9782591880636262686,13977416085296769310,5449893341455876207,12662447203946330794,13435920673186827003,7492487897133128086,3526652259590009018,12221232994009021999,3421924221637882639,12221232995315677361,11135898343899181359,11063167199211371945,718599747183217032]) s28_cfg s28_l_9 s28_n_9 rfl (by decide +kernel)
def s28_d_10_1 : List (List Nat) := [[w2,w1,w0,w178,w3,w4,w5],[w2,w1,w0,w3,w4,w5,w61],[w278,w2,w1,w0,w3,w4,w5],[w279,w2,w1,w0,w3,w4,w5],[w2,w1,w0,w3,w280,w4,w5],[w2,w1,w0,w3,w4,w5,w281],[w60,w2,w1,w0,w3,w4,w5],[w179,w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_10_1 : LevelN true s28_T 10 s28_d_10_1 := levelStep_fast (nl := 108) (nx := s28_x_9) (decHints s28_P 663 [2160549088767975067,11810773051736635537,18122704934315887390,16190979085700923592,4505491122880539521,10889133589633479146,810226512893551080,13382462835366343144,11599038303496567545,811786115000010072,16275810394962180111,11239570421735890423,11172194453772851640,13380410749026503579,10357841399811607647,17344559201290205269,14408903185889848224,16192833990297289119,7491063060156691619,5442753804358510746,9707522808220451016,9841465159284744671,16112642554648823976,1287757846393977361,2157422411466284683,13411308172612705185,11666587597652335529,11578956849218849566,16194028415342021406,13812750822745879728,859657498568732864,10439544799165639438,17431666730659264779,6164321642877108172,9361208879095653048,6161452819954572187,9982934326091358904,17431660510952075448,3147191367784157148,812932652401211947,11177383873296927563,796024406987770718,12878639119623363579,12731942086847957922,829472356251513014,12221092682855186911,12892005767677877771,1287919108892496096,2210932173171529982,13373803653324911081,16112719610611097492,801246810473086481,11509244138709818267,801238222148450572,18156661680123743044,9915106737823392489,5434044806366730665,5475563636963212207,6974879252419817670,7563337206483509099,7491259635541130047,17994624727432170378,13453377803789357085,4542799464940085938,12878529785669482939,13405979806015396201,11100040522391528114,840565695740288399,11050981688605796622,10433146675203445945,10995179609185450347,16077458192087947674,17374313425368643073,16816048611985887722,10511597145082159281,772710206238]) s28_cfg s28_l_9 s28_n_9 rfl (by decide +kernel)
def s28_d_10 : List (List Nat) := (s28_d_10_0 ++ s28_d_10_1)
theorem s28_l_10 : LevelN true s28_T 10 s28_d_10 := (LevelN_append s28_l_10_0 s28_l_10_1)
def s28_x_10 := toC16 s28_d_10
theorem s28_n_10 : 19 = s28_d_10.length := rfl
def s28_d_11 : List (List Nat) := [[w2,w1,w0,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_11 : LevelN true s28_T 11 s28_d_11 := levelStep_fast (nl := 19) (nx := s28_x_10) (decHints s28_P 60 [13023934356149500747,15273041346664068278,13924931061805883211,14965689919906828208,13812768415450976176,7778550798558635254,5977243635869466175,17392834652835872575,8057768005560455042,4]) s28_cfg s28_l_10 s28_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 12 := lowSearch s28_B s28_l_11 (by decide +kernel)

def T_raw : Nat := 12948609789512189439
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [14, 11]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [16]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s28_T) (V := 14) (p0 := 0) (p1 := 9) (p2 := 25) (p3 := 27) (by decide +kernel) (by decide +kernel) s28_B (by change LowN true s28_R s28_T 12; exact s28_L) h hlt

end PEqualNP.Outside.V_meta_128115__k14

theorem PEqualNP.Outside.V_meta_128115__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948609789512189439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948609789512189439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128115__k14.upper, PEqualNP.Outside.V_meta_128115__k14.lower⟩
