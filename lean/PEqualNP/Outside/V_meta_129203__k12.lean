import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129203__k12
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
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18446744069414584320
def w4 : Nat := 18374966859414961920
def w5 : Nat := 17361641481138401520
def w6 : Nat := 4042322160
def w7 : Nat := 18446744073456906480
def w8 : Nat := 4278255360
def w9 : Nat := 18446744073692839680
def w10 : Nat := 11574427654092267680
def w11 : Nat := 12297641735351828480
def w12 : Nat := 18446744073709486080
def w13 : Nat := 2459565876494606882
def w14 : Nat := 14757170082422194176
def w15 : Nat := 2863311530
def w16 : Nat := 18446744073692774400
def w17 : Nat := 4294901760
def w18 : Nat := 18446744070846218240
def w19 : Nat := 187647121205930
def w20 : Nat := 6148820867675914240
def w21 : Nat := 3689292520605548544
def w22 : Nat := 264913582878960
def w23 : Nat := 9838263505978427528
def w24 : Nat := 18374686483949813760
def w25 : Nat := 18446727516610621680
def w26 : Nat := 17361376567555522560
def w27 : Nat := 723401728380766730
def w28 : Nat := 13889313184910721216
def w29 : Nat := 17216961135462248174
def w30 : Nat := 1085086035472220160
def w31 : Nat := 18446687779573189836
def w32 : Nat := 225176545447116
def w33 : Nat := 67818908009165040
def w34 : Nat := 12297818344407081120
def w35 : Nat := 14757432788391882478
def w36 : Nat := 280375465148160
def w37 : Nat := 14757245141270676548
def w38 : Nat := 18446744072109465760
def w39 : Nat := 15987159432502824140
def w40 : Nat := 18374779942438196480
def w41 : Nat := 18446744072277895850
def w42 : Nat := 2497847057451721386
def w43 : Nat := 11574515958619894000
def w44 : Nat := 5787213827046133840
def w45 : Nat := 14699973487531969536
def w46 : Nat := 3435973836
def w47 : Nat := 12249977906276641280
def w48 : Nat := 1080880403494997760
def w49 : Nat := 11719107999768421026
def w50 : Nat := 3674993371882992384
def w51 : Nat := 18446744072850558156
def w52 : Nat := 18446650250148948650
def w53 : Nat := 868082074056920076
def w54 : Nat := 17294086455919964160
def w55 : Nat := 12297829382304604320
def w56 : Nat := 3472328296227680304
def w57 : Nat := 15986934255957377024
def w58 : Nat := 16204198715729174752
def w59 : Nat := 18374950366740541440
def w60 : Nat := 18374910784321932288
def w61 : Nat := 2694881440
def w62 : Nat := 4919131752989213764
def w63 : Nat := 14757382013288497344
def w64 : Nat := 281470681805040
def w65 : Nat := 18442505391958978800
def w66 : Nat := 12250071364765024000
def w67 : Nat := 6124988953138320640
def w68 : Nat := 18446462603027804400
def w69 : Nat := 18446462602775101440
def w70 : Nat := 18446744069414628010
def w71 : Nat := 18229723555195321596
def w72 : Nat := 9838338564826909900
def w73 : Nat := 12297829379778152970
def w74 : Nat := 18085043209519168250
def w75 : Nat := 14916149568230969088
def w76 : Nat := 17510262536618963712
def w77 : Nat := 17723336826295808240
def w78 : Nat := 18446744073692835840
def w79 : Nat := 2459715994191571626
def w80 : Nat := 18446744073692826624
def w81 : Nat := 17149969068787297792
def w82 : Nat := 18446462600164474880
def w83 : Nat := 3689345503322124336
def w84 : Nat := 18446462598985482240
def w85 : Nat := 18374967589559402410
def w86 : Nat := 18446744072648442048
def w87 : Nat := 6872211557990727680
def w88 : Nat := 18446744073456844800
def w89 : Nat := 18446744073407622656
def w90 : Nat := 18446744072887521024
def w91 : Nat := 17197820544983690922
def w92 : Nat := 6148909172203540560
def w93 : Nat := 18446744073187418336
def w94 : Nat := 8608349214746279936
def w95 : Nat := 18446744069414646000
def w96 : Nat := 12297641735351869600
def w97 : Nat := 18446744070223048752
def w98 : Nat := 14468034567615334600
def w99 : Nat := 3617008641903833650
def w100 : Nat := 18446744073541120240
def w101 : Nat := 2694902000
def w102 : Nat := 12587190073825341102
def w103 : Nat := 17361464872083148880
def w104 : Nat := 18446674533894045888
def w105 : Nat := 14757170082422243520
def w106 : Nat := 18446500132451983906
def w107 : Nat := 18446462602168762368
def w108 : Nat := 723578337436019370
def w109 : Nat := 9838301035402668714
def w110 : Nat := 2863267840
def w111 : Nat := 18446744072837188608
def w112 : Nat := 12297642465496268970
def w113 : Nat := 1012762419733073422
def w114 : Nat := 6149008514797120170
def w115 : Nat := 11574438692158220970
def w116 : Nat := 2852192000
def w117 : Nat := 12297829379609766570
def w118 : Nat := 18374686483949875200
def w119 : Nat := 18446744073708564720
def w120 : Nat := 18446462598749552640
def w121 : Nat := 12297829379620864170
def w122 : Nat := 18014673391583296000
def w123 : Nat := 14757395258954271744
def w124 : Nat := 6148820867675934800
def w125 : Nat := 3689292520605560880
def w126 : Nat := 18446744073441177600
def w127 : Nat := 18446744073692796160
def w128 : Nat := 17361641478443520080
def w129 : Nat := 17361641479790960800
def w130 : Nat := 18446744070273564672
def w131 : Nat := 18446639212082995360
def w132 : Nat := 12297652773417781770
def w133 : Nat := 5787390436101386480
def w134 : Nat := 12297791853048793224
def w135 : Nat := 12297679264776069666
def w136 : Nat := 2459791053040053998
def w137 : Nat := 14757395258765525184
def w138 : Nat := 18446744070762025040
def w139 : Nat := 12731870419501494448
def w140 : Nat := 18446744069583014410
def w141 : Nat := 17361553176610775200
def w142 : Nat := 48038393173158570
def w143 : Nat := 18446744073698410240
def w144 : Nat := 18446462601596108800
def w145 : Nat := 18446462603027786410
def w146 : Nat := 18446744072850505728
def w147 : Nat := 18446744069667225600
def w148 : Nat := 18446744072277852160
def w149 : Nat := 17361641477111808240
def w150 : Nat := 47851476196393130
def w151 : Nat := 2459565876503519914
def w152 : Nat := 18446744073491510016
def w153 : Nat := 18446744069987246626
def w154 : Nat := 18446744069414625440
def w155 : Nat := 4294963440
def w156 : Nat := 6148820870370816240
def w157 : Nat := 12297923206022496000
def w158 : Nat := 18446744072266754560
def w159 : Nat := 11577242446809702570
def w160 : Nat := 13902824189954408688
def w161 : Nat := 281470681795788
def w162 : Nat := 61680
def w163 : Nat := 15790320
def w164 : Nat := 18446462603027808000
def w165 : Nat := 18446515585744318512
def w166 : Nat := 17361588498421825728
def w167 : Nat := 17216698429492559872
def w168 : Nat := 4008636142
def w169 : Nat := 11574251045037015040
def w170 : Nat := 17723071912712929280
def w171 : Nat := 14974187289516638208
def w172 : Nat := 3038287259199220266
def w173 : Nat := 4042260480
def w174 : Nat := 18446462603011031040
def w175 : Nat := 18446727516593909760
def w176 : Nat := 6148914691152302160
def w177 : Nat := 18446744069616700428
def w178 : Nat := 18446744073608952320
def w179 : Nat := 18446556426571633920
def w180 : Nat := 187651399417770
def w181 : Nat := 18446744072266776320
def w182 : Nat := 264916277719280
def w183 : Nat := 281470681787050
def w184 : Nat := 3689348814691381296
def w185 : Nat := 18446462603027795148
def w186 : Nat := 18446462599591821312
def w187 : Nat := 18446612720724707464
def w188 : Nat := 17361429550272098352
def w189 : Nat := 12297829382472990720
def w190 : Nat := 3472540227093983472
def w191 : Nat := 13889366167627297008
def w192 : Nat := 12153149036796881064
def w193 : Nat := 14757395255733783564
def w194 : Nat := 14757170082422246400
def w195 : Nat := 8608424273594762308
def w196 : Nat := 17216961131689414158
def w197 : Nat := 3772834016
def w198 : Nat := 5832250510525092080
def w199 : Nat := 11596945995831746800
def w200 : Nat := 4278211840
def w201 : Nat := 18446727516442194160
def w202 : Nat := 280378317274880
def w203 : Nat := 12297923205865206000
def w204 : Nat := 2459565878650512034
def w205 : Nat := 3689517697150995660
def w206 : Nat := 3674993375104267008
def w207 : Nat := 18374686483965604080
def w208 : Nat := 72057589758750960
def w209 : Nat := 71776119077929200
def w210 : Nat := 8102099357864587376
def w211 : Nat := 4294954188
def w212 : Nat := 262705969688302
def w213 : Nat := 768438411859724970
def w214 : Nat := 15046755950319947984
def w215 : Nat := 3526372316402430192
def w216 : Nat := 18446537661876225092
def w217 : Nat := 13527405908887011328
def w218 : Nat := 18446475848706886668
def w219 : Nat := 18446726485818470400
def w220 : Nat := 18446473641093696010
def w221 : Nat := 17361641477096141040
def w222 : Nat := 18446550907555369040
def w223 : Nat := 12659337080509235200
def w224 : Nat := 6196671613727866880
def w225 : Nat := 17361652519204354810
def w226 : Nat := 4557361348983324672
def w227 : Nat := 9982943851654580874
def w228 : Nat := 18374966855388368640
def w229 : Nat := 18422818335611355050
def w230 : Nat := 12297829382472376480
def w231 : Nat := 6148820870528040960
def w232 : Nat := 14974415777468305152
def w233 : Nat := 18446462603027755056
def w234 : Nat := 17216961135446650368
def w235 : Nat := 17216961135226446048
def w236 : Nat := 11574427655434465440
def w237 : Nat := 18446744069666246400
def w238 : Nat := 18085043209502784000
def w239 : Nat := 4278255530
def w240 : Nat := 1085350949055099120
def w241 : Nat := 18446744072277893280
def w242 : Nat := 18446518678120772352
def w243 : Nat := 18446744070270235392
def w244 : Nat := 17361641480329937088
def w245 : Nat := 18446686903399861248
def w246 : Nat := 3233857728
def w247 : Nat := 176609055252640
def w248 : Nat := 18084767257870336000
def w249 : Nat := 275951648832250
def w250 : Nat := 4210752250
def w251 : Nat := 18446649520004508160
def w252 : Nat := 18229445395933298688
def w253 : Nat := 278159262022908
def w254 : Nat := 17578393774649966592
def w255 : Nat := 14757395259776105724
def w256 : Nat := 14757395255545037004
def w257 : Nat := 17216923606038006988
def w258 : Nat := 18446462602725818368
def w259 : Nat := 18446462601584967680
def w260 : Nat := 18446462602205724672
def w261 : Nat := 14757395258966851776
def w262 : Nat := 18446744071418871808
def w263 : Nat := 18446687779556477952
def w264 : Nat := 14699973487582301952
def w265 : Nat := 18374966858609643264
def w266 : Nat := 2242511139975921664
def w267 : Nat := 3993038336
def w268 : Nat := 15597806
def w269 : Nat := 235802126
def w270 : Nat := 18446744073136832512
def w271 : Nat := 2459565879997952754
def w272 : Nat := 18446744071014645760
def w273 : Nat := 17578661999636706048
def w274 : Nat := 18446744073541058560
def w275 : Nat := 12249977907634567920
def w276 : Nat := 9838113388281462784
def w277 : Nat := 187651163486970
def w278 : Nat := 18446742978481749760
def w279 : Nat := 15987178197214940364
def w280 : Nat := 18446744070475677696
def w281 : Nat := 18446744073658957824
def w282 : Nat := 14699973488353017072
def w283 : Nat := 3689573991236825328
def w284 : Nat := 3689292523839418608
def w285 : Nat := 9838263507056380104
def w286 : Nat := 2459565876764095026
def w287 : Nat := 12249977907618839040
def w288 : Nat := 17216961134384295598
def w289 : Nat := 808464432
def w290 : Nat := 17216961131469209838
def w291 : Nat := 14757395256676992068
def w292 : Nat := 18446744069414636748
def w293 : Nat := 17361641477904543792
def w294 : Nat := 1347440720
def w295 : Nat := 12297829383899119530
def w296 : Nat := 18446744070559908932
def w297 : Nat := 18085032171453214960
def w298 : Nat := 12297829380182385186
def w299 : Nat := 18446479095702163200
def w300 : Nat := 18085043205324800250
def w301 : Nat := 18446556061516125440
def w302 : Nat := 12321567108377804800
def w303 : Nat := 18446744072109486320
def w304 : Nat := 6148820870528106240
def w305 : Nat := 43690
def w306 : Nat := 6148914691236495360
def w307 : Nat := 868082078133845772
def w308 : Nat := 3472328299700617008
def w309 : Nat := 3746713415867891712
def w310 : Nat := 9847833801217706154
def w311 : Nat := 14771525306237779968
def w312 : Nat := 18446687775294947532
def w313 : Nat := 1152640029898506240
def w314 : Nat := 18446727512332370160
def w315 : Nat := 17361641481390063600
def w316 : Nat := 12297829383820475130
def w317 : Nat := 18446744069430374640
def w318 : Nat := 17361641481138339840
def w319 : Nat := 71776119077928960
def w320 : Nat := 18446742978492890880
def w321 : Nat := 281470681808640
def w322 : Nat := 281470681804288
def w323 : Nat := 15987146186823680192
def w324 : Nat := 14757395258887161856
def w325 : Nat := 18446462602927144960
def w326 : Nat := 15987196961927065326
def w327 : Nat := 18398892962585378730
def w328 : Nat := 14757395257813421056
def w329 : Nat := 281470681796352
def w330 : Nat := 281470681795584
def w331 : Nat := 14757395258954268672
def w332 : Nat := 3689348814738567168
def w333 : Nat := 281470681804800
def w334 : Nat := 1075813776603614958
def w335 : Nat := 17216945682169913568
def w336 : Nat := 17216713882784894478
def w337 : Nat := 18446709855705096416
def w338 : Nat := 18446744073423159296
def w339 : Nat := 17050888365133589664
def w340 : Nat := 15987163847729205456
def w341 : Nat := 2459795468266435314
def w342 : Nat := 14699973488113544874
def w343 : Nat := 18446744072564178944
def w344 : Nat := 18446744072109424640
def w345 : Nat := 14468025737162571968
def w346 : Nat := 18014662396467015680
def w347 : Nat := 16927554084232937664
def w348 : Nat := 12587011257156897804
def w349 : Nat := 6149085781258793200
def w350 : Nat := 12297906648934707440
def w351 : Nat := 15408433634571829440
def w352 : Nat := 6727546665606908940
def w353 : Nat := 17678299799219466240
def w354 : Nat := 6872316419617259520
def w355 : Nat := 18446744073625272320
def w356 : Nat := 4294922320
def w357 : Nat := 18446744072362065920
def w358 : Nat := 17149931685391944704
def w359 : Nat := 18446744073456885920
def w360 : Nat := 18446744073692839850
def w361 : Nat := 17294086456087738880
def w362 : Nat := 18374966859414918400
def w363 : Nat := 18446744070121990698
def w364 : Nat := 4557430888798814208
def w365 : Nat := 18446744070980960256
def w366 : Nat := 18446744073507373056
def w367 : Nat := 18446744072901033984
def w368 : Nat := 18446744073695985456
def w369 : Nat := 3472936704
def w370 : Nat := 18446744073127919616
def w371 : Nat := 18446744069987281578
def w372 : Nat := 18446744073456894144
def w373 : Nat := 2459528349226279072
def w374 : Nat := 18446744069583055530
def w375 : Nat := 6148914691236188240
def w376 : Nat := 3689348814741712944
def w377 : Nat := 9838263505978445004
def w378 : Nat := 17723342345328783600
def w379 : Nat := 11574427654092288240
def w380 : Nat := 9838263507119295624
def w381 : Nat := 187647121227690
def w382 : Nat := 18446744071705233544
def w383 : Nat := 8608480567613223024
def w384 : Nat := 9838263507864844536
def w385 : Nat := 9838263507974946696
def w386 : Nat := 5497853135693827148
def w387 : Nat := 15987178196995985616
def w388 : Nat := 2459565880202428194
def w389 : Nat := 13527612320535064752
def w390 : Nat := 4919131755953583348
def w391 : Nat := 4919131756126601028
def w392 : Nat := 18446462600332902400
def w393 : Nat := 11574427655686127520
def w394 : Nat := 723401732491247370
def w395 : Nat := 5787213829982191440
def w396 : Nat := 6196766167348039920
def w397 : Nat := 18446744070840669440
def w398 : Nat := 12321755120402473200
def w399 : Nat := 6124988955838445040
def w400 : Nat := 2459528347070365696
def w401 : Nat := 4919281870686178508
def w402 : Nat := 723390690314813440
def w403 : Nat := 4294945450
def w404 : Nat := 11718929183099977728
def w405 : Nat := 2497808943911927808
def w406 : Nat := 12297641735183400960
def w407 : Nat := 6149102338273505520
def w408 : Nat := 12297641736699310320
def w409 : Nat := 12297641732656988160
def w410 : Nat := 12297641736777957120
def w411 : Nat := 12297641732499701760
def w412 : Nat := 18446650249896304800
def w413 : Nat := 18446650246106647050
def w414 : Nat := 18446650245870715050
def w415 : Nat := 18446556426335703120
def w416 : Nat := 2290649224
def w417 : Nat := 14757395259540303598
def w418 : Nat := 572662306
def w419 : Nat := 17361641481306831610
def w420 : Nat := 168430090
def w421 : Nat := 2728567458
def w422 : Nat := 581575338
def w423 : Nat := 2863308960
def w424 : Nat := 11184810
def w425 : Nat := 13889313185967701952
def w426 : Nat := 18229723550967398652
def w427 : Nat := 6727533419927764992
def w428 : Nat := 18446744072143151778
def w429 : Nat := 15948653659115814912
def w430 : Nat := 18446744069996159658
def w431 : Nat := 3746770586126266608
def w432 : Nat := 14771750701624246512
def w433 : Nat := 3674993375119995888
def w434 : Nat := 14757170083230707952
def w435 : Nat := 14757170083277897472
def w436 : Nat := 18446687779320545472
def w437 : Nat := 18446687775530880012
def w438 : Nat := 18446518896911462448
def w439 : Nat := 225180587719932
def w440 : Nat := 225180823650252
def w441 : Nat := 14757451552901886192
def w442 : Nat := 3689292524028165888
def w443 : Nat := 17365598692207165440
def w444 : Nat := 12297829379778194090
def w445 : Nat := 17361376567807246080
def w446 : Nat := 12297829382472993290
def w447 : Nat := 264917861072880
def w448 : Nat := 1085086039498817280
def w449 : Nat := 6148820867844341760
def w450 : Nat := 17361377598347673840
def w451 : Nat := 18446463697991762160
def w452 : Nat := 187647289633450
def w453 : Nat := 12297641735351831050
def w454 : Nat := 18374966859163299840
def w455 : Nat := 6148820870370754560
def w456 : Nat := 187649816046250
def w457 : Nat := 280379507408880
def w458 : Nat := 4026593280
def w459 : Nat := 18446462602219290624
def w460 : Nat := 12252616777133591050
def w461 : Nat := 12297829382461849600
def w462 : Nat := 14757395258967588864
def w463 : Nat := 3689348814741897216
def w464 : Nat := 1085102592571146240
def w465 : Nat := 723401731065162250
def w466 : Nat := 1085086039498752000
def w467 : Nat := 12297641735351872000
def w468 : Nat := 187649973332650
def w469 : Nat := 14757395259823292364
def w470 : Nat := 3689292520605561600
def w471 : Nat := 12297829383904668330
def w472 : Nat := 1431633920
def w473 : Nat := 6124988955990447360
def w474 : Nat := 3435921408
def w475 : Nat := 14757395259826621644
def w476 : Nat := 858980352
def w477 : Nat := 14757395255531719884
def w478 : Nat := 17361641481391042800
def w479 : Nat := 252641280
def w480 : Nat := 57421771435671756
def w481 : Nat := 18422801799987261600
def w482 : Nat := 18446740762289765628
def w483 : Nat := 52982716575792
def w484 : Nat := 14771750482783227084
def w485 : Nat := 18446744073692823552
def w486 : Nat := 18374897590182395904
def w487 : Nat := 281470697533680
def w488 : Nat := 18446744073692831744
def w489 : Nat := 67555025218437360
def w490 : Nat := 71777214293606640
def w491 : Nat := 8608402197462855728
def w492 : Nat := 18374932774554492928
def w493 : Nat := 18437984131425034464
def w494 : Nat := 18378642586917015054
def w495 : Nat := 1296773840986116336
def w496 : Nat := 67007459837742830
def w497 : Nat := 17213005032495046880
def w498 : Nat := 17153663487987027470
def w499 : Nat := 18446537661859513344
def w500 : Nat := 18446537657598017604
def w501 : Nat := 6872476471573606640
def w502 : Nat := 18446744073692839840
def w503 : Nat := 4278214400
def w504 : Nat := 18446567464637587200
def w505 : Nat := 176613333467040
def w506 : Nat := 432069363571295436
def w507 : Nat := 70424793517273850
def w508 : Nat := 3689348814721790464
def w509 : Nat := 281470681807360
def w510 : Nat := 14468034567602227200
def w511 : Nat := 3617008641900556800
def w512 : Nat := 18446550907538657280
def w513 : Nat := 18446550903277158480
def w514 : Nat := 7378810217756544204
def w515 : Nat := 6510781126416199920
def w516 : Nat := 9838188447129945156
def w517 : Nat := 12249884447788258560
def w518 : Nat := 18378166489792142604
def w519 : Nat := 18388326131853980976
def w520 : Nat := 14757395258954236928
def w521 : Nat := 3689348814738559232
def w522 : Nat := 281470681765120
def w523 : Nat := 17510272062856428458
def w524 : Nat := 14916185482747506602
def w525 : Nat := 14757245141257307136
def w526 : Nat := 3689311285314326784
def w527 : Nat := 12898576517117833984
def w528 : Nat := 3689348814453355264
def w529 : Nat := 12541679492244766476
def w530 : Nat := 13416503874683993904
def w531 : Nat := 18229723555060576496
def w532 : Nat := 3472328298383601904
def w533 : Nat := 3674993374164745984
def w534 : Nat := 17578661999618945264
def w535 : Nat := 13889313185449701616
def w536 : Nat := 14699973488102407936
def w537 : Nat := 1080880406179413760
def w538 : Nat := 17294086456087740160
def w539 : Nat := 18442521884465623280
def w540 : Nat := 67555027902853360
def w541 : Nat := 17822418285863760640
def w542 : Nat := 16092996446132227840
def w543 : Nat := 12295091899166945520
def w544 : Nat := 6194121777542983920
def w545 : Nat := 12297923206022430720
def w546 : Nat := 9838338564817996800
def w547 : Nat := 2459584641204499200
def w548 : Nat := 12297641735340687360
def w549 : Nat := 14757395257249654374
def w550 : Nat := 17361641478611950170
def w551 : Nat := 18446462600164518570
def w552 : Nat := 18446674533877334016
def w553 : Nat := 18446674529615806656
def w554 : Nat := 18374788738531220736
def w555 : Nat := 11673610612327382784
def w556 : Nat := 3689348814738567936
def w557 : Nat := 18446462602809704448
def w558 : Nat := 281470681805568
def w559 : Nat := 18446744071385186304
def w560 : Nat := 17197805108871225504
def w561 : Nat := 18299797578733449456
def w562 : Nat := 2351143919617634544
def w563 : Nat := 2497844815478792352
def w564 : Nat := 15948882701131829328
def w565 : Nat := 17197818303010761888
def w566 : Nat := 15948895895271365712
def w567 : Nat := 18446744071416643584
def w568 : Nat := 18446744073530572800
def w569 : Nat := 18446744071013990400
def w570 : Nat := 252702960
def w571 : Nat := 18446727512568361200
def w572 : Nat := 18446744069667287280
def w573 : Nat := 17149966869764041728
def w574 : Nat := 18446744072266752000
def w575 : Nat := 14757382013275127808
def w576 : Nat := 3689345503318781952
def w577 : Nat := 264913582878720
def w578 : Nat := 18446462598985543920
def w579 : Nat := 9856348548114204872
def w580 : Nat := 2464087137028551218
def w581 : Nat := 17198876093326470830
def w582 : Nat := 2495735960766161570
def w583 : Nat := 18085043209518510320
def w584 : Nat := 5787213827056660720
def w585 : Nat := 14757395258969878254
def w586 : Nat := 14757395258958693444
def w587 : Nat := 15987178197213826252
def w588 : Nat := 9838263505982901452
def w589 : Nat := 17723342345328455920
def w590 : Nat := 11574427654097531120
def w591 : Nat := 17216961135457774250
def w592 : Nat := 2459565876503554730
def w593 : Nat := 18229723555194532080
def w594 : Nat := 3472328296240312560
def w595 : Nat := 17578661999652434160
def w596 : Nat := 13889313184913879280
def w597 : Nat := 12297829382461914880
def w598 : Nat := 11574515955935539440
def w599 : Nat := 12297829381041400490
def w600 : Nat := 14757395256390700236
def w601 : Nat := 17361641477348782320
def w602 : Nat := 10344486871501832192
def w603 : Nat := 18446744071301001328
def w604 : Nat := 4294936712
def w605 : Nat := 2004287488
def w606 : Nat := 18446462601023455232
def w607 : Nat := 17908837185407744136
def w608 : Nat := 10342674360942759816
def w609 : Nat := 17940239237504338056
def w610 : Nat := 8608472841084956784
def w611 : Nat := 9838387132317104376
def w612 : Nat := 10344636989198796936
def w613 : Nat := 18413117198488340616
def w614 : Nat := 9838394347862163336
def w615 : Nat := 8608480567731093504
def w616 : Nat := 9838263507982715016
def w617 : Nat := 5642533481369980494
def w618 : Nat := 2233819500556328704
def w619 : Nat := 18446744069650386446
def w620 : Nat := 4008574976
def w621 : Nat := 18446744069414645486
def w622 : Nat := 18446462599019167744
def w623 : Nat := 16208139425533583598
def w624 : Nat := 1013009672410427118
def w625 : Nat := 16204214169021509358
def w626 : Nat := 67253750442421998
def w627 : Nat := 17216699451694776558
def w628 : Nat := 17216961135462187008
def w629 : Nat := 17216961131453673198
def w630 : Nat := 3399936244479623168
def w631 : Nat := 18446744072917930192
def w632 : Nat := 4294910498
def w633 : Nat := 3722248192
def w634 : Nat := 18446462599305494528
def w635 : Nat := 17447774138291909154
def w636 : Nat := 3396328892856938274
def w637 : Nat := 17506092235042726434
def w638 : Nat := 3399973773903864354
def w639 : Nat := 18384294162584445474
def w640 : Nat := 2459808868564401954
def w641 : Nat := 15987178197214887936
def w642 : Nat := 2459565880216855074
def w643 : Nat := 5714786453487026176
def w644 : Nat := 18446744072378953904
def w645 : Nat := 4294919236
def w646 : Nat := 3149594624
def w647 : Nat := 18446462599878148096
def w648 : Nat := 17601461820663854148
def w649 : Nat := 5711777382218878788
def w650 : Nat := 17650807902529930308
def w651 : Nat := 13527600178847789232
def w652 : Nat := 4919326022949991668
def w653 : Nat := 5714861512335508548
def w654 : Nat := 18393901841219077188
def w655 : Nat := 4919337361663655748
def w656 : Nat := 13527612320720289792
def w657 : Nat := 4919131756138808388
def w658 : Nat := 4294942880
def w659 : Nat := 1600061440
def w660 : Nat := 18446462601427681280
def w661 : Nat := 17723248521768181920
def w662 : Nat := 12442509728149187756
def w663 : Nat := 12943542831852598176
def w664 : Nat := 17072196900484849824
def w665 : Nat := 6872295447291972684
def w666 : Nat := 11574511543393512684
def w667 : Nat := 12948869965690413216
def w668 : Nat := 6872316419297266764
def w669 : Nat := 11574427655372336364
def w670 : Nat := 12655308057587265440
def w671 : Nat := 6872299862518354000
def w672 : Nat := 6872316419364638800
def w673 : Nat := 18419899089289257120
def w674 : Nat := 11574532107696930720
def w675 : Nat := 11574427651407872160
def w676 : Nat := 11574427655692329120
def w677 : Nat := 3673304496252531450
def w678 : Nat := 14482108531202509050
def w679 : Nat := 3617229403222899450
def w680 : Nat := 18084988019189401800
def w681 : Nat := 18084822448200102450
def w682 : Nat := 14468089757945101050
def w683 : Nat := 18085043208677017800
def w684 : Nat := 18085043206150566450
def w685 : Nat := 4210688000
def w686 : Nat := 18446744069414648570
def w687 : Nat := 4194368000
def w688 : Nat := 16384250
def w689 : Nat := 18446462598817054720
def w690 : Nat := 70644695842880250
def w691 : Nat := 18084768331612160250
def w692 : Nat := 18085043209519104000
def w693 : Nat := 18085043205308480250
def w694 : Nat := 4294904330
def w695 : Nat := 4126474240
def w696 : Nat := 18446462598901268480
def w697 : Nat := 14846905667382070794
def w698 : Nat := 4254277713131092746
def w699 : Nat := 14901859258551110154
def w700 : Nat := 17723288258805613764
def w701 : Nat := 723618074473451214
def w702 : Nat := 4268016110923352586
def w703 : Nat := 17723342344503477444
def w704 : Nat := 723401731681996494
def w705 : Nat := 723666641963645690
def w706 : Nat := 18377512271783528970
def w707 : Nat := 723671108729634570
def w708 : Nat := 17723342345328721920
def w709 : Nat := 723401732507240970
def w710 : Nat := 2947481600
def w711 : Nat := 18446462600080261120
def w712 : Nat := 18084855562397962320
def w713 : Nat := 15875430926332779600
def w714 : Nat := 8309268101867795280
def w715 : Nat := 15914683491453522000
def w716 : Nat := 12659491613432581260
def w717 : Nat := 5787368359969479900
def w718 : Nat := 8319081243147980880
def w719 : Nat := 12659530246073912460
def w720 : Nat := 5787213829404155100
def w721 : Nat := 18397292786619535440
def w722 : Nat := 5787406241581039440
def w723 : Nat := 12659530246663372800
def w724 : Nat := 5787213829993615440
def w725 : Nat := 12614301084225044480
def w726 : Nat := 18446744070772510960
def w727 : Nat := 4294945280
def w728 : Nat := 18446744070857359360
def w729 : Nat := 1442775040
def w730 : Nat := 16915778314696714944
def w731 : Nat := 6123863036051346684
def w732 : Nat := 12541590431802895884
def w733 : Nat := 13416428008381659696
def w734 : Nat := 17207315197258934784
def w735 : Nat := 6196747256691901644
def w736 : Nat := 12250053549240676044
def w737 : Nat := 13489312229022214656
def w738 : Nat := 6196766167144350924
def w739 : Nat := 12249977907430878924
def w740 : Nat := 18082139425079339520
def w741 : Nat := 6196760605450260720
def w742 : Nat := 12250066897999035120
def w743 : Nat := 12614488001201809920
def w744 : Nat := 6196766167432888320
def w745 : Nat := 12249977907719416320
def w746 : Nat := 6849693559848632320
def w747 : Nat := 18446744072114708720
def w748 : Nat := 4294923520
def w749 : Nat := 18446744072283422720
def w750 : Nat := 2868838400
def w751 : Nat := 18446462600158904320
def w752 : Nat := 15402545749803718080
def w753 : Nat := 12176793295623334140
def w754 : Nat := 6704836252929907980
def w755 : Nat := 8444378152304670000
def w756 : Nat := 15982242639840564480
def w757 : Nat := 12321717518132545740
def w758 : Nat := 6125139362893061580
def w759 : Nat := 8589302374813881600
def w760 : Nat := 12321755119997454540
def w761 : Nat := 6124988955433426380
def w762 : Nat := 17721757996317431040
def w763 : Nat := 12321744061030441200
def w764 : Nat := 6125165905790957040
def w765 : Nat := 6849787018337015040
def w766 : Nat := 12321755120571187200
def w767 : Nat := 6124988956007159040
def w768 : Nat := 3617006434290642992
def w769 : Nat := 18446744070762066160
def w770 : Nat := 18082217421685453040
def w771 : Nat := 5832426432385577200
def w772 : Nat := 18446744072266711040
def w773 : Nat := 6149102336926067370
def w774 : Nat := 3038240899322216448
def w775 : Nat := 12152963597288865792
def w776 : Nat := 6076759957906455804
def w777 : Nat := 13455119822572105776
def w778 : Nat := 9982791526344425472
def w779 : Nat := 17197782431443897344
def w780 : Nat := 13522676909374845696
def w781 : Nat := 9847683537491853312
def w782 : Nat := 6149046044221361356
def w783 : Nat := 12297866911897275596
def w784 : Nat := 12297641734779174912
def w785 : Nat := 6149102338071383244
def w786 : Nat := 12297641736497188044
def w787 : Nat := 12297641733061214208
def w788 : Nat := 18062513142518968320
def w789 : Nat := 768426686599004160
def w790 : Nat := 12657946198299774720
def w791 : Nat := 11577065794804776960
def w792 : Nat := 4557407708860328490
def w793 : Nat := 18229630835441313960
def w794 : Nat := 17578572591318409890
def w795 : Nat := 14974339614826793610
def w796 : Nat := 3746751529407685290
def w797 : Nat := 14771675569963632810
def w798 : Nat := 3689480167726754474
def w799 : Nat := 14757357729543400106
def w800 : Nat := 18446650249289959560
def w801 : Nat := 18446650246712992290
def w802 : Nat := 1152651755159227050
def w803 : Nat := 17365775344212091050
def w804 : Nat := 1085273682593426090
def w805 : Nat := 17361564214676728490
def w806 : Nat := 18446744073456865360
def w807 : Nat := 13889359544787725034
def w808 : Nat := 18229538115687306324
def w809 : Nat := 868260890725363374
def w810 : Nat := 3472480621537835706
def w811 : Nat := 14700011601071763114
def w812 : Nat := 3675143635608845226
def w813 : Nat := 18446556425729360964
def w814 : Nat := 187650557144814
def w815 : Nat := 17294098181180684970
def w816 : Nat := 1081057055499923370
def w817 : Nat := 187647121203360
def w818 : Nat := 187647121164810
def w819 : Nat := 187647121162410
def w820 : Nat := 4126535920
def w821 : Nat := 17072298450691620092
def w822 : Nat := 5497782492071726092
def w823 : Nat := 6845487927871409920
def w824 : Nat := 14757395256676974592
def w825 : Nat := 18446744073136884940
def w826 : Nat := 2290666700
def w827 : Nat := 3689348814169243648
def w828 : Nat := 17361641478443499520
def w829 : Nat := 1085102592402718720
def w830 : Nat := 18374966856562769920
def w831 : Nat := 12153241756550888700
def w832 : Nat := 8463724059399893040
def w833 : Nat := 15948877959487933440
def w834 : Nat := 8598835140628919040
def w835 : Nat := 12297923205460970700
def w836 : Nat := 6148820869966580940
def w837 : Nat := 6869413300897386240
def w838 : Nat := 4557430888445127210
def w839 : Nat := 18229723553780508840
def w840 : Nat := 17578661998288347810
def w841 : Nat := 14974415776319703690
def w842 : Nat := 3746770585886794410
def w843 : Nat := 14771750700680120490
def w844 : Nat := 3689573991001008810
def w845 : Nat := 18446687778141538440
def w846 : Nat := 18446518895732466210
def w847 : Nat := 14757451551958674090
def w848 : Nat := 1152657617700129450
def w849 : Nat := 17365863668866785450
def w850 : Nat := 1085367506069793450
def w851 : Nat := 18446727515178967200
def w852 : Nat := 18446479158695037450
def w853 : Nat := 17361658036889889450
def w854 : Nat := 1085086036819640320
def w855 : Nat := 72057589754145450
def w856 : Nat := 18446463696812769450
def w857 : Nat := 13889313185449697504
def w858 : Nat := 868082074090606094
def w859 : Nat := 14699973488102403584
def w860 : Nat := 1085086038167060480
def w861 : Nat := 14757395258967650030
def w862 : Nat := 14757395258967606340
def w863 : Nat := 13889313185618127594
def w864 : Nat := 707406378
def w865 : Nat := 2829625512
def w866 : Nat := 18229723552365696084
def w867 : Nat := 868082076785487534
def w868 : Nat := 3472328298552015546
def w869 : Nat := 2324335242
def w870 : Nat := 3674993374175869866
def w871 : Nat := 2292877482
def w872 : Nat := 14757170082994891434
def w873 : Nat := 572697258
def w874 : Nat := 2863302792
def w875 : Nat := 18446687776709887044
def w876 : Nat := 225179408723694
def w877 : Nat := 2863276578
def w878 : Nat := 3689292522896206506
def w879 : Nat := 2290657962
def w880 : Nat := 17294086456098880170
def w881 : Nat := 178916010
def w882 : Nat := 1080880406190534570
def w883 : Nat := 2695536810
def w884 : Nat := 17361376567723993770
def w885 : Nat := 168471210
def w886 : Nat := 18446727513747312720
def w887 : Nat := 264916446149370
def w888 : Nat := 2863270410
def w889 : Nat := 1085086038167104170
def w890 : Nat := 2694884010
def w891 : Nat := 18374686483960998570
def w892 : Nat := 280378328416170
def w893 : Nat := 2863268010
def w894 : Nat := 15408221703705526272
def w895 : Nat := 12297783022596030592
def w896 : Nat := 4294951104
def w897 : Nat := 9259588483150817962
def w898 : Nat := 1061093376
def w899 : Nat := 12297829381765628032
def w900 : Nat := 18446462601966649344
def w901 : Nat := 18428941610357145792
def w902 : Nat := 13889382454143287232
def w903 : Nat := 13889313185971814592
def w904 : Nat := 6293499005738876928
def w905 : Nat := 18446744072244209832
def w906 : Nat := 144865785184168618
def w907 : Nat := 4244373504
def w908 : Nat := 12297643942965019138
def w909 : Nat := 18446744069414649084
def w910 : Nat := 12297829379643408898
def w911 : Nat := 18446462598783369216
def w912 : Nat := 71209853409623292
def w913 : Nat := 18229446478265057532
def w914 : Nat := 18229723555195256832
def w915 : Nat := 18229723550950948092
def w916 : Nat := 11673508357745975808
def w917 : Nat := 6701458501668986112
def w918 : Nat := 18446641419696186018
def w919 : Nat := 178816668443298
def w920 : Nat := 12297650565804591112
def w921 : Nat := 4294904844
def w922 : Nat := 578900199373056682
def w923 : Nat := 4092788736
def w924 : Nat := 12297829379744466952
def w925 : Nat := 18446744073693626124
def w926 : Nat := 4076925696
def w927 : Nat := 18446462598934953984
def w928 : Nat := 18378077429350272012
def w929 : Nat := 868349255382531852
def w930 : Nat := 17578661999652569088
def w931 : Nat := 868082078149708812
def w932 : Nat := 8463671076683317248
def w933 : Nat := 18446744071738919562
def w934 : Nat := 12297677057162879008
def w935 : Nat := 4294914096
def w936 : Nat := 2315037856128608938
def w937 : Nat := 3486449664
def w938 : Nat := 12297829380148699168
def w939 : Nat := 18446462599541293056
def w940 : Nat := 18388250265551646768
def w941 : Nat := 3472555895134682928
def w942 : Nat := 14974415777481818112
def w943 : Nat := 3472328299714129968
def w944 : Nat := 2350914877601620128
def w945 : Nat := 17508573660988502778
def w946 : Nat := 146932179850101258
def w947 : Nat := 15010726603536781392
def w948 : Nat := 18446500716567536298
def w949 : Nat := 38113539793578
def w950 : Nat := 9946914504871414282
def w951 : Nat := 14920144093975609344
def w952 : Nat := 18446744070235631856
def w953 : Nat := 12297791268933240832
def w954 : Nat := 4294953984
def w955 : Nat := 9800020438561106602
def w956 : Nat := 18446744070286934016
def w957 : Nat := 872349696
def w958 : Nat := 12297829381891459072
def w959 : Nat := 18446462602155393024
def w960 : Nat := 18226291996584102912
def w961 : Nat := 3746767223218188528
def w962 : Nat := 14700027294882266352
def w963 : Nat := 14920368394347727872
def w964 : Nat := 3746770586177568768
def w965 : Nat := 14699973488404319232
def w966 : Nat := 8598779065535889408
def w967 : Nat := 18446744071707461802
def w968 : Nat := 3029279922503428618
def w969 : Nat := 4543850550098067456
def w970 : Nat := 18446744072651587824
def w971 : Nat := 12297679118747181568
def w972 : Nat := 4294914816
def w973 : Nat := 2450145844981181098
def w974 : Nat := 18446744072853848064
def w975 : Nat := 3439263744
def w976 : Nat := 12297829380180156928
def w977 : Nat := 18446462599588478976
def w978 : Nat := 17577605424812667648
def w979 : Nat := 14771737443262513392
def w980 : Nat := 3675205508907725808
def w981 : Nat := 4543906625191097088
def w982 : Nat := 14771750701826506752
def w983 : Nat := 3674993375322256128
def w984 : Nat := 9982802564410378762
def w985 : Nat := 18446744070223098096
def w986 : Nat := 12297829381900337152
def w987 : Nat := 18216198479838769152
def w988 : Nat := 14973359357260730112
def w989 : Nat := 3689557434188427504
def w990 : Nat := 14757434996005073136
def w991 : Nat := 18446744072277887112
def w992 : Nat := 1152654100211371212
def w993 : Nat := 17365810674613076172
def w994 : Nat := 1085311212017667276
def w995 : Nat := 17361601744100969676
def w996 : Nat := 723437050191817258
def w997 : Nat := 12297829379609731618
def w998 : Nat := 4278242304
def w999 : Nat := 16711884
def w1000 : Nat := 18446744072277860898
def w1001 : Nat := 723543015624968842
def w1002 : Nat := 18446744073456857136
def w1003 : Nat := 12297829379609757832
def w1004 : Nat := 17294100526232829132
def w1005 : Nat := 1081092385900908492
def w1006 : Nat := 18446744071705242282
def w1007 : Nat := 3038251937388169738
def w1008 : Nat := 18446744072648454384
def w1009 : Nat := 12297829380182376448
def w1010 : Nat := 17524614461899665408
def w1011 : Nat := 4554000141936430848
def w1012 : Nat := 6148820868248567808
def w1013 : Nat := 1152657617735912652
def w1014 : Nat := 17365863669405892812
def w1015 : Nat := 1085367506103487692
def w1016 : Nat := 18446727515751628992
def w1017 : Nat := 18446479159267691532
def w1018 : Nat := 17361658037428866252
def w1019 : Nat := 723401728919743018
def w1020 : Nat := 1085086036280672256
def w1021 : Nat := 72057589756382412
def w1022 : Nat := 18446463697385423052
def w1023 : Nat := 187647693859498
def w1024 : Nat := 12297641735351837218
def w1025 : Nat := 6148820869966528512
def w1026 : Nat := 723401730536671882
def w1027 : Nat := 1085086038706028544
def w1028 : Nat := 12297641735351863432
def w1029 : Nat := 187649411820202
def w1030 : Nat := 17294086456134663372
def w1031 : Nat := 1080880406729641932
def w1032 : Nat := 17361376567757688012
def w1033 : Nat := 18446727513174650928
def w1034 : Nat := 264917018803452
def w1035 : Nat := 1085086038706080972
def w1036 : Nat := 18374686483963235532
def w1037 : Nat := 280378901069772
def w1038 : Nat := 17678035916428738560
def w1039 : Nat := 18446744069593500330
def w1040 : Nat := 12297817657212313600
def w1041 : Nat := 4294963200
def w1042 : Nat := 11529402695874030250
def w1043 : Nat := 18446744069682954240
def w1044 : Nat := 268369920
def w1045 : Nat := 12297829382294118400
def w1046 : Nat := 18446462602759372800
def w1047 : Nat := 1152657617789583360
def w1048 : Nat := 17294086456188334080
def w1049 : Nat := 6869396808222965760
def w1050 : Nat := 18446744072110121130
def w1051 : Nat := 12297652730468108800
def w1052 : Nat := 4294905600
def w1053 : Nat := 720763587668257450
def w1054 : Nat := 18446744073457827840
def w1055 : Nat := 4043243520
def w1056 : Nat := 12297829379777497600
def w1057 : Nat := 18446462598984499200
def w1058 : Nat := 17365863670214492160
def w1059 : Nat := 1080880407538241280
def w1060 : Nat := 12297829382304563200
def w1061 : Nat := 1085367505901383920
def w1062 : Nat := 17361376563528990720
def w1063 : Nat := 9838254675525664896
def w1064 : Nat := 17216958927849057516
def w1065 : Nat := 2459563668881416224
def w1066 : Nat := 4919140583441976396
def w1067 : Nat := 12249966911160360960
def w1068 : Nat := 6124999948254600960
def w1069 : Nat := 12297829379609725450
def w1070 : Nat := 4278251520
def w1071 : Nat := 16711920
def w1072 : Nat := 9838334149600528584
def w1073 : Nat := 2459583537400132146
def w1074 : Nat := 12250065867206883840
def w1075 : Nat := 18446744072277854730
def w1076 : Nat := 12297829379609764000
def w1077 : Nat := 18446479159874027520
def w1078 : Nat := 264913582817520
def w1079 : Nat := 18446744072109468330
def w1080 : Nat := 12297829379778150400
def w1081 : Nat := 18446650250148946080
def w1082 : Nat := 18446556426588344400
def w1083 : Nat := 12297641735436042240
def w1084 : Nat := 2459565876629350954
def w1085 : Nat := 18446687779573186752
def w1086 : Nat := 3689292520807661568
def w1087 : Nat := 9838263506012113546
def w1088 : Nat := 18446518897164103728
def w1089 : Nat := 14757170082472722432
def w1090 : Nat := 47851476364167850
def w1091 : Nat := 18446742978492887040
def w1092 : Nat := 71776119329587200
def w1093 : Nat := 18446462603027783840
def w1094 : Nat := 12297641736699248640
def w1095 : Nat := 187647121226490
def w1096 : Nat := 18446462603027763280
def w1097 : Nat := 18446462601680322560
def w1098 : Nat := 18446650250148907530
def w1099 : Nat := 12297829380317129258
def w1100 : Nat := 18446462603027792064
def w1101 : Nat := 18446462599793934336
def w1102 : Nat := 9838263506517403816
def w1103 : Nat := 14757170083230646272
def w1104 : Nat := 225176545459452
def w1105 : Nat := 12297829381934058122
def w1106 : Nat := 18446687779573140492
def w1107 : Nat := 3689292523839356928
def w1108 : Nat := 12297829379788638890
def w1109 : Nat := 18446462603027804160
def w1110 : Nat := 18446462599001210880
def w1111 : Nat := 47851478880788650
def w1112 : Nat := 18446742978492829440
def w1113 : Nat := 71776123104460800
def w1114 : Nat := 18446744069425769130
def w1115 : Nat := 4293980400
def w1116 : Nat := 12320435685142756090
def w1117 : Nat := 14770959040569474300
def w1118 : Nat := 14703140132560309260
def w1119 : Nat := 18446744073703959210
def w1120 : Nat := 6148914691230924800
def w1121 : Nat := 14757395258954219520
def w1122 : Nat := 18446744073706196172
def w1123 : Nat := 13421772
def w1124 : Nat := 3689348814738554880
def w1125 : Nat := 17361641481122611200
def w1126 : Nat := 1085102592570163200
def w1127 : Nat := 18446744072277852330
def w1128 : Nat := 723577650241251850
def w1129 : Nat := 18446744073456845040
def w1130 : Nat := 12297829379609766400
def w1131 : Nat := 2459565876779823906
def w1132 : Nat := 723401728464654090
def w1133 : Nat := 12297641736777891840
def w1134 : Nat := 5787213829730529360
def w1135 : Nat := 18446650250148905130
def w1136 : Nat := 9838263506548861576
def w1137 : Nat := 13889313185716039872
def w1138 : Nat := 14757170083277832192
def w1139 : Nat := 225176545460172
def w1140 : Nat := 2459565878776343074
def w1141 : Nat := 3472328299448954928
def w1142 : Nat := 18446687779573137612
def w1143 : Nat := 3689292524028100608
def w1144 : Nat := 11574427654260042400
def w1145 : Nat := 17361376567807180800
def w1146 : Nat := 264913582882800
def w1147 : Nat := 18446727516610560240
def w1148 : Nat := 17361376567555584000
def w1149 : Nat := 264917609410800
def w1150 : Nat := 12249977906276663040
def w1151 : Nat := 723401728380807850
def w1152 : Nat := 18442521884633395440
def w1153 : Nat := 67555025218498800
def w1154 : Nat := 14757395259253968076
def w1155 : Nat := 14757395257822334156
def w1156 : Nat := 17361641481222615280
def w1157 : Nat := 17361641479790981360
def w1158 : Nat := 18374966857988898560
def w1159 : Nat := 18422818335600213930
def w1160 : Nat := 14699973488387607552
def w1161 : Nat := 17294086456171622400
def w1162 : Nat := 723401731075607050
def w1163 : Nat := 17361641481390059760
def w1164 : Nat := 17361641477111869680
def w1165 : Nat := 17072280789786094828
def w1166 : Nat := 6845575888801652480
def w1167 : Nat := 12249790989299875840
def w1168 : Nat := 6125175870115086080
def w1169 : Nat := 2852170240
def w1170 : Nat := 18374966856562791680
def w1171 : Nat := 4244438268
def w1172 : Nat := 12297829381900372104
def w1173 : Nat := 18084954904991541930
def w1174 : Nat := 18229670572478745804
def w1175 : Nat := 868294004923223244
def w1176 : Nat := 1081144286285725440
def w1177 : Nat := 12297917687000660730
def w1178 : Nat := 14757448241684217084
def w1179 : Nat := 14757183328101338124
def w1180 : Nat := 18374702976624234240
def w1181 : Nat := 18446744069414649600
def w1182 : Nat := 18374966859414896640
def w1183 : Nat := 4278190080
def w1184 : Nat := 18374966855136771840

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3092331279373970154
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s1_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 786453085251308266
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,32,64,128,512,2048]
def s2_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3381691970726276846
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s3_QM : List Nat := [1,16,256,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 1080317444951510782
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s4_QM : List Nat := [1,256,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 215613122155512574
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64,128,512]
def s5_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 211386530737880814
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(6148914691236517205,4,[1,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,9,10,12,13,18,21,22,25],[0,4,8,20,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,512,1024,4096,8192,262144,2097152,4194304,33554432]
def s6_QM : List Nat := [1,16,256,1048576,67108864,134217728,268435456,536870912]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 5 5 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,4,1,2,3]]
def s6_d_5 : List (List Nat) := [[w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 8 [289603616]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 623758066183571624
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [8,32,128,2048]
def s7_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 211109453807616750
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,512]
def s8_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 646276407923050744
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,64,128,2048]
def s9_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 2527742873107192
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(71777214294589695,4,[0,1,2,4],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,5,6,9,12,19],[1,2,8,17,18,21,22,23,25,27])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,64,512,4096,524288]
def s10_QM : List Nat := [2,4,256,131072,262144,2097152,4194304,8388608,33554432,134217728]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_5 : List (List Nat) := [[w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 12 [18906748030976]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 3093457196460944110
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s11_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12172289627275438316
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 624022292571683064
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,21,29),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(71777214294589695,4,[0,2,1,4],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,12,15,21,23,27],[0,1,2,20,25,26,29,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,4096,32768,2097152,8388608,134217728]
def s13_QM : List Nat := [1,2,4,1048576,33554432,67108864,536870912,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,1,5,6,4]]
def s13_d_4 : List (List Nat) := [[w53,w1,w5,w4,w0],[w1,w2,w26,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 2 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 2) (nx := s13_x_4) (decHints s13_P 10 [2294889591264]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 47512972643847372
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,17,21),(3,19,27),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,4,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,11,19,21],[0,4,9,16,17,18,22,25,27])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,2048,524288,2097152]
def s14_QM : List Nat := [1,16,512,65536,131072,262144,4194304,33554432,134217728]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 511 4 9 512 134480385 68719476735 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 776882790012029640
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,1,3]]
def s15_d_3 : List (List Nat) := [[w480,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 4 [12816]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 623969034977200264
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[1,2,4,3],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(18374966859414961920,4,[1,0,2,4],false),(12297641735351828480,3,[1,2,3],false),(18446462603027742720,4,[0,1,2,3],false),(14699973487531969536,3,[0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[0,3]],[7,11,14,15,19,21,23,27],[5,6,10,12,13,17,20,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [128,2048,16384,32768,524288,2097152,8388608,134217728]
def s16_QM : List Nat := [32,64,1024,4096,8192,131072,1048576,33554432,67108864,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 7 7 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,0,1,3,5,7,8,4,6,11,9]]
def s16_d_5 : List (List Nat) := [[w23,w1,w2,w5,w4,w0],[w47,w1,w2,w5,w4,w0],[w1,w2,w5,w24,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 3 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 3) (nx := s16_x_5) (decHints s16_P 30 [90477924433531413,4875674517518886942,3]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 12163282290579646668
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s17_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12316407014408104684
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s18_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12297339283754773740
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,5,13,14,19,21,25],[0,4,9,12,17,18,24,30])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,32,8192,16384,524288,2097152,33554432]
def s19_QM : List Nat := [1,16,512,4096,131072,262144,16777216,1073741824]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 3 3 255 7 8 256 282578800148737 72057594037927935 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3,4]]
def s19_d_4 : List (List Nat) := [[w27,w1,w2,w4,w0],[w1,w2,w71,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 12 [36284185977136]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 12442509728149187756
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,128]
def s20_QM : List Nat := [1,2,16,64]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_2 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 3 := lowSearch s20_B s20_l_2 (by decide +kernel)

def s21_T : Nat := 792082670686178046
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s21_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 777445748555516618
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,64,128,512,2048]
def s22_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w1,w2,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 48128836594498796
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (1085102592571150095,4,[1,0,4,3],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(3472328296227680304,3,[0,3,4],false),(2459565876494606882,3,[2,4,3],false),(12297829382473034410,4,[1,2,4,3],false),(723401728380766730,3,[1,4,3],false),(71777214294589695,4,[0,1,2,4],false),(4222189076152335,3,[0,1,4],false),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,4,[1,0,4,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(2,0,2)]),(6,[]),(0,[]),(7,[]),(8,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,10,12,13,15,17,23],[1,4,8,16,18,22,25,26,27,28,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,1024,4096,8192,32768,131072,8388608]
def s23_QM : List Nat := [2,16,256,65536,262144,4194304,33554432,67108864,134217728,268435456,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 11 11 2047 10 11 2048 (ofL [36046397799139329,550024380480]) (ofL [1152921504606846975,1125899906842623]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[8,9,3,10,5,11,0,1,2,12,4,13,6,7,14,15],[16,19,20,17,18,21,22,23]]
def s23_d_3 : List (List Nat) := [[w2,w4,w481,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w5,w4,w229,w0,w31],[w2,w4,w229,w0,w25],[w319,w2,w5,w229,w0],[w150,w5,w4,w0,w31],[w150,w2,w4,w0,w25],[w150,w2,w5,w0,w320],[w1,w257,w5,w4,w0],[w1,w2,w5,w85,w0],[w1,w4,w0,w31,w25],[w22,w1,w4,w0,w31],[w1,w4,w0,w31,w482],[w483,w1,w4,w0,w31],[w1,w484,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (decHints s23_P 3 [1893]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 13 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w2,w5,w4,w229,w0],[w150,w1,w2,w5,w4,w0],[w150,w2,w5,w4,w0],[w11,w1,w2,w5,w4,w0],[w19,w1,w2,w5,w4,w0],[w1,w5,w4,w0,w31],[w1,w2,w4,w0,w25],[w22,w1,w2,w4,w0],[w1,w2,w5,w4,w0,w320],[w319,w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 13) (nx := s23_x_4) (decHints s23_P 67 [2459163466093725064,13022793512571841307,12949337336999265714,7715030718706530230,8875364732743259927,48067556790]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 10 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 10) (nx := s23_x_5) (decHints s23_P 36 [4260609010439434720,1374442335871444146,34699161474665235]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 2439438345480872
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[3,5,9,19],[0,1,2,4,17,21,25])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,32,512,524288]
def s24_QM : List Nat := [1,2,4,16,131072,2097152,33554432]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 4 7 128 2113665 268435455 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 192246232317099758
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s25_B s21_B s21_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,2,6,12,13,19,21,25],[0,4,8,18,20,24,27,29])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,64,4096,8192,524288,2097152,33554432]
def s25_QM : List Nat := [1,16,256,262144,1048576,16777216,134217728,536870912]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2]]
def s25_d_5 : List (List Nat) := [[w1,w2,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 4 [8448]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 2459809817760424096
def s26_R : List Nat := [0,1,2,3,4,5]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,6,14),(4,9,25),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,6,[2,5,3,4,1],false) := mkSlice (w := 1) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (14757395258967641292,6,[2,0,5,3,4],false) := mkSlice (w := 2) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,6,[0,2,5,1,4],false) := mkSlice (w := 0) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1085102592571150095,5,[0,5,3,1,4],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (4294967295,7,[0,2,3,1,4],false) := mkSlice (w := 0) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,5,2,3,4],false) := mkSlice (w := 0) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (18374966859414961920,7,[0,5,2,1,4],false) := mkSlice (w := 8) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (18446462603027742720,5,[0,2,3,5,1],false) := mkSlice (w := 16) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (17361641481138401520,6,[0,5,3,1,4],false) := mkSlice (w := 4) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,6,[2,5,3,4,1],false),(14757395258967641292,6,[2,0,5,3,4],false),(71777214294589695,6,[0,2,5,1,4],false),(1085102592571150095,5,[0,5,3,1,4],false),(4294967295,7,[0,2,3,1,4],false),(3689348814741910323,6,[0,5,2,3,4],false),(18374966859414961920,7,[0,5,2,1,4],false),(18446462603027742720,5,[0,2,3,5,1],false),(17361641481138401520,6,[0,5,3,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,1,2)]),(1,[(1,2,3),(1,0,2)]),(2,[(2,0,3),(3,5,4)]),(3,[(2,0,3)]),(2,[(2,0,3),(0,0,1)]),(0,[]),(4,[(0,2,3)]),(4,[(1,0,3),(0,5,1)]),(1,[(0,0,1),(0,0,3)]),(5,[(1,1,3),(0,5,4)]),(6,[(2,0,4),(3,5,3)]),(2,[]),(7,[(1,2,3)]),(6,[]),(8,[(1,1,2),(0,5,3)]),(6,[(1,2,4),(0,5,3)]),(5,[(0,3,4),(1,5,1)]),(2,[(1,1,2),(0,5,0)]),(6,[(2,1,4),(1,1,4)]),(3,[]),(4,[]),(5,[]),(6,[(3,0,4),(3,5,3)]),(4,[(3,0,4),(3,5,3)]),(5,[(1,1,2)]),(5,[(3,1,2)]),(5,[(1,1,3)]),(5,[(3,1,3)]),(1,[]),(5,[(3,2,3)]),(2,[(0,0,3)]),(4,[(2,2,3)]),(5,[(0,3,4)]),(6,[(2,2,4)]),(6,[(1,1,4)]),(5,[(0,0,2)]),(8,[(1,1,2)]),(8,[(3,1,2)]),(4,[(1,0,3),(0,5,4)]),(0,[(0,3,4)]),(5,[(0,0,3)]),(6,[(0,3,4),(1,0,3)]),(2,[(0,3,4)]),(6,[(1,0,3),(0,5,2)]),(0,[(1,0,1)]),(1,[(1,0,2)]),(0,[(2,0,1)]),(1,[(2,0,2)]),(0,[(1,1,2)]),(1,[(1,2,3)]),(0,[(3,1,2)]),(1,[(3,2,3)]),(4,[(1,0,3),(2,5,1)]),(8,[]),(6,[(1,0,3),(2,5,2)]),(4,[(1,0,3),(0,5,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(4,[(1,0,3),(2,5,4)]),(6,[(1,2,4),(0,5,0)]),(6,[(1,1,2),(3,1,2)]),(6,[(1,2,4)]),(6,[(1,0,3),(1,1,4)]),(6,[(1,0,3)]),(4,[(1,0,3),(2,5,2)]),(6,[(3,0,4),(1,5,3)]),(4,[(3,0,4),(1,5,3)]),(1,[(0,0,1)]),(6,[(2,0,3)]),(7,[]),(2,[(2,0,3)]),(6,[(2,0,3),(2,2,3)]),(6,[(2,0,3),(1,3,4)]),(6,[(2,0,3),(1,1,3)]),(6,[(2,0,3),(1,1,2)]),(6,[(3,1,2),(2,0,3)]),(6,[(3,1,2)]),(6,[(2,0,3),(1,1,4)]),(6,[(1,1,2)]),(4,[(3,0,4),(3,5,1)]),(6,[(0,0,2),(1,5,1)]),(5,[(0,0,2),(1,5,1)]),(4,[(0,0,1)]),(2,[(0,0,1)]),(6,[(0,0,2),(3,5,1)]),(4,[(1,0,1),(0,5,3)]),(6,[(1,0,2),(0,5,3)]),(4,[(1,0,1),(2,5,3)]),(6,[(1,0,2),(2,5,3)]),(1,[(2,1,3)]),(4,[(1,0,1),(0,5,2)]),(4,[(1,0,1),(0,5,4)]),(4,[(1,0,1),(2,5,4)]),(4,[(1,0,1),(2,5,2)]),(4,[(3,0,4),(1,5,1)]),(2,[(2,0,1)]),(5,[(2,0,2)]),(1,[(2,0,1)]),(6,[(3,0,4),(1,5,1)]),(6,[(1,0,1),(1,1,2)]),(4,[(0,0,2)]),(2,[(0,2,4)]),(6,[(0,0,4),(1,5,1)]),(4,[(3,0,4)]),(4,[(1,1,4),(0,5,0)]),(6,[(0,0,4),(3,5,1)]),(6,[(2,0,4),(1,5,3)]),(4,[(2,0,4),(1,5,3)]),(0,[(0,3,4),(0,2,3)]),(4,[(2,0,4),(3,5,3)]),(4,[(2,0,4),(1,5,2)]),(4,[(2,0,4),(3,5,2)]),(6,[(2,0,4)]),(0,[(0,2,3)]),(0,[(0,2,3),(1,5,1)]),(6,[(3,2,3),(3,5,0)]),(1,[(0,0,3)]),(0,[(1,1,2),(0,5,3)]),(6,[(3,0,4),(1,5,2)]),(6,[(3,0,4),(3,5,2)]),(4,[(3,0,4),(3,5,2)]),(6,[(3,0,4)]),(6,[(2,1,4)]),(4,[(0,0,4)]),(4,[(3,1,3),(3,5,0)]),(4,[(3,1,3),(3,5,2)]),(8,[(0,2,3)]),(4,[(2,1,3),(3,5,2)]),(4,[(2,1,3),(1,5,4)]),(4,[(2,1,3),(3,5,4)]),(4,[(0,2,3),(3,5,0)]),(6,[(0,3,4),(3,5,0)]),(6,[(1,3,4)]),(4,[(1,3,4),(0,5,2)]),(4,[(1,1,4),(0,5,3)]),(6,[(1,2,4),(2,5,3)]),(4,[(1,1,4),(2,5,3)]),(4,[(1,1,4),(0,5,2)]),(4,[(0,2,4),(1,5,1)]),(4,[(0,2,4),(3,5,1)]),(6,[(3,0,4),(3,5,1)]),(4,[(3,0,4),(1,5,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(6,[(0,2,3),(1,5,1)]),(4,[(0,1,3)]),(0,[(2,3,4)]),(6,[(0,2,3),(3,5,1)]),(4,[(3,1,3),(1,5,0)]),(6,[(3,2,3),(1,5,0)]),(4,[(3,1,3),(3,5,4)]),(6,[(3,2,3)]),(4,[(3,1,3),(1,5,2)]),(8,[(0,2,3),(1,5,1)]),(6,[(2,2,3)]),(4,[(2,1,3),(1,5,2)]),(2,[(3,3,4)]),(6,[(3,3,4),(1,0,3)]),(1,[(1,1,3)]),(6,[(1,0,3),(1,1,2)]),(6,[(3,1,2),(1,0,3)]),(6,[(3,3,4),(1,5,1)]),(6,[(1,1,3),(1,1,2)]),(6,[(0,3,4),(1,5,1)]),(4,[(3,3,4)]),(6,[(0,3,4),(3,5,1)]),(4,[(1,3,4),(2,5,2)]),(4,[(0,3,4)]),(6,[(3,3,4),(3,5,1)]),(6,[(3,2,4),(1,5,1)]),(4,[(0,1,2)]),(6,[(0,2,4),(1,5,1)]),(4,[(0,1,4)]),(4,[(3,1,4)]),(6,[(0,2,4),(3,5,1)]),(4,[(1,1,4),(2,5,0)]),(6,[(1,2,4),(2,5,0)]),(6,[(1,2,4),(1,1,4)]),(6,[(1,2,4),(1,5,1)]),(4,[(1,1,4),(2,5,2)]),(6,[(2,2,4),(1,1,4)]),(6,[(3,2,4),(3,5,1)]),(6,[(1,1,2),(1,1,4)]),(6,[(1,1,2),(2,5,4)]),(4,[(0,2,4)]),(6,[(3,1,2),(1,5,4)]),(6,[(3,1,2),(1,1,4)]),(6,[(1,1,4),(3,5,2)]),(6,[(1,2,4),(2,5,1)]),(6,[(2,2,4),(1,5,1)]),(6,[(1,1,4),(1,5,2)]),(2,[(0,2,3)]),(2,[(2,2,3)]),(4,[(1,0,2),(0,5,3)]),(4,[(1,0,2),(2,5,3)]),(4,[(1,2,4),(0,5,3)]),(4,[(1,2,4),(2,5,3)]),(4,[(0,0,3)]),(6,[(0,0,3)]),(4,[(2,0,3)]),(4,[(3,0,3)]),(6,[(3,0,3)]),(4,[(1,0,3)]),(6,[(0,2,4)]),(6,[(3,2,4)]),(6,[(3,1,4)]),(6,[(2,0,3),(0,2,3)]),(6,[(2,3,4),(2,0,3)]),(6,[(3,1,3),(2,0,3)]),(4,[(2,0,1)]),(6,[(0,0,2)]),(6,[(2,0,2)]),(6,[(3,0,2)]),(4,[(3,0,1)]),(6,[(0,3,4)]),(6,[(1,0,2)]),(6,[(2,3,4)]),(6,[(3,3,4)]),(6,[(1,1,3)]),(6,[(3,1,3)]),(4,[(1,0,1)]),(6,[(1,0,4)]),(6,[(1,0,1)]),(4,[(3,0,2)]),(6,[(0,0,4)]),(6,[(2,0,1)]),(4,[(2,0,4)]),(6,[(0,0,4),(3,5,2)]),(4,[(1,0,4)]),(0,[(3,2,3)]),(6,[(0,2,3)]),(6,[(1,2,3)]),(4,[(1,1,3)]),(4,[(3,1,3)]),(4,[(2,1,3)]),(4,[(1,3,4)]),(4,[(2,3,4)]),(4,[(3,1,2)]),(4,[(1,1,4)]),(4,[(2,1,4)]),(4,[(2,2,4)]),(4,[(2,0,2)]),(6,[(0,2,3),(3,5,0)]),(4,[(3,1,3),(1,5,4)]),(4,[(0,2,3),(1,5,0)]),(6,[(0,3,4),(3,5,2)]),(6,[(2,3,4),(3,5,0)]),(6,[(3,3,4),(3,5,2)]),(6,[(3,1,3),(3,5,0)]),(4,[(1,1,2)]),(6,[(0,1,4)]),(6,[(0,0,1)]),(6,[(0,1,2)]),(4,[(2,1,2)]),(4,[(1,2,4)]),(4,[(3,2,4)]),(4,[(1,0,2)]),(4,[(1,2,3)]),(4,[(3,2,3)]),(6,[(3,1,4),(3,5,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,7,13,14,15,21,23,25,29,32,34,35,36,38,39,40,41,42,43,44,49,53,57,61],[0,1,3,4,6,8,9,10,11,12,16,17,19,20,22,24,27,28,30,31,48,50,51,52,54,55,56,58,59,60,62,63])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,128,8192,16384,32768,2097152,8388608,33554432,536870912,4294967296,17179869184,34359738368,68719476736,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,562949953421312,9007199254740992,144115188075855872,2305843009213693952]
def s26_QM : List Nat := [1,2,8,16,64,256,512,1024,2048,4096,65536,131072,524288,1048576,4194304,16777216,134217728,268435456,1073741824,2147483648,281474976710656,1125899906842624,2251799813685248,4503599627370496,18014398509481984,36028797018963968,72057594037927936,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904,9223372036854775808]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 260 260 4294967295 24 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,65536]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[5,53,21,11,28,20,19,13,69,56,57,76,46,25,37,24],[27,36,78,44,26,50,34,123,48,45,47,199,51,103,49,172],[226,82,164,167,239,61,68,184,12,33,197,173,202,145,209,234],[67,213,6,228,235,236,238,63,112,200,210,224,31,35,233,39],[121,220,232,83,170,203,98,240,217,146,214,100,104,132,211,30],[42,66,204,205,154,198,3,70,79,95,7,216,221,223,151,212],[156,215,225,230,143,231,237,59,96,119,201,115,124,10,23,60],[111,94,106,107,109,127,22,43,65,120,187,0,274,15,55,118],[142,222,263,80,133,218,275,52,87,97,134,135,136,137,176,260],[1,272,276,277,279,281,282,289,292,293,304,54,85,89,110,125],[139,693,148,175,219,241,261,262,264,268,270,280,283,284,286,290],[295,299,301,302,303,308,386,86,88,90,509,623,637,638,641,652],[130,138,149,706,190,265,266,267,269,271,273,285,287,288,291,294],[297,298,300,305,373,430,505,522,526,539,563,574,607,122,688,691],[734,768,185,892,1073,255,278,296,307,313,29,330,336,344,346,347],[359,365,366,378,396,399,401,446,478,102,484,495,498,499,500,502],[503,506,517,519,523,530,533,113,538,564,643]]
def s26_d_2 : List (List Nat) := [[w10,w57,w485]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 1 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[w151,w0,w93,w9],[w151,w0,w89,w7],[w10,w57,w486,w3],[w151,w0,w90,w7],[w151,w0,w7,w80],[w487,w1,w2,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 1) (nx := s26_x_2) (decHints s26_P 1 [1119]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 6 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w23,w1,w0,w90,w7],[w23,w1,w0,w7,w80],[w1,w14,w0,w93,w9],[w1,w14,w0,w89,w7],[w1,w2,w58,w0,w488],[w1,w123,w0,w93,w9],[w1,w2,w174,w93,w9],[w321,w1,w2,w93,w9],[w151,w5,w0,w3,w89],[w1,w123,w0,w89,w7],[w1,w123,w5,w258,w3],[w55,w2,w0,w89,w7],[w1,w2,w258,w89,w7],[w322,w1,w2,w89,w7],[w10,w323,w4,w0,w3],[w10,w57,w4,w104,w3],[w13,w28,w0,w38,w9],[w13,w10,w0,w86,w9],[w150,w13,w0,w111,w7],[w6,w39,w4,w0,w38],[w39,w5,w0,w38,w9],[w1,w2,w0,w38,w152],[w1,w63,w0,w38,w9],[w1,w2,w0,w38,w78],[w1,w2,w0,w175,w38],[w10,w39,w59,w0,w3],[w1,w324,w5,w325,w3],[w326,w5,w327,w0,w3],[w1,w328,w5,w259,w3],[w1,w14,w0,w90,w7],[w151,w5,w0,w3,w90],[w1,w123,w0,w90,w7],[w1,w123,w5,w260,w3],[w1,w2,w260,w90,w7],[w329,w1,w2,w90,w7],[w1,w14,w0,w7,w80],[w1,w123,w0,w7,w80],[w1,w2,w69,w7,w80],[w64,w1,w2,w7,w80],[w1,w2,w174,w7,w80],[w330,w1,w2,w7,w80],[w151,w5,w0,w3,w80],[w6,w1,w331,w0,w78],[w6,w332,w1,w0,w78],[w6,w1,w2,w174,w78],[w6,w333,w1,w2,w78],[w64,w489,w1,w2,w16],[w64,w490,w1,w2,w16],[w6,w96,w2,w0,w78],[w6,w124,w2,w0,w78],[w6,w1,w105,w0,w78],[w6,w125,w1,w0,w78],[w230,w261,w4,w0,w16],[w64,w230,w2,w4,w16],[w231,w1,w194,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 6) (nx := s26_x_3) (decHints s26_P 9 [17820681033741694047,14773227712372]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_n_4 : 55 = s26_d_4.length := by decide +kernel
def s26_d_5_0 : List (List Nat) := [[w94,w1,w5,w60,w0,w3],[w1,w2,w4,w0,w262,w7],[w1,w2,w5,w0,w262,w9],[w491,w1,w5,w4,w0,w3],[w94,w1,w75,w5,w0,w3],[w23,w1,w5,w0,w3,w90],[w23,w1,w75,w0,w3,w7],[w6,w23,w1,w75,w0,w3],[w6,w23,w1,w4,w0,w97],[w23,w1,w232,w5,w0,w3],[w195,w1,w4,w0,w3,w7],[w6,w195,w1,w4,w0,w3],[w195,w1,w5,w0,w3,w9],[w8,w195,w1,w5,w0,w3],[w23,w1,w60,w0,w3,w7],[w6,w23,w1,w60,w0,w3],[w23,w1,w5,w0,w3,w80],[w23,w1,w5,w0,w263,w3],[w23,w1,w264,w0,w3,w7],[w6,w23,w1,w265,w0,w3],[w6,w23,w1,w4,w233,w3],[w6,w2,w29,w4,w0,w38],[w2,w29,w5,w0,w38,w9],[w136,w10,w5,w4,w0,w3],[w334,w10,w2,w4,w0,w3],[w10,w2,w335,w4,w0,w3],[w10,w2,w29,w59,w0,w3],[w10,w2,w336,w4,w0,w3],[w10,w2,w196,w4,w0,w3],[w10,w2,w234,w5,w0,w3],[w15,w136,w5,w4,w0,w3],[w150,w136,w5,w4,w0,w3],[w136,w1,w4,w0,w3,w7],[w6,w136,w1,w4,w0,w3],[w136,w1,w5,w0,w3,w9],[w8,w136,w1,w5,w0,w3],[w1,w14,w58,w4,w337,w3],[w266,w1,w14,w58,w4,w3],[w1,w14,w4,w0,w3,w93],[w197,w1,w14,w4,w0,w3],[w1,w14,w58,w0,w3,w9],[w8,w1,w14,w58,w0,w3],[w1,w14,w5,w0,w3,w89],[w1,w14,w81,w0,w3,w7],[w6,w1,w14,w81,w0,w3],[w1,w14,w235,w4,w0,w3],[w1,w14,w234,w5,w0,w3],[w1,w2,w5,w0,w93,w9],[w34,w2,w58,w4,w0,w3],[w1,w2,w58,w59,w0,w3],[w1,w2,w58,w492,w0,w3],[w1,w2,w58,w0,w93,w9],[w1,w2,w4,w0,w93,w9],[w1,w2,w0,w93,w9],[w1,w2,w4,w493,w0,w3],[w1,w2,w58,w4,w0,w16],[w112,w2,w58,w4,w0,w3],[w1,w2,w58,w0,w9,w12],[w1,w2,w4,w494,w0,w3],[w113,w1,w2,w4,w0,w16],[w113,w1,w2,w0,w9,w12],[w1,w123,w5,w0,w3,w89],[w1,w2,w5,w0,w89,w7],[w1,w2,w0,w89,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 31 [17608994259061830751,5753057494649565126,6195421836871664880,18406168789395241871,6878386756902735620,4379792721828085]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w1,w2,w5,w0,w89,w12],[w1,w2,w5,w258,w3,w89],[w322,w1,w2,w5,w3,w89],[w34,w2,w81,w5,w0,w3],[w495,w1,w2,w5,w0,w3],[w55,w2,w81,w5,w0,w3],[w6,w1,w2,w81,w0,w7],[w55,w2,w81,w0,w3,w7],[w1,w2,w5,w0,w338,w9],[w197,w267,w1,w2,w0,w3],[w268,w197,w1,w2,w0,w3],[w269,w267,w1,w2,w0,w3],[w268,w269,w1,w2,w0,w3],[w496,w1,w2,w5,w0,w3],[w61,w2,w196,w4,w0,w3],[w1,w2,w497,w4,w0,w3],[w1,w2,w498,w4,w0,w3],[w1,w2,w234,w5,w0,w12],[w1,w2,w4,w65,w106,w3],[w1,w2,w5,w4,w106,w16],[w10,w28,w57,w4,w0,w3],[w1,w2,w57,w5,w40,w3],[w15,w2,w57,w5,w4,w12],[w1,w323,w5,w4,w0,w3],[w1,w57,w5,w4,w104,w3],[w6,w1,w2,w4,w0,w270],[w1,w2,w5,w0,w270,w9],[w34,w2,w57,w5,w4,w3],[w1,w2,w57,w5,w59,w3],[w1,w2,w57,w4,w65,w3],[w1,w2,w57,w5,w4,w16],[w1,w2,w57,w5,w9,w12],[w55,w2,w4,w0,w153,w7],[w176,w2,w4,w0,w153,w7],[w1,w137,w4,w0,w153,w7],[w13,w28,w4,w0,w3,w38],[w46,w13,w5,w4,w0,w38],[w6,w13,w2,w4,w0,w38],[w13,w2,w5,w0,w38,w9],[w13,w10,w4,w0,w104,w3],[w13,w10,w4,w0,w3,w86],[w13,w10,w28,w0,w3,w9],[w8,w13,w10,w28,w0,w3],[w13,w339,w5,w4,w0,w3],[w10,w2,w340,w4,w0,w3],[w13,w10,w2,w59,w0,w3],[w341,w10,w2,w4,w0,w3],[w6,w13,w2,w4,w0,w138],[w13,w342,w5,w4,w0,w3],[w6,w13,w1,w4,w0,w86],[w13,w1,w5,w0,w86,w9],[w13,w55,w28,w4,w0,w3],[w13,w1,w4,w0,w111,w7],[w271,w1,w2,w4,w0,w7],[w13,w55,w137,w4,w0,w3],[w8,w13,w236,w2,w0,w3],[w1,w139,w2,w59,w0,w3],[w1,w2,w5,w0,w499,w3],[w1,w2,w5,w0,w500,w3],[w1,w2,w5,w0,w343,w9],[w1,w2,w5,w0,w344,w9],[w501,w1,w2,w4,w0,w3],[w1,w2,w4,w0,w154,w7],[w1,w2,w5,w0,w154,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 28 [17316315276582977391,16119774290906271492,2283878476432859648,17582298226463045115,15591376081577795461,47863]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_2 : List (List Nat) := [[w8,w1,w2,w5,w0,w154],[w1,w2,w5,w0,w154,w502],[w503,w1,w2,w5,w0,w154],[w1,w2,w5,w0,w504,w3],[w505,w1,w2,w5,w0,w3],[w1,w2,w4,w0,w272,w7],[w1,w2,w5,w0,w272,w9],[w87,w1,w37,w5,w4,w3],[w6,w11,w2,w4,w0,w38],[w11,w2,w5,w0,w38,w9],[w39,w5,w4,w0,w3,w38],[w6,w20,w2,w4,w0,w38],[w20,w2,w5,w0,w38,w9],[w1,w28,w2,w0,w38,w9],[w1,w2,w76,w0,w3,w38],[w1,w2,w4,w0,w177,w38],[w53,w1,w2,w0,w38,w9],[w1,w2,w4,w0,w38,w126],[w1,w2,w4,w0,w237,w38],[w1,w63,w4,w0,w3,w38],[w1,w2,w59,w0,w3,w38],[w1,w2,w0,w25,w38,w9],[w155,w1,w2,w4,w0,w38],[w1,w2,w4,w0,w95,w38],[w22,w1,w2,w0,w38,w9],[w61,w39,w5,w4,w0,w3],[w61,w1,w2,w76,w0,w3],[w61,w1,w63,w4,w0,w3],[w61,w1,w2,w59,w0,w3],[w10,w11,w345,w4,w0,w3],[w10,w11,w2,w346,w0,w3],[w10,w2,w347,w4,w0,w3],[w10,w348,w2,w4,w0,w3],[w10,w11,w2,w76,w0,w3],[w349,w10,w2,w4,w0,w3],[w10,w11,w63,w4,w0,w3],[w10,w11,w2,w59,w0,w3],[w10,w350,w2,w4,w0,w3],[w64,w10,w11,w2,w4,w3],[w10,w39,w54,w4,w0,w3],[w48,w10,w39,w4,w0,w3],[w10,w39,w4,w0,w25,w3],[w22,w10,w39,w4,w0,w3],[w10,w39,w4,w0,w3,w7],[w6,w10,w39,w4,w0,w3],[w10,w39,w5,w0,w3,w9],[w8,w10,w39,w5,w0,w3],[w10,w2,w351,w4,w0,w3],[w352,w10,w2,w4,w0,w3],[w20,w10,w2,w76,w0,w3],[w10,w2,w353,w4,w0,w3],[w20,w10,w63,w4,w0,w3],[w20,w10,w2,w59,w0,w3],[w156,w10,w2,w4,w0,w3],[w10,w157,w2,w5,w0,w3],[w10,w1,w2,w0,w86,w9],[w10,w1,w2,w0,w3,w152],[w10,w1,w2,w273,w0,w3],[w10,w1,w63,w0,w3,w9],[w8,w10,w1,w63,w0,w3],[w10,w1,w2,w0,w3,w78],[w10,w1,w2,w0,w175,w3],[w354,w1,w2,w5,w0,w9],[w33,w1,w98,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_2 : LevelN true s26_T 5 s26_d_5_2 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 26 [17824974617778321759,5699300238984634353,10804310418378438128,2236584013719269503,2878222056432829951]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_3 : List (List Nat) := [[w1,w98,w5,w4,w0,w16],[w1,w98,w5,w0,w9,w12],[w33,w99,w1,w4,w0,w3],[w99,w1,w5,w4,w0,w16],[w99,w1,w5,w0,w9,w12],[w506,w1,w2,w5,w0,w3],[w507,w1,w2,w5,w0,w3],[w1,w324,w5,w0,w3,w178],[w508,w1,w5,w0,w3,w178],[w1,w2,w5,w0,w178,w12],[w1,w2,w5,w325,w3,w178],[w509,w1,w2,w5,w3,w178],[w1,w2,w5,w0,w355,w9],[w1,w510,w5,w238,w0,w3],[w511,w1,w5,w238,w0,w3],[w1,w2,w5,w238,w0,w12],[w6,w1,w2,w4,w0,w274],[w1,w2,w5,w0,w274,w9],[w1,w2,w4,w0,w140,w86],[w1,w2,w4,w0,w140,w126],[w1,w2,w4,w0,w95,w140],[w27,w1,w2,w0,w86,w9],[w356,w1,w2,w4,w0,w7],[w1,w2,w5,w0,w512,w3],[w1,w2,w5,w0,w513,w3],[w1,w2,w5,w0,w357,w9],[w6,w11,w2,w4,w0,w138],[w198,w34,w2,w4,w0,w3],[w55,w2,w4,w0,w158,w7],[w176,w2,w4,w0,w158,w7],[w275,w1,w2,w4,w0,w7],[w199,w1,w63,w4,w0,w3],[w11,w2,w4,w0,w70,w7],[w514,w1,w5,w4,w0,w3],[w276,w1,w358,w5,w0,w3],[w515,w1,w2,w4,w0,w3],[w114,w326,w5,w4,w0,w3],[w114,w516,w5,w4,w0,w3],[w114,w2,w5,w327,w0,w3],[w114,w517,w2,w5,w0,w3],[w114,w2,w4,w0,w3,w7],[w6,w114,w2,w4,w0,w3],[w114,w2,w5,w0,w3,w9],[w8,w114,w2,w5,w0,w3],[w64,w11,w55,w2,w4,w3],[w1,w2,w141,w76,w0,w3],[w1,w2,w5,w0,w359,w9],[w1,w35,w85,w0,w3,w7],[w6,w1,w35,w85,w0,w3],[w239,w1,w35,w5,w0,w3],[w1,w35,w40,w0,w3,w7],[w6,w1,w35,w40,w0,w3],[w1,w35,w5,w0,w3,w127],[w200,w1,w35,w5,w0,w3],[w1,w35,w4,w0,w70,w7],[w1,w35,w5,w0,w179,w3],[w180,w1,w35,w5,w0,w3],[w6,w1,w35,w4,w0,w7],[w1,w35,w5,w4,w69,w3],[w1,w35,w4,w69,w3,w7],[w64,w1,w35,w4,w3,w7],[w1,w35,w4,w65,w0,w3],[w33,w1,w35,w4,w0,w3],[w1,w35,w5,w4,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_3 : LevelN true s26_T 5 s26_d_5_3 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 4 [28525549056895]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_4 : List (List Nat) := [[w1,w37,w85,w0,w3,w7],[w6,w1,w37,w85,w0,w3],[w239,w1,w37,w5,w0,w3],[w1,w37,w40,w0,w3,w7],[w6,w1,w37,w40,w0,w3],[w1,w37,w5,w0,w3,w127],[w200,w1,w37,w5,w0,w3],[w1,w37,w4,w0,w70,w7],[w1,w37,w5,w0,w179,w3],[w180,w1,w37,w5,w0,w3],[w6,w1,w37,w4,w0,w7],[w1,w37,w4,w65,w0,w3],[w33,w1,w37,w4,w0,w3],[w1,w37,w5,w4,w0,w16],[w1,w2,w85,w0,w70,w7],[w239,w1,w2,w5,w0,w70],[w1,w2,w40,w0,w70,w7],[w1,w2,w5,w0,w70,w127],[w1,w2,w5,w40,w82,w3],[w49,w2,w5,w40,w0,w3],[w1,w2,w5,w518,w0,w3],[w1,w2,w5,w519,w0,w3],[w1,w2,w5,w40,w107,w3],[w6,w1,w2,w40,w0,w7],[w1,w2,w5,w40,w69,w3],[w1,w2,w40,w69,w3,w7],[w64,w1,w2,w40,w3,w7],[w1,w520,w5,w0,w3,w127],[w521,w1,w5,w0,w3,w127],[w1,w2,w5,w174,w3,w127],[w522,w1,w2,w5,w3,w127],[w20,w2,w4,w0,w70,w7],[w1,w2,w0,w70,w7,w360],[w200,w1,w2,w0,w70,w7],[w1,w2,w4,w69,w70,w7],[w64,w1,w2,w4,w70,w7],[w1,w2,w5,w523,w0,w3],[w1,w2,w524,w5,w0,w3],[w277,w1,w2,w4,w0,w7],[w1,w525,w5,w0,w179,w3],[w526,w1,w5,w0,w179,w3],[w39,w128,w5,w4,w0,w3],[w15,w39,w5,w4,w0,w12],[w159,w39,w5,w4,w0,w3],[w34,w39,w5,w4,w0,w3],[w1,w39,w5,w59,w0,w3],[w115,w39,w5,w4,w0,w3],[w55,w39,w5,w4,w0,w3],[w6,w1,w39,w4,w0,w7],[w55,w39,w4,w0,w3,w7],[w61,w6,w39,w4,w0,w3],[w142,w39,w5,w4,w0,w3],[w1,w39,w4,w65,w0,w3],[w33,w1,w39,w4,w0,w3],[w1,w39,w5,w4,w0,w16],[w1,w39,w5,w0,w9,w12],[w72,w34,w5,w4,w0,w3],[w72,w1,w5,w59,w0,w3],[w6,w72,w1,w4,w0,w7],[w72,w1,w4,w65,w0,w3],[w33,w72,w1,w4,w0,w3],[w72,w1,w5,w4,w0,w16],[w72,w1,w5,w0,w9,w12],[w42,w2,w77,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_4 : LevelN true s26_T 5 s26_d_5_4 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 5 [716705178647593183,2399]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_5 : List (List Nat) := [[w1,w2,w77,w60,w0,w3],[w1,w2,w77,w4,w0,w16],[w1,w2,w77,w0,w9,w12],[w43,w49,w2,w4,w0,w3],[w43,w1,w2,w76,w0,w3],[w43,w34,w2,w4,w0,w3],[w43,w1,w63,w4,w0,w3],[w83,w43,w1,w4,w0,w3],[w43,w1,w2,w59,w0,w3],[w43,w1,w527,w2,w0,w3],[w42,w43,w2,w4,w0,w3],[w79,w43,w2,w4,w0,w3],[w43,w1,w2,w60,w0,w3],[w43,w1,w2,w4,w0,w16],[w43,w1,w2,w0,w9,w12],[w1,w328,w5,w0,w3,w181],[w528,w1,w5,w0,w3,w181],[w1,w2,w5,w0,w181,w12],[w1,w2,w5,w259,w3,w181],[w321,w1,w2,w5,w3,w181],[w1,w529,w2,w5,w0,w3],[w49,w66,w2,w5,w0,w3],[w1,w530,w2,w5,w0,w3],[w66,w34,w2,w5,w0,w3],[w66,w1,w63,w5,w0,w3],[w83,w66,w1,w5,w0,w3],[w66,w55,w2,w5,w0,w3],[w6,w66,w1,w2,w0,w7],[w66,w55,w2,w0,w3,w7],[w55,w2,w5,w4,w0,w18],[w55,w2,w4,w0,w18,w7],[w1,w2,w0,w18,w7,w143],[w116,w1,w2,w0,w18,w7],[w6,w1,w2,w0,w18,w143],[w116,w6,w1,w2,w0,w18],[w1,w2,w0,w18,w100,w9],[w8,w1,w2,w0,w18,w100],[w1,w2,w0,w3,w100,w143],[w116,w1,w2,w0,w3,w100],[w101,w1,w2,w0,w18,w9],[w101,w8,w1,w2,w0,w18],[w101,w1,w2,w0,w3,w143],[w101,w116,w1,w2,w0,w3],[w117,w2,w5,w4,w0,w18],[w49,w2,w5,w4,w0,w18],[w1,w2,w5,w76,w0,w18],[w1,w2,w75,w5,w0,w18],[w42,w2,w5,w4,w0,w18],[w79,w2,w5,w4,w0,w18],[w1,w2,w5,w60,w0,w18],[w1,w2,w531,w4,w0,w18],[w532,w1,w2,w4,w0,w18],[w533,w1,w2,w5,w0,w18],[w1,w2,w534,w4,w0,w18],[w1,w535,w2,w4,w0,w18],[w1,w536,w2,w5,w0,w18],[w34,w2,w5,w4,w0,w18],[w1,w63,w5,w4,w0,w18],[w83,w1,w5,w4,w0,w18],[w1,w2,w5,w59,w0,w18],[w537,w1,w2,w5,w0,w18],[w101,w1,w2,w4,w0,w100],[w55,w2,w4,w0,w18,w100],[w1,w2,w0,w18,w100,w143]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_5 : LevelN true s26_T 5 s26_d_5_5 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 2 [2749087]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_6 : List (List Nat) := [[w116,w1,w2,w0,w18,w100],[w101,w1,w2,w0,w18,w143],[w101,w116,w1,w2,w0,w18],[w1,w2,w538,w5,w0,w18],[w1,w2,w4,w65,w0,w18],[w33,w1,w2,w4,w0,w18],[w1,w2,w4,w539,w0,w18],[w540,w1,w2,w4,w0,w18],[w1,w2,w4,w0,w201,w18],[w182,w1,w2,w4,w0,w18],[w202,w1,w2,w5,w0,w18],[w1,w2,w5,w541,w0,w3],[w1,w2,w542,w5,w0,w3],[w6,w1,w203,w2,w4,w0],[w156,w1,w2,w4,w0,w7],[w101,w1,w203,w2,w4,w0],[w61,w156,w2,w4,w0,w3],[w156,w1,w2,w4,w0,w100],[w543,w1,w2,w4,w0,w3],[w544,w1,w2,w4,w0,w3],[w1,w545,w2,w5,w4,w0],[w546,w1,w157,w5,w0,w3],[w547,w1,w157,w5,w0,w3],[w548,w1,w157,w2,w5,w3],[w116,w1,w157,w2,w5,w0],[w1,w157,w2,w5,w0,w12],[w1,w2,w129,w76,w0,w3],[w1,w63,w129,w4,w0,w3],[w1,w2,w129,w59,w0,w3],[w1,w2,w5,w0,w41,w78],[w33,w1,w2,w4,w144,w3],[w183,w33,w1,w2,w4,w3],[w183,w1,w2,w5,w4,w16],[w1,w549,w5,w4,w0,w3],[w1,w2,w550,w4,w0,w3],[w61,w1,w2,w361,w0,w3],[w1,w2,w5,w4,w551,w3],[w1,w2,w5,w4,w145,w16],[w1,w2,w5,w362,w82,w3],[w1,w2,w0,w201,w278,w3],[w202,w1,w2,w0,w201,w3],[w182,w1,w2,w0,w278,w3],[w182,w202,w1,w2,w0,w3],[w15,w279,w5,w4,w0,w12],[w1,w2,w4,w0,w363,w7],[w1,w2,w5,w0,w552,w3],[w1,w2,w5,w0,w553,w3],[w1,w2,w4,w0,w280,w7],[w1,w2,w5,w0,w280,w9],[w6,w21,w1,w4,w0,w86],[w21,w1,w5,w0,w86,w9],[w364,w1,w2,w5,w0,w9],[w6,w1,w2,w4,w0,w281],[w1,w2,w5,w0,w281,w9],[w33,w102,w2,w4,w0,w3],[w102,w2,w5,w4,w0,w16],[w102,w2,w5,w0,w9,w12],[w1,w2,w5,w4,w0,w365],[w49,w2,w5,w554,w0,w3],[w555,w49,w2,w5,w0,w3],[w49,w2,w5,w4,w0,w365],[w33,w49,w2,w4,w0,w3],[w49,w2,w5,w4,w0,w16],[w49,w2,w5,w0,w9,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_6 : LevelN true s26_T 5 s26_d_5_6 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 1 [3]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_7 : List (List Nat) := [[w73,w1,w2,w76,w0,w3],[w556,w1,w5,w0,w3,w152],[w1,w2,w5,w0,w152,w12],[w1,w2,w5,w557,w3,w152],[w558,w1,w2,w5,w3,w152],[w1,w2,w5,w0,w366,w9],[w1,w2,w5,w273,w0,w12],[w1,w2,w5,w4,w0,w559],[w79,w1,w75,w5,w0,w3],[w1,w14,w5,w0,w3,w90],[w1,w14,w75,w0,w3,w7],[w6,w1,w14,w75,w0,w3],[w1,w123,w5,w0,w3,w90],[w1,w2,w0,w90,w7],[w1,w2,w5,w0,w90,w12],[w1,w2,w5,w260,w3,w90],[w329,w1,w2,w5,w3,w90],[w1,w2,w5,w0,w367,w9],[w6,w1,w14,w4,w0,w97],[w6,w1,w2,w0,w97,w368],[w369,w6,w1,w2,w0,w97],[w1,w14,w232,w5,w0,w3],[w1,w2,w232,w5,w0,w12],[w21,w91,w4,w0,w3,w7],[w6,w21,w91,w4,w0,w3],[w2,w560,w5,w4,w0,w3],[w6,w2,w91,w4,w0,w7],[w1,w2,w5,w4,w0,w370],[w42,w2,w561,w4,w0,w3],[w562,w42,w2,w4,w0,w3],[w42,w2,w5,w4,w0,w370],[w563,w2,w5,w4,w0,w3],[w2,w564,w5,w4,w0,w3],[w6,w42,w2,w4,w0,w7],[w42,w184,w4,w0,w3,w7],[w21,w1,w4,w0,w111,w7],[w184,w1,w4,w0,w111,w7],[w2,w565,w5,w4,w0,w3],[w2,w566,w5,w4,w0,w3],[w1,w282,w2,w4,w0,w7],[w1,w2,w5,w4,w0,w567],[w34,w160,w2,w4,w0,w3],[w6,w204,w50,w4,w0,w3],[w1,w2,w4,w0,w371,w7],[w79,w1,w5,w60,w0,w3],[w6,w1,w2,w4,w68,w146],[w6,w1,w2,w4,w84,w146],[w205,w1,w4,w0,w3,w7],[w6,w205,w1,w4,w0,w3],[w205,w1,w5,w0,w3,w9],[w8,w205,w1,w5,w0,w3],[w1,w14,w60,w0,w3,w7],[w6,w1,w14,w60,w0,w3],[w1,w14,w5,w0,w3,w80],[w1,w14,w5,w0,w263,w3],[w6,w283,w1,w2,w4,w0],[w1,w264,w14,w0,w3,w7],[w6,w1,w14,w265,w0,w3],[w6,w1,w14,w4,w233,w3],[w1,w2,w5,w0,w372,w9],[w6,w1,w2,w60,w0,w7],[w1,w2,w5,w0,w7,w80],[w1,w2,w5,w60,w69,w3],[w1,w2,w0,w7,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_7 : LevelN true s26_T 5 s26_d_5_7 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 32 [11477419663650521311,6195932010131740147,18257392771253269407,14264447410562703333,12634274256909987804,8788351815929255420]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_8 : List (List Nat) := [[w1,w2,w60,w69,w3,w7],[w64,w1,w2,w60,w3,w7],[w1,w123,w5,w0,w3,w80],[w1,w2,w5,w174,w3,w80],[w330,w1,w2,w5,w3,w80],[w1,w137,w4,w0,w130,w7],[w1,w2,w4,w69,w130,w7],[w64,w1,w2,w4,w130,w7],[w284,w1,w2,w4,w0,w7],[w373,w2,w5,w4,w0,w3],[w6,w373,w2,w4,w0,w3],[w34,w2,w5,w4,w107,w3],[w1,w2,w5,w0,w51,w78],[w1,w2,w5,w59,w107,w3],[w1,w2,w4,w65,w107,w3],[w161,w1,w2,w4,w65,w3],[w161,w1,w2,w5,w4,w16],[w33,w1,w2,w4,w185,w3],[w1,w2,w5,w4,w185,w16],[w33,w1,w2,w4,w186,w3],[w1,w2,w5,w4,w0,w568],[w1,w2,w5,w4,w0,w569],[w1,w2,w4,w0,w374,w7],[w1,w2,w4,w0,w95,w88],[w22,w1,w2,w0,w88,w9],[w1,w2,w0,w25,w88,w9],[w155,w1,w2,w4,w0,w88],[w570,w1,w2,w4,w0,w3],[w162,w1,w2,w0,w88,w9],[w1,w2,w4,w0,w571,w3],[w1,w2,w4,w0,w3,w572],[w240,w1,w2,w0,w3,w9],[w8,w240,w1,w2,w0,w3],[w1,w2,w5,w0,w241,w9],[w34,w2,w573,w5,w0,w3],[w34,w2,w5,w4,w0,w574],[w34,w2,w5,w0,w241,w9],[w33,w34,w2,w4,w0,w3],[w34,w2,w5,w4,w0,w16],[w33,w92,w2,w4,w0,w3],[w92,w2,w5,w4,w0,w16],[w73,w1,w63,w4,w0,w3],[w33,w1,w63,w4,w0,w3],[w1,w63,w5,w4,w0,w16],[w33,w83,w1,w4,w0,w3],[w83,w1,w5,w4,w0,w16],[w73,w1,w2,w59,w0,w3],[w6,w1,w2,w0,w78],[w1,w331,w5,w0,w3,w78],[w332,w1,w5,w0,w3,w78],[w1,w2,w5,w174,w3,w78],[w333,w1,w2,w5,w3,w78],[w1,w575,w5,w0,w175,w3],[w576,w1,w5,w0,w175,w3],[w577,w1,w2,w5,w175,w3],[w1,w2,w4,w0,w95,w147],[w22,w1,w2,w0,w147,w9],[w6,w285,w1,w4,w0,w7],[w6,w286,w1,w4,w0,w7],[w6,w287,w1,w2,w0,w7],[w6,w2,w288,w4,w0,w7],[w6,w204,w2,w4,w0,w7],[w6,w206,w1,w2,w0,w7],[w6,w96,w2,w4,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_8 : LevelN true s26_T 5 s26_d_5_8 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 22 [9185033129388799391,18401593696011975158,17942587068844113801,2664055058383036311,591]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_9 : List (List Nat) := [[w6,w124,w2,w4,w0,w7],[w6,w1,w105,w4,w0,w7],[w6,w125,w1,w4,w0,w7],[w6,w1,w2,w118,w0,w7],[w1,w2,w207,w4,w0,w7],[w6,w208,w1,w2,w4,w0],[w64,w1,w2,w5,w4,w16],[w1,w2,w4,w69,w7,w16],[w64,w1,w2,w4,w7,w16],[w163,w208,w1,w2,w4,w0],[w1,w2,w5,w4,w68,w16],[w61,w206,w1,w2,w0,w3],[w61,w1,w105,w4,w0,w3],[w61,w1,w2,w118,w0,w3],[w206,w73,w1,w2,w0,w3],[w73,w1,w105,w4,w0,w3],[w73,w1,w2,w118,w0,w3],[w1,w2,w4,w578,w0,w3],[w6,w96,w105,w4,w0,w3],[w6,w125,w96,w4,w0,w3],[w6,w96,w2,w118,w0,w3],[w6,w209,w96,w2,w0,w3],[w6,w124,w105,w4,w0,w3],[w6,w125,w124,w4,w0,w3],[w6,w124,w2,w118,w0,w3],[w6,w209,w124,w2,w0,w3],[w6,w1,w105,w118,w0,w3],[w6,w209,w1,w105,w0,w3],[w6,w125,w1,w118,w0,w3],[w6,w209,w125,w1,w0,w3],[w6,w1,w2,w4,w68,w16],[w6,w1,w2,w0,w68,w78],[w6,w1,w2,w4,w84,w16],[w1,w2,w207,w4,w0,w119],[w33,w579,w1,w4,w0,w3],[w33,w580,w1,w4,w0,w3],[w33,w2,w581,w4,w0,w3],[w33,w582,w2,w4,w0,w3],[w1,w2,w583,w4,w0,w16],[w584,w1,w2,w4,w0,w16],[w1,w585,w5,w4,w0,w16],[w1,w586,w5,w4,w0,w16],[w1,w587,w5,w4,w0,w16],[w588,w1,w5,w4,w0,w16],[w1,w2,w589,w4,w0,w16],[w590,w1,w2,w4,w0,w16],[w2,w591,w5,w4,w0,w16],[w592,w2,w5,w4,w0,w16],[w1,w2,w593,w4,w0,w16],[w594,w1,w2,w4,w0,w16],[w1,w2,w595,w4,w0,w16],[w1,w596,w2,w4,w0,w16],[w230,w2,w5,w4,w0,w16],[w375,w2,w5,w4,w0,w16],[w1,w261,w5,w4,w0,w16],[w376,w1,w5,w4,w0,w16],[w163,w1,w2,w4,w0,w119],[w230,w2,w4,w0,w16,w119],[w375,w2,w4,w0,w16,w119],[w1,w261,w4,w0,w16,w119],[w376,w1,w4,w0,w16,w119],[w64,w1,w2,w4,w16,w119],[w163,w1,w2,w4,w68,w16],[w1,w279,w5,w0,w9,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_9 : LevelN true s26_T 5 s26_d_5_9 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 18 [5989218506513723871,2160179103678214623,1215816996935032659,1228911166421536240,61641574695435951]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_10 : List (List Nat) := [[w377,w1,w5,w0,w9,w12],[w1,w2,w378,w0,w9,w12],[w379,w1,w2,w0,w9,w12],[w597,w1,w2,w5,w0,w12],[w380,w1,w5,w120,w0,w3],[w236,w1,w2,w120,w0,w3],[w381,w1,w2,w5,w120,w3],[w231,w1,w2,w5,w164,w3],[w121,w1,w194,w5,w0,w3],[w8,w598,w1,w2,w0,w3],[w1,w194,w5,w120,w0,w3],[w599,w2,w5,w4,w0,w3],[w1,w600,w5,w4,w0,w3],[w1,w2,w601,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_10 : LevelN true s26_T 5 s26_d_5_10 := levelStep_fast (nl := 55) (nx := s26_x_4) (decHints s26_P 3 [734614105913168095]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (((s26_d_5_0 ++ s26_d_5_1) ++ (s26_d_5_2 ++ (s26_d_5_3 ++ s26_d_5_4))) ++ ((s26_d_5_5 ++ (s26_d_5_6 ++ s26_d_5_7)) ++ (s26_d_5_8 ++ (s26_d_5_9 ++ s26_d_5_10))))
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append (LevelN_append (LevelN_append s26_l_5_0 s26_l_5_1) (LevelN_append s26_l_5_2 (LevelN_append s26_l_5_3 s26_l_5_4))) (LevelN_append (LevelN_append s26_l_5_5 (LevelN_append s26_l_5_6 s26_l_5_7)) (LevelN_append s26_l_5_8 (LevelN_append s26_l_5_9 s26_l_5_10))))
def s26_x_5 := toC16 s26_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_n_5 : 654 = s26_d_5.length := by decide +kernel
def s26_d_6_0 : List (List Nat) := [[w602,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w603],[w27,w210,w1,w2,w4,w0,w3],[w210,w1,w2,w4,w0,w3,w7],[w210,w1,w2,w5,w0,w3,w9],[w8,w210,w1,w2,w5,w0,w3],[w11,w1,w2,w5,w4,w187,w3],[w1,w2,w4,w0,w187,w3,w7],[w6,w1,w2,w4,w0,w187,w3],[w1,w2,w5,w0,w187,w3,w9],[w8,w1,w2,w5,w0,w187,w3],[w604,w1,w2,w5,w4,w0,w3],[w94,w1,w5,w4,w0,w31,w3],[w1,w2,w5,w4,w0,w3,w262],[w605,w1,w2,w5,w4,w0,w3],[w94,w11,w1,w2,w5,w4,w3],[w19,w94,w1,w2,w5,w4,w3],[w56,w94,w1,w5,w4,w0,w3],[w50,w94,w1,w5,w4,w0,w3],[w94,w1,w5,w4,w0,w3,w51],[w94,w1,w2,w4,w0,w3,w7],[w6,w94,w1,w2,w4,w0,w3],[w94,w1,w2,w5,w0,w3,w9],[w8,w94,w1,w2,w5,w0,w3],[w15,w1,w2,w5,w4,w0,w382],[w1,w2,w5,w4,w606,w0,w3],[w23,w1,w2,w5,w40,w0,w3],[w23,w1,w75,w5,w0,w3],[w23,w1,w5,w4,w0,w165,w3],[w23,w1,w5,w4,w0,w3,w97],[w56,w23,w1,w4,w0,w3,w7],[w6,w56,w23,w1,w4,w0,w3],[w56,w23,w1,w5,w0,w3,w9],[w8,w56,w23,w1,w5,w0,w3],[w23,w1,w160,w5,w4,w0,w3],[w23,w1,w5,w4,w0,w242,w3],[w23,w1,w5,w4,w0,w3,w243],[w50,w23,w1,w4,w0,w3,w7],[w6,w50,w23,w1,w4,w0,w3],[w195,w1,w5,w4,w0,w3],[w23,w1,w166,w5,w4,w0,w3],[w23,w1,w4,w0,w31,w3,w7],[w6,w23,w1,w4,w0,w31,w3],[w23,w1,w5,w60,w0,w3],[w23,w1,w5,w0,w31,w3,w9],[w8,w23,w1,w5,w0,w31,w3],[w211,w23,w1,w5,w4,w0,w3],[w23,w1,w244,w5,w4,w0,w3],[w161,w23,w1,w5,w4,w0,w3],[w1,w2,w5,w607,w4,w0,w3],[w608,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w609,w4,w0,w3],[w610,w1,w2,w5,w4,w0,w3],[w23,w34,w2,w5,w4,w0,w3],[w23,w1,w2,w5,w59,w0,w3],[w611,w1,w2,w5,w4,w0,w3],[w612,w1,w2,w5,w4,w0,w3],[w383,w1,w2,w5,w4,w0,w3],[w6,w23,w1,w2,w4,w0,w7],[w383,w1,w2,w4,w0,w3,w7],[w184,w23,w1,w4,w0,w3,w7],[w384,w1,w2,w5,w4,w0,w3],[w6,w384,w1,w2,w4,w0,w3],[w289,w6,w23,w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_0 : LevelN true s26_T 6 s26_d_6_0 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 76 [17469681737776099414,13183359095404326772,12629348678641496757,14482326540279338751,18198967977874224975,2238565263911784422,17798101920616806132,148042967073485135,17590908391756461151,4558205288627855205,6857663621506547715,242157561]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_1 : List (List Nat) := [[w1,w2,w5,w4,w613,w0,w3],[w23,w1,w2,w4,w65,w0,w3],[w33,w23,w1,w2,w4,w0,w3],[w23,w1,w2,w5,w4,w0,w16],[w614,w1,w2,w5,w4,w0,w3],[w23,w1,w2,w5,w0,w9,w12],[w385,w1,w2,w5,w4,w0,w3],[w8,w385,w1,w2,w5,w0,w3],[w615,w1,w2,w5,w4,w0,w3],[w616,w1,w2,w5,w4,w0,w3],[w617,w10,w2,w5,w4,w0,w3],[w2,w29,w5,w4,w0,w3,w38],[w61,w2,w29,w5,w4,w0,w3],[w10,w14,w29,w5,w4,w0,w3],[w10,w2,w167,w5,w4,w0,w3],[w10,w2,w29,w54,w4,w0,w3],[w48,w10,w2,w29,w4,w0,w3],[w10,w2,w29,w4,w0,w25,w3],[w22,w10,w2,w29,w4,w0,w3],[w10,w2,w29,w4,w0,w3,w7],[w6,w10,w2,w29,w4,w0,w3],[w10,w2,w29,w5,w0,w3,w9],[w8,w10,w2,w29,w5,w0,w3],[w2,w29,w128,w5,w4,w0,w3],[w15,w14,w29,w5,w4,w0,w3],[w15,w2,w167,w5,w4,w0,w3],[w15,w2,w29,w5,w4,w0,w12],[w136,w1,w5,w4,w0,w3],[w1,w14,w58,w5,w4,w0,w3],[w1,w14,w58,w4,w0,w3],[w1,w14,w81,w5,w0,w3],[w168,w1,w14,w5,w4,w0,w3],[w1,w14,w29,w4,w0,w3,w7],[w6,w1,w14,w29,w4,w0,w3],[w1,w14,w29,w5,w0,w3,w9],[w8,w1,w14,w29,w5,w0,w3],[w266,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w93],[w48,w1,w2,w58,w4,w0,w3],[w1,w2,w58,w4,w0,w25,w3],[w30,w1,w2,w58,w4,w0,w3],[w1,w2,w58,w4,w0,w3,w7],[w1,w2,w58,w5,w0,w3,w9],[w8,w1,w2,w58,w5,w0,w3],[w618,w1,w2,w58,w4,w0,w3],[w1,w2,w58,w4,w0,w337,w3],[w266,w1,w2,w58,w4,w0,w3],[w1,w2,w58,w4,w0,w3,w93],[w1,w2,w4,w0,w3,w93],[w197,w1,w2,w4,w0,w3],[w1,w2,w58,w24,w4,w0,w3],[w36,w1,w2,w58,w4,w0,w3],[w1,w2,w58,w0,w3,w9],[w8,w1,w2,w58,w4,w0,w3],[w8,w1,w2,w58,w0,w3],[w1,w2,w58,w4,w0,w3,w12],[w17,w1,w2,w58,w4,w0,w3],[w1,w2,w4,w0,w3,w619],[w113,w1,w2,w24,w4,w0,w3],[w36,w113,w1,w2,w4,w0,w3],[w113,w1,w2,w0,w3,w9],[w8,w113,w1,w2,w4,w0,w3],[w8,w113,w1,w2,w0,w3],[w113,w1,w2,w4,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_1 : LevelN true s26_T 6 s26_d_6_1 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 180 [17654183054366655519,9151736337359896641,3022371887551291634,5184694714048576095,11475440196203716831,5331804381387899123,11514283970474866047,1006413203543910901,5269457313696321410,7493813411224979444,17762067160057115935,2530450829165420517,15777523498833409311,14120247041645808255,17591337973234752943,8295056955030856477,16135256166272830347,8007384738663888945,17437856939233741670,2284202381142785823,18283965840966672143,17812264034070641785,15212595628996472817,1063969623420174111,2301886723705777115,14194307893724193023,14195119384849145617,17325073948308630379,17559657022911087645,17562999762656628230,1053]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_2 : List (List Nat) := [[w17,w113,w1,w2,w4,w0,w3],[w1,w2,w5,w0,w3,w89],[w1,w2,w81,w26,w5,w0,w3],[w1,w2,w81,w5,w0,w25,w3],[w22,w1,w2,w81,w5,w0,w3],[w30,w1,w2,w81,w5,w0,w3],[w1,w2,w81,w5,w0,w3,w7],[w1,w2,w81,w0,w3,w7],[w6,w1,w2,w81,w5,w0,w3],[w6,w1,w2,w81,w0,w3],[w1,w2,w81,w5,w0,w3,w12],[w17,w1,w2,w81,w5,w0,w3],[w1,w2,w5,w4,w0,w3,w338],[w620,w1,w2,w5,w4,w0,w3],[w1,w2,w167,w4,w0,w3,w7],[w6,w1,w2,w167,w4,w0,w3],[w1,w2,w167,w5,w0,w3,w9],[w8,w1,w2,w167,w5,w0,w3],[w1,w2,w5,w4,w0,w3,w621],[w212,w1,w2,w4,w0,w3,w7],[w6,w212,w1,w2,w4,w0,w3],[w212,w1,w2,w5,w0,w3,w9],[w8,w212,w1,w2,w5,w0,w3],[w197,w168,w1,w2,w4,w0,w3],[w269,w168,w1,w2,w4,w0,w3],[w267,w168,w1,w2,w5,w0,w3],[w268,w168,w1,w2,w5,w0,w3],[w1,w2,w5,w4,w622,w0,w3],[w168,w1,w2,w5,w4,w0,w12],[w213,w2,w29,w5,w4,w0,w3],[w334,w1,w2,w5,w4,w0,w3],[w159,w2,w29,w5,w4,w0,w3],[w1,w2,w623,w5,w4,w0,w3],[w624,w1,w2,w5,w4,w0,w3],[w34,w2,w29,w5,w4,w0,w3],[w1,w2,w335,w5,w4,w0,w3],[w1,w2,w29,w5,w59,w0,w3],[w1,w2,w336,w5,w4,w0,w3],[w115,w2,w29,w5,w4,w0,w3],[w1,w2,w625,w5,w4,w0,w3],[w55,w2,w29,w5,w4,w0,w3],[w1,w2,w235,w5,w4,w0,w3],[w6,w1,w2,w29,w4,w0,w7],[w55,w2,w29,w4,w0,w3,w7],[w1,w2,w235,w4,w0,w3,w7],[w1,w2,w235,w4,w0,w3],[w1,w2,w196,w5,w4,w0,w3],[w61,w6,w2,w29,w4,w0,w3],[w6,w1,w2,w196,w4,w0,w3],[w1,w2,w196,w4,w0,w3],[w142,w2,w29,w5,w4,w0,w3],[w626,w1,w2,w5,w4,w0,w3],[w1,w2,w29,w4,w65,w0,w3],[w33,w1,w2,w29,w4,w0,w3],[w1,w2,w29,w5,w4,w0,w16],[w112,w2,w29,w5,w4,w0,w3],[w1,w2,w627,w5,w4,w0,w3],[w1,w2,w234,w5,w0,w3],[w1,w2,w29,w5,w0,w9,w12],[w121,w2,w29,w5,w4,w0,w3],[w1,w2,w290,w5,w4,w0,w3],[w8,w121,w2,w29,w5,w0,w3],[w8,w1,w2,w290,w5,w0,w3],[w1,w2,w290,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_2 : LevelN true s26_T 6 s26_d_6_2 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 205 [4329118074687970267,3815465736234746335,6061268195281335119,1004430388886913503,17879536022096655490,13308347060721849373,11437312966683130264,1012178077186126671,11767901385232855481,14131719769514582239,13740590275204750832,2159670757876954063,18393227662064738260,4558170400004880155,12697724447252144043,9153288145636177419,146914282540490522,5899488269933182835,17656716240385743345,17359320150854352651,17437690816938680305,16079291005774342640,5700190563906794065,12409411746534846748,18357592501077103071,12966740716840542989,14829750883587399163,16085957596539632735,2158155735277748785,17312364540422475605,4674643184297137437,71326589908848]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_3 : List (List Nat) := [[w1,w2,w628,w5,w4,w0,w3],[w1,w2,w629,w5,w4,w0,w3],[w27,w1,w2,w214,w4,w0,w3],[w630,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w631],[w1,w2,w214,w4,w0,w3,w7],[w1,w2,w214,w5,w0,w3,w9],[w8,w1,w2,w214,w5,w0,w3],[w11,w1,w2,w5,w4,w106,w3],[w30,w1,w2,w5,w4,w106,w3],[w1,w2,w4,w0,w106,w3,w7],[w6,w1,w2,w4,w0,w106,w3],[w1,w2,w5,w24,w4,w106,w3],[w1,w2,w5,w0,w106,w3,w9],[w8,w1,w2,w5,w0,w106,w3],[w17,w1,w2,w5,w4,w106,w3],[w632,w1,w2,w5,w4,w0,w3],[w10,w2,w57,w5,w4,w0,w3],[w44,w2,w57,w5,w4,w0,w3],[w11,w1,w2,w57,w5,w4,w3],[w19,w1,w2,w57,w5,w4,w3],[w2,w57,w5,w4,w0,w3,w41],[w15,w2,w57,w5,w4,w0,w3],[w32,w1,w57,w5,w4,w0,w3],[w1,w28,w57,w5,w4,w0,w3],[w1,w45,w57,w5,w4,w0,w3],[w46,w1,w57,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w270],[w633,w1,w2,w5,w4,w0,w3],[w1,w2,w57,w5,w4,w25,w3],[w30,w1,w2,w57,w5,w4,w3],[w1,w2,w57,w4,w0,w3,w7],[w6,w1,w2,w57,w4,w0,w3],[w1,w2,w57,w5,w24,w4,w3],[w36,w1,w2,w57,w5,w4,w3],[w1,w2,w57,w5,w0,w3,w9],[w8,w1,w2,w57,w5,w0,w3],[w1,w2,w57,w5,w4,w3,w12],[w17,w1,w2,w57,w5,w4,w3],[w15,w1,w2,w5,w4,w0,w153],[w1,w2,w5,w4,w0,w153,w7],[w1,w2,w4,w0,w153,w7],[w1,w2,w5,w4,w634,w0,w3],[w13,w10,w1,w28,w4,w0,w3],[w13,w386,w10,w5,w4,w0,w3],[w13,w2,w5,w4,w0,w3,w38],[w61,w13,w2,w5,w4,w0,w3],[w13,w10,w28,w4,w0,w3],[w13,w10,w45,w5,w4,w0,w3],[w32,w13,w10,w5,w4,w0,w3],[w46,w13,w10,w5,w4,w0,w3],[w13,w10,w2,w54,w4,w0,w3],[w48,w13,w10,w2,w4,w0,w3],[w13,w10,w2,w4,w0,w25,w3],[w22,w13,w10,w2,w4,w0,w3],[w13,w10,w2,w4,w0,w3,w7],[w6,w13,w10,w2,w4,w0,w3],[w13,w10,w2,w5,w0,w3,w9],[w8,w13,w10,w2,w5,w0,w3],[w27,w13,w1,w28,w4,w0,w3],[w13,w2,w5,w4,w0,w3,w138],[w13,w44,w45,w5,w4,w0,w3],[w32,w13,w44,w5,w4,w0,w3],[w46,w13,w44,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_3 : LevelN true s26_T 6 s26_d_6_3 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 116 [992852262774502998,17654274495179920063,1136347417997471803,5899541728903287796,2158619630361714173,1005944416373355526,18280781448226928416,17563945320687461661,2158457733004998173,17293944334485413718,7052520596950867803,13789213874225618730,62805182741475330,1136628881440513524,17442430490400222194,2157803805628907533,16078118954293325958,1665753583554786304,1301295037345329631,13168426483128558047,1133784993804155893,4]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_4 : List (List Nat) := [[w13,w44,w2,w4,w0,w3,w7],[w6,w13,w44,w2,w4,w0,w3],[w13,w44,w2,w5,w0,w3,w9],[w8,w13,w44,w2,w5,w0,w3],[w13,w1,w2,w5,w40,w0,w3],[w13,w28,w5,w4,w0,w3,w41],[w13,w45,w5,w4,w0,w3,w41],[w32,w13,w5,w4,w0,w3,w41],[w13,w2,w129,w5,w4,w0,w3],[w15,w13,w291,w5,w4,w0,w3],[w13,w2,w128,w5,w4,w0,w3],[w15,w13,w28,w5,w4,w0,w3],[w15,w13,w45,w5,w4,w0,w3],[w15,w32,w13,w5,w4,w0,w3],[w15,w13,w2,w5,w4,w0,w12],[w13,w1,w5,w4,w0,w104,w3],[w13,w1,w5,w4,w0,w3,w86],[w13,w1,w28,w4,w0,w3,w7],[w6,w13,w1,w28,w4,w0,w3],[w13,w1,w28,w5,w0,w3,w9],[w8,w13,w1,w28,w5,w0,w3],[w13,w215,w1,w5,w4,w0,w3],[w13,w1,w5,w4,w0,w245,w3],[w13,w1,w5,w4,w0,w3,w111],[w13,w1,w45,w4,w0,w3,w7],[w6,w13,w1,w45,w4,w0,w3],[w13,w1,w188,w5,w4,w0,w3],[w13,w1,w5,w4,w0,w3,w292],[w32,w13,w1,w4,w0,w3,w7],[w6,w32,w13,w1,w4,w0,w3],[w32,w13,w1,w5,w0,w3,w9],[w8,w32,w13,w1,w5,w0,w3],[w13,w1,w293,w5,w4,w0,w3],[w13,w1,w5,w4,w0,w185,w3],[w1,w2,w5,w635,w4,w0,w3],[w213,w13,w2,w5,w4,w0,w3],[w636,w1,w2,w5,w4,w0,w3],[w13,w159,w2,w5,w4,w0,w3],[w1,w2,w5,w637,w4,w0,w3],[w1,w2,w340,w5,w4,w0,w3],[w13,w34,w2,w5,w4,w0,w3],[w13,w1,w2,w5,w59,w0,w3],[w341,w1,w2,w5,w4,w0,w3],[w638,w1,w2,w5,w4,w0,w3],[w13,w115,w2,w5,w4,w0,w3],[w1,w2,w387,w5,w4,w0,w3],[w13,w55,w2,w5,w4,w0,w3],[w6,w13,w1,w2,w4,w0,w7],[w1,w2,w387,w4,w0,w3,w7],[w13,w55,w2,w4,w0,w3,w7],[w13,w176,w2,w4,w0,w3,w7],[w13,w1,w137,w4,w0,w3,w7],[w271,w1,w2,w5,w4,w0,w3],[w6,w271,w1,w2,w4,w0,w3],[w61,w6,w13,w2,w4,w0,w3],[w294,w6,w13,w2,w4,w0,w3],[w246,w6,w13,w1,w4,w0,w3],[w1,w2,w5,w4,w639,w0,w3],[w142,w13,w2,w5,w4,w0,w3],[w13,w1,w2,w4,w65,w0,w3],[w33,w13,w1,w2,w4,w0,w3],[w13,w1,w2,w5,w4,w0,w16],[w640,w1,w2,w5,w4,w0,w3],[w13,w112,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_4 : LevelN true s26_T 6 s26_d_6_4 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 112 [13885153256197550559,5124518797253755131,5475341266201116604,11095851195594138079,11095496703421608415,1005437135460628159,1006506705376067444,17922035270113161364,12974291876011025421,18167336130002156895,2157437467191156577,17321371448490533383,2157877499423364893,5052459774842625911,10085356027393210559,13362707409520768258,12824389025041981874,14708522322742178271,13555577721350905658,4674496848379109179,2146813]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_5 : List (List Nat) := [[w13,w1,w2,w5,w0,w9,w12],[w388,w1,w2,w5,w4,w0,w3],[w13,w121,w2,w5,w4,w0,w3],[w8,w388,w1,w2,w5,w0,w3],[w8,w13,w295,w2,w5,w0,w3],[w8,w13,w121,w2,w5,w0,w3],[w1,w2,w641,w5,w4,w0,w3],[w642,w1,w2,w5,w4,w0,w3],[w643,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w644],[w21,w1,w139,w5,w4,w0,w3],[w48,w1,w139,w2,w4,w0,w3],[w1,w139,w2,w4,w0,w25,w3],[w1,w139,w2,w4,w0,w3,w7],[w1,w139,w2,w5,w0,w3,w9],[w8,w1,w139,w2,w5,w0,w3],[w1,w2,w4,w0,w216,w3,w7],[w6,w1,w2,w4,w0,w216,w3],[w1,w2,w5,w0,w216,w3,w9],[w8,w1,w2,w5,w0,w216,w3],[w645,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w343],[w646,w1,w2,w5,w4,w0,w3],[w1,w217,w2,w4,w0,w3,w7],[w6,w1,w217,w2,w4,w0,w3],[w1,w217,w2,w5,w0,w3,w9],[w8,w1,w217,w2,w5,w0,w3],[w21,w1,w5,w4,w0,w3,w296],[w1,w2,w5,w4,w0,w296,w12],[w1,w2,w5,w4,w647,w0,w3],[w21,w62,w1,w4,w0,w3,w7],[w6,w21,w62,w1,w4,w0,w3],[w21,w62,w1,w5,w0,w3,w9],[w8,w21,w62,w1,w5,w0,w3],[w1,w2,w5,w648,w4,w0,w3],[w649,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w650,w4,w0,w3],[w1,w651,w2,w5,w4,w0,w3],[w62,w34,w2,w5,w4,w0,w3],[w62,w1,w2,w5,w59,w0,w3],[w652,w1,w2,w5,w4,w0,w3],[w653,w1,w2,w5,w4,w0,w3],[w1,w389,w2,w5,w4,w0,w3],[w6,w62,w1,w2,w4,w0,w7],[w1,w389,w2,w4,w0,w3,w7],[w390,w1,w2,w5,w4,w0,w3],[w6,w390,w1,w2,w4,w0,w3],[w1,w2,w5,w4,w654,w0,w3],[w62,w1,w2,w4,w65,w0,w3],[w33,w62,w1,w2,w4,w0,w3],[w62,w1,w2,w5,w4,w0,w16],[w655,w1,w2,w5,w4,w0,w3],[w62,w1,w2,w5,w0,w9,w12],[w391,w1,w2,w5,w4,w0,w3],[w8,w391,w1,w2,w5,w0,w3],[w1,w656,w2,w5,w4,w0,w3],[w657,w1,w2,w5,w4,w0,w3],[w108,w1,w2,w5,w4,w0,w3],[w87,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w344],[w169,w1,w2,w4,w0,w25,w3],[w169,w1,w2,w4,w0,w3,w7],[w169,w1,w2,w5,w0,w3,w9],[w8,w169,w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_5 : LevelN true s26_T 6 s26_d_6_5 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 64 [13455664030507196380,2330050115440942581,12734538706119848415,3872657933113695737,8507404638796324343,4753820298480938755,519527161187999217,9358225067567341398,80]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_6 : List (List Nat) := [[w10,w11,w2,w5,w4,w131,w3],[w11,w1,w2,w5,w4,w131,w3],[w1,w14,w2,w5,w4,w131,w3],[w1,w2,w4,w0,w131,w3,w7],[w6,w1,w2,w4,w0,w131,w3],[w1,w2,w5,w0,w131,w3,w9],[w8,w1,w2,w5,w0,w131,w3],[w658,w1,w2,w5,w4,w0,w3],[w132,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w154],[w1,w2,w5,w4,w0,w154],[w247,w1,w2,w4,w0,w3,w7],[w247,w1,w2,w5,w0,w3,w9],[w8,w247,w1,w2,w5,w0,w3],[w87,w10,w11,w2,w5,w4,w3],[w87,w1,w2,w4,w0,w25,w3],[w87,w43,w1,w2,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w272],[w659,w1,w2,w5,w4,w0,w3],[w87,w11,w1,w2,w5,w4,w3],[w19,w87,w1,w2,w5,w4,w3],[w87,w1,w14,w2,w5,w4,w3],[w32,w87,w1,w2,w5,w4,w3],[w22,w87,w1,w2,w4,w0,w3],[w87,w1,w2,w4,w0,w3,w7],[w6,w87,w1,w2,w4,w0,w3],[w87,w1,w2,w5,w0,w3,w9],[w8,w87,w1,w2,w5,w0,w3],[w10,w1,w2,w5,w0,w38,w9],[w11,w2,w5,w4,w0,w3,w38],[w20,w2,w5,w4,w0,w3,w38],[w15,w1,w2,w5,w4,w0,w38],[w1,w28,w2,w4,w0,w3,w38],[w53,w1,w2,w4,w0,w3,w38],[w46,w1,w2,w5,w4,w0,w38],[w1,w2,w54,w4,w0,w3,w38],[w48,w1,w2,w4,w0,w3,w38],[w1,w2,w4,w0,w25,w3,w38],[w22,w1,w2,w4,w0,w3,w38],[w6,w1,w2,w4,w0,w38],[w1,w2,w5,w0,w38,w9],[w17,w1,w2,w5,w4,w0,w38],[w1,w2,w5,w4,w660,w0,w3],[w1,w2,w5,w4,w392,w0,w3],[w61,w11,w2,w5,w4,w0,w3],[w61,w20,w2,w5,w4,w0,w3],[w61,w53,w1,w2,w4,w0,w3],[w61,w48,w1,w2,w4,w0,w3],[w61,w1,w2,w4,w0,w25,w3],[w11,w34,w2,w5,w4,w0,w3],[w10,w11,w2,w297,w4,w0,w3],[w133,w10,w11,w2,w4,w0,w3],[w10,w11,w28,w2,w4,w0,w3],[w53,w10,w11,w2,w4,w0,w3],[w10,w11,w2,w54,w4,w0,w3],[w48,w10,w11,w2,w4,w0,w3],[w10,w11,w2,w4,w0,w25,w3],[w22,w10,w11,w2,w4,w0,w3],[w10,w11,w2,w4,w0,w3,w7],[w6,w10,w11,w2,w4,w0,w3],[w10,w11,w2,w5,w0,w3,w9],[w8,w10,w11,w2,w5,w0,w3],[w10,w11,w2,w5,w4,w0,w3],[w10,w1,w35,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_6 : LevelN true s26_T 6 s26_d_6_6 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 147 [16093252575811103505,7746059655115043713,8884453522330190303,8446534059433506809,17704146599555858911,9358314557212543005,16075631806797182730,13089745292483492225,2161026193601922298,13140367956313292776,4115712342821157880,10511267518518432223,10053431374578513845,17983400567073378783,14492012660438051101,2160143790307669606,11969999772946382742,656959854900211791,5713130569383344207,7838829584146466040,9583041842325549135,2006668061660362831,11664315466918040031,4187770005571116528,11664140644617674589,11105305630288256502,9358316868217740785,5053]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_7 : List (List Nat) := [[w10,w1,w37,w5,w4,w0,w3],[w10,w1,w2,w5,w40,w0,w3],[w10,w2,w5,w661,w4,w0,w3],[w10,w39,w5,w4,w0,w3],[w20,w10,w28,w2,w4,w0,w3],[w53,w20,w10,w2,w4,w0,w3],[w20,w10,w2,w54,w4,w0,w3],[w48,w20,w10,w2,w4,w0,w3],[w20,w10,w2,w4,w0,w25,w3],[w22,w20,w10,w2,w4,w0,w3],[w20,w10,w2,w4,w0,w3,w7],[w6,w20,w10,w2,w4,w0,w3],[w20,w10,w2,w5,w0,w3,w9],[w8,w20,w10,w2,w5,w0,w3],[w10,w1,w2,w4,w0,w104,w3],[w10,w1,w2,w4,w0,w3,w86],[w21,w10,w1,w28,w4,w0,w3],[w10,w1,w28,w2,w0,w3,w9],[w8,w10,w1,w28,w2,w0,w3],[w10,w1,w662,w2,w4,w0,w3],[w10,w1,w2,w76,w0,w3],[w10,w1,w2,w4,w0,w218,w3],[w10,w1,w2,w4,w0,w3,w177],[w53,w10,w1,w2,w0,w3,w9],[w8,w53,w10,w1,w2,w0,w3],[w1,w2,w339,w5,w4,w0,w3],[w42,w10,w2,w5,w4,w0,w3],[w1,w663,w2,w5,w4,w0,w3],[w1,w2,w664,w5,w4,w0,w3],[w79,w10,w2,w5,w4,w0,w3],[w665,w1,w2,w5,w4,w0,w3],[w10,w134,w2,w5,w4,w0,w3],[w10,w1,w2,w5,w60,w0,w3],[w666,w1,w2,w5,w4,w0,w3],[w10,w135,w2,w5,w4,w0,w3],[w1,w667,w2,w5,w4,w0,w3],[w668,w1,w2,w5,w4,w0,w3],[w669,w1,w2,w5,w4,w0,w3],[w10,w298,w2,w5,w4,w0,w3],[w10,w1,w2,w4,w0,w219,w3],[w10,w1,w2,w4,w0,w3,w126],[w10,w1,w670,w2,w4,w0,w3],[w10,w1,w2,w4,w0,w299,w3],[w10,w1,w2,w4,w0,w3,w237],[w671,w10,w1,w2,w4,w0,w3],[w10,w1,w63,w4,w0,w3],[w10,w1,w2,w59,w0,w3],[w10,w1,w2,w0,w25,w3,w9],[w8,w10,w1,w2,w0,w25,w3],[w155,w10,w1,w2,w4,w0,w3],[w10,w1,w2,w4,w0,w3,w95],[w22,w10,w1,w2,w0,w3,w9],[w8,w22,w10,w1,w2,w0,w3],[w672,w10,w1,w2,w4,w0,w3],[w64,w10,w1,w2,w4,w0,w3],[w10,w1,w2,w4,w0,w68,w3],[w1,w2,w5,w4,w673,w0,w3],[w10,w1,w2,w5,w4,w0,w16],[w674,w1,w2,w5,w4,w0,w3],[w10,w112,w2,w5,w4,w0,w3],[w10,w1,w2,w5,w0,w9,w12],[w393,w1,w2,w5,w4,w0,w3],[w8,w393,w1,w2,w5,w0,w3],[w8,w675,w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_7 : LevelN true s26_T 6 s26_d_6_7 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 152 [16134178581696224760,11664246197754125713,16139245176896495100,2157982743254659249,6727003405201399099,18204076819965780447,16103497850593204765,18022836846393686193,2160249025746022879,16071409707811564315,13262837802002002609,15800276424709250552,8933659183474801599,2377498040951763216,2158827169241756175,18282379425300877259,16117117479383194397,419996892162690913,8888168261069316114,16073637407343114255,16078116820130592657,18094896777179035553,729012020110470161,2159654000861770623,13371714513527758731,16117117467303595005,13339093175768252337,18239396781821516683,17562657625117600285,1005713123494858880,45974871877]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_8 : List (List Nat) := [[w354,w1,w2,w5,w4,w0,w3],[w10,w189,w2,w5,w4,w0,w3],[w676,w1,w2,w5,w4,w0,w3],[w6,w1,w98,w4,w0,w3],[w1,w98,w5,w24,w4,w0,w3],[w36,w1,w98,w5,w4,w0,w3],[w1,w98,w5,w0,w3,w9],[w8,w1,w98,w5,w4,w0,w3],[w8,w1,w98,w5,w0,w3],[w1,w98,w5,w4,w0,w3,w12],[w17,w1,w98,w5,w4,w0,w3],[w6,w99,w1,w4,w0,w3],[w99,w1,w5,w24,w4,w0,w3],[w36,w99,w1,w5,w4,w0,w3],[w99,w1,w5,w0,w3,w9],[w8,w99,w1,w5,w4,w0,w3],[w8,w99,w1,w5,w0,w3],[w99,w1,w5,w4,w0,w3,w12],[w17,w99,w1,w5,w4,w0,w3],[w42,w2,w5,w74,w4,w0,w3],[w677,w1,w2,w5,w4,w0,w3],[w1,w678,w2,w5,w4,w0,w3],[w679,w1,w2,w5,w4,w0,w3],[w1,w14,w2,w5,w122,w0,w3],[w1,w2,w5,w122,w0,w31,w3],[w1,w2,w5,w680,w4,w0,w3],[w1,w2,w5,w74,w60,w0,w3],[w1,w2,w5,w681,w4,w0,w3],[w32,w1,w2,w5,w122,w0,w3],[w1,w682,w2,w5,w4,w0,w3],[w21,w1,w2,w5,w122,w0,w3],[w1,w2,w5,w122,w0,w3,w51],[w1,w2,w5,w683,w4,w0,w3],[w1,w2,w5,w684,w4,w0,w3],[w46,w1,w2,w5,w122,w0,w3],[w6,w1,w2,w122,w0,w3],[w6,w1,w2,w248,w4,w0,w3],[w6,w249,w1,w2,w4,w0,w3],[w1,w2,w5,w0,w3,w178],[w1,w2,w5,w122,w0,w3,w12],[w17,w1,w2,w5,w122,w0,w3],[w1,w2,w5,w4,w0,w3,w355],[w685,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w248,w0,w3,w9],[w8,w1,w2,w5,w248,w0,w3],[w1,w2,w5,w4,w0,w3,w686],[w249,w1,w2,w5,w0,w3,w9],[w8,w249,w1,w2,w5,w0,w3],[w687,w250,w1,w2,w5,w0,w3],[w688,w250,w1,w2,w5,w0,w3],[w1,w2,w5,w4,w689,w0,w3],[w250,w1,w2,w5,w4,w0,w12],[w33,w1,w2,w74,w4,w0,w3],[w690,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w74,w4,w0,w16],[w1,w2,w5,w691,w4,w0,w3],[w1,w2,w5,w238,w0,w3],[w1,w2,w5,w74,w0,w9,w12],[w1,w2,w5,w300,w4,w0,w3],[w8,w1,w2,w5,w300,w0,w3],[w1,w2,w5,w300,w0,w3],[w1,w2,w5,w692,w4,w0,w3],[w1,w2,w5,w693,w4,w0,w3],[w11,w1,w2,w5,w4,w220,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_8 : LevelN true s26_T 6 s26_d_6_8 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 152 [1653121993101024752,8019817969206890863,17397242392187682225,17707168331639774237,17397189013023690439,2157739880905530397,13654699480598044524,9211260649447157990,16408496826459346941,13561023648808031472,17811908178695620354,1954011116115067405,13970003160396140827,15861113285891595771,17527941442232516223,5823680987780865053,13432967000343924959,12697707194586182579,4522577326709530379,13239236835400228343,12885325325033072317,16134132272796526582,8913698845555029441,514675569589]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_9 : List (List Nat) := [[w6,w1,w2,w4,w0,w220,w3],[w1,w2,w5,w0,w220,w3,w9],[w8,w1,w2,w5,w0,w220,w3],[w694,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w170,w4,w3],[w19,w1,w2,w5,w170,w4,w3],[w22,w1,w2,w170,w4,w0,w3],[w6,w1,w2,w170,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w274],[w695,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w170,w0,w3,w9],[w8,w1,w2,w5,w170,w0,w3],[w15,w1,w2,w5,w4,w0,w140],[w1,w28,w2,w4,w0,w3,w140],[w1,w2,w54,w4,w0,w3,w140],[w22,w1,w2,w4,w0,w3,w140],[w1,w2,w5,w4,w696,w0,w3],[w27,w198,w1,w2,w4,w0,w3],[w27,w133,w1,w2,w4,w0,w3],[w27,w1,w35,w5,w4,w0,w3],[w27,w1,w37,w5,w4,w0,w3],[w27,w1,w2,w103,w4,w0,w3],[w27,w1,w2,w5,w40,w0,w3],[w27,w1,w2,w128,w4,w0,w3],[w27,w1,w2,w4,w0,w104,w3],[w27,w1,w2,w4,w0,w3,w86],[w27,w21,w1,w28,w4,w0,w3],[w27,w1,w28,w2,w0,w3,w9],[w8,w27,w1,w28,w2,w0,w3],[w1,w2,w697,w5,w4,w0,w3],[w27,w42,w2,w5,w4,w0,w3],[w698,w1,w2,w5,w4,w0,w3],[w27,w1,w160,w2,w4,w0,w3],[w1,w2,w699,w5,w4,w0,w3],[w27,w190,w1,w2,w4,w0,w3],[w1,w2,w5,w700,w4,w0,w3],[w27,w1,w2,w166,w4,w0,w3],[w27,w1,w2,w5,w60,w0,w3],[w701,w1,w2,w5,w4,w0,w3],[w702,w1,w2,w5,w4,w0,w3],[w27,w1,w191,w2,w4,w0,w3],[w1,w2,w5,w703,w4,w0,w3],[w27,w1,w2,w244,w4,w0,w3],[w704,w1,w2,w5,w4,w0,w3],[w27,w1,w2,w4,w0,w219,w3],[w27,w1,w2,w4,w0,w3,w126],[w22,w705,w1,w2,w4,w0,w3],[w27,w1,w2,w4,w0,w3,w95],[w162,w27,w1,w2,w4,w0,w3],[w22,w27,w1,w2,w0,w3,w9],[w8,w22,w27,w1,w2,w0,w3],[w27,w1,w2,w4,w0,w68,w3],[w1,w2,w5,w4,w706,w0,w3],[w33,w27,w1,w2,w4,w0,w3],[w27,w1,w2,w5,w4,w0,w16],[w707,w1,w2,w5,w4,w0,w3],[w27,w1,w2,w5,w0,w9,w12],[w394,w1,w2,w5,w4,w0,w3],[w8,w394,w1,w2,w5,w0,w3],[w1,w2,w5,w708,w4,w0,w3],[w709,w1,w2,w5,w4,w0,w3],[w27,w1,w2,w221,w4,w0,w3],[w1,w2,w4,w0,w222,w3,w7],[w6,w1,w2,w4,w0,w222,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_9 : LevelN true s26_T 6 s26_d_6_9 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 59 [1500225673199238919,4275554178761609695,10168556014441143799,15122926049318343093,3419076696733457913,17929357753157017373,1017597684585672547,2159398966575250256,50192363949]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_10 : List (List Nat) := [[w1,w2,w5,w0,w222,w3,w9],[w8,w1,w2,w5,w0,w222,w3],[w356,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w357],[w710,w1,w2,w5,w4,w0,w3],[w1,w223,w2,w4,w0,w3,w7],[w6,w1,w223,w2,w4,w0,w3],[w1,w223,w2,w5,w0,w3,w9],[w8,w1,w223,w2,w5,w0,w3],[w11,w2,w5,w4,w0,w3,w138],[w6,w1,w2,w4,w0,w138],[w61,w1,w2,w4,w0,w3,w138],[w1,w2,w5,w4,w0,w138,w12],[w1,w2,w5,w4,w711,w0,w3],[w11,w2,w5,w712,w4,w0,w3],[w44,w11,w2,w4,w0,w3,w7],[w6,w44,w11,w2,w4,w0,w3],[w44,w11,w2,w5,w0,w3,w9],[w8,w44,w11,w2,w5,w0,w3],[w1,w2,w713,w5,w4,w0,w3],[w42,w44,w2,w5,w4,w0,w3],[w714,w1,w2,w5,w4,w0,w3],[w1,w2,w715,w5,w4,w0,w3],[w79,w44,w2,w5,w4,w0,w3],[w1,w716,w2,w5,w4,w0,w3],[w44,w134,w2,w5,w4,w0,w3],[w44,w1,w2,w5,w60,w0,w3],[w717,w1,w2,w5,w4,w0,w3],[w44,w135,w2,w5,w4,w0,w3],[w718,w1,w2,w5,w4,w0,w3],[w1,w719,w2,w5,w4,w0,w3],[w720,w1,w2,w5,w4,w0,w3],[w44,w298,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w721,w0,w3],[w44,w1,w2,w5,w4,w0,w16],[w722,w1,w2,w5,w4,w0,w3],[w44,w112,w2,w5,w4,w0,w3],[w44,w1,w2,w5,w0,w9,w12],[w395,w1,w2,w5,w4,w0,w3],[w8,w395,w1,w2,w5,w0,w3],[w1,w723,w2,w5,w4,w0,w3],[w44,w189,w2,w5,w4,w0,w3],[w724,w1,w2,w5,w4,w0,w3],[w1,w725,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w726],[w198,w1,w2,w4,w0,w25,w3],[w198,w1,w2,w4,w0,w3,w7],[w11,w1,w2,w5,w4,w251,w3],[w1,w2,w4,w0,w251,w3,w7],[w6,w1,w2,w4,w0,w251,w3],[w727,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w728],[w729,w1,w2,w5,w4,w0,w3],[w224,w11,w1,w2,w5,w4,w3],[w19,w224,w1,w2,w5,w4,w3],[w224,w1,w2,w4,w0,w3,w7],[w6,w224,w1,w2,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w158],[w1,w2,w5,w4,w0,w158,w7],[w1,w2,w4,w0,w158,w7],[w1,w2,w5,w4,w0,w158,w12],[w1,w2,w5,w4,w259,w0,w3],[w47,w1,w35,w5,w4,w0,w3],[w47,w1,w37,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_10 : LevelN true s26_T 6 s26_d_6_10 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 90 [2158204787764271979,18073472465104485325,6227844269397237021,6391097975176556981,2368684693265806928,7166172257260201200,8080648568697593333,10398589670412352147,3895043160492007903,3895043650145706207,15024686640608617]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_11 : List (List Nat) := [[w1,w2,w730,w5,w4,w0,w3],[w731,w1,w2,w5,w4,w0,w3],[w1,w732,w2,w5,w4,w0,w3],[w49,w47,w2,w5,w4,w0,w3],[w1,w733,w2,w5,w4,w0,w3],[w1,w2,w734,w5,w4,w0,w3],[w735,w1,w2,w5,w4,w0,w3],[w736,w1,w2,w5,w4,w0,w3],[w1,w737,w2,w5,w4,w0,w3],[w738,w1,w2,w5,w4,w0,w3],[w739,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w740,w4,w0,w3],[w741,w1,w2,w5,w4,w0,w3],[w47,w34,w2,w5,w4,w0,w3],[w47,w1,w63,w5,w4,w0,w3],[w83,w47,w1,w5,w4,w0,w3],[w742,w1,w2,w5,w4,w0,w3],[w1,w743,w2,w5,w4,w0,w3],[w396,w1,w2,w5,w4,w0,w3],[w47,w55,w2,w5,w4,w0,w3],[w6,w47,w1,w2,w4,w0,w7],[w396,w1,w2,w4,w0,w3,w7],[w47,w55,w2,w4,w0,w3,w7],[w176,w47,w2,w4,w0,w3,w7],[w275,w1,w2,w5,w4,w0,w3],[w6,w275,w1,w2,w4,w0,w3],[w744,w1,w2,w5,w4,w0,w3],[w745,w1,w2,w5,w4,w0,w3],[w746,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w747],[w53,w199,w1,w2,w4,w0,w3],[w199,w1,w2,w4,w0,w25,w3],[w199,w1,w2,w4,w0,w3,w7],[w1,w2,w4,w0,w301,w3,w7],[w6,w1,w2,w4,w0,w301,w3],[w748,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w749],[w750,w1,w2,w5,w4,w0,w3],[w1,w302,w2,w4,w0,w3,w7],[w6,w1,w302,w2,w4,w0,w3],[w1,w2,w5,w4,w0,w397,w12],[w1,w2,w5,w4,w751,w0,w3],[w1,w2,w752,w5,w4,w0,w3],[w753,w1,w2,w5,w4,w0,w3],[w754,w1,w2,w5,w4,w0,w3],[w67,w49,w2,w5,w4,w0,w3],[w755,w1,w2,w5,w4,w0,w3],[w1,w2,w756,w5,w4,w0,w3],[w1,w757,w2,w5,w4,w0,w3],[w758,w1,w2,w5,w4,w0,w3],[w759,w1,w2,w5,w4,w0,w3],[w1,w760,w2,w5,w4,w0,w3],[w761,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w762,w4,w0,w3],[w1,w763,w2,w5,w4,w0,w3],[w67,w34,w2,w5,w4,w0,w3],[w67,w1,w63,w5,w4,w0,w3],[w83,w67,w1,w5,w4,w0,w3],[w764,w1,w2,w5,w4,w0,w3],[w765,w1,w2,w5,w4,w0,w3],[w1,w398,w2,w5,w4,w0,w3],[w67,w55,w2,w5,w4,w0,w3],[w6,w67,w1,w2,w4,w0,w7],[w1,w398,w2,w4,w0,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_11 : LevelN true s26_T 6 s26_d_6_11 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 63 [1139937882895673088,1609524622964875125,5900242251173388767,6197132178257485296,16954702267368540239,3990477255790801593,6044357465128204064]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_12 : List (List Nat) := [[w67,w55,w2,w4,w0,w3,w7],[w399,w1,w2,w5,w4,w0,w3],[w6,w399,w1,w2,w4,w0,w3],[w1,w766,w2,w5,w4,w0,w3],[w767,w1,w2,w5,w4,w0,w3],[w11,w1,w35,w5,w4,w0,w3],[w11,w1,w37,w5,w4,w0,w3],[w11,w1,w2,w5,w40,w0,w3],[w11,w2,w103,w5,w4,w0,w3],[w11,w2,w5,w4,w0,w3,w70],[w19,w11,w2,w4,w0,w3,w7],[w6,w19,w11,w2,w4,w0,w3],[w19,w11,w2,w5,w0,w3,w9],[w8,w19,w11,w2,w5,w0,w3],[w79,w11,w2,w5,w4,w0,w3],[w276,w1,w257,w5,w4,w0,w3],[w11,w1,w2,w358,w5,w0,w3],[w109,w11,w2,w5,w4,w0,w3],[w400,w401,w1,w5,w4,w0,w3],[w108,w11,w2,w5,w4,w0,w3],[w169,w1,w2,w297,w4,w0,w3],[w11,w1,w345,w5,w4,w0,w3],[w768,w11,w1,w5,w4,w0,w3],[w11,w1,w2,w5,w346,w0,w3],[w115,w11,w2,w5,w4,w0,w3],[w402,w133,w1,w2,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w769],[w30,w133,w1,w2,w4,w0,w3],[w133,w1,w2,w4,w0,w3,w7],[w133,w1,w2,w5,w0,w3,w9],[w8,w133,w1,w2,w5,w0,w3],[w142,w11,w2,w5,w4,w0,w3],[w11,w1,w2,w770,w4,w0,w3],[w771,w11,w1,w2,w4,w0,w3],[w11,w1,w2,w5,w4,w0,w772],[w110,w1,w2,w5,w4,w0,w148],[w15,w11,w2,w5,w4,w0,w148],[w11,w1,w2,w5,w0,w148,w9],[w15,w1,w2,w5,w4,w0,w148],[w1,w2,w5,w0,w148,w9],[w17,w1,w2,w5,w4,w0,w148],[w11,w117,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w4,w82,w3],[w110,w117,w2,w5,w4,w0,w3],[w110,w1,w2,w5,w4,w82,w3],[w110,w1,w2,w5,w4,w0,w12],[w114,w11,w2,w5,w4,w0,w3],[w114,w2,w5,w4,w0,w3],[w11,w2,w141,w5,w4,w0,w3],[w11,w2,w4,w0,w52,w3,w7],[w6,w11,w2,w4,w0,w52,w3],[w11,w2,w5,w0,w52,w3,w9],[w8,w11,w2,w5,w0,w52,w3],[w403,w11,w2,w5,w4,w0,w3],[w773,w11,w2,w5,w4,w0,w3],[w11,w2,w129,w5,w4,w0,w3],[w11,w1,w2,w5,w4,w145,w3],[w11,w2,w128,w5,w4,w0,w3],[w15,w11,w2,w5,w4,w145,w3],[w15,w11,w2,w5,w4,w82,w3],[w15,w11,w2,w5,w4,w0,w12],[w1,w2,w347,w5,w4,w0,w3],[w774,w1,w2,w5,w4,w0,w3],[w775,w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_12 : LevelN true s26_T 6 s26_d_6_12 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 58 [2159325799463763765,16101615642731470686,16076194770336052705,1737814857754833569,6191322211013618679,16275730770372067007,13699381489557183992,18366206900472439263,16275971798718340876,32408800462638334]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_13 : List (List Nat) := [[w776,w1,w2,w5,w4,w0,w3],[w192,w11,w2,w5,w4,w0,w3],[w1,w348,w2,w5,w4,w0,w3],[w404,w1,w2,w5,w4,w0,w3],[w49,w11,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w76,w0,w3],[w1,w777,w2,w5,w4,w0,w3],[w778,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w75,w5,w0,w3],[w1,w2,w779,w5,w4,w0,w3],[w405,w1,w2,w5,w4,w0,w3],[w42,w11,w2,w5,w4,w0,w3],[w1,w780,w2,w5,w4,w0,w3],[w781,w1,w2,w5,w4,w0,w3],[w782,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w60,w0,w3],[w1,w783,w2,w5,w4,w0,w3],[w784,w1,w2,w5,w4,w0,w3],[w785,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w4,w107,w3],[w161,w11,w1,w2,w5,w4,w3],[w786,w1,w2,w5,w4,w0,w3],[w787,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w788,w4,w0,w3],[w789,w1,w2,w5,w4,w0,w3],[w1,w790,w2,w5,w4,w0,w3],[w791,w1,w2,w5,w4,w0,w3],[w159,w11,w2,w5,w4,w0,w3],[w349,w1,w2,w5,w4,w0,w3],[w11,w1,w63,w5,w4,w0,w3],[w83,w11,w1,w5,w4,w0,w3],[w11,w1,w2,w5,w59,w0,w3],[w1,w350,w2,w5,w4,w0,w3],[w406,w1,w2,w5,w4,w0,w3],[w407,w1,w2,w5,w4,w0,w3],[w11,w55,w2,w5,w4,w0,w3],[w6,w11,w1,w2,w4,w0,w7],[w11,w1,w2,w5,w4,w69,w3],[w64,w11,w1,w2,w5,w4,w3],[w406,w1,w2,w4,w0,w3,w7],[w407,w1,w2,w4,w0,w3,w7],[w11,w55,w2,w4,w0,w3,w7],[w176,w11,w2,w4,w0,w3,w7],[w11,w1,w2,w4,w69,w3,w7],[w64,w11,w1,w2,w4,w3,w7],[w408,w1,w2,w5,w4,w0,w3],[w409,w1,w2,w5,w4,w0,w3],[w6,w408,w1,w2,w4,w0,w3],[w6,w409,w1,w2,w4,w0,w3],[w61,w6,w11,w2,w4,w0,w3],[w294,w6,w11,w2,w4,w0,w3],[w11,w1,w2,w4,w65,w0,w3],[w33,w11,w1,w2,w4,w0,w3],[w11,w1,w2,w5,w4,w0,w16],[w11,w1,w2,w5,w0,w9,w12],[w410,w1,w2,w5,w4,w0,w3],[w411,w1,w2,w5,w4,w0,w3],[w8,w410,w1,w2,w5,w0,w3],[w8,w411,w1,w2,w5,w0,w3],[w792,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w793,w4,w0,w3],[w49,w2,w5,w4,w0,w52,w3],[w1,w2,w5,w76,w0,w52,w3],[w1,w2,w5,w794,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_13 : LevelN true s26_T 6 s26_d_6_13 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 78 [12629678709794791172,3476815054599647311,11664041634042171479,11664068643430997494,1919060113058104361,3837771608790987231,17374618736663797591,1005782849535459227,17428680262632207766,529]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_14 : List (List Nat) := [[w53,w1,w2,w141,w4,w0,w3],[w1,w2,w75,w5,w0,w52,w3],[w1,w2,w171,w5,w4,w52,w3],[w1,w2,w795,w5,w4,w0,w3],[w42,w2,w5,w4,w0,w52,w3],[w796,w1,w2,w5,w4,w0,w3],[w1,w2,w797,w5,w4,w0,w3],[w798,w1,w2,w5,w4,w0,w3],[w1,w799,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w800,w3],[w1,w2,w5,w4,w0,w801,w3],[w802,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w803,w4,w0,w3],[w48,w1,w2,w141,w4,w0,w3],[w804,w1,w2,w5,w4,w0,w3],[w1,w2,w805,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w359],[w1,w2,w141,w4,w0,w3,w7],[w1,w2,w141,w5,w0,w3,w9],[w8,w1,w2,w141,w5,w0,w3],[w6,w1,w2,w4,w0,w52,w7],[w1,w2,w5,w4,w0,w412,w3],[w1,w2,w4,w0,w412,w3,w7],[w1,w2,w5,w4,w0,w413,w3],[w6,w1,w2,w4,w0,w413,w3],[w1,w2,w4,w65,w0,w52,w3],[w33,w1,w2,w4,w0,w52,w3],[w1,w2,w5,w4,w0,w52,w16],[w1,w2,w5,w4,w0,w414,w3],[w8,w1,w2,w5,w0,w414,w3],[w1,w37,w35,w5,w4,w0,w3],[w1,w2,w35,w5,w85,w0,w3],[w1,w2,w35,w5,w40,w0,w3],[w1,w35,w5,w225,w4,w0,w3],[w1,w35,w103,w5,w4,w0,w3],[w1,w35,w5,w85,w0,w3],[w1,w35,w5,w40,w4,w0,w3],[w1,w35,w5,w40,w0,w3],[w1,w35,w5,w4,w0,w3,w70],[w19,w1,w35,w4,w0,w3,w7],[w6,w19,w1,w35,w4,w0,w3],[w19,w1,w35,w5,w0,w3,w9],[w8,w19,w1,w35,w5,w0,w3],[w15,w1,w35,w5,w4,w0,w3],[w1,w35,w54,w5,w4,w0,w3],[w48,w1,w35,w5,w4,w0,w3],[w1,w35,w26,w5,w4,w0,w3],[w30,w1,w35,w5,w4,w0,w3],[w1,w35,w5,w4,w0,w3,w7],[w1,w35,w4,w0,w3,w7],[w6,w1,w35,w5,w4,w0,w3],[w6,w1,w35,w4,w0,w3],[w1,w35,w5,w24,w4,w0,w3],[w1,w35,w5,w0,w3,w9],[w8,w1,w35,w5,w4,w0,w3],[w8,w1,w35,w5,w0,w3],[w17,w1,w35,w5,w4,w0,w3],[w1,w37,w2,w5,w85,w0,w3],[w1,w37,w2,w5,w40,w0,w3],[w1,w37,w5,w225,w4,w0,w3],[w1,w37,w103,w5,w4,w0,w3],[w1,w37,w5,w85,w0,w3],[w1,w37,w5,w40,w4,w0,w3],[w1,w37,w5,w40,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_14 : LevelN true s26_T 6 s26_d_6_14 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 85 [17682295762599222768,14954294626739146524,17640422847740329202,8356094556285034332,4570296892523854751,16101487652040929976,17867393391711353841,17428794185188569567,18352431814485749247,17438745967715696515,17888082713722695725,4547637229502913667,4624625344059785447,6980445294339291087,11497740391900220668,12]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_15 : List (List Nat) := [[w1,w37,w5,w4,w0,w3,w70],[w19,w1,w37,w4,w0,w3,w7],[w6,w19,w1,w37,w4,w0,w3],[w19,w1,w37,w5,w0,w3,w9],[w8,w19,w1,w37,w5,w0,w3],[w15,w1,w37,w5,w4,w0,w3],[w1,w37,w54,w5,w4,w0,w3],[w48,w1,w37,w5,w4,w0,w3],[w1,w37,w26,w5,w4,w0,w3],[w30,w1,w37,w5,w4,w0,w3],[w1,w37,w5,w4,w0,w3,w7],[w1,w37,w4,w0,w3,w7],[w6,w1,w37,w5,w4,w0,w3],[w6,w1,w37,w4,w0,w3],[w1,w37,w5,w24,w4,w0,w3],[w1,w37,w5,w0,w3,w9],[w8,w1,w37,w5,w4,w0,w3],[w8,w1,w37,w5,w0,w3],[w17,w1,w37,w5,w4,w0,w3],[w1,w2,w5,w225,w85,w0,w3],[w1,w2,w5,w225,w40,w0,w3],[w1,w2,w103,w5,w85,w0,w3],[w1,w2,w103,w5,w40,w0,w3],[w20,w2,w103,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w806],[w1,w2,w103,w4,w0,w3,w7],[w1,w2,w103,w5,w0,w3,w9],[w8,w1,w2,w103,w5,w0,w3],[w1,w2,w5,w85,w0,w3,w70],[w19,w1,w2,w85,w0,w3,w7],[w6,w19,w1,w2,w85,w0,w3],[w239,w19,w1,w2,w5,w0,w3],[w1,w2,w5,w40,w0,w3,w70],[w19,w1,w2,w40,w0,w3,w7],[w6,w19,w1,w2,w40,w0,w3],[w19,w1,w2,w5,w0,w3,w127],[w200,w19,w1,w2,w5,w0,w3],[w15,w1,w2,w5,w40,w0,w3],[w1,w28,w2,w5,w40,w0,w3],[w1,w2,w5,w71,w40,w0,w3],[w53,w1,w2,w5,w40,w0,w3],[w56,w1,w2,w5,w40,w0,w3],[w1,w14,w2,w5,w40,w0,w3],[w21,w1,w2,w5,w40,w0,w3],[w1,w2,w5,w40,w0,w3,w51],[w46,w1,w2,w5,w40,w0,w3],[w1,w2,w26,w5,w40,w0,w3],[w30,w1,w2,w5,w40,w0,w3],[w1,w2,w5,w40,w0,w3,w7],[w1,w2,w40,w0,w3,w7],[w6,w1,w2,w5,w40,w0,w3],[w6,w1,w2,w40,w0,w3],[w1,w2,w5,w0,w3,w127],[w17,w1,w2,w5,w40,w0,w3],[w19,w1,w2,w4,w0,w70,w7],[w20,w2,w5,w4,w0,w3,w70],[w15,w1,w2,w5,w4,w0,w70],[w1,w2,w5,w4,w0,w70,w7],[w1,w2,w4,w0,w70,w7],[w1,w2,w5,w0,w3,w70,w360],[w200,w1,w2,w5,w0,w3,w70],[w19,w20,w2,w4,w0,w3,w7],[w6,w19,w20,w2,w4,w0,w3],[w19,w20,w2,w5,w0,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_15 : LevelN true s26_T 6 s26_d_6_15 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 149 [4624632478456609231,16104027538671335631,3313526583241984002,10662623798073532368,17960236518126493483,4544464008125607981,15914757881935952313,17992129273085030975,3543764250477019027,8047080688248344375,17428705637596871923,16084310381582888437,8902759734235165714,9236308681622295263,18144879950823546635,17927136452965947219,1359930054818095405,18347539328085974840,16127722289469374765,16115356733326470674,157062018549150320,17375696452031083839,18000726081303421485,7382282556773949356,3311309968039083967,7746035425829117778,17851410415539725023,16082967783437980205,3994942945]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_16 : List (List Nat) := [[w8,w19,w20,w2,w5,w0,w3],[w19,w1,w2,w5,w4,w82,w3],[w1,w807,w2,w5,w4,w0,w3],[w1,w2,w5,w808,w4,w0,w3],[w809,w1,w2,w5,w4,w0,w3],[w19,w49,w2,w5,w4,w0,w3],[w19,w1,w2,w5,w76,w0,w3],[w810,w1,w2,w5,w4,w0,w3],[w19,w1,w2,w75,w5,w0,w3],[w1,w811,w2,w5,w4,w0,w3],[w19,w42,w2,w5,w4,w0,w3],[w812,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w813,w3],[w19,w1,w2,w5,w4,w107,w3],[w814,w1,w2,w5,w4,w0,w3],[w1,w2,w815,w5,w4,w0,w3],[w816,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w415,w3],[w6,w19,w1,w2,w4,w0,w7],[w19,w1,w2,w5,w4,w69,w3],[w817,w1,w2,w4,w0,w3,w7],[w1,w2,w4,w0,w415,w3,w7],[w19,w1,w2,w4,w69,w3,w7],[w19,w64,w1,w2,w4,w3,w7],[w277,w1,w2,w5,w4,w0,w3],[w6,w277,w1,w2,w4,w0,w3],[w6,w818,w1,w2,w4,w0,w3],[w19,w1,w2,w4,w65,w0,w3],[w19,w33,w1,w2,w4,w0,w3],[w19,w1,w2,w5,w4,w0,w16],[w19,w1,w2,w5,w0,w179,w3],[w1,w2,w5,w0,w179,w3],[w180,w1,w2,w5,w4,w0,w3],[w8,w180,w1,w2,w5,w0,w3],[w19,w180,w1,w2,w5,w0,w3],[w180,w1,w2,w5,w0,w3],[w8,w819,w1,w2,w5,w0,w3],[w15,w39,w5,w4,w0,w3],[w1,w39,w54,w5,w4,w0,w3],[w48,w1,w39,w5,w4,w0,w3],[w1,w39,w26,w5,w4,w0,w3],[w1,w39,w5,w4,w0,w25,w3],[w22,w1,w39,w5,w4,w0,w3],[w30,w1,w39,w5,w4,w0,w3],[w1,w39,w5,w4,w0,w3,w7],[w1,w39,w4,w0,w3,w7],[w6,w1,w39,w5,w4,w0,w3],[w6,w1,w39,w4,w0,w3],[w1,w39,w5,w24,w4,w0,w3],[w36,w1,w39,w5,w4,w0,w3],[w1,w39,w5,w0,w3,w9],[w8,w1,w39,w5,w4,w0,w3],[w8,w1,w39,w5,w0,w3],[w1,w39,w5,w4,w0,w3,w12],[w17,w1,w39,w5,w4,w0,w3],[w72,w1,w54,w5,w4,w0,w3],[w48,w72,w1,w5,w4,w0,w3],[w72,w1,w26,w5,w4,w0,w3],[w72,w1,w5,w4,w0,w25,w3],[w22,w72,w1,w5,w4,w0,w3],[w30,w72,w1,w5,w4,w0,w3],[w72,w1,w5,w4,w0,w3,w7],[w72,w1,w4,w0,w3,w7],[w6,w72,w1,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_16 : LevelN true s26_T 6 s26_d_6_16 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 197 [15147646396677353679,2625844259952017189,3314560554981925599,4788096229310727058,17867646889914486223,16136148969322708383,7303571510260579346,1595083307555484127,6278826988739232479,13812856313538552543,12461510682092740786,16086506106299362803,13771431220341502722,6272941809265803999,18168329803134234847,15914690900825292627,9008008285348132147,18271630745624524535,16297948597188612653,16137010926759835167,13763056398262729889,16071833952858595140,14920319514047279666,7059591646003984574,16072663036094166559,17417164546236330161,3665649610067250156,11758328199027830263,17735135591707571743,18100775464189508819,12748916127384289121,17358596635917753853,3312203097910010413,4542719425701081283,12028847272947]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_17 : List (List Nat) := [[w6,w72,w1,w4,w0,w3],[w72,w1,w5,w24,w4,w0,w3],[w36,w72,w1,w5,w4,w0,w3],[w72,w1,w5,w0,w3,w9],[w8,w72,w1,w5,w4,w0,w3],[w8,w72,w1,w5,w0,w3],[w72,w1,w5,w4,w0,w3,w12],[w17,w72,w1,w5,w4,w0,w3],[w1,w45,w2,w77,w4,w0,w3],[w50,w1,w2,w77,w4,w0,w3],[w1,w14,w2,w77,w4,w0,w3],[w1,w2,w77,w4,w0,w31,w3],[w32,w1,w2,w77,w4,w0,w3],[w21,w1,w2,w77,w4,w0,w3],[w1,w2,w77,w4,w0,w3,w51],[w46,w1,w2,w77,w4,w0,w3],[w820,w1,w2,w4,w0,w3],[w1,w2,w77,w24,w4,w0,w3],[w36,w1,w2,w77,w4,w0,w3],[w1,w2,w77,w0,w3,w9],[w8,w1,w2,w77,w4,w0,w3],[w8,w1,w2,w77,w0,w3],[w1,w2,w77,w4,w0,w3,w12],[w17,w1,w2,w77,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w303],[w43,w1,w2,w71,w4,w0,w3],[w53,w43,w1,w2,w4,w0,w3],[w48,w43,w1,w2,w4,w0,w3],[w43,w1,w2,w4,w0,w25,w3],[w30,w43,w1,w2,w4,w0,w3],[w43,w1,w2,w4,w0,w3,w7],[w43,w1,w2,w5,w0,w3,w9],[w8,w43,w1,w2,w5,w0,w3],[w43,w1,w2,w821,w4,w0,w3],[w822,w43,w1,w2,w4,w0,w3],[w823,w43,w1,w2,w4,w0,w3],[w43,w1,w2,w4,w0,w3,w303],[w1,w2,w4,w0,w3,w303],[w101,w1,w2,w4,w0,w3],[w43,w1,w45,w2,w4,w0,w3],[w50,w43,w1,w2,w4,w0,w3],[w43,w1,w14,w2,w4,w0,w3],[w43,w1,w2,w4,w0,w31,w3],[w32,w43,w1,w2,w4,w0,w3],[w21,w43,w1,w2,w4,w0,w3],[w43,w1,w2,w4,w0,w3,w51],[w46,w43,w1,w2,w4,w0,w3],[w43,w1,w2,w24,w4,w0,w3],[w36,w43,w1,w2,w4,w0,w3],[w43,w1,w2,w0,w3,w9],[w8,w43,w1,w2,w4,w0,w3],[w8,w43,w1,w2,w0,w3],[w43,w1,w2,w4,w0,w3,w12],[w17,w43,w1,w2,w4,w0,w3],[w1,w2,w5,w0,w3,w181],[w66,w1,w28,w2,w5,w0,w3],[w66,w1,w2,w5,w71,w0,w3],[w53,w66,w1,w2,w5,w0,w3],[w56,w66,w1,w2,w5,w0,w3],[w66,w1,w14,w2,w5,w0,w3],[w66,w1,w2,w5,w0,w31,w3],[w32,w66,w1,w2,w5,w0,w3],[w21,w66,w1,w2,w5,w0,w3],[w66,w1,w2,w5,w0,w3,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_17 : LevelN true s26_T 6 s26_d_6_17 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 122 [17522929177948631215,17992794292177879775,3743127766715023283,17992139168699120447,3759925302104637235,7203013997429539551,17777596962203107009,17744991102226943812,12746399961343872867,5793391497880593334,16106048737124822512,16119559519152834882,16354614097479924802,13143423447611556575,16072857645897208312,16098906519334944578,16132736293260095826,3435088722151993938,2679075666464190702,16428638057050362591,3311925697533268703,10749512010302436213,347678069471]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_18 : List (List Nat) := [[w46,w66,w1,w2,w5,w0,w3],[w66,w1,w2,w26,w5,w0,w3],[w66,w1,w2,w5,w0,w25,w3],[w22,w66,w1,w2,w5,w0,w3],[w30,w66,w1,w2,w5,w0,w3],[w66,w1,w2,w5,w0,w3,w7],[w66,w1,w2,w0,w3,w7],[w6,w66,w1,w2,w5,w0,w3],[w6,w66,w1,w2,w0,w3],[w66,w1,w2,w5,w0,w3,w12],[w17,w66,w1,w2,w5,w0,w3],[w1,w2,w5,w4,w0,w18,w51],[w46,w1,w2,w5,w4,w0,w18],[w1,w2,w5,w4,w0,w18,w7],[w1,w2,w4,w0,w18,w7],[w6,w1,w2,w5,w4,w0,w18],[w6,w1,w2,w4,w0,w18],[w1,w2,w4,w0,w3,w18,w100],[w101,w1,w2,w4,w0,w3,w18],[w1,w2,w5,w0,w18,w9],[w8,w1,w2,w5,w4,w0,w18],[w8,w1,w2,w5,w0,w18],[w1,w2,w5,w0,w3,w18,w143],[w116,w1,w2,w5,w0,w3,w18],[w1,w2,w5,w4,w0,w18,w12],[w17,w1,w2,w5,w4,w0,w18],[w1,w28,w2,w5,w4,w0,w18],[w1,w2,w5,w71,w4,w0,w18],[w53,w1,w2,w5,w4,w0,w18],[w56,w1,w2,w5,w4,w0,w18],[w1,w45,w2,w5,w4,w0,w18],[w50,w1,w2,w5,w4,w0,w18],[w1,w14,w2,w5,w4,w0,w18],[w1,w2,w5,w4,w0,w31,w18],[w32,w1,w2,w5,w4,w0,w18],[w21,w1,w2,w5,w4,w0,w18],[w1,w824,w2,w5,w4,w0,w18],[w1,w2,w5,w4,w0,w18,w825],[w826,w1,w2,w5,w4,w0,w18],[w827,w1,w2,w5,w4,w0,w18],[w1,w2,w54,w5,w4,w0,w18],[w48,w1,w2,w5,w4,w0,w18],[w1,w2,w26,w5,w4,w0,w18],[w1,w2,w5,w4,w0,w25,w18],[w22,w1,w2,w5,w4,w0,w18],[w30,w1,w2,w5,w4,w0,w18],[w1,w2,w828,w5,w4,w0,w18],[w1,w2,w5,w4,w0,w18,w100],[w1,w2,w4,w0,w18,w100],[w101,w1,w2,w5,w4,w0,w18],[w101,w1,w2,w4,w0,w18],[w829,w1,w2,w5,w4,w0,w18],[w1,w2,w5,w24,w4,w0,w18],[w36,w1,w2,w5,w4,w0,w18],[w1,w2,w5,w830,w4,w0,w18],[w1,w2,w5,w0,w18,w143],[w116,w1,w2,w5,w4,w0,w18],[w116,w1,w2,w5,w0,w18],[w1,w2,w5,w4,w82,w0,w18],[w110,w1,w2,w5,w4,w0,w18],[w20,w2,w128,w5,w4,w0,w3],[w15,w20,w2,w5,w4,w0,w12],[w1,w2,w351,w5,w4,w0,w3],[w831,w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_18 : LevelN true s26_T 6 s26_d_6_18 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 167 [18181839885376114931,16425101792051713325,17946311228494589433,7017416361918724835,3311098863299210736,1984698778716441414,8515733374941670897,13430542874881581791,18186344218823330657,18090872834797590061,1130673279319635501,17846599254473956155,16084093681214129709,4232647937234957666,3311943287072225243,16070823672618868646,16118648542040486002,17614386298504544882,17758501660932396845,8277483271685633837,16120403947518635513,18407019993961008242,7124422129102035888,18433104804536618753,3312592017335994413,9430450726997516120,3097273140494478839,18090867035704296159,17487401865506181040,16130502643641159600,15577375582909756546,15145025622783163151,135172988801524447]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_19 : List (List Nat) := [[w20,w192,w2,w5,w4,w0,w3],[w352,w1,w2,w5,w4,w0,w3],[w20,w49,w2,w5,w4,w0,w3],[w20,w1,w2,w5,w76,w0,w3],[w832,w1,w2,w5,w4,w0,w3],[w20,w1,w2,w75,w5,w0,w3],[w20,w1,w2,w5,w4,w165,w3],[w20,w1,w2,w171,w5,w4,w3],[w1,w2,w833,w5,w4,w0,w3],[w42,w20,w2,w5,w4,w0,w3],[w834,w1,w2,w5,w4,w0,w3],[w79,w20,w2,w5,w4,w0,w3],[w20,w1,w2,w5,w60,w0,w3],[w20,w109,w2,w5,w4,w0,w3],[w1,w835,w2,w5,w4,w0,w3],[w836,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w353,w4,w0,w3],[w837,w1,w2,w5,w4,w0,w3],[w20,w159,w2,w5,w4,w0,w3],[w108,w20,w2,w5,w4,w0,w3],[w20,w34,w2,w5,w4,w0,w3],[w20,w1,w63,w5,w4,w0,w3],[w83,w20,w1,w5,w4,w0,w3],[w20,w1,w2,w5,w59,w0,w3],[w20,w115,w2,w5,w4,w0,w3],[w1,w203,w2,w5,w4,w0,w3],[w20,w55,w2,w5,w4,w0,w3],[w6,w20,w1,w2,w4,w0,w7],[w1,w203,w2,w4,w0,w3,w7],[w1,w203,w2,w4,w0,w3],[w20,w55,w2,w4,w0,w3,w7],[w156,w1,w2,w5,w4,w0,w3],[w6,w156,w1,w2,w4,w0,w3],[w156,w1,w2,w4,w0,w3],[w61,w6,w20,w2,w4,w0,w3],[w142,w20,w2,w5,w4,w0,w3],[w20,w1,w2,w4,w65,w0,w3],[w33,w20,w1,w2,w4,w0,w3],[w20,w1,w2,w5,w4,w0,w16],[w1,w157,w2,w5,w0,w3],[w20,w1,w2,w5,w0,w9,w12],[w304,w1,w2,w5,w4,w0,w3],[w8,w304,w1,w2,w5,w0,w3],[w304,w1,w2,w5,w0,w3],[w20,w117,w2,w5,w4,w0,w3],[w172,w2,w5,w4,w0,w3,w41],[w838,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w839,w4,w0,w3],[w49,w2,w5,w4,w0,w3,w41],[w1,w2,w5,w76,w0,w3,w41],[w1,w2,w5,w840,w4,w0,w3],[w53,w1,w2,w129,w4,w0,w3],[w1,w2,w75,w5,w0,w3,w41],[w1,w2,w5,w4,w0,w97,w41],[w1,w2,w841,w5,w4,w0,w3],[w42,w2,w5,w4,w0,w3,w41],[w842,w1,w2,w5,w4,w0,w3],[w1,w2,w843,w5,w4,w0,w3],[w79,w2,w5,w4,w0,w3,w41],[w844,w1,w2,w5,w4,w0,w3],[w1,w14,w2,w5,w4,w144,w3],[w183,w1,w14,w2,w5,w4,w3],[w134,w2,w5,w4,w0,w3,w41],[w1,w2,w5,w60,w0,w3,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_19 : LevelN true s26_T 6 s26_d_6_19 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 253 [1323296457527132692,3312770118705431263,4818590222695612167,17613322153803394552,10583453576145689373,11813631076502396720,8079880902827630436,13611054496642703983,4818613031140797939,2368687189182123519,17519548264171711984,12817051370277263149,3311889492200589062,14049334038577209091,5472189962562261727,18181839995558616850,17385952276689932056,17478423072131232813,3310659395367657237,2157892686696393924,1814375949151690635,16075086490280861599,1942246655760753298,16767344375848578545,2261812926686679536,16070582851461960189,3312874573590958690,5844310218796883753,1950438167491678943,17623394221428195099,17884602498411356973,3311996062783042349,10605403697849995144,6267184251804861151,17672933165518959327,16107456101342713133,17983682432153270961,17571727412547266861,15649443830543141165,3310782204622011967,14688822218697400164,17689155135026886005,17113924512417040397,10583179979680319728,4621332374577173758,17214338383]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_20 : List (List Nat) := [[w1,w2,w5,w4,w0,w845,w3],[w135,w2,w5,w4,w0,w3,w41],[w1,w2,w5,w4,w0,w846,w3],[w32,w1,w2,w5,w4,w144,w3],[w1,w2,w847,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w41,w126],[w848,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w849,w4,w0,w3],[w48,w1,w2,w129,w4,w0,w3],[w850,w1,w2,w5,w4,w0,w3],[w1,w2,w26,w5,w4,w144,w3],[w183,w1,w2,w26,w5,w4,w3],[w34,w2,w5,w4,w0,w3,w41],[w1,w63,w5,w4,w0,w3,w41],[w83,w1,w5,w4,w0,w3,w41],[w1,w2,w129,w4,w0,w25,w3],[w1,w2,w5,w59,w0,w3,w41],[w1,w2,w5,w4,w0,w851,w3],[w132,w2,w5,w4,w0,w3,w41],[w1,w2,w5,w4,w0,w95,w41],[w1,w2,w5,w4,w0,w852,w3],[w22,w1,w2,w5,w4,w144,w3],[w1,w2,w5,w853,w4,w0,w3],[w854,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w65,w0,w3,w41],[w33,w1,w2,w4,w0,w3,w41],[w1,w2,w5,w4,w0,w41,w16],[w855,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w24,w4,w144,w3],[w183,w1,w2,w5,w24,w4,w3],[w112,w2,w5,w4,w0,w3,w41],[w1,w2,w5,w4,w0,w856,w3],[w36,w1,w2,w5,w4,w144,w3],[w416,w1,w417,w5,w4,w0,w3],[w15,w1,w857,w2,w4,w0,w3],[w15,w858,w1,w2,w4,w0,w3],[w15,w1,w859,w2,w5,w0,w3],[w418,w1,w291,w5,w4,w0,w3],[w61,w1,w2,w419,w4,w0,w3],[w15,w1,w2,w361,w5,w0,w3],[w420,w1,w2,w128,w4,w0,w3],[w860,w1,w2,w5,w4,w0,w3],[w110,w1,w2,w5,w4,w145,w3],[w15,w1,w2,w5,w4,w145,w12],[w1,w2,w5,w24,w4,w145,w3],[w15,w1,w861,w5,w4,w0,w3],[w15,w1,w862,w5,w4,w0,w3],[w15,w1,w2,w5,w362,w0,w3],[w305,w1,w2,w5,w4,w82,w3],[w15,w1,w2,w4,w0,w201,w3],[w15,w182,w1,w2,w4,w0,w3],[w15,w202,w1,w2,w5,w0,w3],[w15,w1,w2,w5,w4,w82,w12],[w1,w2,w4,w82,w0,w201,w3],[w182,w1,w2,w4,w82,w0,w3],[w182,w1,w2,w4,w0,w3],[w1,w2,w5,w82,w0,w278,w3],[w202,w1,w2,w5,w82,w0,w3],[w1,w2,w5,w24,w4,w82,w3],[w36,w1,w2,w5,w4,w82,w3],[w1,w2,w5,w4,w82,w0,w12],[w1,w863,w2,w5,w4,w0,w3],[w864,w1,w2,w5,w4,w0,w3],[w15,w172,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_20 : LevelN true s26_T 6 s26_d_6_20 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 72 [17955271307794776901,1886428844960817887,4301961148438016097,17830492954770580191,3412090196414380589,16098730351012057849,16098730333149460386,16116744762260584610,3313421031840807586,11736339044807276234,18239527872712158718,3097085926147340845,16730308166243986935,374547921783]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_21 : List (List Nat) := [[w865,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w866,w4,w0,w3],[w867,w1,w2,w5,w4,w0,w3],[w421,w1,w2,w5,w4,w0,w3],[w15,w49,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w76,w0,w3],[w868,w1,w2,w5,w4,w0,w3],[w869,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w75,w5,w0,w3],[w1,w342,w2,w5,w4,w0,w3],[w422,w1,w2,w5,w4,w0,w3],[w15,w42,w2,w5,w4,w0,w3],[w870,w1,w2,w5,w4,w0,w3],[w871,w1,w2,w5,w4,w0,w3],[w1,w872,w2,w5,w4,w0,w3],[w873,w1,w2,w5,w4,w0,w3],[w15,w79,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w146],[w874,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w875,w3],[w15,w134,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w60,w0,w3],[w876,w1,w2,w5,w4,w0,w3],[w877,w1,w2,w5,w4,w0,w3],[w15,w135,w2,w5,w4,w0,w3],[w878,w1,w2,w5,w4,w0,w3],[w879,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w130],[w1,w2,w880,w5,w4,w0,w3],[w881,w1,w2,w5,w4,w0,w3],[w882,w1,w2,w5,w4,w0,w3],[w883,w1,w2,w5,w4,w0,w3],[w1,w2,w884,w5,w4,w0,w3],[w885,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w88],[w423,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w886,w3],[w15,w34,w2,w5,w4,w0,w3],[w15,w1,w63,w5,w4,w0,w3],[w15,w83,w1,w5,w4,w0,w3],[w15,w1,w2,w5,w59,w0,w3],[w887,w1,w2,w5,w4,w0,w3],[w888,w1,w2,w5,w4,w0,w3],[w15,w132,w2,w5,w4,w0,w3],[w889,w1,w2,w5,w4,w0,w3],[w890,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w147],[w1,w2,w5,w891,w4,w0,w3],[w424,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w4,w65,w0,w3],[w15,w33,w1,w2,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w16],[w892,w1,w2,w5,w4,w0,w3],[w893,w1,w2,w5,w4,w0,w3],[w15,w112,w2,w5,w4,w0,w3],[w15,w189,w2,w5,w4,w0,w12],[w15,w306,w2,w5,w4,w0,w12],[w1,w2,w894,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w363],[w172,w1,w2,w4,w0,w3,w7],[w6,w172,w1,w2,w4,w0,w3],[w172,w1,w2,w5,w0,w3,w9],[w8,w172,w1,w2,w5,w0,w3],[w895,w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_21 : LevelN true s26_T 6 s26_d_6_21 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 63 [2157385789206295872,17655560962456163911,1154917136824735378,8313937510832610805,694362740138067205,17559254546653737750,58]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_22 : List (List Nat) := [[w1,w2,w4,w0,w104,w3,w7],[w6,w1,w2,w4,w0,w104,w3],[w1,w2,w5,w0,w104,w3,w9],[w8,w1,w2,w5,w0,w104,w3],[w896,w1,w2,w5,w4,w0,w3],[w897,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w280],[w898,w1,w2,w5,w4,w0,w3],[w226,w1,w2,w4,w0,w3,w7],[w6,w226,w1,w2,w4,w0,w3],[w226,w1,w2,w5,w0,w3,w9],[w8,w226,w1,w2,w5,w0,w3],[w899,w1,w2,w5,w4,w0,w3],[w21,w1,w5,w4,w0,w3,w86],[w6,w1,w2,w4,w0,w86],[w1,w2,w5,w0,w86,w9],[w1,w2,w5,w4,w900,w0,w3],[w109,w1,w28,w5,w4,w0,w3],[w21,w1,w28,w4,w0,w3,w7],[w6,w21,w1,w28,w4,w0,w3],[w21,w1,w28,w5,w0,w3,w9],[w8,w21,w1,w28,w5,w0,w3],[w55,w1,w28,w2,w4,w0,w3],[w73,w1,w28,w2,w4,w0,w3],[w1,w2,w5,w4,w901,w0,w3],[w1,w28,w2,w5,w4,w0,w16],[w1,w902,w2,w5,w4,w0,w3],[w1,w28,w2,w5,w0,w9,w12],[w1,w425,w2,w5,w4,w0,w3],[w8,w1,w425,w2,w5,w0,w3],[w364,w1,w2,w5,w4,w0,w3],[w1,w903,w2,w5,w4,w0,w3],[w904,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w905],[w6,w192,w1,w2,w4,w0,w3],[w192,w1,w2,w5,w0,w3,w9],[w8,w192,w1,w2,w5,w0,w3],[w6,w1,w2,w252,w4,w0,w3],[w6,w253,w1,w2,w4,w0,w3],[w906,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w281],[w907,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w252,w0,w3,w9],[w8,w1,w2,w5,w252,w0,w3],[w908,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w909],[w253,w1,w2,w5,w0,w3,w9],[w8,w253,w1,w2,w5,w0,w3],[w910,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w911,w0,w3],[w33,w1,w2,w71,w4,w0,w3],[w912,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w71,w4,w0,w16],[w1,w2,w5,w913,w4,w0,w3],[w1,w2,w5,w71,w0,w9,w12],[w1,w2,w5,w426,w4,w0,w3],[w8,w1,w2,w5,w426,w0,w3],[w1,w2,w5,w914,w4,w0,w3],[w1,w2,w5,w915,w4,w0,w3],[w6,w102,w2,w4,w0,w3],[w102,w2,w5,w24,w4,w0,w3],[w36,w102,w2,w5,w4,w0,w3],[w102,w2,w5,w0,w3,w9],[w8,w102,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_22 : LevelN true s26_T 6 s26_d_6_22 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 105 [3311795659474041745,12630122721605269275,6146056645413383668,11469354774402299503,2159038276569592505,7723093822645854139,15914689684590092187,16209918547771560159,1689377125132269167,10439158887039679283,17295854135328443891,17992689250162871085,1953255688647318317,16117026206581747473,13226961518156250034,17838607476742649590,519549442936]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_23 : List (List Nat) := [[w8,w102,w2,w5,w0,w3],[w102,w2,w5,w4,w0,w3,w12],[w17,w102,w2,w5,w4,w0,w3],[w427,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w428],[w6,w49,w1,w2,w4,w0,w3],[w49,w1,w2,w5,w0,w3,w9],[w8,w49,w1,w2,w5,w0,w3],[w916,w49,w2,w5,w4,w0,w3],[w917,w49,w2,w5,w4,w0,w3],[w404,w49,w2,w5,w4,w0,w3],[w49,w2,w5,w4,w0,w918,w3],[w919,w49,w2,w5,w4,w0,w3],[w427,w49,w2,w5,w4,w0,w3],[w49,w2,w5,w4,w0,w3,w428],[w421,w49,w2,w5,w4,w0,w3],[w6,w49,w2,w4,w0,w3],[w49,w2,w5,w24,w4,w0,w3],[w36,w49,w2,w5,w4,w0,w3],[w49,w2,w5,w0,w3,w9],[w8,w49,w2,w5,w4,w0,w3],[w8,w49,w2,w5,w0,w3],[w49,w2,w5,w4,w0,w3,w12],[w17,w49,w2,w5,w4,w0,w3],[w6,w1,w2,w76,w0,w3],[w1,w2,w5,w0,w3,w152],[w1,w2,w5,w76,w0,w3,w12],[w17,w1,w2,w5,w76,w0,w3],[w920,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w4,w0,w218,w3],[w1,w2,w5,w0,w218,w3,w9],[w8,w1,w2,w5,w0,w218,w3],[w921,w1,w2,w5,w4,w0,w3],[w922,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w254,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w366],[w923,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w254,w0,w3,w9],[w8,w1,w2,w5,w254,w0,w3],[w924,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w0,w3,w177,w925],[w926,w1,w2,w5,w0,w3,w177],[w1,w2,w5,w4,w0,w177,w12],[w1,w2,w5,w4,w927,w0,w3],[w53,w73,w1,w2,w4,w0,w3],[w1,w2,w5,w4,w928,w0,w3],[w33,w53,w1,w2,w4,w0,w3],[w53,w1,w2,w5,w4,w0,w16],[w929,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w273,w0,w3],[w53,w1,w2,w5,w0,w9,w12],[w307,w1,w2,w5,w4,w0,w3],[w8,w307,w1,w2,w5,w0,w3],[w307,w1,w2,w5,w0,w3],[w1,w2,w5,w930,w4,w0,w3],[w931,w1,w2,w5,w4,w0,w3],[w932,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w933],[w227,w1,w2,w4,w0,w3,w7],[w6,w227,w1,w2,w4,w0,w3],[w227,w1,w2,w5,w0,w3,w9],[w8,w227,w1,w2,w5,w0,w3],[w1,w14,w75,w5,w0,w3],[w1,w2,w5,w0,w3,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_23 : LevelN true s26_T 6 s26_d_6_23 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 167 [16102325470967216015,15158468592569167026,16074013284708138789,877638646117955394,14041961125779673407,286460959973673201,284077779202424683,4277182755616698431,18343688206818557755,13596894647339273261,17613414711321225654,14042078699980811309,16084398108652204856,6237731060522625474,13419453325914106679,17813076689645958443,12889089660476697389,13167876458778691835,17524754556212852409,14042165561399421997,16085581841367432115,18083566784319850640,17663078353500685023,16085917785500150829,10439128488571293122,18032311692035073017,15194930935452609837,820]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_24 : List (List Nat) := [[w1,w2,w75,w0,w3,w7],[w6,w1,w2,w75,w0,w3],[w1,w2,w75,w5,w0,w3,w12],[w17,w1,w2,w75,w5,w0,w3],[w934,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w0,w165,w3,w7],[w6,w1,w2,w4,w0,w165,w3],[w1,w2,w5,w0,w165,w3,w9],[w8,w1,w2,w5,w0,w165,w3],[w935,w1,w2,w5,w4,w0,w3],[w936,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w367],[w937,w1,w2,w5,w4,w0,w3],[w1,w2,w171,w4,w0,w3,w7],[w6,w1,w2,w171,w4,w0,w3],[w1,w2,w171,w5,w0,w3,w9],[w8,w1,w2,w171,w5,w0,w3],[w938,w1,w2,w5,w4,w0,w3],[w1,w14,w5,w4,w0,w3,w97],[w6,w1,w2,w4,w0,w97],[w1,w2,w5,w0,w3,w97,w368],[w369,w1,w2,w5,w0,w3,w97],[w1,w2,w5,w4,w0,w97,w12],[w1,w2,w5,w4,w939,w0,w3],[w79,w56,w1,w5,w4,w0,w3],[w56,w1,w14,w4,w0,w3,w7],[w6,w56,w1,w14,w4,w0,w3],[w56,w1,w14,w5,w0,w3,w9],[w8,w56,w1,w14,w5,w0,w3],[w1,w2,w5,w4,w940,w0,w3],[w56,w1,w2,w5,w4,w0,w16],[w941,w1,w2,w5,w4,w0,w3],[w1,w2,w232,w5,w0,w3],[w56,w1,w2,w5,w0,w9,w12],[w308,w1,w2,w5,w4,w0,w3],[w8,w308,w1,w2,w5,w0,w3],[w308,w1,w2,w5,w0,w3],[w1,w2,w942,w5,w4,w0,w3],[w943,w1,w2,w5,w4,w0,w3],[w21,w91,w5,w4,w0,w3],[w2,w91,w26,w5,w4,w0,w3],[w2,w91,w5,w4,w0,w25,w3],[w22,w2,w91,w5,w4,w0,w3],[w30,w2,w91,w5,w4,w0,w3],[w2,w91,w5,w4,w0,w3,w7],[w2,w91,w4,w0,w3,w7],[w6,w2,w91,w5,w4,w0,w3],[w6,w2,w91,w4,w0,w3],[w2,w91,w5,w4,w0,w3,w12],[w17,w2,w91,w5,w4,w0,w3],[w1,w2,w429,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w430],[w42,w1,w2,w4,w0,w3,w7],[w6,w42,w1,w2,w4,w0,w3],[w944,w42,w2,w5,w4,w0,w3],[w42,w2,w5,w945,w4,w0,w3],[w946,w42,w2,w5,w4,w0,w3],[w42,w2,w947,w5,w4,w0,w3],[w405,w42,w2,w5,w4,w0,w3],[w42,w2,w5,w4,w0,w948,w3],[w949,w42,w2,w5,w4,w0,w3],[w42,w2,w429,w5,w4,w0,w3],[w42,w2,w5,w4,w0,w3,w430],[w422,w42,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_24 : LevelN true s26_T 6 s26_d_6_24 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 187 [11815734496999685007,18143025076597019359,17652697271709450975,8233633204835462445,16093000699869323075,7286662766246973824,18426146784878720342,8898318985466969389,6105641751290299164,17018536480802403383,18001696320569459423,10516975570845921617,4367697782578822204,11815988430330543923,13334586163710844859,16209068654593806559,17667565460579868446,1004956915867834637,16793356568934670313,3311474712305941714,1008684131437558205,17415900998768179705,12453261295865252698,17483150633259104795,3230151024746424589,17454758497620030992,2481267624768160550,3311196988853248735,9243561774]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_25 : List (List Nat) := [[w42,w2,w26,w5,w4,w0,w3],[w42,w2,w5,w4,w0,w25,w3],[w22,w42,w2,w5,w4,w0,w3],[w30,w42,w2,w5,w4,w0,w3],[w42,w2,w5,w4,w0,w3,w7],[w42,w2,w4,w0,w3,w7],[w6,w42,w2,w5,w4,w0,w3],[w6,w42,w2,w4,w0,w3],[w42,w2,w5,w4,w0,w3,w12],[w17,w42,w2,w5,w4,w0,w3],[w950,w1,w2,w5,w4,w0,w3],[w1,w2,w951,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w952],[w215,w21,w1,w5,w4,w0,w3],[w215,w1,w2,w4,w0,w25,w3],[w215,w1,w2,w4,w0,w3,w7],[w953,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w0,w245,w3,w7],[w6,w1,w2,w4,w0,w245,w3],[w954,w1,w2,w5,w4,w0,w3],[w955,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w956],[w957,w1,w2,w5,w4,w0,w3],[w309,w1,w2,w4,w0,w3,w7],[w6,w309,w1,w2,w4,w0,w3],[w958,w1,w2,w5,w4,w0,w3],[w21,w1,w5,w4,w0,w3,w111],[w1,w2,w5,w4,w0,w111,w7],[w1,w2,w4,w0,w111,w7],[w1,w2,w5,w4,w0,w111,w12],[w1,w2,w5,w4,w959,w0,w3],[w109,w1,w45,w5,w4,w0,w3],[w21,w1,w45,w4,w0,w3,w7],[w6,w21,w1,w45,w4,w0,w3],[w1,w2,w5,w960,w4,w0,w3],[w34,w45,w2,w5,w4,w0,w3],[w92,w45,w2,w5,w4,w0,w3],[w961,w1,w2,w5,w4,w0,w3],[w1,w962,w2,w5,w4,w0,w3],[w1,w2,w963,w5,w4,w0,w3],[w431,w1,w2,w5,w4,w0,w3],[w6,w1,w45,w2,w4,w0,w7],[w431,w1,w2,w4,w0,w3,w7],[w184,w1,w45,w4,w0,w3,w7],[w1,w282,w2,w5,w4,w0,w3],[w6,w1,w282,w2,w4,w0,w3],[w6,w1,w45,w255,w4,w0,w3],[w964,w1,w2,w5,w4,w0,w3],[w1,w965,w2,w5,w4,w0,w3],[w966,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w967],[w310,w1,w2,w4,w0,w3,w7],[w6,w310,w1,w2,w4,w0,w3],[w968,w1,w2,w5,w4,w0,w3],[w969,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w970],[w1,w160,w14,w5,w4,w0,w3],[w1,w160,w2,w4,w0,w25,w3],[w1,w160,w2,w4,w0,w3,w7],[w971,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w0,w242,w3,w7],[w6,w1,w2,w4,w0,w242,w3],[w972,w1,w2,w5,w4,w0,w3],[w973,w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_25 : LevelN true s26_T 6 s26_d_6_25 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 123 [8008775485820367804,17633249364098071602,16347833113891532333,15280144761973158117,10932086929212187247,17858867783118633483,2551738949109251629,16479410868697816907,16347868174726606320,11065590127616122776,16104275174514382411,3313755283174325202,3310337238505807774,12640446227713310782,7939274080679505397,13703886192986612447,16093127070291812612,8217797412063670416]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_26 : List (List Nat) := [[w1,w2,w5,w4,w0,w3,w974],[w975,w1,w2,w5,w4,w0,w3],[w1,w2,w311,w4,w0,w3,w7],[w6,w1,w2,w311,w4,w0,w3],[w976,w1,w2,w5,w4,w0,w3],[w1,w14,w5,w4,w0,w3,w243],[w1,w2,w5,w4,w0,w243,w12],[w1,w2,w5,w4,w977,w0,w3],[w79,w50,w1,w5,w4,w0,w3],[w50,w1,w14,w4,w0,w3,w7],[w6,w50,w1,w14,w4,w0,w3],[w1,w2,w5,w978,w4,w0,w3],[w1,w2,w979,w5,w4,w0,w3],[w50,w34,w2,w5,w4,w0,w3],[w50,w92,w2,w5,w4,w0,w3],[w980,w1,w2,w5,w4,w0,w3],[w981,w1,w2,w5,w4,w0,w3],[w1,w2,w432,w5,w4,w0,w3],[w6,w50,w1,w2,w4,w0,w7],[w1,w2,w432,w4,w0,w3,w7],[w50,w1,w137,w4,w0,w3,w7],[w433,w1,w2,w5,w4,w0,w3],[w6,w433,w1,w2,w4,w0,w3],[w6,w50,w1,w193,w4,w0,w3],[w1,w2,w982,w5,w4,w0,w3],[w983,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w371],[w79,w1,w5,w4,w0,w31,w3],[w79,w1,w5,w4,w0,w3,w51],[w79,w1,w2,w4,w0,w3,w7],[w6,w79,w1,w2,w4,w0,w3],[w79,w1,w2,w5,w0,w3,w9],[w8,w79,w1,w2,w5,w0,w3],[w984,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w985],[w30,w190,w1,w2,w4,w0,w3],[w190,w1,w2,w4,w0,w3,w7],[w190,w1,w2,w5,w0,w3,w9],[w8,w190,w1,w2,w5,w0,w3],[w986,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w5,w4,w0,w146],[w6,w1,w2,w4,w0,w146],[w1,w2,w5,w0,w146,w9],[w17,w1,w2,w5,w4,w0,w146],[w205,w1,w5,w4,w0,w3],[w1,w14,w166,w5,w4,w0,w3],[w1,w14,w4,w0,w31,w3,w7],[w6,w1,w14,w4,w0,w31,w3],[w1,w14,w5,w60,w0,w3],[w1,w14,w5,w0,w31,w3,w9],[w8,w1,w14,w5,w0,w31,w3],[w211,w1,w14,w5,w4,w0,w3],[w1,w14,w244,w5,w4,w0,w3],[w1,w2,w5,w987,w4,w0,w3],[w1,w2,w988,w5,w4,w0,w3],[w34,w14,w2,w5,w4,w0,w3],[w92,w14,w2,w5,w4,w0,w3],[w989,w1,w2,w5,w4,w0,w3],[w1,w14,w2,w5,w59,w0,w3],[w1,w2,w990,w5,w4,w0,w3],[w283,w1,w2,w5,w4,w0,w3],[w6,w1,w14,w2,w4,w0,w7],[w283,w1,w2,w4,w0,w3,w7],[w184,w1,w14,w4,w0,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_26 : LevelN true s26_T 6 s26_d_6_26 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 82 [1465111411510452447,17397986950899627126,859675099271650861,1093798630873096927,13380957546168497167,1365398962054440293,17555276904629402033,17500776143638444557,4552566321331514868,17938645796936741599,9164249376558613005,3311587869532418783,17794530620889816927,17500737406927782481,14237275467259]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_27 : List (List Nat) := [[w1,w434,w2,w5,w4,w0,w3],[w1,w14,w2,w5,w4,w68,w3],[w1,w14,w2,w5,w4,w84,w3],[w6,w1,w434,w2,w4,w0,w3],[w289,w6,w1,w14,w4,w0,w3],[w6,w1,w14,w2,w4,w68,w3],[w6,w1,w14,w2,w4,w84,w3],[w1,w14,w2,w4,w65,w0,w3],[w33,w1,w14,w2,w4,w0,w3],[w1,w14,w2,w5,w4,w0,w16],[w1,w14,w2,w5,w0,w9,w12],[w1,w435,w2,w5,w4,w0,w3],[w8,w1,w435,w2,w5,w0,w3],[w1,w2,w5,w4,w0,w3,w991],[w134,w1,w2,w4,w0,w3,w7],[w6,w134,w1,w2,w4,w0,w3],[w134,w1,w2,w5,w0,w3,w9],[w8,w134,w1,w2,w5,w0,w3],[w992,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w993,w4,w0,w3],[w994,w1,w2,w5,w4,w0,w3],[w1,w2,w26,w5,w60,w0,w3],[w1,w2,w995,w5,w4,w0,w3],[w30,w1,w2,w5,w60,w0,w3],[w996,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w372],[w1,w2,w166,w4,w0,w3,w7],[w1,w2,w166,w5,w0,w3,w9],[w8,w1,w2,w166,w5,w0,w3],[w6,w1,w2,w4,w0,w31,w7],[w1,w2,w5,w60,w0,w3,w7],[w1,w2,w5,w4,w69,w31,w3],[w1,w2,w5,w4,w0,w436,w3],[w1,w2,w60,w0,w3,w7],[w1,w2,w4,w69,w31,w3,w7],[w64,w1,w2,w4,w31,w3,w7],[w1,w2,w4,w0,w436,w3,w7],[w1,w2,w5,w4,w0,w437,w3],[w6,w1,w2,w5,w60,w0,w3],[w6,w1,w2,w4,w0,w437,w3],[w6,w1,w2,w60,w0,w3],[w1,w2,w4,w65,w0,w31,w3],[w33,w1,w2,w4,w0,w31,w3],[w1,w2,w5,w4,w0,w31,w16],[w1,w2,w5,w0,w3,w80],[w17,w1,w2,w5,w60,w0,w3],[w1,w2,w5,w0,w263,w3],[w1,w2,w5,w4,w0,w312,w3],[w8,w1,w2,w5,w0,w312,w3],[w1,w2,w5,w0,w312,w3],[w997,w1,w2,w5,w4,w0,w3],[w998,w211,w1,w2,w5,w0,w3],[w999,w211,w1,w2,w5,w0,w3],[w1,w2,w5,w4,w0,w3,w1000],[w135,w1,w2,w4,w0,w3,w7],[w6,w135,w1,w2,w4,w0,w3],[w135,w1,w2,w5,w0,w3,w9],[w8,w135,w1,w2,w5,w0,w3],[w1001,w1,w2,w5,w4,w0,w3],[w21,w1,w188,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w1002],[w1,w2,w188,w4,w0,w3,w7],[w1,w2,w188,w5,w0,w3,w9],[w8,w1,w2,w188,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_27 : LevelN true s26_T 6 s26_d_6_27 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 121 [3314071941767971922,17796852634759651311,5905269414682373933,6582589153972540028,17725937235668194935,4463352963807854442,16135013133025409056,11038390827677038578,16098955040532988895,7707540591963214851,10736503389953963257,17566114129398443066,17565731653156642605,17964630481338044477,9240813606446881940,4372764288185032499,2448075373615914812,1006364566651207903,14068246292927143786,1377]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_28 : List (List Nat) := [[w1003,w1,w2,w5,w4,w0,w3],[w21,w1,w5,w4,w0,w3,w292],[w32,w109,w1,w5,w4,w0,w3],[w32,w21,w1,w4,w0,w3,w7],[w6,w32,w21,w1,w4,w0,w3],[w32,w21,w1,w5,w0,w3,w9],[w8,w32,w21,w1,w5,w0,w3],[w1,w2,w1004,w5,w4,w0,w3],[w1005,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w438,w3],[w6,w32,w1,w2,w4,w0,w7],[w1,w2,w4,w0,w438,w3,w7],[w439,w1,w2,w5,w4,w0,w3],[w32,w1,w2,w5,w4,w84,w3],[w6,w439,w1,w2,w4,w0,w3],[w6,w32,w1,w2,w4,w68,w3],[w6,w32,w1,w2,w4,w84,w3],[w32,w1,w2,w4,w65,w0,w3],[w32,w33,w1,w2,w4,w0,w3],[w32,w1,w2,w5,w4,w0,w16],[w440,w1,w2,w5,w4,w0,w3],[w8,w440,w1,w2,w5,w0,w3],[w1,w2,w5,w4,w0,w3,w1006],[w46,w109,w1,w5,w4,w0,w3],[w109,w1,w2,w4,w0,w3,w7],[w6,w109,w1,w2,w4,w0,w3],[w109,w1,w2,w5,w0,w3,w9],[w8,w109,w1,w2,w5,w0,w3],[w1007,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w1008],[w30,w1,w191,w2,w4,w0,w3],[w1,w191,w2,w4,w0,w3,w7],[w1,w191,w2,w5,w0,w3,w9],[w8,w1,w191,w2,w5,w0,w3],[w1009,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w130,w7],[w1,w2,w4,w0,w130,w7],[w1,w2,w5,w0,w130,w9],[w17,w1,w2,w5,w4,w0,w130],[w21,w1,w293,w5,w4,w0,w3],[w1,w2,w5,w1010,w4,w0,w3],[w1011,w1,w2,w5,w4,w0,w3],[w21,w34,w2,w5,w4,w0,w3],[w21,w92,w2,w5,w4,w0,w3],[w21,w1,w2,w5,w59,w0,w3],[w1,w2,w441,w5,w4,w0,w3],[w6,w21,w1,w2,w4,w0,w7],[w21,w1,w2,w5,w4,w69,w3],[w64,w21,w1,w2,w5,w4,w3],[w1,w2,w441,w4,w0,w3,w7],[w21,w1,w137,w4,w0,w3,w7],[w21,w1,w2,w4,w69,w3,w7],[w64,w21,w1,w2,w4,w3,w7],[w284,w1,w2,w5,w4,w0,w3],[w6,w284,w1,w2,w4,w0,w3],[w246,w6,w21,w1,w4,w0,w3],[w21,w1,w2,w4,w65,w0,w3],[w33,w21,w1,w2,w4,w0,w3],[w21,w1,w2,w5,w4,w0,w16],[w21,w1,w2,w5,w0,w9,w12],[w442,w1,w2,w5,w4,w0,w3],[w8,w442,w1,w2,w5,w0,w3],[w1012,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w51,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_28 : LevelN true s26_T 6 s26_d_6_28 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 82 [3311257194413821751,3915157694259060559,6204901439301547451,18015489137242403942,6141812639106052157,5978303217353728223,279052919028708628,279135482154311449,13852505122425492493,14298660191153816543,17674593544271376186,159035323045612045]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_29 : List (List Nat) := [[w1013,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w1014,w4,w0,w3],[w1015,w1,w2,w5,w4,w0,w3],[w34,w2,w5,w4,w0,w3,w51],[w92,w2,w5,w4,w0,w3,w51],[w1,w2,w5,w59,w0,w3,w51],[w1,w2,w5,w4,w107,w25,w3],[w1,w2,w5,w4,w0,w1016,w3],[w1,w2,w5,w4,w0,w1017,w3],[w1,w2,w5,w4,w0,w147,w51],[w1,w2,w5,w1018,w4,w0,w3],[w30,w1,w2,w5,w4,w107,w3],[w161,w30,w1,w2,w5,w4,w3],[w1019,w1,w2,w5,w4,w0,w3],[w1020,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w65,w0,w3,w51],[w33,w1,w2,w4,w0,w3,w51],[w1,w2,w5,w4,w0,w51,w16],[w1021,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w24,w4,w107,w3],[w161,w1,w2,w5,w24,w4,w3],[w1,w2,w5,w4,w0,w1022,w3],[w36,w1,w2,w5,w4,w107,w3],[w1023,w1,w2,w5,w4,w0,w3],[w1024,w1,w2,w5,w4,w0,w3],[w1025,w1,w2,w5,w4,w0,w3],[w1026,w1,w2,w5,w4,w0,w3],[w1027,w1,w2,w5,w4,w0,w3],[w1028,w1,w2,w5,w4,w0,w3],[w1,w2,w26,w5,w4,w185,w3],[w1,w2,w5,w24,w4,w185,w3],[w1029,w1,w2,w5,w4,w0,w3],[w1,w2,w26,w5,w4,w186,w3],[w22,w1,w2,w5,w4,w186,w3],[w1,w2,w5,w24,w4,w186,w3],[w36,w1,w2,w5,w4,w186,w3],[w1,w2,w1030,w5,w4,w0,w3],[w1031,w1,w2,w5,w4,w0,w3],[w1,w2,w1032,w5,w4,w0,w3],[w46,w1,w2,w5,w4,w0,w88],[w1,w2,w5,w4,w0,w1033,w3],[w46,w34,w2,w5,w4,w0,w3],[w46,w92,w2,w5,w4,w0,w3],[w46,w1,w2,w5,w59,w0,w3],[w1034,w1,w2,w5,w4,w0,w3],[w1035,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w1036,w4,w0,w3],[w46,w1,w2,w4,w65,w0,w3],[w46,w33,w1,w2,w4,w0,w3],[w46,w1,w2,w5,w4,w0,w16],[w1037,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w1038,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w1039],[w213,w1,w2,w4,w0,w3,w7],[w6,w213,w1,w2,w4,w0,w3],[w1040,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w0,w219,w3,w7],[w6,w1,w2,w4,w0,w219,w3],[w1041,w1,w2,w5,w4,w0,w3],[w1042,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w1043],[w1044,w1,w2,w5,w4,w0,w3],[w313,w1,w2,w4,w0,w3,w7],[w6,w313,w1,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_29 : LevelN true s26_T 6 s26_d_6_29 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 64 [1431864572208233969,4765111730558984065,13489147157961112259,4465074105550640095,17659704099145506609,4915522029169893693,1431952533169066867,4465143409658542903,17812294163844347265,39437]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_30 : List (List Nat) := [[w1045,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w4,w0,w126],[w1,w2,w5,w4,w0,w126,w12],[w1,w2,w5,w4,w1046,w0,w3],[w55,w1,w2,w54,w4,w0,w3],[w73,w1,w2,w54,w4,w0,w3],[w1047,w1,w2,w5,w4,w0,w3],[w1,w2,w1048,w5,w4,w0,w3],[w1049,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w1050],[w6,w159,w1,w2,w4,w0,w3],[w1051,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w4,w0,w299,w3],[w1052,w1,w2,w5,w4,w0,w3],[w1053,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w443,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w1054],[w1055,w1,w2,w5,w4,w0,w3],[w1056,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w237,w12],[w1,w2,w5,w4,w1057,w0,w3],[w48,w73,w1,w2,w4,w0,w3],[w1,w2,w5,w1058,w4,w0,w3],[w1059,w1,w2,w5,w4,w0,w3],[w22,w108,w1,w2,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w374],[w108,w1,w2,w4,w0,w25,w3],[w108,w1,w2,w4,w0,w3,w7],[w6,w108,w1,w2,w4,w0,w3],[w108,w1,w2,w5,w0,w3,w9],[w8,w108,w1,w2,w5,w0,w3],[w1,w2,w26,w4,w0,w3,w95],[w22,w1,w2,w4,w0,w3,w88],[w22,w1,w2,w26,w0,w3,w9],[w8,w22,w1,w2,w26,w0,w3],[w1,w2,w26,w5,w0,w88,w9],[w1060,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w0,w25,w3,w88],[w6,w1,w2,w4,w0,w88],[w162,w1,w2,w4,w0,w3,w88],[w1,w2,w5,w0,w88,w9],[w17,w1,w2,w5,w4,w0,w88],[w444,w1,w2,w5,w4,w0,w3],[w173,w1,w2,w4,w0,w25,w3],[w240,w1,w2,w26,w4,w0,w3],[w240,w1,w2,w4,w0,w3],[w1,w2,w26,w0,w25,w3,w9],[w8,w1,w2,w26,w0,w25,w3],[w155,w1,w2,w26,w4,w0,w3],[w1061,w1,w2,w26,w4,w0,w3],[w1,w2,w26,w5,w4,w0,w16],[w1,w2,w26,w5,w0,w9,w12],[w1,w2,w445,w5,w4,w0,w3],[w8,w1,w2,w445,w5,w0,w3],[w8,w1,w2,w1062,w5,w0,w3],[w1,w2,w5,w4,w0,w3,w241],[w6,w34,w1,w2,w4,w0,w3],[w34,w1,w2,w5,w0,w3,w9],[w8,w34,w1,w2,w5,w0,w3],[w1063,w34,w2,w5,w4,w0,w3],[w34,w2,w1064,w5,w4,w0,w3],[w1065,w34,w2,w5,w4,w0,w3],[w1066,w34,w2,w5,w4,w0,w3],[w1067,w34,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_30 : LevelN true s26_T 6 s26_d_6_30 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 108 [12268918364081382261,17920797442611147839,5717623052302356749,12787145783885487992,12771639081555803633,4465250027420335605,18236164875560548289,4464569640682512701,1007575821323204017,16090448040671043514,4296680034702544931,1431900855961116531,3620318110381391359,18380279979829957599,16865405616757530941,5926162219105427679,16108302066189969397,2265941731467796305,1]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_31 : List (List Nat) := [[w1068,w34,w2,w5,w4,w0,w3],[w34,w2,w5,w4,w0,w3,w241],[w423,w34,w2,w5,w4,w0,w3],[w6,w34,w2,w4,w0,w3],[w34,w2,w5,w24,w4,w0,w3],[w34,w2,w5,w0,w3,w9],[w8,w34,w2,w5,w4,w0,w3],[w8,w34,w2,w5,w0,w3],[w17,w34,w2,w5,w4,w0,w3],[w6,w92,w2,w4,w0,w3],[w92,w2,w5,w24,w4,w0,w3],[w92,w2,w5,w0,w3,w9],[w8,w92,w2,w5,w4,w0,w3],[w8,w92,w2,w5,w0,w3],[w17,w92,w2,w5,w4,w0,w3],[w6,w1,w63,w4,w0,w3],[w1,w63,w5,w24,w4,w0,w3],[w1,w63,w5,w0,w3,w9],[w8,w1,w63,w5,w4,w0,w3],[w8,w1,w63,w5,w0,w3],[w17,w1,w63,w5,w4,w0,w3],[w6,w83,w1,w4,w0,w3],[w83,w1,w5,w24,w4,w0,w3],[w83,w1,w5,w0,w3,w9],[w8,w83,w1,w5,w4,w0,w3],[w8,w83,w1,w5,w0,w3],[w17,w83,w1,w5,w4,w0,w3],[w73,w1,w2,w4,w0,w25,w3],[w1,w2,w4,w84,w0,w25,w3],[w6,w1,w2,w59,w0,w3],[w33,w1,w2,w4,w0,w25,w3],[w1,w2,w5,w4,w0,w25,w16],[w1,w2,w5,w0,w3,w78],[w17,w1,w2,w5,w59,w0,w3],[w1,w2,w5,w0,w175,w3],[w1,w2,w149,w4,w0,w25,w3],[w1,w2,w5,w4,w0,w314,w3],[w8,w1,w2,w149,w0,w25,w3],[w8,w1,w2,w5,w0,w314,w3],[w1,w2,w5,w0,w314,w3],[w1069,w1,w2,w5,w4,w0,w3],[w1070,w155,w1,w2,w5,w0,w3],[w1071,w155,w1,w2,w5,w0,w3],[w22,w1072,w1,w5,w4,w0,w3],[w22,w1073,w1,w5,w4,w0,w3],[w22,w1074,w1,w2,w5,w0,w3],[w1,w2,w5,w4,w0,w3,w1075],[w132,w1,w2,w4,w0,w3,w7],[w6,w132,w1,w2,w4,w0,w3],[w132,w1,w2,w5,w0,w3,w9],[w8,w132,w1,w2,w5,w0,w3],[w1076,w1,w2,w5,w4,w0,w3],[w30,w1,w2,w4,w0,w3,w95],[w6,w1,w2,w4,w0,w95],[w173,w1,w2,w4,w0,w3,w95],[w446,w1,w2,w5,w4,w0,w3],[w22,w115,w1,w2,w4,w0,w3],[w22,w1,w2,w4,w0,w3,w147],[w22,w30,w1,w2,w0,w3,w9],[w8,w22,w30,w1,w2,w0,w3],[w22,w1,w2,w4,w0,w1077,w3],[w22,w55,w1,w2,w4,w0,w3],[w22,w1,w2,w4,w69,w0,w3],[w22,w73,w1,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_31 : LevelN true s26_T 6 s26_d_6_31 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 213 [16073662706981807071,9384922316678232355,15857727051063816479,12748616578899914716,1953173671511192502,2584980690248857711,7725348328852653820,17560484057543723119,17901592650443329077,17488235041747106077,17455387160778592244,12848504322602565455,6567640581434832118,4268281178025419343,3737725315828490063,7711837948791176688,17559639426455159135,4463543728277753349,4463245211253071826,3737747971709381667,4466202898606193315,18024496339180838882,16074259661043253821,3312028922706342320,4463734639616483098,16079522918269443907,16131010042810250035,12808764227288167987,14318835697715461622,14570235149937982154,4255325175025974733,809297433802798455,16119295618989105003,4464669485274915363,2584999381956812723,399505505007123955]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_32 : List (List Nat) := [[w22,w1,w2,w4,w84,w0,w3],[w22,w1,w2,w5,w4,w0,w16],[w447,w1,w2,w5,w4,w0,w3],[w8,w447,w1,w2,w5,w0,w3],[w8,w1078,w1,w2,w5,w0,w3],[w8,w22,w1,w2,w315,w0,w3],[w8,w22,w1,w2,w149,w0,w3],[w1,w2,w5,w4,w0,w3,w1079],[w6,w115,w1,w2,w4,w0,w3],[w115,w1,w2,w5,w0,w3,w9],[w8,w115,w1,w2,w5,w0,w3],[w1080,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w0,w147,w9],[w17,w1,w2,w5,w4,w0,w147],[w33,w30,w1,w2,w4,w0,w3],[w30,w1,w2,w5,w4,w0,w16],[w30,w1,w2,w5,w0,w9,w12],[w448,w1,w2,w5,w4,w0,w3],[w8,w448,w1,w2,w5,w0,w3],[w30,w1,w2,w221,w4,w0,w3],[w449,w1,w2,w5,w4,w0,w3],[w6,w1,w316,w2,w4,w0,w7],[w6,w73,w1,w2,w4,w0,w7],[w6,w1,w2,w255,w4,w0,w7],[w6,w1,w193,w2,w4,w0,w7],[w6,w1,w2,w228,w4,w0,w7],[w6,w1,w2,w4,w0,w68,w7],[w6,w1,w2,w4,w84,w0,w7],[w6,w1,w2,w24,w4,w0,w7],[w6,w36,w1,w2,w4,w0,w7],[w33,w1,w2,w4,w0,w3,w7],[w1,w2,w5,w4,w0,w7,w16],[w208,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w24,w4,w69,w3],[w64,w1,w2,w5,w24,w4,w3],[w1,w2,w450,w4,w0,w3,w7],[w1,w2,w5,w4,w0,w451,w3],[w36,w1,w2,w5,w4,w69,w3],[w452,w1,w2,w5,w4,w0,w3],[w453,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w0,w1081,w3,w7],[w449,w1,w2,w4,w0,w3,w7],[w55,w1,w137,w2,w4,w0,w3],[w55,w1,w2,w454,w4,w0,w3],[w64,w55,w1,w2,w4,w0,w3],[w1,w2,w4,w0,w1082,w3,w7],[w1083,w1,w2,w4,w0,w3,w7],[w1084,w1,w2,w4,w0,w3,w7],[w1,w2,w4,w0,w1085,w3,w7],[w1086,w1,w2,w4,w0,w3,w7],[w1087,w1,w2,w4,w0,w3,w7],[w1,w264,w2,w0,w3,w7],[w1,w2,w4,w0,w1088,w3,w7],[w1,w1089,w2,w4,w0,w3,w7],[w142,w1,w2,w4,w0,w3,w7],[w1,w2,w4,w0,w7,w16],[w208,w1,w2,w4,w0,w3,w7],[w208,w1,w2,w4,w0,w3],[w1,w2,w24,w4,w69,w3,w7],[w64,w1,w2,w24,w4,w3,w7],[w112,w1,w2,w4,w0,w3,w7],[w1,w2,w4,w0,w451,w3,w7],[w36,w1,w2,w4,w69,w3,w7],[w36,w64,w1,w2,w4,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_32 : LevelN true s26_T 6 s26_d_6_32 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 136 [2041451006070432735,7753525074268738395,11100798384086987743,16092702578361082079,17654431456481375664,4608095005731443517,16087967567704243700,4464267756564247107,17599913678260658004,1006951731920536637,17677537025550136939,11834887734828700733,13312512454148874005,5409089094885117431,1529810802747881963,11815734285594982329,18080772925376549599,1007001678103308045,14729882371871530859,11298630157053738489,4890796582321412713,16119577074107211629,101751659587]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_33 : List (List Nat) := [[w1090,w1,w2,w4,w0,w3,w7],[w1,w2,w4,w0,w1091,w3,w7],[w1092,w1,w2,w4,w0,w3,w7],[w452,w1,w2,w4,w0,w3,w7],[w64,w1,w2,w4,w69,w0,w3],[w453,w1,w2,w4,w0,w3,w7],[w6,w285,w1,w5,w4,w0,w3],[w6,w286,w1,w5,w4,w0,w3],[w6,w287,w1,w2,w5,w0,w3],[w455,w1,w2,w5,w4,w0,w3],[w6,w2,w288,w5,w4,w0,w3],[w6,w204,w2,w5,w4,w0,w3],[w6,w206,w1,w2,w5,w0,w3],[w6,w96,w2,w5,w4,w0,w3],[w6,w124,w2,w5,w4,w0,w3],[w6,w1,w105,w5,w4,w0,w3],[w6,w125,w1,w5,w4,w0,w3],[w6,w1,w2,w5,w118,w0,w3],[w96,w1,w2,w5,w4,w0,w3],[w96,w2,w5,w4,w0,w3],[w1,w2,w5,w24,w4,w68,w3],[w456,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w24,w4,w84,w3],[w36,w1,w2,w5,w4,w84,w3],[w1,w2,w5,w207,w4,w0,w3],[w6,w1,w2,w5,w4,w0,w16],[w457,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w4,w0,w1093,w3],[w6,w1,w2,w4,w392,w0,w3],[w61,w1,w193,w2,w4,w0,w3],[w61,w1,w2,w228,w4,w0,w3],[w61,w1,w2,w4,w0,w68,w3],[w6,w285,w1,w4,w0,w3],[w6,w286,w1,w4,w0,w3],[w6,w287,w1,w2,w0,w3],[w6,w1094,w1,w2,w4,w0,w3],[w6,w1095,w1,w2,w4,w0,w3],[w6,w1,w2,w4,w0,w1096,w3],[w6,w1,w2,w4,w1097,w0,w3],[w246,w73,w1,w2,w4,w0,w3],[w73,w1,w193,w2,w4,w0,w3],[w458,w73,w1,w2,w4,w0,w3],[w73,w1,w2,w228,w4,w0,w3],[w73,w1,w2,w4,w0,w68,w3],[w162,w73,w1,w2,w4,w0,w3],[w6,w1,w2,w4,w0,w1098,w3],[w6,w455,w1,w2,w4,w0,w3],[w6,w1099,w1,w2,w4,w0,w3],[w6,w1,w2,w4,w0,w1100,w3],[w6,w1,w2,w4,w1101,w0,w3],[w6,w1102,w1,w2,w4,w0,w3],[w6,w1,w1103,w2,w4,w0,w3],[w6,w1104,w1,w2,w4,w0,w3],[w6,w1105,w1,w2,w4,w0,w3],[w6,w1,w2,w265,w0,w3],[w6,w1,w2,w4,w0,w233,w3],[w6,w1,w2,w4,w233,w3],[w6,w1,w2,w4,w459,w0,w3],[w6,w1,w2,w4,w459,w3],[w6,w2,w288,w4,w0,w3],[w6,w204,w1,w2,w4,w0,w3],[w6,w204,w2,w4,w0,w3],[w6,w206,w1,w2,w0,w3],[w6,w1,w2,w4,w0,w1106,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_33 : LevelN true s26_T 6 s26_d_6_33 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 140 [3737800366758161227,18317229419488391677,13483531285252076349,16079044676054659570,4464549231809393475,17734632133965897572,9529044717937353789,12745083472146314067,16076466444536247578,12777801781387312963,1653224909678965169,5700303561480583967,16715658939335815405,6043578961960808890,12993974769659523250,12889033452011986417,16081791016047634008,16964988271671787515,9286417961348739199,16075614257525820912,8019508225557770624,5410017201147836151,17383660451554058027,4890668668553518867,172422322]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_34 : List (List Nat) := [[w6,w1107,w1,w2,w4,w0,w3],[w6,w1108,w1,w2,w4,w0,w3],[w6,w1,w2,w4,w0,w1109,w3],[w6,w1,w2,w4,w1110,w0,w3],[w6,w1111,w1,w2,w4,w0,w3],[w6,w1,w2,w4,w0,w1112,w3],[w6,w1113,w1,w2,w4,w0,w3],[w6,w444,w1,w2,w4,w0,w3],[w173,w1,w2,w4,w0,w68,w3],[w1,w2,w4,w84,w0,w68,w3],[w6,w96,w1,w2,w4,w0,w3],[w6,w96,w2,w4,w0,w68,w3],[w6,w96,w2,w4,w0,w3],[w6,w124,w2,w4,w0,w68,w3],[w6,w124,w2,w4,w0,w3],[w6,w1,w105,w4,w0,w68,w3],[w6,w1,w105,w4,w0,w3],[w6,w125,w1,w4,w0,w68,w3],[w6,w125,w1,w4,w0,w3],[w6,w1,w2,w24,w4,w68,w3],[w6,w36,w1,w2,w4,w68,w3],[w6,w1,w2,w118,w0,w68,w3],[w6,w1,w2,w118,w0,w3],[w6,w209,w1,w2,w0,w68,w3],[w6,w446,w1,w2,w4,w0,w3],[w162,w1,w2,w4,w84,w0,w3],[w6,w456,w1,w2,w4,w0,w3],[w6,w1,w2,w24,w4,w84,w3],[w6,w36,w1,w2,w4,w84,w3],[w6,w1,w2,w207,w4,w0,w3],[w1,w2,w207,w4,w0,w3],[w163,w1,w2,w4,w0,w3],[w6,w142,w1,w2,w4,w0,w3],[w6,w1,w2,w4,w0,w16],[w6,w457,w1,w2,w4,w0,w3],[w6,w112,w1,w2,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w1114],[w1115,w1,w2,w4,w0,w3],[w1,w2,w4,w65,w0,w3,w12],[w17,w1,w2,w4,w65,w0,w3],[w460,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w317],[w33,w1,w1116,w2,w4,w0,w3],[w33,w460,w1,w2,w4,w0,w3],[w33,w1,w2,w1117,w4,w0,w3],[w33,w1,w1118,w2,w4,w0,w3],[w33,w1,w2,w4,w0,w3,w317],[w1,w2,w4,w0,w3,w317],[w33,w1,w2,w4,w0,w3,w12],[w17,w33,w1,w2,w4,w0,w3],[w461,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w0,w3,w16,w119],[w163,w1,w2,w4,w0,w3,w16],[w17,w1,w2,w5,w4,w0,w16],[w461,w1,w2,w5,w4,w0,w16],[w1,w2,w5,w4,w0,w16,w1119],[w424,w1,w2,w5,w4,w0,w16],[w1120,w1,w2,w5,w4,w0,w16],[w1,w1121,w2,w5,w4,w0,w16],[w1,w2,w5,w4,w0,w16,w1122],[w1123,w1,w2,w5,w4,w0,w16],[w1124,w1,w2,w5,w4,w0,w16],[w1,w2,w1125,w5,w4,w0,w16],[w1,w2,w5,w4,w0,w16,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_34 : LevelN true s26_T 6 s26_d_6_34 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 221 [4463548083417578283,6043695726143463269,11906938939030912505,13642493734476796895,8006023047540502961,18132967602855577336,17317431236569748447,17488238993653839165,6043678133880573940,7223194788617928187,4464780207026076651,18182121883988003622,3908544692007986493,4890814934716339167,16116873659681208983,4467381576195242323,8859816178073460502,8861530432335266783,10837533926077326303,2755634184594304831,12297938539040236511,14748385715754283231,12745082615080395724,6008676074698509820,4467222793011225567,15784543018530627462,11065123700483159657,12627839824988376939,4465103248148594495,18137045994135871398,13535073884325235245,4467117692974411251,17567441801260031990,16088896309634737981,13527475934629512563,18137706400920638431,13897893802428819261,17974956309718748320,10014193144261748541,705414544307]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_35 : List (List Nat) := [[w1,w2,w4,w0,w16,w119],[w163,w1,w2,w5,w4,w0,w16],[w163,w1,w2,w4,w0,w16],[w1126,w1,w2,w5,w4,w0,w16],[w1,w2,w5,w4,w0,w3,w1127],[w1128,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w1129],[w1130,w1,w2,w5,w4,w0,w3],[w189,w1,w2,w5,w0,w9,w12],[w306,w1,w2,w5,w0,w9,w12],[w1,w462,w2,w5,w0,w9,w12],[w463,w1,w2,w5,w0,w9,w12],[w1,w2,w318,w5,w0,w9,w12],[w464,w1,w2,w5,w0,w9,w12],[w231,w1,w2,w5,w4,w0,w3],[w465,w1,w2,w5,w4,w0,w3],[w466,w1,w2,w5,w4,w0,w3],[w467,w1,w2,w5,w4,w0,w3],[w468,w1,w2,w5,w4,w0,w3],[w1,w295,w2,w5,w120,w0,w3],[w8,w380,w1,w5,w0,w3],[w8,w1131,w1,w5,w0,w3],[w8,w236,w1,w2,w5,w0,w3],[w8,w236,w1,w2,w0,w3],[w8,w1132,w1,w2,w0,w3],[w8,w1133,w1,w2,w5,w0,w3],[w8,w381,w1,w2,w5,w0,w3],[w121,w1,w256,w2,w5,w0,w3],[w121,w1,w2,w149,w5,w0,w3],[w121,w1,w2,w5,w0,w164,w3],[w8,w1134,w1,w2,w5,w0,w3],[w8,w1,w2,w5,w0,w1135,w3],[w8,w231,w1,w2,w5,w0,w3],[w1,w2,w469,w149,w5,w0,w3],[w8,w1136,w1,w2,w5,w0,w3],[w8,w1,w1137,w2,w5,w0,w3],[w8,w1,w1138,w2,w5,w0,w3],[w8,w1139,w1,w2,w5,w0,w3],[w1,w256,w2,w5,w315,w0,w3],[w1,w256,w2,w5,w120,w0,w3],[w8,w1140,w1,w2,w5,w0,w3],[w8,w1141,w1,w2,w5,w0,w3],[w8,w1,w2,w5,w0,w1142,w3],[w8,w1143,w1,w2,w5,w0,w3],[w8,w1144,w1,w2,w5,w0,w3],[w8,w1,w2,w1145,w5,w0,w3],[w8,w1146,w1,w2,w5,w0,w3],[w1,w2,w149,w5,w120,w0,w3],[w8,w465,w1,w2,w5,w0,w3],[w8,w1,w2,w5,w0,w1147,w3],[w8,w466,w1,w2,w5,w0,w3],[w1,w2,w5,w120,w0,w164,w3],[w8,w467,w1,w2,w5,w0,w3],[w8,w1,w194,w5,w0,w164,w3],[w8,w1,w194,w5,w0,w3],[w8,w470,w1,w5,w0,w164,w3],[w8,w470,w1,w5,w0,w3],[w8,w1,w2,w1148,w5,w0,w3],[w8,w468,w1,w2,w5,w0,w3],[w8,w1149,w1,w2,w5,w0,w3],[w1,w279,w5,w4,w0,w3,w12],[w377,w1,w5,w4,w0,w3,w12],[w1,w2,w378,w4,w0,w3,w12],[w379,w1,w2,w4,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_35 : LevelN true s26_T 6 s26_d_6_35 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 144 [18007429793844271503,11065071871844409240,10333783740143737231,4466360864950730233,18392604876870433764,12318463781171570749,8067067283344981823,8908365627357645973,6358507096139906547,13213974989293126623,8041245272243663707,16087414995476299251,1005908139628951683,16117217317506572060,9502455553137369792,8205465111903305977,4464034229917573627,4466088155551607720,15581878272468691912,4268061017129727419,2079792480788168179,16734801307230926111,14105519481949893919,1005640681832773053,17547114838771330892,29341522266638397]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_36 : List (List Nat) := [[w1150,w1,w2,w5,w0,w3,w12],[w1151,w1,w2,w5,w4,w0,w3],[w1,w2,w4,w1152,w0,w3,w12],[w1153,w1,w2,w4,w0,w3,w12],[w117,w1,w2,w5,w4,w0,w12],[w110,w471,w2,w5,w4,w0,w3],[w17,w1,w1154,w5,w4,w0,w3],[w17,w1,w1155,w5,w4,w0,w3],[w17,w1,w2,w1156,w4,w0,w3],[w17,w1,w2,w1157,w4,w0,w3],[w17,w1,w2,w5,w1158,w0,w3],[w472,w117,w2,w5,w4,w0,w3],[w17,w473,w1,w2,w5,w0,w3],[w117,w1,w2,w5,w1159,w0,w3],[w473,w117,w1,w2,w5,w0,w3],[w474,w1,w475,w5,w4,w0,w3],[w17,w1,w1160,w2,w5,w0,w3],[w476,w1,w477,w5,w4,w0,w3],[w173,w1,w2,w478,w4,w0,w3],[w17,w1,w2,w1161,w5,w0,w3],[w479,w1,w2,w221,w4,w0,w3],[w1162,w1,w2,w5,w4,w0,w3],[w17,w1,w2,w1163,w4,w0,w3],[w17,w1,w2,w1164,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_36 : LevelN true s26_T 6 s26_d_6_36 := levelStep_fast (nl := 654) (nx := s26_x_5) (decHints s26_P 13 [4466373735338037983,10655361725865648120,1818875441931959792]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6 : List (List Nat) := (((((s26_d_6_0 ++ s26_d_6_1) ++ (s26_d_6_2 ++ s26_d_6_3)) ++ ((s26_d_6_4 ++ s26_d_6_5) ++ (s26_d_6_6 ++ (s26_d_6_7 ++ s26_d_6_8)))) ++ (((s26_d_6_9 ++ s26_d_6_10) ++ (s26_d_6_11 ++ s26_d_6_12)) ++ ((s26_d_6_13 ++ s26_d_6_14) ++ (s26_d_6_15 ++ (s26_d_6_16 ++ s26_d_6_17))))) ++ ((((s26_d_6_18 ++ s26_d_6_19) ++ (s26_d_6_20 ++ s26_d_6_21)) ++ ((s26_d_6_22 ++ s26_d_6_23) ++ (s26_d_6_24 ++ (s26_d_6_25 ++ s26_d_6_26)))) ++ (((s26_d_6_27 ++ s26_d_6_28) ++ (s26_d_6_29 ++ (s26_d_6_30 ++ s26_d_6_31))) ++ ((s26_d_6_32 ++ s26_d_6_33) ++ (s26_d_6_34 ++ (s26_d_6_35 ++ s26_d_6_36))))))
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s26_l_6_0 s26_l_6_1) (LevelN_append s26_l_6_2 s26_l_6_3)) (LevelN_append (LevelN_append s26_l_6_4 s26_l_6_5) (LevelN_append s26_l_6_6 (LevelN_append s26_l_6_7 s26_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s26_l_6_9 s26_l_6_10) (LevelN_append s26_l_6_11 s26_l_6_12)) (LevelN_append (LevelN_append s26_l_6_13 s26_l_6_14) (LevelN_append s26_l_6_15 (LevelN_append s26_l_6_16 s26_l_6_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s26_l_6_18 s26_l_6_19) (LevelN_append s26_l_6_20 s26_l_6_21)) (LevelN_append (LevelN_append s26_l_6_22 s26_l_6_23) (LevelN_append s26_l_6_24 (LevelN_append s26_l_6_25 s26_l_6_26)))) (LevelN_append (LevelN_append (LevelN_append s26_l_6_27 s26_l_6_28) (LevelN_append s26_l_6_29 (LevelN_append s26_l_6_30 s26_l_6_31))) (LevelN_append (LevelN_append s26_l_6_32 s26_l_6_33) (LevelN_append s26_l_6_34 (LevelN_append s26_l_6_35 s26_l_6_36))))))
def s26_x_6 := toC16 s26_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_n_6 : 2328 = s26_d_6.length := by decide +kernel
def s26_d_7_0 : List (List Nat) := [[w210,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w187,w3],[w94,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w382],[w23,w10,w1,w2,w5,w4,w0,w3],[w27,w23,w1,w2,w5,w4,w0,w3],[w23,w47,w1,w2,w5,w4,w0,w3],[w23,w11,w1,w2,w5,w4,w0,w3],[w19,w23,w1,w2,w5,w4,w0,w3],[w15,w23,w1,w2,w5,w4,w0,w3],[w56,w23,w1,w5,w4,w0,w3],[w50,w23,w1,w5,w4,w0,w3],[w23,w1,w5,w4,w0,w31,w3],[w23,w1,w5,w4,w0,w3,w51],[w23,w1,w2,w54,w5,w4,w0,w3],[w48,w23,w1,w2,w5,w4,w0,w3],[w23,w1,w2,w26,w5,w4,w0,w3],[w23,w1,w2,w5,w4,w0,w25,w3],[w22,w23,w1,w2,w5,w4,w0,w3],[w30,w23,w1,w2,w5,w4,w0,w3],[w23,w1,w2,w5,w4,w0,w3,w7],[w23,w1,w2,w4,w0,w3,w7],[w6,w23,w1,w2,w5,w4,w0,w3],[w6,w23,w1,w2,w4,w0,w3],[w23,w1,w2,w5,w24,w4,w0,w3],[w36,w23,w1,w2,w5,w4,w0,w3],[w23,w1,w2,w5,w0,w3,w9],[w8,w23,w1,w2,w5,w4,w0,w3],[w8,w23,w1,w2,w5,w0,w3],[w23,w1,w2,w5,w4,w0,w3,w12],[w17,w23,w1,w2,w5,w4,w0,w3],[w10,w2,w29,w5,w4,w0,w3],[w15,w2,w29,w5,w4,w0,w3],[w1,w14,w29,w5,w4,w0,w3],[w1,w2,w58,w5,w4,w0,w3],[w1,w2,w58,w4,w0,w3],[w113,w1,w2,w4,w0,w3],[w1,w2,w81,w5,w0,w3],[w1,w2,w167,w5,w4,w0,w3],[w212,w1,w2,w5,w4,w0,w3],[w168,w1,w2,w5,w4,w0,w3],[w1,w2,w29,w54,w5,w4,w0,w3],[w48,w1,w2,w29,w5,w4,w0,w3],[w1,w2,w29,w26,w5,w4,w0,w3],[w1,w2,w29,w5,w4,w0,w25,w3],[w22,w1,w2,w29,w5,w4,w0,w3],[w30,w1,w2,w29,w5,w4,w0,w3],[w1,w2,w29,w5,w4,w0,w3,w7],[w1,w2,w29,w4,w0,w3,w7],[w6,w1,w2,w29,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_0 : LevelN true s26_T 7 s26_d_7_0 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1003 [9671325314703179780,14336684219612612086,10056442299390840610,10310452724145193988,2519479834119497468,2478651327679205253,10327355890429157378,2837185245515945215,10804740646211889247,13988602337155811314,18181119804068603903,11489654604750526204,7015836646327275392,18189777495792946980,2891556307411104466,4774979211774981156,4991439053191619058,4918528937164271810,4777298044475012127,18257375136657568289,5007759011680888037,1221243999516511407,18023240737426109471,17295651342117913153,10949449129590781049,2530446994833366852,18229445676592656962,12102373002830433711,2252423452921033250,17456499996318883620,9447973753026933533,17483530320534965935,2432821150039323421,3593627480378919716,14176823511968380093,10325513385944208560,1246195067866576060,9176631680398471647,18159672534491972791,2477333696839016206,7940373058009043300,17528536601207128543,3165233444388922141,6511971857115777803,9181135271317863676,8296828840126169784,7214191841384723011,2465793222820446687,11199216366261094836,18184233043403324783,16842822825749378556,11673277224573720049,2304879965873621535,2463679183817843194,17555581237554542388,11669986902579328029,12949466128576789023,14202090152491985141,9943489611272249295,2649275408203054171,4761709165396181471,18220666894679929378,16095122922867258397,5899434109893464401,5899510031817236226,16081218825468845557,13770865186887694673,18181558364986465492,16273001704833802386,16078485028293910001,1121974599047770449,4913235737824271860,5905419873171825119,17537543925433262559,13791743848614938141,4639234480941465093,17691861130822513408,11969994706132571677,7779623238324592118,5755870932350530038,14120577316574686784,2158938488819883510,11485430153217963559,8205492509332206073,17902336026666320887,2161481272713516829,16434445320155422647,5611503953865834001,18406738373171601310,2157367016405356294,4043665456798334744,5395373792106414559,2159444540327583598,17834781637635945304,9358256796929591325,5753381482466385402,238598414862857459,3265636524801253150,5765583022068089892,16080416885760365023,1005870479977608081,2890820707537706850,7574479529586155798,16102934877598507096,1007277856203339921,13339087345173944483,2158932626859203062,13543300347547038681,4855407330924289928,16069354339086245188,11664045739807207841,17294167944341952002,3577579889175251485,7502417950400180327,4757668036941314575,2160258331885396447,442704656480604282,2157618198316981744,2157226051668864136,8212738190740676538,7777938786544472543,15716990655007787793,17098913566824198160,2157736454625659723,13741715975752682490,10932409719729545112,15387525721474896351,1953982460098990545,13810834585102129329,7039899359440274945,11678210848273]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_1 : List (List Nat) := [[w6,w1,w2,w29,w4,w0,w3],[w1,w2,w29,w5,w24,w4,w0,w3],[w36,w1,w2,w29,w5,w4,w0,w3],[w1,w2,w29,w5,w0,w3,w9],[w8,w1,w2,w29,w5,w4,w0,w3],[w8,w1,w2,w29,w5,w0,w3],[w1,w2,w29,w5,w4,w0,w3,w12],[w17,w1,w2,w29,w5,w4,w0,w3],[w1,w2,w214,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w106,w3],[w1,w2,w57,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w153],[w13,w10,w1,w2,w5,w4,w0,w3],[w13,w10,w2,w5,w4,w0,w3],[w27,w13,w1,w2,w5,w4,w0,w3],[w13,w44,w2,w5,w4,w0,w3],[w13,w47,w1,w2,w5,w4,w0,w3],[w13,w11,w1,w2,w5,w4,w0,w3],[w19,w13,w1,w2,w5,w4,w0,w3],[w13,w2,w5,w4,w0,w3,w41],[w15,w13,w1,w2,w5,w4,w0,w3],[w15,w13,w2,w5,w4,w0,w3],[w13,w1,w28,w5,w4,w0,w3],[w13,w1,w45,w5,w4,w0,w3],[w32,w13,w1,w5,w4,w0,w3],[w46,w13,w1,w5,w4,w0,w3],[w13,w1,w2,w54,w5,w4,w0,w3],[w48,w13,w1,w2,w5,w4,w0,w3],[w13,w1,w2,w26,w5,w4,w0,w3],[w13,w1,w2,w5,w4,w0,w25,w3],[w22,w13,w1,w2,w5,w4,w0,w3],[w30,w13,w1,w2,w5,w4,w0,w3],[w13,w1,w2,w5,w4,w0,w3,w7],[w13,w1,w2,w4,w0,w3,w7],[w6,w13,w1,w2,w5,w4,w0,w3],[w6,w13,w1,w2,w4,w0,w3],[w13,w1,w2,w5,w24,w4,w0,w3],[w36,w13,w1,w2,w5,w4,w0,w3],[w13,w1,w2,w5,w0,w3,w9],[w8,w13,w1,w2,w5,w4,w0,w3],[w8,w13,w1,w2,w5,w0,w3],[w13,w1,w2,w5,w4,w0,w3,w12],[w17,w13,w1,w2,w5,w4,w0,w3],[w1,w139,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w216,w3],[w1,w217,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w296],[w21,w62,w1,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_1 : LevelN true s26_T 7 s26_d_7_1 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1154 [7041834432322580959,15753410205732614623,17416192521128817073,7052385280327485965,12803942106114670517,9880318911069528240,2157256233274430747,281226446043598187,2159671594589860319,5454385822779432859,8583294489645219890,17995743910516715999,15119109212071762930,14788807555374894300,15810879479594605517,15801193743031328619,15975707265130402271,15122198580000660988,17351557709075172337,14829522470721288989,14787414448913609183,16085366566962716587,12379776608796062401,15759149922644634459,16117006872848941521,13510583013759254369,6537698198920175098,4820291900614712605,13727498571316163039,17329935057596571483,8205378329743441867,144821051980258812,8588896661653954038,7548560018457454691,13970073813818023413,2316046615242874363,17014020368031145856,17813768480076317151,15122951496257183005,2315992898696247379,9015633410321620464,3085493085631205855,5535450658873745472,17603394325361578463,2158706601343653595,2157754045738115069,17717688682273693486,16108845867634486813,3162053658944600545,922707891634586917,13889489793966793183,1017242792444245808,14915924465828381768,6727552509493190944,9273140897501663,2259994413480524988,17714297596909792507,17428751289467887389,17428859218362874360,5031684406140467196,1031323343850168082,2305962984801767680,18095181840129967568,3314174220505898929,17582861293230903072,3974273344949378940,14708178324620780732,18141137162933359071,17676347668545699885,17943149079296318749,908870945899061076,865499321242485260,2617246695850773516,17461109208825717215,13608173621192351634,3412270425859809468,1359967236451684553,4470967419223905008,16088055521707346639,3241218497283370193,1008455433574150623,17456779185883373548,14926075814588112833,9308367665273843195,15338448841656771618,2238339539976454663,16077871422087752652,18141319478300125458,14708704903448158145,2310155153203919819,17378815007431463647,16095616560640508450,11312972857216987650,17375695512802497247,2314889941795938861,2473089706257294047,206968724605846052,4891121198652263923,17808041098594362079,1739197924153408604,10312666393927147268,16105512501656898591,16121192468342456801,16090179643369458722,17450872879920213538,18285141307866083393,2159970660123356701,13771428436365100494,16986715928420156127,8904136256439426882,16275986977688303995,5818877088556182355,5443597732821409461,16072235068927131871,13743880913478874418,13200858700610416126,5080955334792634574,18226594775023354319,3312109452644245372,18100775744299841171,13817801012514898733,18166957646396760529,12804495753919578107,13892268805097124529,13916932071882829296,2158195421843767776,17459260238382358285,4818574721911283649,4818574740226523329,11671566372174791715,14610204318620241371,889427800331460083,13672288259923494156,14681946741912107001,13988988842371263995,4912847479374594240,6065773361642650636,13562435531835306051,3981990468296384444,14708637833174900508,12808759332409428929,14038246827998704563,12347551592244714993,868223854783191979,878815393652151007,11830380646597785630,12983301874444815055,2158299402756743647,8588366559572189358,7873100685948971107,18393509492795843109,2679067924181157165,9503301247822942943,9463520719374587414,8443675712186512243,2171826115274835200,10749517266882355478,3313333069168661215,2306094994900049861,5931841158325273856,8319254539217071597,3312421912735408863,2513277319355828389,12621429158869594690,7124472706491408161,5647860]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_2 : List (List Nat) := [[w62,w1,w2,w54,w5,w4,w0,w3],[w48,w62,w1,w2,w5,w4,w0,w3],[w62,w1,w2,w26,w5,w4,w0,w3],[w62,w1,w2,w5,w4,w0,w25,w3],[w22,w62,w1,w2,w5,w4,w0,w3],[w30,w62,w1,w2,w5,w4,w0,w3],[w62,w1,w2,w5,w4,w0,w3,w7],[w62,w1,w2,w4,w0,w3,w7],[w6,w62,w1,w2,w5,w4,w0,w3],[w6,w62,w1,w2,w4,w0,w3],[w62,w1,w2,w5,w24,w4,w0,w3],[w36,w62,w1,w2,w5,w4,w0,w3],[w62,w1,w2,w5,w0,w3,w9],[w8,w62,w1,w2,w5,w4,w0,w3],[w8,w62,w1,w2,w5,w0,w3],[w62,w1,w2,w5,w4,w0,w3,w12],[w17,w62,w1,w2,w5,w4,w0,w3],[w10,w1,w2,w1165,w5,w4,w0,w3],[w386,w10,w1,w2,w5,w4,w0,w3],[w1166,w10,w1,w2,w5,w4,w0,w3],[w169,w1,w2,w5,w4,w0,w3],[w10,w1,w2,w5,w4,w0,w131,w3],[w1,w2,w5,w4,w0,w131,w3],[w247,w1,w2,w5,w4,w0,w3],[w87,w10,w1,w2,w5,w4,w0,w3],[w87,w1,w2,w5,w4,w0,w3],[w10,w1,w2,w5,w4,w0,w3,w38],[w1,w2,w5,w4,w0,w3,w38],[w61,w1,w2,w5,w4,w0,w3],[w10,w47,w1,w2,w5,w4,w0,w3],[w10,w11,w1,w2,w5,w4,w0,w3],[w10,w11,w2,w5,w4,w0,w3],[w19,w10,w1,w2,w5,w4,w0,w3],[w20,w10,w2,w5,w4,w0,w3],[w15,w10,w1,w2,w5,w4,w0,w3],[w10,w1,w28,w2,w4,w0,w3],[w53,w10,w1,w2,w4,w0,w3],[w10,w1,w45,w2,w5,w4,w0,w3],[w50,w10,w1,w2,w5,w4,w0,w3],[w10,w1,w14,w2,w5,w4,w0,w3],[w10,w1,w2,w5,w4,w0,w31,w3],[w32,w10,w1,w2,w5,w4,w0,w3],[w21,w10,w1,w2,w5,w4,w0,w3],[w10,w1,w2,w5,w4,w0,w3,w51],[w46,w10,w1,w2,w5,w4,w0,w3],[w10,w1,w2,w54,w4,w0,w3],[w48,w10,w1,w2,w4,w0,w3],[w10,w1,w2,w4,w0,w25,w3],[w22,w10,w1,w2,w4,w0,w3],[w10,w1,w2,w4,w0,w3,w7],[w6,w10,w1,w2,w4,w0,w3],[w10,w1,w2,w5,w24,w4,w0,w3],[w36,w10,w1,w2,w5,w4,w0,w3],[w10,w1,w2,w5,w0,w3,w9],[w8,w10,w1,w2,w5,w4,w0,w3],[w8,w10,w1,w2,w5,w0,w3],[w10,w1,w2,w5,w4,w0,w3,w12],[w17,w10,w1,w2,w5,w4,w0,w3],[w1,w98,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_2 : LevelN true s26_T 7 s26_d_7_2 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1116 [3310206616680672752,9668648906567778678,10821569431238209888,17508696687358141151,3310252533477682672,72430187035951574,18179656528921780959,5423791855344778059,17371709696168907487,16090037155346974509,1670254958016909922,7093977968877311494,13817802125428690731,17488975846426325170,1957706149488084269,16073029119610137387,8277412902876676978,249718817140714997,13383043996714743588,13137808920429853110,9164648077885517305,16112643459358913271,3314331425954788450,1094354862393519495,17578379988816196319,15402081971181168429,3831989010159355313,15412775833111289691,16094558484868849374,577874921806288226,3310294357557080799,6991225194825310151,8507051164079031312,3918769536696214288,17685480565195629431,14927231500460361773,99101744124458607,17870566452235698911,17366168665290467373,3312176766807668781,13271536726968557464,3918736700442185573,15577377545626482550,17883222946922529503,72481536821767670,2612668331963113318,3460051900491705840,7578983759095423863,11037751571453128181,10583287131808633567,16802364592050744827,3310170286497698527,10055164806731783946,11736218082366038751,14241190481390540051,17844070149270416886,14315304915753208365,12706560052440296550,7812841752343629656,16874422254802072435,2612718243875991032,14337822900524381030,3311182985177275382,12889103079704491547,1401032036235766884,3311696995660759286,17294246323209396601,1886430531567503405,16073746390204142511,17992689250162706354,16126033449791236909,3314564525561085362,16107394621805616908,14042220757496230850,6703259358564900741,9868196097141752543,17416228081248010720,16117307717191699501,3314019167273614274,15194878158986993644,78032537625367905,6945855605655864324,17496305387602841350,17874612205033327405,16078121412337216813,16075267776728397010,9291226614819985362,12478895799896953567,15182442872230396177,3312893266544686549,8245478348756803517,16089126256967528195,3310850469417865170,11037749303704823310,2375104896817835504,280031718150108230,2729989720668036886,18055739602951659270,1179209170540584733,3311348923321668166,17321581036992617870,1499512458465160749,7467776767588529921,15568669447789171167,15136434257824263679,16347903794527437055,3310569037554519916,2225586774131933406,17916127970114659039,12889178017373478730,9295394274985913851,4120213679002922001,5417260404719022815,3313720099805155807,2246716912896573900,3310448035428306705,7346179207995776831,9292651123670671360,17430878967269875473,17749213255535933741,17500948767073034092,5470724880021270007,16102670991772596153,16093268871241138050,16122638139077368306,7787303202313862834,6203338148602711916,1108465389054264912,3129920506392686072,10583292560647282870,3167550862746109533,14970774381234287071,17731643069656151750,4535933201191985024,11182990591685484294,2895238621854121020,6814754416684008159,7812841752343126751,17868403019041209685,3310359992832060379,13631821933170261261,7818018003913539069,14978927034502085996,8588758325076639702,3603969592127357171,13826006942150231007,17787729453317993427,10583205334611058684,13759023785207163999,15194894651576529850,5705494285570092529,279056492551271135,4464873685652618740,6747200801180147552,8087895254316896224,9191914994143346161,279117890009896700,278966975651134971,6171934205]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_3 : List (List Nat) := [[w99,w1,w5,w4,w0,w3],[w1,w45,w2,w5,w74,w4,w0,w3],[w50,w1,w2,w5,w74,w4,w0,w3],[w1,w14,w2,w5,w74,w4,w0,w3],[w1,w2,w5,w74,w4,w0,w31,w3],[w32,w1,w2,w5,w74,w4,w0,w3],[w21,w1,w2,w5,w74,w4,w0,w3],[w1,w2,w5,w74,w4,w0,w3,w51],[w46,w1,w2,w5,w74,w4,w0,w3],[w6,w1,w2,w74,w4,w0,w3],[w1,w2,w5,w122,w0,w3],[w1,w2,w5,w248,w4,w0,w3],[w249,w1,w2,w5,w4,w0,w3],[w250,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w74,w24,w4,w0,w3],[w36,w1,w2,w5,w74,w4,w0,w3],[w1,w2,w5,w74,w0,w3,w9],[w8,w1,w2,w5,w74,w4,w0,w3],[w8,w1,w2,w5,w74,w0,w3],[w1,w2,w5,w74,w4,w0,w3,w12],[w17,w1,w2,w5,w74,w4,w0,w3],[w10,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w220,w3],[w1,w2,w5,w170,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w140],[w27,w47,w1,w2,w5,w4,w0,w3],[w27,w11,w1,w2,w5,w4,w0,w3],[w19,w27,w1,w2,w5,w4,w0,w3],[w15,w27,w1,w2,w5,w4,w0,w3],[w27,w1,w28,w2,w4,w0,w3],[w27,w1,w45,w2,w5,w4,w0,w3],[w27,w50,w1,w2,w5,w4,w0,w3],[w27,w1,w14,w2,w5,w4,w0,w3],[w27,w1,w2,w5,w4,w0,w31,w3],[w32,w27,w1,w2,w5,w4,w0,w3],[w27,w21,w1,w2,w5,w4,w0,w3],[w27,w1,w2,w5,w4,w0,w3,w51],[w46,w27,w1,w2,w5,w4,w0,w3],[w27,w1,w2,w54,w4,w0,w3],[w22,w27,w1,w2,w4,w0,w3],[w6,w27,w1,w2,w4,w0,w3],[w27,w1,w2,w5,w24,w4,w0,w3],[w36,w27,w1,w2,w5,w4,w0,w3],[w27,w1,w2,w5,w0,w3,w9],[w8,w27,w1,w2,w5,w4,w0,w3],[w8,w27,w1,w2,w5,w0,w3],[w27,w1,w2,w5,w4,w0,w3,w12],[w17,w27,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w222,w3],[w1,w223,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w138],[w44,w11,w2,w5,w4,w0,w3],[w44,w1,w45,w2,w5,w4,w0,w3],[w50,w44,w1,w2,w5,w4,w0,w3],[w44,w1,w14,w2,w5,w4,w0,w3],[w44,w1,w2,w5,w4,w0,w31,w3],[w32,w44,w1,w2,w5,w4,w0,w3],[w21,w44,w1,w2,w5,w4,w0,w3],[w44,w1,w2,w5,w4,w0,w3,w51],[w46,w44,w1,w2,w5,w4,w0,w3],[w44,w1,w2,w4,w0,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_3 : LevelN true s26_T 7 s26_d_7_3 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1074 [16113349364971094496,1432100632652619523,17443531900496893937,18253045258061295933,4463301384084607293,320673121330791025,4463069924785470960,16087685780081689249,16069983749363858451,4823704776931999251,1314470566281880543,2584858176317022018,17294389934884365555,1988046919460606525,278962254967291163,4465916081980027159,17402540015594705266,1108155305047462461,1431896406104538630,2467392207737404923,16714586508559777407,2584853093224937953,2584980690466452282,17645457667558336508,15149534102823338557,233623285229560799,4909452137038827743,1386533641579077138,4465639946485620824,24986461656047395,16091662001967875109,16084453459829666867,1230573840048360995,17812826558718481935,4463350071366508384,3737832699102954371,279138780521390330,3390766159729081849,11199221086379685556,17739506249090689852,13773097692967168817,6201281819093188086,8602710656161296235,3414562015329252911,18317229301448007926,7130173696318091325,16085717941483156403,15052079671244156995,6574059453391680438,6986125170429606684,12912910001151800847,16127458389716766547,8304063474439157011,4466783438426424287,16131961975971184866,4908950118515734035,7805458782694617090,7016758784085577814,17884988150453245457,1157443882437337160,16092555500494013407,6995625405697824323,2973465938062481648,1227868473738138660,3995735472538797023,16095095271641183505,4464142217891413571,2603385415451098373,1230419340732743156,3734557574495752509,1789123088495802167,16282012245397042961,16083548307013585137,17393340561940748355,17965948634090403133,7284928499626008369,1591183807113060117,17294127399911562543,18311586542976622546,18244035077718656317,7196740376170061778,7196478641182859040,4699011383179727602,7196521441418670391,4743124266379264533,7196497546791239156,2102920056218464761,14284838731112660468,4466836215993095135,1284354029595337190,82540299629768470,3602087860034855408,4467041996362554911,2247845007295651607,18244032543754501630,8349452973346004961,6043729810899781140,1589602709293752083,16132454752855076608,2283713212891133811,16074547595486212395,4463416039266147139,18311520902207451527,2239334916401506109,7753909091507727134,4890745729908651567,12907166113518665054,2264172884165244598,17569621264948736499,3599254876383813425,16280861695794159421,16083233036324534065,2247845686927900275,17561139898108789683,17599490882982067040,16085638764970628053,4412796725672259683,12630131789428289921,16073861907555278616,2892120759147168131,2899739135728452644,4465186226796987359,7511432776097455944,3995644042133257733,7374789385637459200,18123575239156270047,9502313739545790525,7410183088204218381,4464851555266584429,665960136436012536,38425592807546733,9502323123012845040,10655235320238198541,7583487363016900083,4463127859027328496,4632396277731221385,17312435828826367218,10655239651160209725,18344250956618654972,738009809520816194,17312298620795674404,4463137757861257444,16068882657186828074,16954664120793318563,9502467222513732491,10040448632139675826,13309143910873692337,376270104]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_4 : List (List Nat) := [[w6,w44,w1,w2,w4,w0,w3],[w44,w1,w2,w5,w24,w4,w0,w3],[w36,w44,w1,w2,w5,w4,w0,w3],[w44,w1,w2,w5,w0,w3,w9],[w8,w44,w1,w2,w5,w4,w0,w3],[w8,w44,w1,w2,w5,w0,w3],[w44,w1,w2,w5,w4,w0,w3,w12],[w17,w44,w1,w2,w5,w4,w0,w3],[w198,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w251,w3],[w224,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w158],[w47,w11,w1,w2,w5,w4,w0,w3],[w19,w47,w1,w2,w5,w4,w0,w3],[w15,w47,w1,w2,w5,w4,w0,w3],[w47,w1,w28,w2,w5,w4,w0,w3],[w47,w1,w2,w5,w71,w4,w0,w3],[w53,w47,w1,w2,w5,w4,w0,w3],[w56,w47,w1,w2,w5,w4,w0,w3],[w47,w1,w14,w2,w5,w4,w0,w3],[w47,w1,w2,w5,w4,w0,w31,w3],[w32,w47,w1,w2,w5,w4,w0,w3],[w21,w47,w1,w2,w5,w4,w0,w3],[w47,w1,w2,w5,w4,w0,w3,w51],[w46,w47,w1,w2,w5,w4,w0,w3],[w47,w1,w2,w26,w5,w4,w0,w3],[w47,w1,w2,w5,w4,w0,w25,w3],[w22,w47,w1,w2,w5,w4,w0,w3],[w30,w47,w1,w2,w5,w4,w0,w3],[w47,w1,w2,w5,w4,w0,w3,w7],[w47,w1,w2,w4,w0,w3,w7],[w6,w47,w1,w2,w5,w4,w0,w3],[w6,w47,w1,w2,w4,w0,w3],[w47,w1,w2,w5,w4,w0,w3,w12],[w17,w47,w1,w2,w5,w4,w0,w3],[w199,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w301,w3],[w1,w302,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w397],[w67,w1,w28,w2,w5,w4,w0,w3],[w67,w1,w2,w5,w71,w4,w0,w3],[w53,w67,w1,w2,w5,w4,w0,w3],[w56,w67,w1,w2,w5,w4,w0,w3],[w67,w1,w14,w2,w5,w4,w0,w3],[w67,w1,w2,w5,w4,w0,w31,w3],[w32,w67,w1,w2,w5,w4,w0,w3],[w21,w67,w1,w2,w5,w4,w0,w3],[w67,w1,w2,w5,w4,w0,w3,w51],[w46,w67,w1,w2,w5,w4,w0,w3],[w67,w1,w2,w26,w5,w4,w0,w3],[w67,w1,w2,w5,w4,w0,w25,w3],[w22,w67,w1,w2,w5,w4,w0,w3],[w30,w67,w1,w2,w5,w4,w0,w3],[w67,w1,w2,w5,w4,w0,w3,w7],[w67,w1,w2,w4,w0,w3,w7],[w6,w67,w1,w2,w5,w4,w0,w3],[w6,w67,w1,w2,w4,w0,w3],[w67,w1,w2,w5,w4,w0,w3,w12],[w17,w67,w1,w2,w5,w4,w0,w3],[w19,w11,w1,w2,w5,w4,w0,w3],[w19,w11,w2,w5,w4,w0,w3],[w19,w1,w2,w5,w4,w0,w3],[w276,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w257,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_4 : LevelN true s26_T 7 s26_d_7_4 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 944 [7052948618040727126,4052666432719337211,7963454227071122934,7861958105004710742,16096273194708496493,16068904647418893987,15797672442256914595,18281381784895478683,17830928874684659773,13670322308359641922,15479404288443760118,7873123583136513526,17543543901860594735,3405559918076228418,12347650941646861236,14428964438673435500,12950866880529618645,16099644825891894202,11808379115365486739,4467188058732879629,8575753383737061512,6968158650336503904,17733836072482496357,8663586423187057469,5421754927018156144,3680275455005799391,4910894422981212243,3674998271837081954,3823372138232626677,17532781266158072799,5833229409451237200,4463101548841733939,17528645701026142171,18425315700163993444,2248251626871594753,4465090813683053360,10033448345033252620,12961143389922210616,14114048401791726457,17543059017501213555,3977299436788636477,2793321553398587204,5243279872054517507,17542156314428253043,17470496761591333389,3804483905335245885,4450646340815234103,14114060450169872167,16073683193673512511,16081577945901953235,3703317749263156179,10624859945622750743,1240155923707846417,16103623760178238431,5448991300319131859,13492214160229475065,139646752384884629,17946417480397298005,17977098246784265533,10177554750934884097,13430040247892000243,13449680595387760112,12875985605142330864,18040080876900592559,1011990635381902141,4463101324074617770,3709768535262115084,8575825157321380831,16098226231593550880,17734618300624621795,16419952596769517117,9399138729792099172,17718250644961772098,15596936599595871805,8102072365858750525,15607984539582976,16419941601659207157,5899768353706098170,7017222996568057687,2519515717426425649,16419881235966292791,17167141239710277517,17365385315268764704,17381395637739851581,2609559110033616445,17311876834039643632,3963835341671190333,4621891704402604068,2594793831509474800,1170441060080369136,17572777413080727024,499686186606870012,17372919233325850935,350999630698270269,11435967353394093825,4465704125778229579,5616298051076552110,13369850622277826864,351001515903558391,5617713104404176997,795768182020220512,16420018824150711083,11899339450685317030,4463682007791701515,521211413441021390,5618012516370613471,794004629611667344,17296228321474414398,351245921302401101,5197295896626286079,4068852961967745092,6655194385188933635,5619171964535200989,17587927791327638065,0]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_5 : List (List Nat) := [[w400,w11,w1,w2,w5,w4,w0,w3],[w401,w11,w1,w2,w5,w4,w0,w3],[w169,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w297,w4,w0,w3],[w402,w11,w1,w2,w5,w4,w0,w3],[w133,w11,w1,w2,w5,w4,w0,w3],[w133,w1,w2,w5,w4,w0,w3],[w1167,w11,w1,w2,w5,w4,w0,w3],[w1168,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w4,w0,w3,w148],[w1,w2,w5,w4,w0,w3,w148],[w110,w11,w1,w2,w5,w4,w0,w3],[w110,w1,w2,w5,w4,w0,w3],[w11,w2,w5,w4,w0,w52,w3],[w11,w2,w5,w4,w0,w3,w41],[w15,w11,w1,w2,w5,w4,w0,w3],[w15,w11,w2,w5,w4,w0,w3],[w11,w1,w28,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w71,w4,w0,w3],[w53,w11,w1,w2,w5,w4,w0,w3],[w56,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w45,w2,w5,w4,w0,w3],[w50,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w14,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w4,w0,w31,w3],[w32,w11,w1,w2,w5,w4,w0,w3],[w21,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w4,w0,w3,w51],[w46,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w54,w5,w4,w0,w3],[w48,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w26,w5,w4,w0,w3],[w11,w1,w2,w5,w4,w0,w25,w3],[w22,w11,w1,w2,w5,w4,w0,w3],[w30,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w4,w0,w3,w7],[w11,w1,w2,w4,w0,w3,w7],[w6,w11,w1,w2,w5,w4,w0,w3],[w6,w11,w1,w2,w4,w0,w3],[w11,w1,w2,w5,w24,w4,w0,w3],[w36,w11,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w0,w3,w9],[w8,w11,w1,w2,w5,w4,w0,w3],[w8,w11,w1,w2,w5,w0,w3],[w11,w1,w2,w5,w4,w0,w3,w12],[w17,w11,w1,w2,w5,w4,w0,w3],[w1,w28,w2,w5,w4,w0,w52,w3],[w1,w2,w5,w71,w4,w0,w52,w3],[w53,w1,w2,w5,w4,w0,w52,w3],[w56,w1,w2,w5,w4,w0,w52,w3],[w1,w45,w2,w5,w4,w0,w52,w3],[w50,w1,w2,w5,w4,w0,w52,w3],[w1,w14,w2,w5,w4,w0,w52,w3],[w21,w1,w2,w5,w4,w0,w52,w3],[w1,w2,w5,w4,w0,w52,w3,w51],[w46,w1,w2,w5,w4,w0,w52,w3],[w1,w2,w54,w5,w4,w0,w52,w3],[w48,w1,w2,w5,w4,w0,w52,w3],[w1,w2,w26,w5,w4,w0,w52,w3],[w30,w1,w2,w5,w4,w0,w52,w3],[w1,w2,w141,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w52,w3,w7],[w1,w2,w4,w0,w52,w3,w7],[w6,w1,w2,w5,w4,w0,w52,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_5 : LevelN true s26_T 7 s26_d_7_5 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 705 [1503999767285419506,16100735841941189190,7025982614801348498,16109743036995908319,1504026421080488468,6954069432331419132,5255707891263673567,17654409844614374466,16203781301102633293,16095905612466878051,16083002943121256740,5618719781861323812,18208070023162874722,2656983602313917005,2604635069151575225,16126242312684354740,5619567882921622308,16093372337039102146,18210064162288958756,8313950732090667597,14659865442046500663,17303759886688562990,17668992447241204557,613419698391835469,6124988905802649072,807516299583960287,16093715182806682571,25373291897027636,16128320399558073525,17955571284334644788,17056762924249710738,16074558675175624177,3768941910312493636,16077943363500040004,17889668842135692868,5617285256995725056,14145225954880779428,4768824783562207810,17583546034604077171,5616028334967362893,1095867787535925793,5616023937994804720,5617190866063074385,5616698255192940389,13064365561638417045,16076358492633191647,18398575630361763156,8164445998912289581,14640622279681147615,16079625218747729519,17393047329677833060,17420290528444013357,16069492118222008653,18352977061975496036,17898676041927309629,6692434784102094413,10058710299225877323,17373590898008175916,16162844245140162125,16595198811623377803,14629747673840733131,8421556982798378207,16139544224489028338,17741734978259907731,16097921109682243405,18098661714688784484,13054839796813933563,17315766849251269820,5616049240466705179,8421598597139980082,13677455018269146297,7740324562494276553,10542352030946632927,69063334957473739,13084046585844731767,13600220053423476221,12055569664878510332,16082371633908551627,68529520883219316,17298299015742836211,12808736199637524224,14605777082706033909,10655266227104762706,13452556512145570486,9224583641922753004,15154032549115360479,4825411218977858783,1751319987794272022,4057162731387482415,17895138817628996831,17312532193700243533,8305368123331217485,5441719727154917380,974148894596812274,17294740559540257284,670455808564590669,4129223154580165855,16097030689115730912,16091757376384795780,5617820061594379412,5618122747433317977,11046758779291480409,3209812349338300432,8905791208384318347,16093851680086199693,470993367219640980,618364334820118000]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_6 : List (List Nat) := [[w6,w1,w2,w4,w0,w52,w3],[w1,w2,w5,w24,w4,w0,w52,w3],[w1,w2,w5,w0,w52,w3,w9],[w8,w1,w2,w5,w4,w0,w52,w3],[w8,w1,w2,w5,w0,w52,w3],[w17,w1,w2,w5,w4,w0,w52,w3],[w403,w1,w2,w5,w4,w0,w3],[w11,w1,w2,w5,w4,w0,w3],[w19,w1,w2,w35,w5,w4,w0,w3],[w19,w1,w35,w5,w4,w0,w3],[w1,w35,w5,w4,w0,w3],[w19,w1,w37,w2,w5,w4,w0,w3],[w19,w1,w37,w5,w4,w0,w3],[w1,w37,w5,w4,w0,w3],[w19,w1,w2,w5,w225,w4,w0,w3],[w19,w1,w2,w103,w5,w4,w0,w3],[w1,w2,w103,w5,w4,w0,w3],[w19,w1,w2,w5,w85,w0,w3],[w19,w1,w2,w5,w40,w4,w0,w3],[w19,w1,w2,w5,w40,w0,w3],[w1,w2,w5,w40,w0,w3],[w19,w1,w2,w5,w4,w0,w3,w70],[w1,w2,w5,w4,w0,w3,w70],[w305,w1,w2,w5,w4,w0,w3],[w19,w20,w2,w5,w4,w0,w3],[w15,w19,w1,w2,w5,w4,w0,w3],[w19,w1,w28,w2,w5,w4,w0,w3],[w19,w1,w2,w5,w71,w4,w0,w3],[w19,w53,w1,w2,w5,w4,w0,w3],[w19,w56,w1,w2,w5,w4,w0,w3],[w19,w1,w45,w2,w5,w4,w0,w3],[w19,w50,w1,w2,w5,w4,w0,w3],[w19,w1,w14,w2,w5,w4,w0,w3],[w19,w21,w1,w2,w5,w4,w0,w3],[w19,w1,w2,w5,w4,w0,w3,w51],[w46,w19,w1,w2,w5,w4,w0,w3],[w19,w1,w2,w54,w5,w4,w0,w3],[w19,w48,w1,w2,w5,w4,w0,w3],[w19,w1,w2,w26,w5,w4,w0,w3],[w19,w30,w1,w2,w5,w4,w0,w3],[w19,w1,w2,w5,w4,w0,w3,w7],[w19,w1,w2,w4,w0,w3,w7],[w6,w19,w1,w2,w5,w4,w0,w3],[w6,w19,w1,w2,w4,w0,w3],[w19,w1,w2,w5,w24,w4,w0,w3],[w19,w1,w2,w5,w0,w3,w9],[w8,w19,w1,w2,w5,w4,w0,w3],[w8,w19,w1,w2,w5,w0,w3],[w17,w19,w1,w2,w5,w4,w0,w3],[w1,w39,w5,w4,w0,w3],[w72,w1,w5,w4,w0,w3],[w1,w2,w77,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_6 : LevelN true s26_T 7 s26_d_7_6 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1049 [10198768578381963702,12804509659578031899,15623191666703380914,15658441467747218888,4003129757169259743,15803410083707412443,16074175205221325723,13679922284955350676,10199897993687653837,221512909022761717,12335693027242298864,16116996518562123251,13453864738907404340,10176916054900339141,386281356367977613,9599267991583998544,2201415832395776088,3995644042133244040,576470164132640000,11880294378758007984,5618322233805299490,9630067653373458576,9774182780484625631,16107275408508603896,5618487893187070628,11880454370512658362,6043796562505571918,17816205984173908215,17888263602994208736,5619899565041049568,5616469082124009227,13033280929368344619,8885028896573705716,9509138993901336639,5619002357574399807,5245371920764321723,13033376974555991538,17889041949869268878,17455820267140479821,4345396142860147789,1119307202042919048,14186176433331953540,1102306525710142967,1097820527613263348,1119320764069127156,2598467368637142004,5616621109048041438,4601638649174745020,958703516735262201,17907109125103408351,5617067215107473187,16107474965948063565,1800118193493083860,13857005221655170550,5618347240620205279,16095892489085706141,2606410866833094995,15339067916615628388,17099594790551848300,4201287256307127519,14186298479168955615,15963524410713104257,17907279142741575811,15196516363905031693,3192481097879277053,5618393388191112503,16135075819841445706,10003866451076678596,9601539049114863581,17790590024148372728,18216840559868214861,18216880370321686573,10017376792141079869,18006763281515007224,16492109602585108307,9866909534920789500,5616257975355172063,17907144307500203807,17644909061306531661,16380708900769320437,5618332839151881715,5618984766277548191,17692477232785973068,15009926794987810637,13068548152465552607,5617622561815937628,8312620262153280751,9832202814997132511,2901523416845124869,9836768096876368226,9454426743719626844,13784937953947344776,423074885641195016,6680390783028190706,5620392141077372408,6698224416812642204,5618292367487426034,18027751382220022958,3396884550741311053,16131208173457395187,10516543443753191941,6769684699814946015,17645206626336254160,5513777271733284957,2645950538237079794,5618890505402055951,9301585802367879183,5618644212714135026,6769944115618832159,16075670741633677361,17488848683461898676,17644998833096084557,15874612219714555378,5617313506170631967,8925375734529318892,16073775739194111199,16106866641469306133,16135194933966192132,14186140211057964468,6795352290684624799,12632022518121582073,6770411922890481500,10079141698264306049,11627720042636238731,6770706145981699551,1589011965523494593,17753574521322802017,14273560753057747293,13593234954509110773,17489382669215813119,16072796413636517197,6654299037457426148,423086696805823836,17497856241642620354,16069509770576344850,17991897009622466853,5617054938937743949,7712746362120412028,14250817476921450347,15934401749039570261,16130727289006794207,15406187353657430789,17884961660940439005,4455035525192985421,3973827859800466911,18293014918619260127,17424045287567724877,5617599265910864717,18252512817906376541,12760069203730730411,16108632993460779706,11479103839098764468,10546865042969457376,18248537286459252288,16128056553115726429,242620572018540069,17525158867975091679,17669274814486273889,6770658325248221139,6770634085060960115,16006321262065737619,16119503742299930080,6772910125051935797,17385547350701105139,4558872022236472413,4567879255741193715,5034870855419507707,5034800062619999736,15997117942885277178,16088252392308339169,6773209192499903813,17462108750542659333,1465323123850032477,4969253656272917983,9610109128068625983,11915950940692764127,1677415903]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_7 : List (List Nat) := [[w43,w1,w2,w5,w4,w0,w3],[w43,w1,w2,w4,w0,w3],[w66,w1,w2,w5,w0,w3],[w1,w2,w5,w4,w0,w3,w18],[w1,w2,w5,w4,w0,w18],[w15,w20,w2,w5,w4,w0,w3],[w20,w1,w28,w2,w5,w4,w0,w3],[w20,w1,w2,w5,w71,w4,w0,w3],[w53,w20,w1,w2,w5,w4,w0,w3],[w56,w20,w1,w2,w5,w4,w0,w3],[w20,w1,w45,w2,w5,w4,w0,w3],[w50,w20,w1,w2,w5,w4,w0,w3],[w20,w1,w14,w2,w5,w4,w0,w3],[w20,w1,w2,w5,w4,w0,w31,w3],[w32,w20,w1,w2,w5,w4,w0,w3],[w21,w20,w1,w2,w5,w4,w0,w3],[w20,w1,w2,w5,w4,w0,w3,w51],[w46,w20,w1,w2,w5,w4,w0,w3],[w20,w1,w2,w54,w5,w4,w0,w3],[w48,w20,w1,w2,w5,w4,w0,w3],[w20,w1,w2,w26,w5,w4,w0,w3],[w20,w1,w2,w5,w4,w0,w25,w3],[w22,w20,w1,w2,w5,w4,w0,w3],[w30,w20,w1,w2,w5,w4,w0,w3],[w20,w1,w2,w5,w4,w0,w3,w7],[w20,w1,w2,w4,w0,w3,w7],[w6,w20,w1,w2,w5,w4,w0,w3],[w6,w20,w1,w2,w4,w0,w3],[w20,w1,w2,w5,w24,w4,w0,w3],[w36,w20,w1,w2,w5,w4,w0,w3],[w20,w1,w2,w5,w0,w3,w9],[w8,w20,w1,w2,w5,w4,w0,w3],[w8,w20,w1,w2,w5,w0,w3],[w20,w1,w2,w5,w4,w0,w3,w12],[w17,w20,w1,w2,w5,w4,w0,w3],[w1,w28,w2,w5,w4,w0,w3,w41],[w1,w2,w5,w71,w4,w0,w3,w41],[w53,w1,w2,w5,w4,w0,w3,w41],[w56,w1,w2,w5,w4,w0,w3,w41],[w1,w45,w2,w5,w4,w0,w3,w41],[w50,w1,w2,w5,w4,w0,w3,w41],[w1,w14,w2,w5,w4,w0,w3,w41],[w1,w2,w5,w4,w0,w31,w3,w41],[w32,w1,w2,w5,w4,w0,w3,w41],[w21,w1,w2,w5,w4,w0,w3,w41],[w1,w2,w54,w5,w4,w0,w3,w41],[w48,w1,w2,w5,w4,w0,w3,w41],[w1,w2,w26,w5,w4,w0,w3,w41],[w1,w2,w5,w4,w0,w25,w3,w41],[w22,w1,w2,w5,w4,w0,w3,w41],[w30,w1,w2,w5,w4,w0,w3,w41],[w1,w2,w129,w5,w4,w0,w3],[w1,w2,w5,w24,w4,w0,w3,w41],[w36,w1,w2,w5,w4,w0,w3,w41],[w1,w2,w5,w4,w144,w0,w3],[w183,w1,w2,w5,w4,w0,w3],[w416,w15,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w417,w5,w4,w0,w3],[w418,w15,w1,w2,w5,w4,w0,w3],[w15,w1,w291,w2,w5,w4,w0,w3],[w61,w15,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w419,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_7 : LevelN true s26_T 7 s26_d_7_7 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1107 [1252976169419284960,17734618345486897807,17790052431814448477,1611714748875208029,17538670416735133174,16097384453199906397,16097947403359839845,17898957917107740773,16000479850518713949,14293860273968866783,18403361632831759839,8493533114690111325,8493756957526577650,17687289277569819380,18239546568336172893,3594103371996301149,6772815925263851454,8493744220911558583,1755823887523208702,6769901861516510687,17763849875859849032,9646679583388301405,14437972532821253625,16743817741062110783,9646477326923206207,16081301221407284735,14093415977688678805,1555394532651654642,1093277834386431478,17494397539567137483,17544500085317736797,6772452725414410589,17316305781044030681,16071761572537559389,16118659108912886181,6770499993265370021,11952424072256020330,14582087858336194041,16887933066573576975,17417072373839930847,16090057395020966749,6771080535958484405,6772023624652754827,18209706664171081643,10799609220334345053,1958485902111759868,6771495191917413855,2174206180156825746,4756581718071297503,16815873067350947346,960919365136604973,18191692160800513796,16068927436918618461,16091632798305101253,16083196864061654981,11253918289792728437,11267431287600471536,2261128879365866975,16070199880721063417,7340801825412615365,15879112281550615419,18250238410783219184,4616457511794886237,1141202902260327456,16071311486977793535,18331304098922647493,11952348137114689313,2688073997607631317,17307322776332656420,18589265485043805,8493530915484587487,8969584904071270640,18036660724907237156,6768981018949924957,6187704005068451885,16089212994674187763,17344309918892511381,18205202497661848925,6146128445890448,2032776764001277407,18099925524477335007,1212416062241356845,11952369096715100512,16128056534593635534,7520442657028382261,14042151046180267231,15411209476678442492,578235317090082298,16135379262843528671,991600729273530245,17464392925512209039,16100915562662610399,17308985990255081605,17848440281969136733,6768928182530709597,17360635461516845021,16135143246598503773,13340891301830766901,13311098844032853944,5963542805542112092,17358526127149725877,14033504369443020381,15411052034361548274,17301472903965302543,17345070132935730013,13817852156815849565,16076529460311842289,6769396661612144101,13317622178827410286,3106106275436409266,18022013774724351455,6769686176432113757,423072400551980105,17673777793117315778,17542495830284391773,16564096896428968797,68340033011998200,17750339128516752863,15834930849364002653,15808582418710507823,17779575498777533403,6769866677001352541,10799399751910415191,8607803103176213191,12741492304497676251,17658381232244650477,5832949755062004816,278763513675171087,17894454454031693279,1105798494460012381,12969907308399550261,6597117393364822842,17706670185301089451,13354825717413287005,13454352013611367091,5963550502123514716,14124941129130257909,6771801816257393122,16129745401140338597,6771163989126372501,6769180578161578190,8493706837496291235,421471387884945913,6768913058207233503,17311841322156835375,17294490376225115997,6770686054126022493,12636520030951301007,200968691821847887,6768915133026491888,4683451000707960799,17295756768959131650,17591095801148280941,288301217179709549,11310235069037479647,17294954308135477058,3859705768115667053,16068868971457601280,495114903874304774,103018771490303485,3561769060365594096,22920377772633585,28553689741844225,6915300828649183,361708551544641247,17716989565429042672,6563679146377424903,7140140276814075500,1648248666676708972,9157752084301442557,2800958759709601267,4786753778032246834,30949208454661384,16132014748729804511,175067777151580438,14684919025607386847,4936517304059739317,3713067823943524996,1183869323195041024,1327987694972726776,16080085720706172360,5805969248452814118,17881225053085247199,10551358599383204466,15118634479526534948,2801074208434171379,7901438408218]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_8 : List (List Nat) := [[w420,w15,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w128,w5,w4,w0,w3],[w1,w2,w128,w5,w4,w0,w3],[w1169,w15,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w1170,w4,w0,w3],[w110,w15,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w145,w3],[w1,w2,w5,w4,w0,w145,w3],[w305,w15,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w4,w82,w0,w3],[w1,w2,w5,w4,w82,w0,w3],[w15,w1,w28,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w71,w4,w0,w3],[w15,w53,w1,w2,w5,w4,w0,w3],[w15,w56,w1,w2,w5,w4,w0,w3],[w15,w1,w45,w2,w5,w4,w0,w3],[w15,w50,w1,w2,w5,w4,w0,w3],[w15,w1,w14,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w31,w3],[w15,w32,w1,w2,w5,w4,w0,w3],[w15,w21,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w54,w5,w4,w0,w3],[w15,w48,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w26,w5,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w25,w3],[w15,w22,w1,w2,w5,w4,w0,w3],[w15,w30,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w24,w4,w0,w3],[w15,w36,w1,w2,w5,w4,w0,w3],[w15,w1,w2,w5,w4,w0,w12],[w172,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w104,w3],[w226,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w86],[w21,w1,w28,w5,w4,w0,w3],[w1,w28,w2,w4,w0,w3,w7],[w6,w1,w28,w2,w4,w0,w3],[w1,w28,w2,w5,w24,w4,w0,w3],[w36,w1,w28,w2,w5,w4,w0,w3],[w1,w28,w2,w5,w0,w3,w9],[w8,w1,w28,w2,w5,w4,w0,w3],[w8,w1,w28,w2,w5,w0,w3],[w1,w28,w2,w5,w4,w0,w3,w12],[w17,w1,w28,w2,w5,w4,w0,w3],[w192,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w71,w4,w0,w3],[w1,w2,w5,w252,w4,w0,w3],[w253,w1,w2,w5,w4,w0,w3],[w1171,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w71,w24,w4,w0,w3],[w36,w1,w2,w5,w71,w4,w0,w3],[w1,w2,w5,w71,w0,w3,w9],[w8,w1,w2,w5,w71,w4,w0,w3],[w8,w1,w2,w5,w71,w0,w3],[w1,w2,w5,w71,w4,w0,w3,w12],[w17,w1,w2,w5,w71,w4,w0,w3],[w102,w2,w5,w4,w0,w3],[w49,w1,w2,w5,w4,w0,w3],[w49,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_8 : LevelN true s26_T 7 s26_d_7_8 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1055 [7044313649103369926,6940149964533933791,2361539678265103327,2801072269658842148,12031205246187667549,14443874632106619871,238125798234672629,17320339350043371231,9622094762589876845,15623375665056187653,9860868016290622968,3954103071935925640,16083319602685373937,17308705026840956148,6011741680154526573,17656141197463664351,6772891429892359021,17733265339527086672,8299056708733346669,16101445561969555167,3809812381352984118,17666495501448469680,16074593856379421805,206941754666394182,16079335969333210623,84211537395185222,16089469069278332639,5106926897786124870,3334598677585105660,4616998808917668644,10588600532730926815,17303994524282220018,17678156842785523053,16110210769542735213,7922521109728004182,16124414919156621221,4964495099097465106,17551361132276519666,17398274186897458797,17731990130729625197,6225909161496888941,7922138950118191839,7924759602433286022,15451276870299344822,17435243885347366623,5942182024463714157,16084382279332752883,7923369823393673270,9758724026548019047,17362341902295856863,11167726088603281261,17313771573051598559,18325673603894280346,8565596206070554540,2306443710980550667,17906950793877209092,5928672144555104109,16082088131437749794,7926184570224767477,3310753128739430152,9718703390746402609,1470007337252161539,8323593765587967764,2483856100087003251,17294461245109755781,2555568562280503405,7072261572349321042,16748321344982642166,4408447972156606175,2625018081117557727,7288269099629486624,4984732899484030509,15246618973027825131,7924164281006240466,2599216449239263416,3338257271388037362,7922422654509068068,10871559130893967209,14937116115178403001,10932405293063695867,15404683423188967243,4929592164847669970,6077248629114285357,9718516624688178502,11964763582473644896,3271258671150558710,15534849341886994143,17732698324397400786,2604181667974076781,3312883173030878107,3430605187638812529,17993717656151259571,3258756695181355117,7753935182833341741,15577813640292535963,9437344893659640530,8588980932615614253,9436645520319939315,6582899733154871343,12710248233385333471,13224502939052880117,4277103336604855797,2892105742706216539,7922668945140786911,2307039570652749626,7924227876184355586,4923638217731601738,4905629860543913745,9974901045780442609,12760570071195258658,16076063821863690593,8139991718085073574,4774109891323446495,11127815310174929986,12024552103717648243,17296349719247118173,3995557227959290733,17370740382952715588,16085571383301483117,1104583998881924166,15739503966047774039,8138304960790454152,17597453663277641969,3967543101151804269,7740414997325864772,17778275551051226075,8139992010745065378,17684276113091503839,16114714520837361520,17802627047440317110,3402315292342502306,11743751529091513146,12949461584550864607,17802548117824132021,4268125965523541872,5210021414292123893,13177326739648067295,13177424885892578830,17421857919057977119,7922613357607612280,7923924634675109692,2306443853508829020,17908358168760747072,6288959723902696557,4540745269953565154,1751328804801822192,6769261449580185055,7922133096500485967,1288799623926177692,7921901030903045918,15483371593279135708,16081630727323348464,11392385303140627414,16069958198602553055,15483098378602280662,4540747550588497399,5624924851760625]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_9 : List (List Nat) := [[w1,w2,w5,w76,w0,w3],[w1,w2,w5,w4,w0,w218,w3],[w1,w2,w5,w254,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w177],[w6,w53,w1,w2,w4,w0,w3],[w53,w1,w2,w5,w24,w4,w0,w3],[w36,w53,w1,w2,w5,w4,w0,w3],[w53,w1,w2,w5,w0,w3,w9],[w8,w53,w1,w2,w5,w4,w0,w3],[w8,w53,w1,w2,w5,w0,w3],[w53,w1,w2,w5,w4,w0,w3,w12],[w17,w53,w1,w2,w5,w4,w0,w3],[w227,w1,w2,w5,w4,w0,w3],[w1,w2,w75,w5,w0,w3],[w1,w2,w5,w4,w0,w165,w3],[w1,w2,w171,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w97],[w56,w1,w14,w5,w4,w0,w3],[w56,w1,w2,w4,w0,w3,w7],[w6,w56,w1,w2,w4,w0,w3],[w56,w1,w2,w5,w24,w4,w0,w3],[w36,w56,w1,w2,w5,w4,w0,w3],[w56,w1,w2,w5,w0,w3,w9],[w8,w56,w1,w2,w5,w4,w0,w3],[w8,w56,w1,w2,w5,w0,w3],[w56,w1,w2,w5,w4,w0,w3,w12],[w17,w56,w1,w2,w5,w4,w0,w3],[w2,w91,w5,w4,w0,w3],[w42,w1,w2,w5,w4,w0,w3],[w42,w2,w5,w4,w0,w3],[w215,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w245,w3],[w309,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w111],[w21,w1,w45,w5,w4,w0,w3],[w1,w45,w2,w26,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_9 : LevelN true s26_T 7 s26_d_7_9 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1052 [17429808074819834338,16113982762924348493,10695475126436558789,3588645398087869551,7923079910323052350,1860795092090413037,1445958816880453343,3345601914638622484,17895122448486229727,6804358994341482093,7922132191486550304,16104430217131946862,16117941036493265126,16076393676834469520,5932052180082035686,4985754255109452049,17545152095713293071,16082634536884887149,1661584758907310054,12817600847532962527,7924583680716795377,7924665233439809869,17685193669095584205,17349800015820706096,17381416397429693805,7922448518875131757,3993969329738556239,17994610353364507547,11205793390830529645,16636186172245785135,8299908666936725337,15194968593607400311,17523280710233339579,3671295092497518384,4032655858565444399,17543553368964492786,4176771288774079282,13093568506949383003,18142433732375375354,17705637344307813741,17514317423503425133,4255439010315236656,12496914775519851279,2892980491849752507,13793947794106152671,13649837379637798623,145311753036494879,7924236672277377824,4925608544799946191,16140740531350094950,3595026938587901959,16099929824852571678,6772294396475735108,18178462752777584540,9094425850748003491,17791204204022532063,7207975912094492429,9077638260522813407,17889036196442005344,4920191423487126621,9075071172902921346,12717592739333005200,17895061975382886367,16176350093777424509,4910097622597389808,567264726811283748,16073767042272034303,1005454864185946647,11483603755862122264,4903090543000018765,7266071212609378271,6103033719501086541,9075729718010137933,12789647734342644625,2469169913630129656,16089145394136564802,16087457933846267415,9079001624130485527,10457066824780212994,16951687509766470635,15336183338922215391,13625605399250070356,5937192783991591470,2303273870205986402,7280033228347455073,17642378852756490207,1720369809027658109,8304963027733897150,3638332686113568275,567413812726539331,9075817780881847984,17675869131777195184,9077320868504870801,17778441912723529538,5570268813284143485,17643167726938957791,2249393272147276945,14087961061750202169,12370012214778600497,2030379547696891871,15336236115263490015,17561139914954661716,567378018752529021,2965584381145611766,1720272244532477428,12548119760538705728,2175291259645274079,18313852504875214815,16069826386354762365,1005208573346443575,16083265572226392911,1005771523836736752,5148847022988010063,9076270016727237855,16094442172908494707,2177653006462220051,18304282037034370271,5107010912734141533,13588343005749663999,16119366004921802275,16392524179506592823,17386110096873830367,2706439616613310296,17674340747902575582,5178955915585348733,13005826485516533240,16093880671935542671,16068955138877684807,4915527544794676807,6198498957467711110,9075565315589484018,6331887730652570389,17572186173249549155,2846875332279525153,16092907319153141543,2271862891331401303,4962781349309391410,6995904585235558414,6331943969322321780,3730526384810828378,6331960968615181583,16536639634856664845,11887204441876058658,15551043722898931187,4842351713743626599,16104052572820895703,9075917126633488999,16210658628191134774,17496754135128767986,1093908375462352253,3411052256447910653,18169736769175539957,15589316058301565]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_10 : List (List Nat) := [[w1,w45,w2,w5,w4,w0,w25,w3],[w22,w1,w45,w2,w5,w4,w0,w3],[w30,w1,w45,w2,w5,w4,w0,w3],[w1,w45,w2,w5,w4,w0,w3,w7],[w1,w45,w2,w4,w0,w3,w7],[w6,w1,w45,w2,w5,w4,w0,w3],[w6,w1,w45,w2,w4,w0,w3],[w1,w45,w2,w5,w4,w0,w3,w12],[w17,w1,w45,w2,w5,w4,w0,w3],[w310,w1,w2,w5,w4,w0,w3],[w1,w160,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w242,w3],[w1,w2,w311,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w243],[w50,w1,w14,w5,w4,w0,w3],[w50,w1,w2,w26,w5,w4,w0,w3],[w50,w1,w2,w5,w4,w0,w25,w3],[w22,w50,w1,w2,w5,w4,w0,w3],[w30,w50,w1,w2,w5,w4,w0,w3],[w50,w1,w2,w5,w4,w0,w3,w7],[w50,w1,w2,w4,w0,w3,w7],[w6,w50,w1,w2,w5,w4,w0,w3],[w6,w50,w1,w2,w4,w0,w3],[w50,w1,w2,w5,w4,w0,w3,w12],[w17,w50,w1,w2,w5,w4,w0,w3],[w79,w1,w2,w5,w4,w0,w3],[w190,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w146],[w1,w14,w5,w4,w0,w31,w3],[w1,w14,w5,w4,w0,w3,w51],[w1,w14,w2,w54,w5,w4,w0,w3],[w48,w1,w14,w2,w5,w4,w0,w3],[w1,w14,w2,w26,w5,w4,w0,w3],[w1,w14,w2,w5,w4,w0,w25,w3],[w22,w1,w14,w2,w5,w4,w0,w3],[w30,w1,w14,w2,w5,w4,w0,w3],[w1,w14,w2,w5,w4,w0,w3,w7],[w1,w14,w2,w4,w0,w3,w7],[w6,w1,w14,w2,w5,w4,w0,w3],[w6,w1,w14,w2,w4,w0,w3],[w1,w14,w2,w5,w24,w4,w0,w3],[w36,w1,w14,w2,w5,w4,w0,w3],[w1,w14,w2,w5,w0,w3,w9],[w8,w1,w14,w2,w5,w4,w0,w3],[w8,w1,w14,w2,w5,w0,w3],[w1,w14,w2,w5,w4,w0,w3,w12],[w17,w1,w14,w2,w5,w4,w0,w3],[w134,w1,w2,w5,w4,w0,w3],[w1,w2,w54,w5,w4,w0,w31,w3],[w48,w1,w2,w5,w4,w0,w31,w3],[w1,w2,w26,w5,w4,w0,w31,w3],[w30,w1,w2,w5,w4,w0,w31,w3],[w1,w2,w166,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w31,w3,w7],[w1,w2,w4,w0,w31,w3,w7],[w6,w1,w2,w5,w4,w0,w31,w3],[w6,w1,w2,w4,w0,w31,w3],[w1,w2,w5,w24,w4,w0,w31,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_10 : LevelN true s26_T 7 s26_d_7_10 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1168 [17827463203953387487,9075336151341041277,2785051899851457174,7017872649894180644,2873141675918488300,9547050907858140671,2735230832802206027,7484867905807965985,16074329985039774589,16090037194851661879,17631890831172148242,9028410310960829821,17371709051562387423,7484783891450685053,15544726609683011540,16081624053992372183,16078833579190280311,7883515554077698631,12876486084994889695,17487955330819678112,13005818176236106621,3102430031278713643,6331827316010955023,17488234782197120348,17858972346748851837,2672461951382012797,16079886639424855848,9076778835814249591,1252131556769128275,8637772235403327270,3766440225395957589,8637753993270867011,5327924926339064312,8585059869154074468,7743903663938037858,15527834498254107717,17606809012041907702,8248382594161375101,1764831095353120372,16106354616105595443,254417100781605511,4789338584830472818,1095879382331285332,17362282045151673855,1544154716277361395,6071996840318727232,17370268260166365455,17808133499443877392,16073622531561694992,4904213859530673031,9790623429139756068,1221111531203064393,16752824948907635999,17394300880665313039,10943476056104163197,9076006332739976689,5295658032936797753,17587936972890519361,8316316689834858877,15327921855396812985,1105220152838315927,6482817172951601393,18355977048322427883,17370361263547289360,16088713703145847056,839377515473824151,18427158025860454367,11605610754387655037,9019314822885276187,1222015356363111930,17357069500358283535,12141126119398828157,16090152197330782277,4679770270984961431,18989897543197184,1091337231246286676,1007561528140755492,14258151563959787320,1720133538221612543,9075590518607961900,9075500775768977930,2713382493295730490,7673558999970050878,7345616331078497878,12096502194358615542,9076256142172782073,14205798121340793018,7901529867030493384,14891116486286242145,6123345150811257032,4774084957409780308,9075909376781836098,5439772557751869227,17591741283200130884,4774083930912619389,10108531534396670549,11204377678029594508,1925252716255393586,16079083506827915842,17594921491026017207,4774655073534864253,16073711534533059620,9076073521546864807,9077203724620743377,13462583872946391834,6397580408314640308,15599893732975907147,13315108578692423499,2434159377192353268,16094877655817832415,17489107370311247559,7478191317330157949,16112892074283445035,16076491175602551495,12478114841429717671,10100263083165027115,9075515592035641311,16772164447234894824,14402320234309777185,15058011612450160123,2159955029897485122,17993773527569505126,16108420791193541245,1114624369344695975,13094180302467496383,14469801655405169081,10155897601974369784,8589528046633955087,3519527095746295219,13096203768995732315,15399414334338268666,8960943341553563066,17703693975457155269,2629009870654499709,18049849260898174943,249727752599766085,5000523846741086242,7924239210603490804,15555201657021587232,16088042970154892787,17813944205007337175,15555328632890035581,17322104169070165498,4910093903155219837,2455437288211709428,17113105212011700049,17113099037763796470,8876170393524575921,9169686078981138399,5443703557603589815,16978209743656105951,11347922602148882399,9114712696611909021,16046634331461507541,1629878603256593913,13117770195599351574,9195539540606443375,3106352462416445368,18135916327128512479,11316414516058449887,16708171934687014301,11384675378588974589,115]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_11 : List (List Nat) := [[w1,w2,w5,w60,w0,w3],[w1,w2,w5,w0,w31,w3,w9],[w8,w1,w2,w5,w4,w0,w31,w3],[w8,w1,w2,w5,w0,w31,w3],[w17,w1,w2,w5,w4,w0,w31,w3],[w211,w1,w2,w5,w4,w0,w3],[w135,w1,w2,w5,w4,w0,w3],[w1,w2,w188,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w292],[w32,w21,w1,w5,w4,w0,w3],[w32,w1,w2,w54,w5,w4,w0,w3],[w32,w48,w1,w2,w5,w4,w0,w3],[w32,w1,w2,w26,w5,w4,w0,w3],[w32,w30,w1,w2,w5,w4,w0,w3],[w32,w1,w2,w5,w4,w0,w3,w7],[w32,w1,w2,w4,w0,w3,w7],[w6,w32,w1,w2,w5,w4,w0,w3],[w6,w32,w1,w2,w4,w0,w3],[w32,w1,w2,w5,w24,w4,w0,w3],[w32,w1,w2,w5,w0,w3,w9],[w8,w32,w1,w2,w5,w4,w0,w3],[w8,w32,w1,w2,w5,w0,w3],[w17,w32,w1,w2,w5,w4,w0,w3],[w109,w1,w2,w5,w4,w0,w3],[w1,w191,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w130],[w46,w21,w1,w5,w4,w0,w3],[w21,w1,w2,w54,w5,w4,w0,w3],[w48,w21,w1,w2,w5,w4,w0,w3],[w21,w1,w2,w26,w5,w4,w0,w3],[w21,w1,w2,w5,w4,w0,w25,w3],[w22,w21,w1,w2,w5,w4,w0,w3],[w30,w21,w1,w2,w5,w4,w0,w3],[w21,w1,w2,w5,w4,w0,w3,w7],[w21,w1,w2,w4,w0,w3,w7],[w6,w21,w1,w2,w5,w4,w0,w3],[w6,w21,w1,w2,w4,w0,w3],[w21,w1,w2,w5,w24,w4,w0,w3],[w36,w21,w1,w2,w5,w4,w0,w3],[w21,w1,w2,w5,w0,w3,w9],[w8,w21,w1,w2,w5,w4,w0,w3],[w8,w21,w1,w2,w5,w0,w3],[w21,w1,w2,w5,w4,w0,w3,w12],[w17,w21,w1,w2,w5,w4,w0,w3],[w1172,w1,w2,w5,w4,w0,w3],[w1,w2,w54,w5,w4,w0,w3,w51],[w48,w1,w2,w5,w4,w0,w3,w51],[w1,w2,w26,w5,w4,w0,w3,w51],[w1,w2,w5,w4,w0,w25,w3,w51],[w22,w1,w2,w5,w4,w0,w3,w51],[w30,w1,w2,w5,w4,w0,w3,w51],[w1,w2,w244,w5,w4,w0,w3],[w1,w2,w5,w24,w4,w0,w3,w51],[w36,w1,w2,w5,w4,w0,w3,w51],[w1,w2,w5,w4,w107,w0,w3],[w161,w1,w2,w5,w4,w0,w3],[w298,w1,w2,w5,w4,w0,w3],[w1,w2,w293,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_11 : LevelN true s26_T 7 s26_d_7_11 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1128 [1431949165765892084,16077356524591529470,7924451938164835156,9076693427501326128,17909082746500015179,16708124261156371837,16399010215983218165,9077168821219851763,14822709627383576607,1097923226429406643,7781514210023961549,15981498471255206716,17565619220641686009,2447550401897553697,3977795434192183197,5728001603504644599,9940041558281150236,17706660369152859932,16708104461945105277,6177489368474829744,17879043671623835037,7297052918845302125,10339692120066881041,17591937504408392567,2461360037646596989,5783751631993659904,3310750137235142623,17356713594571710318,9078226465999157382,17861222787179863983,2373254000239894317,4905395476573445966,1192880529025326929,1359844133499342326,16078050153499495935,7019663578196223240,2617814621179534033,9075366841257161762,17592477274376172287,9263331626046349453,12722091293782116575,15555172256185464626,2380397668440309242,10037363094965509921,13237408359838637899,1246189617831299991,1029919336187234527,17501144217833375967,6995798372617945485,16081054753423755487,13465209690854912792,3137931141822198194,13091310293135002379,15566937363951267314,10229109476630330074,17995743898166157153,17993773591457156989,17702996278492471437,11178547775512999682,15767153985238654734,214712832585555402,3472054805382401522,6558068093589461215,13094433336277818283,15768682685289854387,10227927311305366362,1089378823317597600,17663120175729284622,16209656130788368781,5014440552347014367,10228906816469952479,1792381584466829233,17726213071689584126,1312644552905115197,17356666625378350369,16096754431974831719,18399139052722713640,6076553151365800589,14395801149220490740,2945209132668510567,11713290640857483209,10228288346782978642,12794150681410990770,3801757115077121314,4908124108307251827,16079083377475646322,17595327211203592119,2612892067991323533,16073887078704817218,4098065952460895016,17453945834384748017,17922284398378431373,5447024282174210445,8970188104074704268,3314285631656553301,17635731921992933158,14895155350091886733,17854583255077877703,1603922016853042061,17736175886951440225,16139691112074224525,15099990871371137592,14234800491371077115,6232405065340770247,16701608972712094715,4098085386397579073,17363573632018910716,17568006546164235330,17993051351296982049,8970205696260031984,7124480003726446421,16112538729281318388,14397180973958023432,8993966698821553655,8589530179102002447,3551333759521149683,12811913905022775068,4259452095222905530,8970142163986341691,12810936500999811525,10096644443629531589,10228313730257051428,8590072444696675746,2473119270282022387,4914892352632374341,3839564165810505951,16101650656680428647,10230577002980845640,4927572705639528612,16088007771533625567,15776207213582745160,3342760952210518116,8589565755206681893,7121636122830006371,16088421320158555437,16101324753142502744,10228874477803796312,16070344164417003413,5913611102576380760,10230569626510967890,17823241212271561972,10111185089746216333,9607658796322130060,17663773337240080738,16106073520526455975,15769500940083318872,8313950920041999754,5032084257268621111,16089740766491910740,3310776899731323120,2172183138826913346,7149032808028776671,5576816728225668968,77]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_12 : List (List Nat) := [[w1,w2,w5,w4,w0,w185,w3],[w1,w2,w5,w4,w186,w0,w3],[w46,w1,w2,w54,w5,w4,w0,w3],[w46,w48,w1,w2,w5,w4,w0,w3],[w46,w1,w2,w26,w5,w4,w0,w3],[w46,w1,w2,w5,w4,w0,w25,w3],[w46,w22,w1,w2,w5,w4,w0,w3],[w46,w30,w1,w2,w5,w4,w0,w3],[w46,w1,w2,w5,w24,w4,w0,w3],[w46,w36,w1,w2,w5,w4,w0,w3],[w213,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w219,w3],[w313,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w126],[w1,w2,w54,w4,w0,w3,w7],[w6,w1,w2,w54,w4,w0,w3],[w1,w2,w54,w5,w4,w0,w3,w12],[w17,w1,w2,w54,w5,w4,w0,w3],[w159,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w299,w3],[w1,w2,w5,w443,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w237],[w6,w48,w1,w2,w4,w0,w3],[w48,w1,w2,w5,w4,w0,w3,w12],[w17,w48,w1,w2,w5,w4,w0,w3],[w1,w2,w26,w5,w1173,w4,w0,w3],[w108,w1,w2,w26,w5,w4,w0,w3],[w108,w1,w2,w5,w4,w0,w3],[w1,w2,w26,w5,w1174,w4,w0,w3],[w1175,w1,w2,w26,w5,w4,w0,w3],[w22,w1,w2,w26,w4,w0,w3],[w22,w1,w2,w5,w4,w0,w3],[w1176,w1,w2,w26,w5,w4,w0,w3],[w1,w2,w26,w5,w4,w0,w3,w88],[w1,w2,w5,w4,w0,w3,w88],[w173,w1,w2,w5,w4,w0,w3],[w1,w2,w26,w4,w0,w25,w3],[w1,w2,w26,w4,w0,w3,w7],[w6,w1,w2,w26,w4,w0,w3],[w1,w2,w26,w5,w24,w4,w0,w3],[w36,w1,w2,w26,w5,w4,w0,w3],[w1,w2,w26,w5,w0,w3,w9],[w8,w1,w2,w26,w5,w4,w0,w3],[w8,w1,w2,w26,w5,w0,w3],[w1,w2,w26,w5,w4,w0,w3,w12],[w17,w1,w2,w26,w5,w4,w0,w3],[w34,w1,w2,w5,w4,w0,w3],[w34,w2,w5,w4,w0,w3],[w92,w2,w5,w4,w0,w3],[w1,w63,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_12 : LevelN true s26_T 7 s26_d_7_12 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1108 [2452210447526538738,7500338326346737026,4051030256043807073,5016308676220651319,2667090711493795668,10228915961022784037,17755687217859951702,8958861573166495373,10228298393857159804,16096611146763801238,1322766223734075752,16613213227312385522,544357860325777218,1697278872473434210,7556885359000154642,5156044848878751218,17884470929595398367,8072460723829372557,8614814943832643441,11664131062191590901,17976363324504419825,4466412903731275661,2891452486621250311,10228080982019572772,1662699295783575495,17719287356599807111,8233758214924059981,17332348714340521745,9862646299153995917,8349618930921370419,9862761108201241393,3786950571318501124,10445592700070930703,8471540784240234742,17803630449578947963,16109646934829111184,17922412823537747848,5411225445718398861,14379423039219125227,1826508239138229753,7018597755930081209,7455242335021533407,13117761578217879057,7888300355481199295,7316343408364325087,7533951596912228950,16084390266523301941,4909230577033280392,9864376266896996098,3922069614814333151,17523815262640020981,17370943649702999373,10228218109869549709,1662130714702807288,4523645043715137303,1032695756124816657,8187811588460419295,1240586913395695985,1095313249450692085,16070700404398284602,1373901506724692838,3988833921870278417,16101274334569315119,11015673403740977048,10228993179615433093,9862621161164535449,1195950986962795294,3389984680703138015,10228098441962042107,1556239659299879849,2768755956182519558,5836686519800193604,5617789007078201567,11015780009529171825,1913450024805174780,1256810115498158303,1651916774899427551,12168544283947339249,8588754009182896230,2168027019195732243,6225286262332968646,17755124100521391638,10229012131109440141,5372224434218353334,6108405743131321542,16090440137807924726,10229019693587680424,16901428886868414938,5503634278294365250,3311487981989112031,1273582040001339144,11136823229875796191,13321414111420983519,16108031115945513315,8907755844154212248,6597198737214347643,6225493528942003393,7352845410916984454,5504825524383788027,1689778175945124063,16100919277168582967,4367325170763674242,14242879704042257563,16090370318814803646,1114536408347102376,14318536266756257466,11599600611410965700,8590115705926061900,12361804401628913907,3066382623038306831,14314936728477785003,10228718517991035833,1212810544531693371,12168551720149552630,3995538463247176029,6297967125557741184,3313561768791244463,14050156740128924070,17930483268381832159,1233870221846437649,18354666415421438175,16076880835107617677,3441581109326779080,10186571188458524156,1294442804571664671,16123726896721424865,18314133663056261527,1233940728150286097,17908784778741079966,10230428891922636738,16105188664761966508,7484734161121479880,13249354249678042616,9551563544417138828,15892633407088126175,6883456672127028721,2129623013077585395,2173036907989496671,5705284412021616113,9806110987464418546,7922138370664945119,4435475956520406950,5761496246716829169,9047158637778013682,2407440720392783]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_13 : List (List Nat) := [[w83,w1,w5,w4,w0,w3],[w6,w1,w2,w4,w0,w25,w3],[w1,w2,w5,w24,w4,w0,w25,w3],[w1,w2,w5,w59,w0,w3],[w1,w2,w5,w0,w25,w3,w9],[w8,w1,w2,w5,w4,w0,w25,w3],[w8,w1,w2,w5,w0,w25,w3],[w17,w1,w2,w5,w4,w0,w25,w3],[w155,w1,w2,w5,w4,w0,w3],[w22,w1,w1177,w2,w5,w4,w0,w3],[w22,w132,w1,w2,w5,w4,w0,w3],[w132,w1,w2,w5,w4,w0,w3],[w22,w1,w2,w1178,w5,w4,w0,w3],[w22,w1,w1179,w2,w5,w4,w0,w3],[w1,w2,w26,w5,w4,w0,w3],[w22,w1,w2,w5,w1180,w4,w0,w3],[w22,w1,w2,w5,w4,w0,w3,w95],[w1,w2,w5,w4,w0,w3,w95],[w162,w1,w2,w5,w4,w0,w3],[w22,w30,w1,w2,w4,w0,w3],[w22,w1,w2,w4,w0,w3,w7],[w6,w22,w1,w2,w4,w0,w3],[w22,w1,w2,w5,w24,w4,w0,w3],[w22,w1,w2,w5,w0,w3,w9],[w8,w22,w1,w2,w5,w4,w0,w3],[w8,w22,w1,w2,w5,w0,w3],[w17,w22,w1,w2,w5,w4,w0,w3],[w115,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w147],[w6,w30,w1,w2,w4,w0,w3],[w30,w1,w2,w5,w24,w4,w0,w3],[w36,w30,w1,w2,w5,w4,w0,w3],[w30,w1,w2,w5,w0,w3,w9],[w8,w30,w1,w2,w5,w4,w0,w3],[w8,w30,w1,w2,w5,w0,w3],[w30,w1,w2,w5,w4,w0,w3,w12],[w17,w30,w1,w2,w5,w4,w0,w3],[w55,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w4,w0,w7],[w1,w2,w5,w24,w4,w0,w3,w7],[w36,w1,w2,w5,w4,w0,w3,w7],[w1,w2,w5,w4,w69,w0,w3],[w64,w1,w2,w5,w4,w0,w3],[w55,w1,w2,w4,w0,w3,w7],[w176,w1,w2,w4,w0,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_13 : LevelN true s26_T 7 s26_d_7_13 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1122 [428919344765874148,17906985981064376415,7412680267759856989,10228129461843334651,10227779301590141101,17320806293792415677,16090004640871872533,16780406224310685656,14474319307734061264,16074118690472309015,17413687887025738712,7772035040771382925,17045553706291679569,3354603025174157535,2159260327678569644,7124644230410133411,5616519928614149915,1648077752196106294,17429808047119035892,16079522171655351165,1377558739389643080,5660448463258181486,3312501489777636147,11280943936343862079,13384637479481207659,16099027931184860662,7722422076892171224,14612716086017597291,13672183870816896702,14374020438348711605,16073690018377026522,10227913208942688488,14355006979961315181,17526659221394682810,18071480655815618189,10228728879916994349,12815238187051596732,4259379658653299637,4268070552729409759,15840632808729819917,18215054554539024219,16135709139868265869,10227682892176291304,16091662003514655438,9599280669409885672,14631615840967922006,10077879201355315423,17933332126888423528,7018403636561441120,1168529484583027302,7376446348441023745,17933323193353166728,8038351359173430771,4774380268765200966,6995608393750115094,16097578344847046161,16100137727832777640,574454815500661619,18280356363165918943,14307810618829167373,17751436465195162729,6379128118531436429,4912293455245762897,4464928052743714402,9928685229087604551,17404434396921695729,17428805170949312397,10085861942911561613,10718213846511181707,11382175828438252411,17012850898413416704,7306622373192665567,1443930477349243359,3129920718846172001,11497120053906268342,18358386472283391334,18283964207057359005,12168615401195528077,17030865316716716277,17030148651065797751,17261724211373203436,17072192760136375452,8314035653720665244,11381564506985393207,17072196887803191168,6588640887879865055,15255036266414808092,8349549661725170779,14985973205568228854,1225616957415086537,711378040288147248,3665835667345599995,16076959926803362064,16127563971436682488,1083642545800535561,2603323889668945631,1247792938926792468,1864223726064718037,1269435477122928848,12759128872370660621,797895776063315729,8579586903669825953,950714659493581683,11227647554105031183,6489523976348068668,17676858129635020139,10227928401224628081,8210295328277859823,1392067420158482207,4266626143473317747,711352872770598687,14104099435398153662,18414639312173600084,7283474945102581005,2383830947915751189,17543544248435016260,6227449252894234189,17920123235076973023,16102143215273999677,10228142518491860693,17730227603440079240,12798656890057167261,15104499497033637366,17678301573066890742,4463225534538572573,5616557042248728461,15411143506115485574,17599860624435650079,16077426197153147261,188572708685872648,1827920759886836799,16069580107698809311,16101286338901529385,8259022382998353193,11380923773287788819,17339595170895493266,9075918899347691085,711310446408818494,3978016654094176594,1496542157871422967,11380605382156504145,8588792564778549938,16076428860897120531,8867008513809353316,11285042280686951960,8904952089502882248,6772333980471392635,1780448440370192257,18074035277914939871,7795271347925368909,14321977458124984684,1639373894604463606,10932410354586307345,15358292845714333579,16096760039306122966,7885112343862492115,72591937931]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_14 : List (List Nat) := [[w1,w137,w2,w4,w0,w3,w7],[w184,w1,w2,w4,w0,w3,w7],[w1,w2,w24,w4,w0,w3,w7],[w36,w1,w2,w4,w0,w3,w7],[w1,w2,w454,w4,w0,w3,w7],[w1,w2,w4,w69,w0,w3,w7],[w64,w1,w2,w4,w0,w3,w7],[w6,w1,w316,w2,w5,w4,w0,w3],[w6,w73,w1,w2,w5,w4,w0,w3],[w73,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w255,w5,w4,w0,w3],[w6,w1,w193,w2,w5,w4,w0,w3],[w6,w1,w2,w5,w228,w4,w0,w3],[w6,w1,w2,w5,w4,w0,w68,w3],[w1,w2,w5,w4,w0,w68,w3],[w6,w1,w2,w5,w4,w84,w0,w3],[w1,w2,w5,w4,w84,w0,w3],[w6,w1,w2,w5,w24,w4,w0,w3],[w6,w36,w1,w2,w5,w4,w0,w3],[w61,w6,w1,w2,w4,w0,w3],[w6,w1,w316,w2,w4,w0,w3],[w294,w6,w1,w2,w4,w0,w3],[w6,w73,w1,w2,w4,w0,w3],[w246,w6,w1,w2,w4,w0,w3],[w6,w1,w2,w255,w4,w0,w3],[w289,w6,w1,w2,w4,w0,w3],[w6,w1,w193,w2,w4,w0,w3],[w458,w6,w1,w2,w4,w0,w3],[w6,w1,w2,w228,w4,w0,w3],[w173,w6,w1,w2,w4,w0,w3],[w6,w1,w2,w4,w0,w68,w3],[w162,w6,w1,w2,w4,w0,w3],[w6,w1,w2,w4,w84,w0,w3],[w6,w1,w2,w24,w4,w0,w3],[w6,w36,w1,w2,w4,w0,w3],[w142,w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_14 : LevelN true s26_T 7 s26_d_7_14 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1112 [3311470307887254347,8897788025693134707,6141185081246348473,13301345538025008429,15326049892651208180,1601556932947808482,8331089673660918673,15389818068993171435,16134994616633742548,5570366959171583847,11383051540388450635,8906233212059498915,14750306913603348409,18174803585388860876,11297200197550723997,17554466447081393275,332696325309718283,13904035348515253067,10932792239005981711,16079150227697639035,11383051547789275977,16954679486869903684,17966158506555324747,10483070481026344093,10446012549713956731,17921874466614693361,13024045883725968973,13365442589674601982,1496534598738484727,14177758915899182161,1576001245068333332,16999764320117635256,6469919019044944203,12780635702297119199,9479505365936650719,17409962009310476767,1231815722839866125,16115179048200593820,16072155877902211913,1864321269192067353,6142065584147539562,15320674746574518131,16086080933839917333,10230358520166742934,2178951249877589913,2644068132126614086,13047314366362590710,7168633154147032560,17354178172008404245,16083935308439033245,16132348999995122777,17830841361892423001,17329992608771499421,8859851657772031101,13655284985046263727,8679407915638579133,7387329849941474749,2832200227273184533,7817672964187725296,5824577695875406047,15047663109959901025,15805910269646288688,16082583882877526224,6476041702685764697,11380642296314814826,6476039299159504341,7194049684916539755,17698573303651940091,13166886998478593526,17467738239214249569,3311185724201907869,7812740803410059171,17949623097944138166,16080976997715502688,3122857113151452265,795759494941243931,5888572919746305530,1109686574430642417,11382467676056517478,16734803192157435542,18100775161247676006,7040832030096713549,18188314545539364379,16138260030752282269,18098671942408990841,17614949923805604859,15359418768784562077,11382315234768442643,8781854762001823287,7104110848292544356,17488276037336525279,7120994998135014189,18093738354535478827,17753681976062762864,12734615102770849661,18124628946996289440,13143316768943968021,12733478312328421217,13231002217456051808,8781974871839898079,15432541141083311470,16120854630978821620,8141498633257088212,3529724654247917099,620933222547266347,12876554819607322411,11381355513550909664,13047789401187232568,1974373114497826290,12895542341822619126,10445669005571694070,7353091118099433695,10444052735194730742,12735733203396851983,12335308380669610848,12262170575376080667,12150142903107872267,13143389354427790069,820419273092095841,16098865495001847462,17539795476275424393,14455981386931107485,11384407024165494262,16138822981242568161,11087611462367162521,3570784716412526065,3169207705530916651,11087696934760734715,11087749711401688567,15839366159008506042,13143293517274797675,820419273109921633,16098671982298257062,14328657351743369337,15608903293759901929,5616234037553765878,13813298439282170695,838822779548467122,15046713134475505850,11382299459071071840,11793203004018915866,11384987568113053882,11581651433962502914,5827862477079837483,816784085503311050,12240608882177653259,11380783035916876390,12877948437445376786,13906006589455346607,3679090090698214309,3690556766473823298,6086297732886392839,5616901136892473823,11384488380141526834,1087682560778147]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_15 : List (List Nat) := [[w1,w2,w4,w65,w0,w3],[w33,w1,w2,w5,w4,w0,w3],[w33,w1,w2,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w16],[w1,w2,w5,w4,w0,w16],[w1,w2,w5,w24,w4,w0,w3,w12],[w17,w1,w2,w5,w24,w4,w0,w3],[w112,w1,w2,w5,w4,w0,w3],[w1,w2,w450,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w1181],[w17,w36,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w0,w9,w12],[w121,w1,w2,w5,w4,w0,w3],[w1,w2,w149,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w164,w3],[w1,w2,w5,w4,w120,w0,w3],[w8,w1,w295,w2,w5,w0,w3],[w8,w121,w1,w2,w5,w0,w3],[w8,w1,w2,w469,w5,w0,w3],[w8,w1,w256,w2,w5,w0,w3],[w8,w1,w2,w5,w315,w0,w3],[w8,w1,w2,w149,w5,w0,w3],[w8,w1,w2,w5,w0,w164,w3],[w8,w1,w2,w5,w120,w0,w3],[w189,w1,w2,w5,w4,w0,w3,w12],[w189,w1,w2,w5,w4,w0,w3],[w306,w1,w2,w5,w4,w0,w3,w12],[w1,w462,w2,w5,w4,w0,w3,w12],[w463,w1,w2,w5,w4,w0,w3,w12],[w1,w2,w318,w5,w4,w0,w3,w12],[w1,w2,w318,w5,w4,w0,w3],[w464,w1,w2,w5,w4,w0,w3,w12],[w1,w2,w5,w1182,w4,w0,w3,w12],[w17,w1,w2,w5,w4,w0,w12],[w110,w17,w1,w2,w5,w4,w0,w3],[w17,w1,w471,w2,w5,w4,w0,w3],[w472,w17,w1,w2,w5,w4,w0,w3],[w17,w117,w1,w2,w5,w4,w0,w3],[w117,w1,w2,w5,w4,w0,w3],[w474,w17,w1,w2,w5,w4,w0,w3],[w17,w1,w2,w475,w5,w4,w0,w3],[w476,w17,w1,w2,w5,w4,w0,w3],[w17,w1,w477,w2,w5,w4,w0,w3],[w173,w17,w1,w2,w5,w4,w0,w3],[w17,w1,w2,w5,w478,w4,w0,w3],[w479,w17,w1,w2,w5,w4,w0,w3],[w17,w1,w2,w221,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_15 : LevelN true s26_T 7 s26_d_7_15 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 1118 [18389006017103217119,17831122144908756781,10344308744281643341,16386617135096491510,16708280391682833089,16098394189230870013,16374550099533886296,17409400988924852931,7390330701216341864,8589264182714162944,16097393019469631859,17777642210808690739,17739272070467301229,17030069669487583645,16100273969972240227,10229396802539315385,4295856499712771630,16097023908099300854,2176772297076898225,17304483336369501407,8565795286481346141,16708297983869015798,16093328739162754558,17023102393565181016,6601701707948159795,7925797544678634863,321689643384818807,14229368581224450995,14063017381848163372,11384199743974645244,11382311195304709210,13601772178170830731,13604467598330113595,8465860265925910011,18064465270171450565,16131662926776833069,12913689162510367283,16139016473461863227,11383615378486587685,10871649497092054971,2485410811016343037,18338092292608078307,18354947924757518559,16365128803462151069,16086451009817099185,11381381168765990153,14546447154916482876,4301750987254439414,18062213851236973363,14715436100642098077,11383879261778040691,1595472956312117083,10132524148949742433,3759938005299197663,16107180736129266399,11380677483300778534,17512750585725587322,1689192303161393824,3017244845068295669,16105421173149463399,1099513867448290249,13903599355670479100,9854147785183424995,3709857190313417743,17960882808804798687,17775574885695938507,8421619419162071869,16077494214773820874,10871650596621765833,5944178623373864447,13543324625652336607,18202984329280872254,13493239671983421663,2134140858589110046,3727628005008555707,6140511536379470914,6301993410077947103,17526518142715539935,17356657394632519590,12030169096393828091,3238333530364571747,3996473201320129572,7158319108951803477,17540940965989637939,16080932862544563981,1605606120574420441,9454162886171614998,16369162630011909429,12614008024377384833,16082474794456927731,7019687810653498096,3868325960964090609,4247139861683630965,12912852550261634355,12915676658470726458,13452254147122572794,15699298349680008693,13536096091811526073,15699455725643479731,16093461174718167741,3723134057427365889,16852204402209824243,6565153534833521457,16081964989404087263,11382889698937405044,10677456106543347022,16083958848505899631,12811253205597697513,13252368638829249338,16852219729504486323,134844234702737865,17525110729476792113,6600935554499718813,12949453346957811627,17707847930395663861,17704215143903526557,4245169529646161949,12752469471398148915,12912318982286652339,11383394374723345907,3852640034400189215,12914972837884783071,18226313106296877875,14247899356432379965,18005298461409396145,17687701692717506037,16131627757823041165,18005166124720668144,16080932253852098359,16094646269749410041,16076824948569405945,17563468861471063033,17225704460252840093,6302206096965689139,11381650268895042015,3710858287120249663,11383620417310625267,13321397400428588015,12320352402851886010,11166018844795303219,2921932220165221872,5788536706597741124,10206246716281572299,17368940106919177400,4660657935798444205,17873791724688283103,17889120832991845533,16070547292414934173,5852273123826730250,5497880048916808981,12535218566223230998,17991823580403710832,13859108659813646509,17459885155484323314,12537095301358287279,783556713659424672,15662952972220858877,783611276754464240,16069316226626661887,16084062232948555556,23417514066669850,1107319418210770005,16103823093048229468,2608056914951405479,11713291720148130527,942689242693348852,7038552692041296095,11381940419770900321,584024711578382609]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_16 : List (List Nat) := [[w1,w2,w221,w5,w4,w0,w3],[w1183,w17,w1,w2,w5,w4,w0,w3],[w17,w1,w2,w5,w1184,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_16 : LevelN true s26_T 7 s26_d_7_16 := levelStep_fast (nl := 2328) (nx := s26_x_6) (decHints s26_P 44 [4762624732868304646,7621587095960905282,7622089341630684661,18094020338415803548,17545113211336515498,790401]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7 : List (List Nat) := ((((s26_d_7_0 ++ s26_d_7_1) ++ (s26_d_7_2 ++ s26_d_7_3)) ++ ((s26_d_7_4 ++ s26_d_7_5) ++ (s26_d_7_6 ++ s26_d_7_7))) ++ (((s26_d_7_8 ++ s26_d_7_9) ++ (s26_d_7_10 ++ s26_d_7_11)) ++ ((s26_d_7_12 ++ s26_d_7_13) ++ (s26_d_7_14 ++ (s26_d_7_15 ++ s26_d_7_16)))))
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s26_l_7_0 s26_l_7_1) (LevelN_append s26_l_7_2 s26_l_7_3)) (LevelN_append (LevelN_append s26_l_7_4 s26_l_7_5) (LevelN_append s26_l_7_6 s26_l_7_7))) (LevelN_append (LevelN_append (LevelN_append s26_l_7_8 s26_l_7_9) (LevelN_append s26_l_7_10 s26_l_7_11)) (LevelN_append (LevelN_append s26_l_7_12 s26_l_7_13) (LevelN_append s26_l_7_14 (LevelN_append s26_l_7_15 s26_l_7_16)))))
def s26_x_7 := toC16 s26_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_n_7 : 852 = s26_d_7.length := by decide +kernel
def s26_d_8_0 : List (List Nat) := [[w23,w1,w2,w5,w4,w0,w3],[w1,w2,w29,w5,w4,w0,w3],[w13,w1,w2,w5,w4,w0,w3],[w62,w1,w2,w5,w4,w0,w3],[w10,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w74,w4,w0,w3],[w27,w1,w2,w5,w4,w0,w3],[w44,w1,w2,w5,w4,w0,w3],[w47,w1,w2,w5,w4,w0,w3],[w67,w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8_0 : LevelN true s26_T 8 s26_d_8_0 := levelStep_fast (nl := 852) (nx := s26_x_7) (decHints s26_P 950 [5040128394256188450,2501452871740060194,23118833767335666,13326337049740968482,1135161027935117808,16785728311427992975,5702172370205564706,9653289557187076593,6892179237249612719,17338755153301084155,3022371887710731425,2310281186926119455,6876447793770788320,6855644270408253453,9172126016693617230,405097333033868805,9151321722786902023,8643823439289057286,9943771608571170253,2160179549614256607,14804209324614868819,16134986593291743711,3593623796975532593,4899918740131618300,8391407747948889108,2158425932387599412,2473676948525831172,17308492194216092128,450886990086292509,9520029568840240828,4746525697451688128,2157862096163697163,5639033555268150484,14682226607332992066,3827481691783765499,5899447596592943583,906663828416437750,16121774768947708863,14685765456696835153,3314860852346428912,389085382377474,670560359220999,1233510396551647,6205391713880653317,13831397984649998818,11969997583377898997,17780147686014149087,3388710225126219643,16137240649343114751,17506742855012315761,6994632723423404013,182147245426548210,7176237479676950016,16099367973606521023,17685479468176375153,6254232564301498397,4746552243331730799,15003775075232055299,2157321107189915407,9808259912145170536,17773488850769928032,15572877689512376349,17780371718708036063,1410153790787674043,17751252328869125910,2159046240881436957,15749615652179931529,18199573555346134735,2161325259976726813,2166266468031819001,2157297751520309280,2158965173394726682,11664140644617674554,16107719959902821878,11664215351744330145,8574977635182116890,15716982160774524928,11664130250719121408,17730499043896812287,12817010472128733026,12817045656574059251,1446243383546831093,1238896102934053396,5875823060052549105,16071815798575537649,770642279123715137,914757440654738207,2169819199602290749,873121218088120799,17564565402295583199,7790653143443655709,10096496288433303869,2282232034713531105,16082903832412823027,3602529919157796033,16158085460571316029,1884421198184515,512230684821255,1075180722115039,3315016585208339973,15122912822427963871,15122926049151632117,12474401222680190455,1616173369958457197,13793911989784155670,17357399917715382045,16275760692339895618,16139765080798404082,2540948434374284769,3965259071834231603,4098802546957737779,17345883565180706613,12330275478621414429,13699370272148176496,16005213418800808432,8318414452051337695,4391800309864849182,3963718318553952287,14968268554260771303,9209612730927874550,3347052414987345407,17294631805868056435,562967133779713,17293946199784488961,17316393541097758765,3346304129411596333,16108520459397297632,14972772226898491394,11515754765392817657,1360069692611830525,1359844073100357104,3414060552060743155,8155440785850790770,586683103]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
def s26_d_8_1 : List (List Nat) := [[w11,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w52,w3],[w19,w1,w2,w5,w4,w0,w3],[w20,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w41],[w15,w1,w2,w5,w4,w0,w3],[w1,w28,w2,w5,w4,w0,w3],[w1,w2,w5,w71,w4,w0,w3],[w53,w1,w2,w5,w4,w0,w3],[w56,w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8_1 : LevelN true s26_T 8 s26_d_8_1 := levelStep_fast (nl := 852) (nx := s26_x_7) (decHints s26_P 935 [13920061985832637151,3311519213521284594,1309976565893690097,2512782289996492273,17798497310822510068,8227502346503152173,13412528459192214239,9358206530195591004,2157429958771219956,16068843535065014093,914245909501311778,1018622559546778335,17380199116725756639,17073162684324586285,17812545093269533407,11758328199032570669,3310162223006146507,18389005466797793219,2607005028842144813,4818793619998851807,1138004388525048053,10677463257665777136,13493593329794592783,4818726304790593036,17594998882382917116,1526141033231962847,16149966735309689567,10184096659753897282,8443670060873437919,3310309750793065183,3313333070959141029,12650018914039947205,10191646438582319233,3310535911114928431,3312552619867713318,17655345149116745782,16080197225058111789,5225914945588033122,13127415284404675295,16075630080886775288,8110944690367233378,16082762046540478343,3311116454627115634,17358831590694582343,14636118693993546781,17947652715454537200,3310247324339527900,3312805305278918775,15987153252541194151,17712502163859108239,15936037815021668397,9430405988327870429,3312259946991449541,9847171118916624264,16089386208301243613,16181014407722950018,661450931216506692,10583210641451848160,3460743024332058098,22612753437201119,383334185650459359,464679718835314478,3312559012533427998,10583381256472551321,10583416440752132348,1886428401271123454,16081292338451898156,16094226748909089954,3312576606642239138,16121248370623720602,18348473215592823970,17658381390340874064,14199615626451017530,16077290763597073138,16509646627904817473,3312031248552224001,17748575278238719867,12889226464711597924,2314391380867886588,17748515705870828256,14042092735102389293,415139323496377843,8948078855632843054,16532714713922819663,6467977403665932033,13559760874401780997,3310950766009396724,949681161850552300,4408446597765869041,17531719465232200435,16099574795269528877,3311679405472741330,6849288183584317341,613016263741869053,517646646420287967,8587784918690243295,3311646582398070256,17703611849801654205,17357681598705696045,16086345440225599021,3419065421882348770,10245117281120955895,3311242687305867999,6797954725119995838,3310711022555095775,16096643651066790638,3449227310433114497,4818836405554742008,7418229661559631356,2819856097259279071,16078466271118762791,2675738455621050610,7017138386682700306,3311904042533347681,8011332194505978191,3312383092742871087,17500756717547478927,4747115348879158778,17158134331278684895,229109648268130863,17983682102448440031,2814693889425989488,2604246222149788178,4746563083519009828,4922138483499681603,5093364767868842719,3395782263778065909,278994744668811514,279065921758182900,4463100383835733494,11546658814671585920,16082960269661324002,16078462014806174467,2675751722775031043,3390350570993611038,4818591214478504691,16082629778064485886,2395390602849941426,89493581751509406,3400485102143009583,4701180852718091763,7007026060956070703,5121682668299502351,17529263704590393924,17601352938947903805,6072173077252579645,17428755830672783090,3665789556644352496,13343597741770812914,4909571596902129485,4777215153838235938,17393290306755240996,17383316086429503805,10517269757021780255,17520092313562457055,5571583807793876369]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
def s26_d_8_2 : List (List Nat) := [[w1,w45,w2,w5,w4,w0,w3],[w50,w1,w2,w5,w4,w0,w3],[w1,w14,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w31,w3],[w32,w1,w2,w5,w4,w0,w3],[w21,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w51],[w46,w1,w2,w5,w4,w0,w3],[w1,w2,w54,w5,w4,w0,w3],[w48,w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8_2 : LevelN true s26_T 8 s26_d_8_2 := levelStep_fast (nl := 852) (nx := s26_x_7) (decHints s26_P 941 [8232002197663121954,15284638663372324338,18094885654901562866,3314542803902910943,16104249041892859653,2461067104383531442,17447633771005157921,17461214684393939517,16302592917982331453,17523074947777445363,16069756061415891517,17524595917485232435,6805915219468960573,9039637004704251251,5149729001031599172,4932137805620199748,6103290039350017524,4965485032920792564,17348392680311865124,17389207319994658077,18064746319403212568,3346865171611979309,2598843359482297842,3737956070931773252,16073612343892000255,4464267756564247107,4463365693880995668,17438538163395223396,16078464605793453117,2157718861252525441,3314385378293702525,17478229558165692304,2174670940763121965,2491684604005835404,4890668557470429810,3327056073992774186,17573806874102150111,18379141966842741821,6043817772050538480,4465532696018632176,6043642949534998325,9601110422480353478,4465692726800207631,6043704191591112613,2613325776201006588,17492508005826986463,14551727576638786845,4464467106469393119,18208862108886762725,2468608398105325101,16087493585366893535,16070600430431895379,3908548496713089379,6214391770631705316,7196643860732601311,8400970273962195080,11978996801474950212,2459563282801583071,16088059948008601757,7196506051945254499,2459092798731796015,1674761071562532647,12390216342112981538,18001414634870317535,8299564355816533804,16130537045622972296,2171425375151379426,5133523234975871967,16117652157289034719,4465727909398443891,12466799996343135655,16662752870454194223,307528402402463791,17601215113782490116,4765429030482876477,2613254658885672773,17843788428868936159,18234860464206990365,5971635864441380816,3312328956240670195,4824163512767143915,4766007204746568770,9502353605319848484,4466743795551297347,9502445946299211608,4466026976382565880,16103984128311156664,8993969397719694979,4463511291842919695,10655298181695082281,16121745666309302212,2160551203507665057,3313808060383383391,11736108147416424339,307375455906045522,2649310591503712834,5722172914986509636,16107473675814413562,4493347642058602899,18272193385413033460,4846970120789286820,16499286828538872903,17438502778732953074,16078450050205030973,16078452270733337251,16308190263461946275,11664086768519749105,8020063014766779897,5971671048840517369,18078045198782249205,6502623183040231485,8808467629897873775,6531309738175013855,18204639958321585982,16076715420013815190,6934879180202128993,8319973829654057439,9430367392899456798,16139544237338930674,1604164663540512226,17671558980820985697,4465617308465984479,3968207356472581993,4585754256780549939,7007166932955946805,3115917114074030433,4268841866572493681,17366162813075370975,1290036382414232381,12961097041800270103,13039347093915768087,10511143965743249535,5971706233015967252,14042138931233815799,16660818448589139440,5133523462020939249,4465200144550560735,4464722195196358506,12339294735282631067,3002840031]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
def s26_d_8_3 : List (List Nat) := [[w1,w2,w26,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w25,w3],[w22,w1,w2,w5,w4,w0,w3],[w30,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w4,w0,w3,w7],[w1,w2,w4,w0,w3,w7],[w6,w1,w2,w5,w4,w0,w3],[w6,w1,w2,w4,w0,w3],[w1,w2,w5,w24,w4,w0,w3],[w36,w1,w2,w5,w4,w0,w3],[w1,w2,w5,w0,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8_3 : LevelN true s26_T 8 s26_d_8_3 := levelStep_fast (nl := 852) (nx := s26_x_7) (decHints s26_P 955 [9664146808864503647,18281200558077348854,11598404431250910013,3313860838203193871,16090352314296229765,12961120362571887042,16096171033652092751,16132806434384576035,4464602007595777859,5510785231883291752,11597722058810473974,16093069092767790951,5506844572686087363,4464892686063722853,14114114947673100572,18141589606473391897,14114224323762801824,18175952819824901629,2161551375102694367,2167799183038340917,12610410986781340127,17374111044811487360,4412948196775505213,17429420451254800317,4467346391142560317,15266941154015283205,18146643228627178516,12402381041101150525,7871721371049259281,4463403322794917361,16117465461378085261,1930869822896077267,1787152765669262303,8205388224875401493,16140124742193331709,4464303211682095331,3908629635186778670,6201759388633884652,9096697775704630239,16088298197519889820,10096491018873432673,3310447954055969270,4336396656348989683,233613310342849247,9805811865809317100,11808342831637496799,14114107425300769225,11402535264373906961,17044081963040652790,16131399071651851420,1265480569543642851,4702075835298939137,16419861670470607137,10805561649748972819,1973103668432613855,16117528880880209694,3311696997793001538,985775897705385370,16100921855665107425,4463739990731256131,16120984445800144743,2168733769611139747,16100918371571397599,6862913119924122867,17354374320456397791,12612314100364447549,10511151261991378429,8916878763201867287,5971513818500751227,17374424068021300731,4552559785224023869,13236699291176530657,5061469097785834999,1302074278043677663,8867888605508669972,11402534889241571601,17502605799670801681,4492268008449494845,17572783948165116209,18041162134127062558,13614908803321552807,3310782202709407671,17430542639396216773,3692372272738271309,16088333358876031867,2187487040088438115,351052407273293023,5617085478052165556,1256589997368873312,13255992826041730271,5618808841023587551,351076588271380144,351129522376365357,5620216217621886526,5616293160435971585,3167492749825217825,1919060212856088511,796002428371190239,3313896019421166543,5705486913211916168,4465020229426032113,4917351009886658529,17974956167984927711,797897855999526973,1856573116489076918,17572793837030921183,16092869946460165458,17862695872143340308,16100735862133707085,5618826435546183700,795959892032937905,17304201895752897759,6625885020691042893,2159847516183327103,7002517637539422198,17979178837827928799,795821284677507629,17826337375986729951,2656875692165146429,2880022323246526643,2157349425108169183,15122995318576242585,3346232955615851327,16116181782597217779,14691550590156983970,89492566552030716,8319329611422831583,8349539834868784926,4466888994846162427,17537665605328686266,16660806796854915661,13708385330148425201,351227161098843103,8321740774604623348,11695277744109867806,14732187470212190691,14757383719168040908,4837941656957420339,16306957089030480707,3692710760555865911,8205360575453006325,13555255100207341041,9674540271424037343,16103796928193113592,2323284505789529314,4463602702516032479,10655447447043541125,14114033275392114174,16086290586721450123,17592431515989771487,10092497457971148736,18351948562289407199,16120949268279182621,3310675552412496305,6030240933518434164,17511085513471289118,16110851347886055741,16653837068103514723,14861309033780624883,11165920904760128479,1968076117]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
def s26_d_8_4 : List (List Nat) := [[w8,w1,w2,w5,w4,w0,w3],[w8,w1,w2,w5,w0,w3],[w1,w2,w5,w4,w0,w3,w12],[w17,w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8_4 : LevelN true s26_T 8 s26_d_8_4 := levelStep_fast (nl := 852) (nx := s26_x_7) (decHints s26_P 327 [4837749242422559539,3696878132393091907,16083256095957792599,16114756815261496628,2160762309119442257,16660836052826709803,17622328253618511666,279099129414884141,3347144446460378612,15509829098106338803,16083171443211342815,4466976955245133251,8464360981541414255,3809823410489517390,16084945677455777591,4338337786447739444,12906738873832125663,18271630659757691359,16086327899025521437,3313948795744418114,17655200838986097963,16119858555730739517,2184971359094701155,18366769709228934111,18172552012777226045,12817219379471054109,13546579188428578292,12648540070795730875,18317511178753875540,4962781169332056909,1431969025846599424,18139292258070052341,4124726115327501373,5616697379505697253,12961284665422771236,4492608769703558650,4465345712182478047,13297762865294663550,4962718684928521563,4962718676537604150,16106083891791482455,17340070160958880290,17497696198123828301,382230873513452621,2688075873731825138,6115683020054023665,17834808136870219253,9175878490867856717,7430359263388835316,17352896421673538015,17879151913524485661,16084093676382290221,13775932802307325570,17664207772221637599,17817330300114400061,16138435948217095485,2270364740551070867,14789241544136932856,5617085632363881439,7951139241176080322,1431782623]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
def s26_d_8 : List (List Nat) := ((s26_d_8_0 ++ s26_d_8_1) ++ (s26_d_8_2 ++ (s26_d_8_3 ++ s26_d_8_4)))
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := (LevelN_append (LevelN_append s26_l_8_0 s26_l_8_1) (LevelN_append s26_l_8_2 (LevelN_append s26_l_8_3 s26_l_8_4)))
def s26_x_8 := toC16 s26_d_8
theorem s26_n_8 : 45 = s26_d_8.length := rfl
def s26_d_9 : List (List Nat) := [[w1,w2,w5,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_9 : LevelN true s26_T 9 s26_d_9 := levelStep_fast (nl := 45) (nx := s26_x_8) (decHints s26_P 64 [18261943641565492319,15634103650018365352,1510386987107417967,10807424720721369935,9158064755506114687,8259409985901234674,16572506906313082359,11481258519101917685,9185082229287976822,409625687416]) s26_cfg s26_l_8 s26_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 10 := lowSearch s26_B s26_l_9 (by decide +kernel)

def T_raw : Nat := 2459809817760424096
def wit : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.not, [12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s26_T) (V := 12) (p0 := 32) (p1 := 48) (p2 := 49) (p3 := 51) (by decide +kernel) (by decide +kernel) s26_B (by change LowN true s26_R s26_T 10; exact s26_L) h hlt

end PEqualNP.Outside.V_meta_129203__k12

theorem PEqualNP.Outside.V_meta_129203__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459809817760424096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459809817760424096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129203__k12.upper, PEqualNP.Outside.V_meta_129203__k12.lower⟩
