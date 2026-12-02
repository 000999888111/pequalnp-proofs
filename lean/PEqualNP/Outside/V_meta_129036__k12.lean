import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129036__k12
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def wc : Nat := 14757395258967641292
def wd : Nat := 17216961135462248174
def we : Nat := 18085043209519168250
def wf : Nat := 18229723555195321596
def wg : Nat := 17361641481138401520
def wh : Nat := 18374403900871474942
def wi : Nat := 1012762419733073422
def wj : Nat := 3038287259199220266
def wk : Nat := 3617008641903833650
def wl : Nat := 723401728380766730
def wm : Nat := 5787213827046133840
def wn : Nat := 9838263505978427528
def wo : Nat := 11574427654092267680
def wp : Nat := 3472328296227680304
def wq : Nat := 17213020425657839328
def wr : Nat := 17348130476094714048
def wt : Nat := 18432388630850633676
def wu : Nat := 1084258154755919628
def wv : Nat := 1097769159799607100
def ww : Nat := 18374966859414961920
def wx : Nat := 17158976405483089440
def wy : Nat := 15983518966682279376
def wz : Nat := 18158790778715962368
def wA : Nat := 70932776479359228
def wB : Nat := 287108857178358780
def wC : Nat := 2459565876494606882
def wD : Nat := 18442521884633399280
def wE : Nat := 1021769756428865070
def wF : Nat := 18445899635894321148
def wG : Nat := 17216398176918761196
def wH : Nat := 18388477864458649392
def wI : Nat := 13511005043687472
def wJ : Nat := 18312478461087907362
def wK : Nat := 15986896717943201244
def wL : Nat := 216176080698999552
def wM : Nat := 15982393049595305420
def wN : Nat := 17072280789786094828
def wO : Nat := 18297278580413758956
def wP : Nat := 66429108131463404
def wQ : Nat := 6124988953138320640
def wR : Nat := 3539883321446117664
def wS : Nat := 940140767623253260
def wT : Nat := 3684563667122271010
def wV : Nat := 12295014589755599520
def wW : Nat := 6147507294877799760
def wX : Nat := 3688504376926679856
def wY : Nat := 6148633211964773716
def wZ : Nat := 14770906264011328764
def w16 : Nat := 14973571339666640844
def w17 : Nat := 18441395967546425324
def w18 : Nat := 18420003542893920160
def w19 : Nat := 3684000708578784032
def w1a : Nat := 17699416607230588320
def w1b : Nat := 6866968313454157644
def w1c : Nat := 18422818335611355050
def w1d : Nat := 18206079296368868520
def w1e : Nat := 216739039242486530
def w1f : Nat := 17578380520380888050
def w1g : Nat := 14974134298210127822
def w1h : Nat := 18301782248761654780
def w1i : Nat := 17721934948970067440
def w1j : Nat := 3544386989794013488
def w1k : Nat := 12176793295623334140
def w1l : Nat := 67555025218437360
def w1m : Nat := 1080880403494997760
def w1n : Nat := 18162168529976884236
def w1o : Nat := 18350759642045021866
def w1p : Nat := 12297266423929547432
def w1q : Nat := 6129492621486216464
def w1r : Nat := 14970193588405718976
def w1s : Nat := 17351508227355635916
def w1t : Nat := 732409065076558378
def w1u : Nat := 11718545041224934048
def w1v : Nat := 17577817561837401072
def w1w : Nat := 14767528512750406896
def w1x : Nat := 3674993371882992384
def w1y : Nat := 2459002917951119904
def w1z : Nat := 1229501458975559952
def w1A : Nat := 16204198715729174752
def w1B : Nat := 18384537154654240546
def w1C : Nat := 15924971278159633664
def w1D : Nat := 17207390840222969548
def w1E : Nat := 5832250510525092080
def w1F : Nat := 1083695196212432650
def w1G : Nat := 6076574518398440532
def w1H : Nat := 12288259087233755784
def w1I : Nat := 9570295239278626
def w1J : Nat := 768438411859724970
def w1K : Nat := 18216212550151634124
def w1L : Nat := 12249977906276641280
def w1M : Nat := 47851476196393130
def w1N : Nat := 17294086455919964160
def w1O : Nat := 1102272828147502924
def w1P : Nat := 17339123139398922400
def w1Q : Nat := 66992066674950382
def w1R : Nat := 18413248040372076424
def w1S : Nat := 5714029216392826700
def w1T : Nat := 5497853135693827148
def w1U : Nat := 14719114078010526788
def w1V : Nat := 57421771435671756
def w1W : Nat := 1092702532908224298
def w1X : Nat := 886096747448503372
def w1Y : Nat := 18225219886847425772
def w1Z : Nat := 3732415143318664140
def w20 : Nat := 3512861311358742720
def w21 : Nat := 6153699838856156518
def w22 : Nat := 1093828449995198254
def w23 : Nat := 1083132237668945672
def w24 : Nat := 8594125124872206148
def w25 : Nat := 13513256877861419912
def w26 : Nat := 2516987647930278638
def w27 : Nat := 18226345803934399728
def w28 : Nat := 14699973487531969536
def w29 : Nat := 17159539364026576418
def w2a : Nat := 14754017507706719424
def w2b : Nat := 16208139425533583598
def w2c : Nat := 18394107449893519172
def w2d : Nat := 4919131752989213764
def w2e : Nat := 13524516048731159472
def w2f : Nat := 5711777382218878788
def w2g : Nat := 18396359284067467084
def w2h : Nat := 11595820078744772844
def w2i : Nat := 14766965554206919918
def w2j : Nat := 14738254668489084040
def w2k : Nat := 18429010879589711808
def w2l : Nat := 4551519824092217130
def w2m : Nat := 14954993707731570570
def w2n : Nat := 18227471721021373684
def w2o : Nat := 13889313184910721216
def w2p : Nat := 18441958926089912302
def w2q : Nat := 17352634144442609872
def w2r : Nat := 6144129543616877892
def w2s : Nat := 868082074056920076
def w2t : Nat := 17651002172490708212
def w2u : Nat := 4957412933946328268
def w2v : Nat := 9857404096456984780
def w2w : Nat := 12587190073825341102
def w2x : Nat := 17197820544983690922
def w2y : Nat := 2497847057451721386
def w2z : Nat := 3526372316402430192
def w2A : Nat := 12316969972951591662
def w2B : Nat := 12259548201515919906
def w2C : Nat := 17307597460963651632
def w2D : Nat := 13522827173100698538
def w2E : Nat := 9847833801217706154
def w2F : Nat := 922126094231669964
def w2G : Nat := 12658122850304700330
def w2H : Nat := 13892690936171643084
def w2I : Nat := 16927600444109941482
def w2J : Nat := 18440833009002938346
def w2K : Nat := 65866149587976426
def w2L : Nat := 6143003626529903936
def w2M : Nat := 19140590478557252
def w2N : Nat := 18370463191067066096
def w2O : Nat := 1084821113299406606
def w2P : Nat := 17149969068787297792
def w2Q : Nat := 1224997790627664128
def w2R : Nat := 14757394382794312704
def w2S : Nat := 18442452409242403008
def w2T : Nat := 18446742978492890880
def w2U : Nat := 13527612247705893802
def w2V : Nat := 18446674533894045888
def w2W : Nat := 4543919819330633472
def w2X : Nat := 18446462603027742720
def w2Y : Nat := 18433233004241354688
def w2Z : Nat := 1085102528146640640
def w30 : Nat := 3689348595698578176
def w31 : Nat := 18442521678474969024
def w32 : Nat := 71846212944216000
def w33 : Nat := 58266144826392768
def w34 : Nat := 13523108648077474730
def w35 : Nat := 18379188984066604800
def w36 : Nat := 3689349420332299200
def w37 : Nat := 17361640450346250240
def w38 : Nat := 18442241303009820864
def w39 : Nat := 1085155304704786176
def w3a : Nat := 18085025548613642986
def w3b : Nat := 723437050191817258
def w3c : Nat := 17365862574997893120
def w3d : Nat := 14714328969045593148
def w3e : Nat := 3729881868527678412
def w3f : Nat := 723401865819720234
def w3g : Nat := 14757395207428033728
def w3h : Nat := 13889313236450328780
def w3i : Nat := 1085103558938791920
def w3j : Nat := 18085042865921784490
def w3k : Nat := 18446743803126611904
def w3l : Nat := 18446531872260308736
def w3m : Nat := 1085086035472220160
def w3n : Nat := 4539697694678990592
def w3o : Nat := 71776119077928960
def w3p : Nat := 71776943711649984
def w3q : Nat := 18392699782951862016
def w3r : Nat := 4557361348983324672
def w3s : Nat := 4553208699722678064
def w3t : Nat := 4557430618215890688
def w3u : Nat := 13907046108447621312
def w3v : Nat := 14974399220382941376
def w3w : Nat := 71777149870080240
def w3x : Nat := 17361641274979971264
def w3y : Nat := 18446463427661463744
def w3z : Nat := 54044020174749888
def w3A : Nat := 18379119714834038784
def w3B : Nat := 17361588498421825728
def w3C : Nat := 18374897590182395904
def w3D : Nat := 280375465148160
def w3E : Nat := 69269232566016
def w3F : Nat := 18374967684048682944
def w3G : Nat := 13889312360277000192
def w3H : Nat := 18392699989110292272
def w3I : Nat := 14703351187253283840
def w3J : Nat := 3675837796813320960
def w3K : Nat := 824633721024
def w3L : Nat := 14974415713057361856
def w3M : Nat := 18446743030032498444
def w3N : Nat := 17578660955975578368
def w3O : Nat := 18157383034464893866
def w3P : Nat := 18446743184651321136
def w3Q : Nat := 14974414888423640832
def w3R : Nat := 14920355200208191488
def w3S : Nat := 18446727516610621680
def w3T : Nat := 3689345503322124336
def w3U : Nat := 18446686903399861248
def w3V : Nat := 1085099229611756544
def w3W : Nat := 225176545447116
def w3X : Nat := 18446687728033582272
def w3Y : Nat := 18446727310452191424
def w3Z : Nat := 281251638476748
def w40 : Nat := 18446686954939468812
def w41 : Nat := 14703351238792891404
def w42 : Nat := 17365863399631614144
def w43 : Nat := 12302603487731753136
def w44 : Nat := 14699973539071577100
def w45 : Nat := 6867801708908467524
def w46 : Nat := 18446726691976900656
def w47 : Nat := 17365862781156323376
def w48 : Nat := 18446463479201071308
def w49 : Nat := 281406257299440
def w4a : Nat := 18446687779573189836
def w4b : Nat := 18442465603381939392
def w4c : Nat := 14757382013288497344
def w4d : Nat := 18446518678120772352
def w4e : Nat := 3746770521753072624
def w4f : Nat := 71776995251257548
def w4g : Nat := 18379132960513182732
def w4h : Nat := 18432388579311026112
def w4i : Nat := 281200098869184
def w4j : Nat := 1080933180053143296
def w4k : Nat := 17361657767654391744
def w4l : Nat := 18446462654567350284
def w4m : Nat := 18442521059999678256
def w4n : Nat := 18374967735588290508
def w4o : Nat := 13527611148194265770
def w4p : Nat := 18446726485818470400
def w4q : Nat := 18446743854666219468
def w4r : Nat := 17361640656504680496
def w4s : Nat := 13889313391069151472
def w4t : Nat := 868082898690641100
def w4u : Nat := 1085099281151364108
def w4v : Nat := 14771749658149506060
def w4w : Nat := 18379172491392184320
def w4x : Nat := 18446463633819894000
def w4y : Nat := 18374687514741965040
def w4z : Nat := 17365863451171221708
def w4A : Nat := 1080881279668326348
def w4B : Nat := 13527330772729117610
def w4C : Nat := 18442520853841248000
def w4D : Nat := 18389322289388977968
def w4E : Nat := 57421719896064192
def w4F : Nat := 14771750688941657340
def w4G : Nat := 14355429974016048
def w4H : Nat := 18433233055780962252
def w4I : Nat := 54044071714357452
def w4J : Nat := 3472329120861401328
def w4K : Nat := 3689349471871906764
def w4L : Nat := 6148914618222073156
def w4M : Nat := 3689349626490729456
def w4N : Nat := 1085103404319969228
def w4O : Nat := 18446744009285042160
def w4P : Nat := 14757394434333920268
def w4Q : Nat := 18085043140799691498
def w4R : Nat := 52636550801588394
def w4S : Nat := 1030792151280
def w4T : Nat := 17732923536900096
def w4U : Nat := 211930866303168
def w4V : Nat := 4557414331699900464
def w4W : Nat := 18428941610357145792
def w4X : Nat := 18442505391958978800
def w4Y : Nat := 13889382454143287232
def w4Z : Nat := 17361657973812822000
def w50 : Nat := 18446463685359501564
def w51 : Nat := 18229722472863562752
def w52 : Nat := 1082331758844
def w53 : Nat := 18378344610675883788
def w54 : Nat := 280427004755724
def w55 : Nat := 18446475848706886668
def w56 : Nat := 868349255382531852
def w57 : Nat := 280581623578416
def w58 : Nat := 58265320192671744
def w59 : Nat := 18446515585744318512
def w5a : Nat := 227598907002624
def w5b : Nat := 71776325236359216
def w5c : Nat := 18388250265551646768
def w5d : Nat := 13455272147882261178
def w5e : Nat := 3472555895134682928
def w5f : Nat := 3530593616420352048
def w5g : Nat := 18446516410378039536
def w5h : Nat := 18446740710750158064
def w5i : Nat := 3746767223218188528
def w5j : Nat := 14920368394347727872
def w5k : Nat := 18446556353573901636
def w5l : Nat := 18432163454305186560
def w5m : Nat := 264913582878960
def w5n : Nat := 868294004923223244
def w5o : Nat := 1084522862180368332
def w5p : Nat := 18374950366740541440
def w5q : Nat := 18432372086636605632
def w5r : Nat := 18374967890207113200
def w5s : Nat := 13889326430589865164
def w5t : Nat := 17348147020308742092
def w5u : Nat := 876173328588
def w5v : Nat := 14699974363705298124
def w5w : Nat := 17365863605790044400
def w5x : Nat := 1085086087011827724
def w5y : Nat := 18427509951728167594
def w5z : Nat := 18389266008137518080
def w5A : Nat := 18389305796714557488
def w5B : Nat := 1139130107186577612
def w5C : Nat := 18446674740052476144
def w5D : Nat := 13902824189954408688
def w5E : Nat := 4543850550098067456
def w5F : Nat := 18446730815145505776
def w5G : Nat := 212137024733424
def w5H : Nat := 17577605424812667648
def w5I : Nat := 14771737443262513392
def w5J : Nat := 4543906625191097088
def w5K : Nat := 1152654100211371212
def w5L : Nat := 17365810674613076172
def w5M : Nat := 18379189035606212364
def w5N : Nat := 17294089754454848256
def w5O : Nat := 14757170958595522764
def w5P : Nat := 67554819060007104
def w5Q : Nat := 4222176191250444
def w5R : Nat := 17361429550272098352
def w5S : Nat := 18442508690493862896
def w5T : Nat := 18442296759627559728
def w5U : Nat := 1081092385900908492
def w5V : Nat := 13527593556008217258
def w5W : Nat := 17578658688232845552
def w5X : Nat := 68399450148765936
def w5Y : Nat := 18389322083230547712
def w5Z : Nat := 54044226333180144
def w60 : Nat := 17524614461899665408
def w61 : Nat := 3689292520605548544
def w62 : Nat := 3743336746938728688
def w63 : Nat := 18446476673340607692
def w64 : Nat := 18446740556131335372
def w65 : Nat := 3689345297163694080
def w66 : Nat := 1152641060690657520
def w67 : Nat := 18446687985731620092
def w68 : Nat := 3689292726763978800
def w69 : Nat := 18378908608601456640
def w6a : Nat := 18446674585433653452
def w6b : Nat := 18378345435309604812
def w6c : Nat := 17510051430386381568
def w6d : Nat := 18445899429735890892
def w6e : Nat := 3688504170768249600
def w6f : Nat := 1085350949055099120
def w6g : Nat := 17361377598347673840
def w6h : Nat := 18432387806216912652
def w6i : Nat := 18429010931129319372
def w6j : Nat := 14754004313567183040
def w6k : Nat := 3688501078391795760
def w6l : Nat := 1085102579686248204
def w6m : Nat := 3689348801857008432
def w6n : Nat := 17361376567555522560
def w6o : Nat := 18374686483949813760
def w6p : Nat := 278159262022908
def w6q : Nat := 17365019232399323388
def w6r : Nat := 18389041707765399552
def w6s : Nat := 18229710309516177648
def w6t : Nat := 3472540227093983472
def w6u : Nat := 18432387754677305088
def w6v : Nat := 17361654726817545468
def w6w : Nat := 18374742559042843392
def w6x : Nat := 13889366167627297008
def w6y : Nat := 18446479095702163200
def w6z : Nat := 18084954904991541930
def w6A : Nat := 18229670572478745804
def w6B : Nat := 1081144286285725440
def w6C : Nat := 12297917687000660730
def w6D : Nat := 14757183328101338124
def w6E : Nat := 12659524727630441130
def w6F : Nat := 18432332555757604044
def w6G : Nat := 57646071807790284
def w6H : Nat := 67818908009165040
def w6I : Nat := 12321754755499010730
def w6J : Nat := 17294087486712115440
def w6K : Nat := 14757170082422194176
def w6L : Nat := 18446744069414584320

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,wc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1591483802437686806
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (85,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_2 : SliceProp true s1_R s1_T (15,3,[0,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(85,3,[1,2],false),(51,3,[0,2],false),(15,3,[0,1],false)]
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
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1],[0],[0,1],[1,0],[1,0,1]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,16]
def s1_QM : List Nat := [1,8,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 3 3 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,6,4,12,5]]
def s1_d_2 : List (List Nat) := [[wd,we,wf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 3 [1]) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,wc,we,wf],[w0,wc,wg,wh],[wi,w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 1) (nx := s1_x_2) (decHints s1_P 4 [259]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 3 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w0,wc,wd,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 15 [2833349105903735264]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 1 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 1) (nx := s1_x_4) (decHints s1_P 12 [36563598708784]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 1736164148113840152
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (153,3,[0,2],false) := mkEqSlice (src := 0) (dst := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(153,3,[0,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,2,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,4,2,3,6,1,5,12,9,10,11]]
def s2_d_2 : List (List Nat) := [[wj,wc,wg],[wk,w0,wg],[wl,wm,wc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 3 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[wn,w0,wc,wg],[w0,wc,wd,wg],[wo,w0,wc,wg],[w0,wc,wg,we],[wl,w0,wc,wg],[wp,w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 3) (nx := s2_x_2) (decHints s2_P 8 [1126174720]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 6 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 6) (nx := s2_x_3) (decHints s2_P 12 [82018676441125]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 434041037028460038
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (15,3,[0,1],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(15,3,[0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8,16,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 1880844493789993498
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (51,3,[0,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(51,3,[0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16]
def s4_QM : List Nat := [1,4,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (170,3,[1,2],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(170,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [480]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s9_T : Nat := 84443781523046700
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (170,3,[1,2],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (1285,3,[1,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (42405,6,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(13107,5,[0,2,3],false),(21845,4,[1,3,2],false),(170,3,[1,2],false),(1285,3,[1,3],false),(42405,6,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,3,0)]),(0,[(2,1,2)]),(0,[(1,0,2)]),(0,[(2,2,0)]),(0,[(1,1,2),(2,3,0)]),(0,[(2,2,1)]),(0,[(0,0,1)]),(4,[]),(4,[(1,0,2)]),(4,[(1,0,2),(2,3,1)]),(0,[(1,0,2),(2,3,1)]),(4,[(1,1,2),(2,3,0)]),(4,[(1,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,8],[0,1,4,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,256]
def s9_QM : List Nat := [1,2,16,64,128,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 20 20 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,3,1,0,6,8,12,20,22,11,9,21,23,29,25,26],[7,33,48,53,24,30,32,35,36,38,39,54,4,31,18,46],[47,50,51,56,87,27,28,34,37,40,41,44,45,52,55,57],[10,63,83,86,14,43,49,5,58,60,61,62,64,66,67,68],[69,70,71,76,78,42,59,65,72,73,74,75,79,81,88,19],[92,93,99,13,77,80,82,84,85,91,94,95,96,97,98,100],[103,104,107,109,110,112,113,16,17,89,90,101,102,105,106,108],[111,114,115,116,15]]
def s9_d_2 : List (List Nat) := [[wq,wr,wt],[wu,wq,wt],[wv,wd,ww],[wx,wg,wt],[wy,wz,wf],[wA,wy,wf],[wB,wC,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [16]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 7 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[wq,wg,wt,wD],[wq,wg,wt],[wd,wr,wt,wD],[wu,wd,wt,wD],[wE,wg,ww,wt],[wd,wr,ww,wF],[wG,wg,ww,wt],[wA,wd,wg,wt],[wd,wg,wH,wt],[wI,wu,wd,ww],[wy,wf,ww,wD],[wy,wf,ww],[wC,wz,wf,wD],[wA,wC,wf,wD],[wg,wf,wJ,ww],[wC,wg,wz,wF],[wK,wg,wf,ww],[wu,wC,wf,ww],[wA,wL,wC,wg],[wM,wN,wg,ww],[wc,wg,wO,ww],[wP,wQ,wc,wg],[wR,wc,wg,ww],[wS,wo,wc,ww],[wA,wT,w0,wg],[wV,wf,wt,wD],[wW,wf,wt,wD],[wA,wW,wc,wg],[wA,wX,w0,wg],[wK,wf,ww,wD],[wB,w0,wc,wg],[wA,wY,wc,wg],[wA,wu,w0,wc],[wu,wX,w0,ww],[wG,wg,wt,wD],[wv,w0,wc,ww],[wX,wG,wg,ww],[wX,wK,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 7) (nx := s9_x_2) (decHints s9_P 31 [1737008541350278912,5405639222802758065,34633089296]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 38 = s9_d_3.length := rfl
def s9_d_4_0 : List (List Nat) := [[wd,wg,wt,wD],[wd,wr,wg,ww,wt],[wd,wg,ww,wt,wF],[wI,wd,wg,ww,wt],[wu,wd,wg,ww,wt],[wc,wq,wg,ww,wD],[wc,wq,wg,ww],[wc,wZ,wd,wg,ww],[wC,wc,wM,wg,ww],[wC,wf,ww,wD],[wC,wg,wz,wf,ww],[wC,wg,wf,ww,wF],[wA,wC,wg,wf,ww],[wL,wC,wg,wf,ww],[wc,wy,wg,ww,wD],[wc,wy,wg,ww],[wC,wc,w16,wg,ww],[wQ,wc,wN,wg,ww],[w0,wN,wg,ww,wt],[w0,wc,wg,ww,w17],[wP,w0,wc,wg,ww],[w0,wc,wg,w18,wt],[w19,w0,wc,wg,ww],[wc,wg,w1a,ww],[wo,wc,wM,wg,ww],[w1b,w0,wc,wg,ww],[wu,wo,w0,wc,ww],[wT,w0,wg,wf,ww],[wA,w0,wc,wg,w1c],[w0,wc,wg,w1d,ww],[w1e,w0,wc,wg,ww],[w0,wc,wg,w1f,ww],[w0,wc,w1g,wg,ww],[w0,wM,wg,wf,ww],[w0,wc,wg,w1h,ww],[wS,w0,wc,wg,ww],[w0,wc,w1i,wf,ww],[w1j,w0,wc,wg,ww],[w1k,w0,wc,wg,ww],[wA,wQ,w0,wc,wg],[w0,wg,wf,wt,wD],[w0,wf,ww,wt,wD],[w0,wf,wt,wD],[w1l,w0,wf,ww,wt],[w1m,w0,wg,wf,wt],[w0,wr,wf,ww,wt],[wu,w0,wf,ww,wt],[w0,wg,wz,wf,wt],[wA,w0,wg,wf,wt],[wW,wc,wg,wf,ww],[wX,w0,wg,wf,ww],[wA,w0,wc,wg,wD],[wV,wc,wf,ww,wD],[wW,wc,wf,ww,wD],[wX,w0,wf,ww,wD],[w0,wc,wz,wf,wD],[wA,w0,wc,wf,wD],[w0,wc,w1n,wf,ww],[w0,w16,wg,wf,ww],[wA,w1m,w0,wc,wg],[wc,wg,wf,w1o,ww],[w0,wc,wg,wz,wF],[wY,wc,wg,wf,ww],[wA,w0,wc,wg,wF]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4_0 : LevelN true s9_T 4 s9_d_4_0 := levelStep_fast (nl := 38) (nx := s9_x_3) (decHints s9_P 192 [229685470782255840,13595306266505773979,16551326795700056107,12334814021933861632,12768210792821275436,16963707173074574523,10453630509319372468,149251895136886297,16055255774148104131,3459644179507839290,3459610051478757376,217018312127484160,13843416418189841171,13619397075903427349,3537209247057119564,8898048265231797425,45]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_1 : List (List Nat) := [[w1p,wc,wg,ww,wF],[wY,wc,wg,ww,wF],[wX,w0,wg,ww,wF],[wu,w0,wc,ww,wF],[wA,wL,w0,wc,wg],[w1q,wc,wg,ww,wH],[w0,wc,w1r,ww,wD],[wp,wW,wc,ww,wD],[wX,w0,wg,ww,wt],[wu,w0,wc,ww,wD],[wV,wc,wg,wt,wD],[wW,wc,wg,wt,wD],[wX,w0,wg,wt,wD],[w0,wc,wr,wt,wD],[wu,w0,wc,wt,wD],[w0,wZ,wg,ww,wt],[w1l,wu,w0,wc,ww],[w0,wc,w1s,wg,wt],[w1t,wc,wg,ww,wt],[w0,wc,wr,ww,wF],[wI,wu,w0,wc,ww],[w1u,wc,wg,w1v,ww],[w0,wc,w1w,wg,wD],[w1x,wV,wc,wg,wD],[wc,wG,wg,ww,wD],[wV,wc,wg,ww,wF],[wX,wV,wc,wg,ww],[wc,wK,wg,ww,wD],[wW,wc,wg,ww,wF],[wX,wW,wc,wg,ww],[wc,wK,wg,ww],[w1y,wX,wc,wg,ww],[w1z,wX,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4_1 : LevelN true s9_T 4 s9_d_4_1 := levelStep_fast (nl := 38) (nx := s9_x_3) (decHints s9_P 80 [10032955336299389888,4339415058165230637,9223737080538795147,4412704856531382272,14483730724295802923,14245471493765513251,2936347634308534789,77]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4 : List (List Nat) := (s9_d_4_0 ++ s9_d_4_1)
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := (LevelN_append s9_l_4_0 s9_l_4_1)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 97 = s9_d_4.length := by decide +kernel
def s9_d_5_0 : List (List Nat) := [[wC,wd,wg,ww],[wo,wc,wd,wg,ww],[wi,w0,wc,wg,ww],[wd,wg,ww,wt],[wc,w1A,wd,wg,ww],[wi,wc,wd,wg,ww],[wc,wd,wg,ww,wD],[w1l,wc,wd,wg,ww],[w0,wc,wg,ww,w1B],[wC,wc,wg,ww,w1c],[wC,wQ,wc,wg,ww],[wC,wc,wg,ww,w1B],[wC,wc,w1C,wg,ww],[wC,wg,wf,ww],[wC,wc,wg,ww,wD],[w1m,wC,wc,wg,ww],[w0,wc,wN,wg,ww],[w0,wc,wg,ww,w18],[wQ,wo,wc,wg,ww],[wo,w0,wc,wg,ww,wt],[w0,wc,w1D,wg,ww],[w0,w1D,wg,ww],[w1E,w0,wc,ww],[w0,wc,wg,wf,ww,w1c],[wT,w0,wc,wg,ww],[w1F,w0,wc,wg,ww],[w0,wc,wM,wg,ww],[w0,wc,wg,w1i,ww],[wQ,w0,wc,wg,wf,ww],[w0,wc,wg,wf,wh,ww],[w1G,w0,wc,wg,wf,ww],[w0,wg,wf,ww,wt],[w0,wc,wg,wf,ww,wD],[w0,wc,wf,ww,wD],[w1l,w0,wc,wf,ww],[w1m,w0,wc,wg,wf,ww],[w0,wc,wg,wz,wf,ww],[w0,wc,wg,wf,ww,wF],[w0,wc,wg,ww,wF],[wA,w0,wc,wg,wf,ww],[wA,w0,wc,wg,ww],[wL,w0,wc,wg,wf,ww],[w0,wc,wg,ww,wH]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5_0 : LevelN true s9_T 5 s9_d_5_0 := levelStep_fast (nl := 97) (nx := s9_x_4) (decHints s9_P 818 [16145932576274391859,2450523354892999734,2464053055922900992,18303135958080515587,12805997635173351936,1153233770793147961,5620828906629109728,4617561877501497601,12948658458135130180,16154882665311456772,9008496356888595,1225597239735230498,2378501134437516042,2454463596559663618,72914951652639234,1161961830946509345,144715788151962273,6706145426961203730,3810334323205275904,13525095492793078067,14685132353771016198,72413025198484244,72917081956421888,16292932805017538862,1309916514465553457,1067265164455313073,3529700477197484576,15132694944153662459,12826290067609813210,13907680604941515838,158227433477112356,3675466289907835424,2459002805206261776,2166761385390637537,1288115393344307456,4209740565497365280,2463869751248748547,746472475487502339,2449961960439152672,419644911891906816,15614789204542566403,1225598266449334277,878637668982923264,1784422846959584467,79673911651664064,3679722439563095249,13902912176908140013,1153207442105901297,6986188105609974576,3116843899389276177,18434378832750252288,1080899030302802944,2239154403740418824,390987434635367449,17298591358319300848,17380252090518973201,6988213412188779777,2318262148750189046,1404377368117694960,3600583987132346417,6088025776791429122,1085920630407231413,2387208257464087625,1455846033608339488,17838129]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_1 : List (List Nat) := [[wp,w0,wc,ww,wD],[w1H,w0,wc,wg,ww,wt],[w1I,w0,wc,wg,ww,wt],[w0,wc,wg,ww,wt,wD],[w0,wc,wg,wt,wD],[w1l,w0,wc,wg,ww,wt],[w1m,w0,wc,wg,wt],[w0,wc,wr,wg,ww,wt],[w0,wc,wg,ww,wt,wF],[wI,w0,wc,wg,ww,wt],[wu,w0,wc,wg,ww,wt],[wu,w0,wc,wg,ww],[w0,wc,wg,w1v,ww],[w1x,w0,wc,wg,wD],[w1J,wc,wg,ww],[w0,wc,wg,w1K,ww],[w0,wg,w1K,ww],[wV,wc,wg,ww,wD],[wW,wc,wg,ww,wD],[wW,wc,wg,ww],[w0,wc,wg,ww,wD,wF],[wX,w0,wc,wg,ww,wD],[wX,w0,wc,wg,ww],[w0,wc,wZ,wg,ww],[w0,wc,wg,ww,wD],[w0,wc,w16,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5_1 : LevelN true s9_T 5 s9_d_5_1 := levelStep_fast (nl := 97) (nx := s9_x_4) (decHints s9_P 440 [2167624437589950720,144118491227901471,17510273545358286858,5134124755329286225,1147644054716092416,1310284911024800832,3762510180981408559,4625249881385927444,437113048256218096,270483164319756560,5904291645245825782,17373555243683005743,14064496418093007714,332193262498636537,3414280900887076915,4611721349887427588,4611738808910885940,517632757920174080,135545732458361668,2386907940236689726,3593893475300417040,16145406730774343171,2093892356315104246,10589572612368826143,2395357820233974017,17988213640869838351,16169030974779228338,11743188109168545562,72399608222372865,15073531439457956624,10169137025314668360,17609343111907180596,17429214240800314449,72360321321469297,4829006690714259998,145804042734469187,3474037831604568066,3]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5 : List (List Nat) := (s9_d_5_0 ++ s9_d_5_1)
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := (LevelN_append s9_l_5_0 s9_l_5_1)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 69 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := [[w0,wc,wd,wg,ww],[wc,wd,wg,ww],[wC,w0,wc,wg,ww],[wC,wc,wg,ww],[wo,w0,wc,wg,ww],[w0,wc,wg,we,ww],[w1L,w0,wc,wg,ww],[w0,wc,wg,ww,w1c],[w1M,w0,wc,wg,ww],[wQ,w0,wc,wg,ww],[w0,wc,wg,wf,ww],[wp,w0,wc,wg,ww],[w0,wc,wg,ww,wt],[w1x,w0,wc,wg,ww],[w0,wc,w1N,wg,ww],[w0,wc,wg,ww,wD],[w1l,w0,wc,wg,ww],[w1m,w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 69) (nx := s9_x_5) (decHints s9_P 693 [13979185487830786531,16366978247889526785,3728426337619358467,16157518753383005751,2387509380909810867,2536373363348218146,2459284397222998899,1226354670280253995,3727611333501400880,2530509182773551979,2511920213573903067,2213204837628846594,9025893133430814,144153534115487762,2440968796382436880,3444904221070843938,1085898149410779934,16285614791163249194,12826286923456716305,153159810439709186,216176278245134638,2544008029097091085,153159908737622560,16149363378969518114,844445334691859,2354010422690971740,8867625050258284779,16228355200981533021,8870632243015499042,15077549913966580707,18290473287396628658,3607400971304299952,16357374017327406641,1644118304479206931,2238203128798262033,12401392204328452,17442160100988124211,8138392607270375216,230792979891949533,545358575971842,230533380507624208,11313044463328198896,17334619092825534496,89511108476416017,75647821644955934,15717317512726052880,3250225786698993673,17312698026689369227,15131003159972754560,1288066744451141648,13911619459695317778,1432162278003359769,1224984875108470977,224901814288515088,1792656187724923648,384850796222013]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 18 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 18) (nx := s9_x_6) (decHints s9_P 26 [11357299373038373747,12910758772971711563,242836575120187]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 16782920098433788136
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1],[0],[0,1],[1,0],[1,0,1]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,32,64,128]
def s10_QM : List Nat := [1,2,4,16]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 4485090715960753726
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (85,3,[1,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(85,3,[1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32]
def s11_QM : List Nat := [1,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [480]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s13_T : Nat := 2170205185142300190
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (85,3,[1,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(85,3,[1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16]
def s13_QM : List Nat := [1,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [736]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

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
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32]
def s14_QM : List Nat := [1,16,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s17_T : Nat := 247138800590783342
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (42405,6,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (39321,4,[0,3,2],false) := mkEqSlice (src := 0) (dst := 1) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (1285,3,[1,3],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (240,3,[0,1],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (50115,4,[0,3,1],false) := mkEqSlice (src := 1) (dst := 2) s17_B s13_B s13_L (by decide +kernel)
def s17_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[1,2,3],true),(42405,6,[0,1,3],false),(3855,4,[0,1,3],false),(13107,3,[0,3,2],false),(39321,4,[0,3,2],false),(1285,3,[1,3],false),(240,3,[0,1],false),(50115,4,[0,3,1],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(2,[(1,0,1)]),(2,[(1,1,2)]),(2,[(2,2,1)]),(2,[(2,1,2)]),(2,[(1,0,2)]),(8,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,256,512]
def s17_QM : List Nat := [1,16,128,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 14 14 511 7 9 512 18049651735527937 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[7,0,1,3,6,4,2,5,15,26,25,17,23,24,29,14],[18,19,20,21,22,30,31,32,34,40,78,16,28,33,35,36],[37,46,68,69,101,102,103,27,41,55,56,73,87,97,124,42],[43,45,9,47,49,51,52,54,57,58,62,65,66,67,70,71],[74,79,83,84,85,88,89,94,96,106,107,112,113,120,121,122],[8,38,39,44,48,50,53,59,60,63,64,72,75,77,80,81],[82,86,90,93,95,98,99,104,13,105,109,110,111,114,116,117],[118,119,61,11,76,91,92,100,108,115,123,10,12,125]]
def s17_d_2 : List (List Nat) := [[w1O,wT,ww],[wP,wT,w1P]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w1Q,wc,wg,w1R],[w1Q,w1x,wn,wg],[w1Q,wc,wg,w18],[w1Q,w1m,wo,wc],[w1Q,wu,w0,wc],[w1Q,wX,w0,wg],[w1S,w0,wc,ww],[wP,wc,wg,w1c],[wT,w1T,wg,ww],[w1U,wg,w1c,wt],[w1M,w1V,wT,wg],[w1V,wc,wr,w1c],[wT,w1P,ww,wt],[w1O,wc,ww,w1c],[w1W,wc,ww,w1c],[w1V,wT,w1P,ww],[w1X,wT,wg,ww],[wT,w1P,w1Y,ww],[w1X,wT,w1P,ww],[wP,wc,w1P,w1c],[w1Z,w0,wc,wr],[w20,w1Z,w0,wc],[w21,wc,wg,ww],[w22,w0,wc,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 8 [577752156992]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 24 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[wc,wd,wg,ww,w1R],[wc,wg,ww,w1R,w1c],[w23,w0,wc,ww,w1R],[w1x,wn,wd,wg,ww],[w1Q,wn,wc,wg,ww],[wT,wn,wc,wg,ww],[w24,w0,wc,wg,ww],[wu,wn,w0,wc,ww],[w0,w25,wc,wg,ww],[wc,wd,wg,ww,w18],[w1Q,wo,wc,wg,ww],[w1m,wo,wc,wd,ww],[w1M,w1Q,wc,wg,ww],[w26,w0,wc,wg,ww],[w0,wc,wd,w27,ww],[w0,w28,wd,wg,wt],[w1Q,w0,wc,wg,wt],[wu,w0,wc,wd,ww],[w0,wc,w29,wg,ww],[w1Q,w1x,w0,wc,wg],[w1Q,w0,wc,wg,wD],[w1Q,w1m,w0,wc,wg],[w0,w2a,wd,wg,ww],[wX,w0,wd,wg,ww],[w0,wc,wq,wg,ww],[w0,wc,w2b,wg,ww],[wc,wg,ww,w1B,w1c],[w0,wc,wg,w1B,wt],[w1x,w0,wc,wg,w1B],[wC,w0,wc,w27,ww],[wu,wC,w0,wc,ww],[w1V,wC,w1x,w0,wg],[w1M,wc,wg,ww,w2c],[wu,w2d,w0,wc,ww],[w0,w2e,wc,wg,ww],[wX,w2d,w0,wg,ww],[w2f,w0,wc,wg,ww],[wc,wN,wg,ww,w1c],[w0,wN,wg,ww,wt],[w1V,w0,wN,wg,ww],[w0,wc,wg,ww,w17],[wP,w0,wc,wg,ww],[w0,wc,wg,ww,w2g],[w1T,wc,wg,ww,w1c],[w1T,w0,wg,ww,wt],[w1m,w1T,w0,wc,ww],[w0,wc,wg,w18,wt],[w19,w0,wc,wg,ww],[wT,wo,wc,wg,ww],[w1b,w0,wc,wg,ww],[w2h,w0,wc,wg,ww],[wo,w0,wc,w16,ww],[wc,w2i,wg,ww,w1c],[w1U,wc,wg,ww,w1c],[w1M,wc,wg,w1c,wt],[w1M,w1V,wc,wg,w1c],[w1M,w2j,wc,wg,ww],[w1M,wT,wc,wg,ww],[w0,w2j,wg,ww,wt],[wT,w0,wg,ww,wt],[w1V,wT,w0,wg,ww],[wc,wg,w1c,w2k],[w2l,wc,wg,ww,w1c],[wc,w2m,wg,ww,w1c]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 24) (nx := s17_x_3) (decHints s17_P 129 [1693639543439706917,12736813911062423627,9378095704310942496,2383552190477969074,1778960441784934523,2391433700313772064,2595325121287789312,8575611395828199856,288762551341330689,18291442193]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w1V,wc,wg,w1c,wt],[w2j,wg,ww,w1c,wt],[wT,wg,ww,w1c,wt],[wc,w1P,ww,w1c,wt],[wc,wr,ww,w1c,wt],[wc,wr,ww,w1c],[w1V,w2j,wg,ww,w1c],[w1V,wT,wg,ww,w1c],[w1V,wc,w1P,ww,w1c],[wT,w2j,wc,wg,ww],[wT,wc,w1P,wg,ww],[wT,wc,w1P,ww],[wc,wg,w1Y,ww,w1c],[w1X,wc,wg,ww,w1c],[wc,w1P,w1Y,ww,w1c],[w1X,wc,w1P,ww,w1c],[w0,w2i,wg,ww,wt],[w1V,w0,w2i,wg,ww],[w0,w1U,wg,ww,wt],[w1U,wc,w2i,wg,ww],[w1M,w2i,wg,ww,wt],[w1M,w1V,w2i,wg,ww],[w1M,w1U,wc,w2n,ww],[w1M,w1U,wg,ww,wt],[w1M,w1V,w1U,wg,ww],[w1M,w1V,wc,wg,wt],[w1M,wc,wr,ww,wt],[w0,wc,w1r,ww],[w0,w2o,wc,w16,ww],[w0,wc,wg,wH,wt],[w1Z,w0,wc,wg,wt],[w1Z,w0,wc,wg],[w0,w28,wc,wr,wt],[w1H,wc,wg,ww,w2p],[wu,w1H,w0,wc,ww],[w0,wc,wr,ww,w2p],[wu,w0,wc,ww,w2p],[w0,wc,w2q,ww,wt],[w1I,w2r,wc,wg,ww],[w1I,wu,w0,wc,ww],[w2r,w0,wc,wr,ww],[wu,w2r,w0,wc,ww],[w1V,w0,wc,wr,ww],[w1V,w0,wc,wr,wt],[w1V,wu,w0,wc,wt],[w0,wr,w1K,ww,wt],[w0,wc,wr,ww,wt]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 24) (nx := s17_x_3) (decHints s17_P 110 [300831400314145296,12831953549506135200,156130660064699059,2931883195869410368,2067187562597534384,4617334489167802689,15785189124530585627,13850176736590496704,503555524]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4 : List (List Nat) := (s17_d_4_0 ++ s17_d_4_1)
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append s17_l_4_0 s17_l_4_1)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 111 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := [[w0,wc,wg,ww,w1R],[wn,wc,wd,wg,ww],[wn,wc,wg,ww,w1c],[wn,w0,wc,wg,ww,wt],[w1x,wn,w0,wc,wg,ww],[wo,wc,wd,wg,ww],[w1M,wc,wd,wg,ww],[w0,wc,wd,wg,wf,ww],[w2s,w0,wc,wd,wg,ww],[w0,w28,wc,wd,wg,ww],[w0,wc,wd,wg,ww,wt],[w1V,w0,wc,wd,wg,ww],[w1x,w0,wc,wd,wg,ww],[w1Q,w0,wc,wg,ww],[w0,wc,wd,wg,ww,wD],[w1m,w0,wc,wd,wg,ww],[w0,wc,wg,ww,w1B],[wC,wc,wg,ww,w1c],[wC,w0,w28,wc,wg,ww],[wC,w0,wc,wg,ww,wt],[w1V,wC,w0,wc,wg,ww],[wC,w1x,w0,wc,wg,ww],[w0,wc,w2t,ww],[w0,wc,wg,ww,w2c],[w1M,w2d,wc,wg,ww],[w2d,w0,wc,wg,wf,ww],[w2d,w0,wc,wg,ww,wt],[w1x,w2d,w0,wc,wg,ww],[w2d,w0,wc,wg,ww,wD],[w1m,w2d,w0,wc,wg,ww],[w0,wc,wN,wg,ww],[w1T,w0,wc,wg,ww],[w0,wc,wg,ww,w18],[wo,wc,wg,ww,w1c],[wo,w0,wc,wf,ww],[wo,w0,wc,wg,ww,wt],[w1V,wo,w0,wc,wg,ww],[w1m,wo,w0,wc,ww],[w1M,wc,wg,ww],[w0,wc,w1D,wg,ww],[w2u,w0,wc,wg,ww],[w1M,wc,wg,ww,w1c],[w1M,wc,wg,w1c],[w0,wc,wg,ww,w1c,wt],[w1V,w0,wc,wg,ww,w1c],[w0,w2j,wc,wg,ww],[wT,w0,wc,wg,ww],[w1F,w0,wc,ww],[w2o,wc,wg,ww,w1c],[wp,wc,wg,ww,w1c],[wc,wg,ww,w1c,wt],[w1V,wc,wg,ww,w1c],[w2j,wc,wg,ww,w1c],[wT,wc,wg,ww,w1c],[wc,w1P,wg,ww,w1c]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 111) (nx := s17_x_4) (decHints s17_P 883 [2688949316786590027,1225194827137957920,13066087199527084321,2378324195493894944,11208123736371898034,1229959963981712146,1520601157068801311,4796899036685800466,6202056062514894111,12698780112691971346,2383190498568442394,1518313483249126162,2171494074831340369,6650727294978272041,2243356809964420528,16279127367408944039,4778975465997151922,16939186166275781684,3220375154981150977,2252382632440251857,1298393567723658440,16163511766583206509,1639629201858504482,8219667661241455954,7792425961573650961,4977211499459522562,17438553504897727373,1369413188565194129,3652977657254096190,3829433321428668451,15929536517056569907,3538635183241770289,15128436746333589521,3616955527146622288,1158020840576585778,1163092008590639632,4621909221711361073,945735843279221762,17433718936131542225,2450803013584949781,3513356654269697858,16437577769382133834,3765854005755919889,1319593535374173442,1301277573729566977,1090487869484303380,4791284800948416068,15001211160526053918,2383003579003963344,2459255939555232786,5778719819777040977,1635336719583678803,15141782893081133858,16153889660001645103,2179814650518840388,4653329076441060080,4629775459750527006,306319558703197986,3395154671108684590,8943590338372760580,1131529681289514928,17874506524094542369,18622153665478800,16321315594442905604,288303090769207761,2438997384682602987,4774081871764655906,3030680657813829423,2603678994935058498,576]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[wc,w1P,ww,w1c],[w1F,wc,ww,w1c],[w0,wc,w2i,wg,ww],[w0,w1U,wc,wg,ww],[w1M,w0,wc,wg,ww,wt],[w1M,w1V,w0,wc,wg,ww],[w1M,wc,w2i,wg,ww],[w1M,w1U,wc,wg,ww],[wc,wg,ww,w1c],[w1M,wc,wg,ww,wt],[w1M,w1V,wc,wg,ww],[w0,wc,wM,wg,ww],[w2v,w0,wc,wg,ww],[w0,wc,wg,ww,w2k],[w0,w2o,wc,wf,ww],[w0,w2o,wc,wg,ww,wt],[w1m,w0,w2o,wc,ww],[w2w,wc,wg,ww],[w0,wc,wg,ww,wH],[wp,w0,wc,wg,ww,wt],[w1V,wp,w0,wc,wg,ww],[wp,w0,wc,ww,wD],[wc,w2x,wg,ww],[w2y,wc,wg,ww],[w1V,w0,wc,wg,ww],[w0,wc,w27,ww],[w2z,w0,wc,ww],[w0,w28,wc,wg,wt],[w1H,w0,wc,wg,ww,wt],[w0,wc,wg,ww,wt,w2p],[w1I,w0,wc,wg,ww,wt],[w2r,w0,wc,wg,ww,wt],[w1V,w0,wc,wg,ww,wt],[w1V,w0,wc,wg,wt],[w0,wc,wr,wg,ww,wt],[w0,wc,wr,ww,wt],[w0,wc,wr,ww],[wI,w0,wc,wg,ww,wt],[wu,w0,wc,ww,wt],[wu,w0,wc,ww],[w1V,w0,w2A,wc,wg,ww],[w1V,w2B,w0,wc,wg,ww],[w1V,w0,wc,w2C,wg,ww],[w0,wc,wg,ww,wt],[w1V,w1x,w0,wc,wg],[w2D,wc,wg,ww],[w2E,wc,wg,ww],[w1J,wc,wg,ww],[w0,wc,wg,w1K,ww],[w0,wg,w1K,ww],[w2F,w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 111) (nx := s17_x_4) (decHints s17_P 741 [445648487903638516,2450525635294065378,2318828104638128164,1229780947040301537,154587227047595844,3535643402277098769,15056747562561523781,1303724000199819509,13916709519398932546,1220828635839193352,10520941661866902545,4688826728050666768,14141345436526464063,4630230510457604809,1187996625362042400,14047853188172770322,14640957823414830084,13970373027234318538,16150473555017084427,3612205833881059377,4635611538035577680,6139303635886281456,4842218297899549957,230542501496438868,1144744453814431237,712184481599140622,4629771061906657362,361711903029928260,13514110554539491,4918180314317074515,2328449313251930965,4976779395896189278,3841889417359066437,6709325636028093264,3738075673206816261,361770387888162206,5791400233198238549,4540178254276854768,1923174634209873185,17596673348102720527,18088214583176012099,5769204925316728252,5976333743792791301,17362490640467708975,4836621856141340675,4482282781065470750,17362449816518521808,2589603871468019760,2242234195674133567,9081746279394688516,2377994084025442597,3473351734670458913,5764702024936804352,1332530990177724117,1332522211201901585,4836375493559313169,230531312568508705,4747643930542334750,3473122912758677059,361763725819109427,88312635216965]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w2F,w0,wg,ww],[w0,w2a,wc,wg,ww],[wX,w0,wc,wg,ww],[w2G,wc,wg,ww],[w0,wc,w16,wg,ww],[w0,w2H,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 111) (nx := s17_x_4) (decHints s17_P 122 [4908413765409785157,23857280909001792,5787181954172474197,216225563538359557,4763649786955285811,1090188885933032448,16158369203530706432,6124931918844986161,5842044925187]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := (s17_d_5_0 ++ (s17_d_5_1 ++ s17_d_5_2))
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append s17_l_5_0 (LevelN_append s17_l_5_1 s17_l_5_2))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 112 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[wn,w0,wc,wg,ww],[w0,wc,wd,wg,ww],[wC,w0,wc,wg,ww],[w2d,w0,wc,wg,ww],[wo,w0,wc,wg,ww],[w0,wc,wg,we,ww],[w1L,w0,wc,wg,ww],[w0,wc,wg,ww,w1c],[wc,wg,ww,w1c],[w1M,w0,wc,wg,ww],[w1M,wc,wg,ww],[wQ,w0,wc,wg,ww],[w0,w2o,wc,wg,ww],[w0,wc,wg,wf,ww],[w2s,w0,wc,wg,ww],[wp,w0,wc,wg,ww],[w0,w28,wc,wg,ww],[w0,wc,wg,ww,wt],[w1V,w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 112) (nx := s17_x_5) (decHints s17_P 820 [12759033170030043873,1229702469619028244,9300465786343998789,1306362829415309841,3106157425645916795,13988745737654133402,1230096310386573868,16213259559934038294,2180043189770183027,1234586512010194123,13988855672217804321,2387313600161128997,13061971591978488353,9364075840936402014,1231383827446157585,1264735335344419088,729474301732975409,16289908057416848099,3324821200714146322,2460131103031238148,1275065228011311652,16222268296870829265,13915632329457524999,2310954437490446880,18826924383076626,2246781776312524036,4548686365027483725,18383427730273014039,8943588174023684096,16284099174795846284,1252300875717755123,7057441311331324209,2291982433581613329,1289160955535680513,18432885915475972399,4629807068226782242,2459861645123330592,1305505277807830063,4612813095710102034,5922570171813216736,230885335462982980,16388866239072760803,10036569935625850706,2311525579812467188,247965161904939028,1548678621317574192,230634676361032192,3839799168998573312,3400221223425164100,1369147076168910141,3683168446995178275,5629293049871983619,12752521803951432516,4540192831199966000,417457430994026762,6633520790504408446,17295235441698484224,16047102486479130832,1130648834415251465,17493091128514375981,14537849329062895744,17297815733136027146,9437800168640480224,364860998754964908,18071189470204396368,594194371450742017,5766021560769974253,16145950763242598640,2]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w1x,w0,wc,wg,ww],[w0,wc,w1N,wg,ww],[w0,wc,wg,ww,wD],[w1l,w0,wc,wg,ww],[w1m,w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 112) (nx := s17_x_5) (decHints s17_P 219 [16424909454038925328,6557244553605160704,3314964894139139017,3692724328307175908,17524425617841593906,16366630131450770243,2175294707513295619,18019021023429060,8282964153087565844,3473192249032045280,3680323954022755843,2175770796046365443,3593928784753213508,1171515616864059454,3458805127035289606,4829066972111287347,2162572284977480704,3342387]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := (s17_d_6_0 ++ s17_d_6_1)
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append s17_l_6_0 s17_l_6_1)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 24 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 24) (nx := s17_x_6) (decHints s17_P 26 [13237881085241641035,12948355570056935864,415672353860402106]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s19_T : Nat := 101895496371143018
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (204,3,[0,2],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (50115,6,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (771,3,[0,3],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (240,3,[0,1],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(21845,5,[1,2,3],false),(13107,4,[0,2,3],false),(204,3,[0,2],false),(50115,6,[0,1,3],false),(771,3,[0,3],false),(240,3,[0,1],false)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,0,1)]),(4,[]),(5,[]),(0,[(1,0,2)]),(0,[(0,0,1)]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[1]],[1,3,5,6,8],[0,2,4,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,64,256]
def s19_QM : List Nat := [1,4,16,128,512,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 9 9 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[2,1,0,4,5,3,11,8,9,10,12,13,14,6,7,23],[27,28,15,16,17,18,20,33,21,22,19,25,26]]
def s19_d_4 : List (List Nat) := [[wc,w2I,wg,ww,w1c],[w0,wc,wg,w1c,w2k],[w0,wc,wg,ww,w2J],[w2l,w0,wc,wg,ww],[w2K,w0,wc,wg,ww],[w2L,w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 9 [302252817]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 6 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w2o,wc,we,ww],[w0,wc,wg,ww,w2c],[w2d,w0,wg,ww,wt],[w0,w2o,wc,wg,ww,w1c],[w0,w2j,wc,wg,ww,w1c],[w2M,w0,wc,wg,ww,w1c],[w0,wc,w2I,wg,ww],[w0,wc,wg,ww,w2k],[w0,wc,w2x,wg,ww],[wc,w2x,wg,ww],[w2F,w0,wg,ww],[w2r,w0,wc,wg,ww],[wu,w0,wc,ww],[w0,w2G,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 6) (nx := s19_x_4) (decHints s19_P 203 [5779318255318676770,144681097530454096,1369394651769999889,180443065195036929,9080870997987476,4288326112641200144,4683756119445741857,1165886950472032403,136055861799813182,2320289561229467934,135971174454059266,3602923545429664094,18303161178145235780,2316048744878982150,11778]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 14 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w0,wc,wd,wg,ww],[w2d,w0,wc,wg,ww],[w0,wc,wg,ww,w1c],[wQ,w0,wc,wg,ww],[w0,w2o,wc,wg,ww],[w0,wc,wg,wf,ww],[w0,w28,wc,wg,ww],[w0,wc,wg,ww,wt],[w1V,w0,wc,wg,ww],[w1m,w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 14) (nx := s19_x_5) (decHints s19_P 351 [12771681044485247970,844429226148100,1230345891707272708,10241504548738371859,2450855472162484961,291047464228892192,306244850628496174,144645445656003419,13700794508571127297,16222382650438984224,4296490360979395761,1225279862605884944,1153203198631534963,1233426655071044067,1229483798100447603,1302132592376683488,2168259887077909310,2166250124827761843,3315568749662179808,1226122598170099714,15781789601871298832,1226071055710364129,16149399262899212545,66149084953641233,4849818247087788064,807395380]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 10 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 10) (nx := s19_x_6) (decHints s19_P 24 [838341036742972034,2021108648586737435,43867]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 85006740066533678
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (1285,3,[1,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (255,3,[0,1,2],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (771,3,[0,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(21845,4,[1,3,2],false),(13107,4,[0,2,3],false),(1285,3,[1,3],false),(255,3,[0,1,2],false),(771,3,[0,3],false)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,256]
def s20_QM : List Nat := [1,16,64,128,512,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 5 5 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[2,0,1,4,3,5,6,7,8,10,9,11,12,13,14,15],[16,17,18,19,20]]
def s20_d_2 : List (List Nat) := [[wd,w2N,wt]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[wT,wd,wg,ww],[wM,wd,wg,ww],[w1Q,wQ,wc,wg],[w2O,w0,wc,ww],[w2P,wd,wg,wt],[w1Q,wd,wg,wt],[wu,wd,ww,wt],[wc,wd,w2N,ww],[w2O,wc,wd,ww],[w1Q,w2Q,wc,wg],[wS,w0,wc,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 1) (nx := s20_x_2) (decHints s20_P 4 [20560]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 11 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[wc,wd,wg,ww,w1c],[wQ,wc,wd,wg,ww],[w0,wd,wg,ww,wt],[w0,wc,wg,ww,w2p],[w1Q,w0,wc,wg,ww],[wd,wg,ww,wt],[wc,w2P,wd,wg,ww],[wc,wd,wg,ww,w2p],[w1Q,wc,wd,wg,ww],[w2Q,wc,wd,wg,ww],[wT,w0,wc,wg,ww],[w0,wc,wM,wg,ww],[w2r,w0,wc,wg,ww],[wu,w0,wc,ww,wt],[wu,w0,wc,ww],[w0,w2D,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 11) (nx := s20_x_3) (decHints s20_P 51 [11129098372067239461,13412038595929191185,5853381787223000321,219228188694]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 16 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w0,wc,wd,wg,ww],[wc,wd,wg,ww],[wC,wc,wg,ww],[w0,wc,wg,ww,w1c],[wQ,w0,wc,wg,ww],[w0,wc,wg,ww,wt],[w1x,w0,wc,wg,ww],[w0,wc,wg,ww,wD],[w1m,w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 16) (nx := s20_x_4) (decHints s20_P 182 [1252371236141474529,16289824040068065026,1948654769034306050,2485443909387303723,4702286881736379936,5022098598222148226,2965357850887527938,230849192764577810,1484800468238664451,235069276208508964,14128943510651182,298418519630954560,4416083985152]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 9 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 9) (nx := s20_x_5) (decHints s20_P 26 [3648339014461101649,756579975729666]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s22_T : Nat := 233627795547095870
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (21845,6,[1,2,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(21845,6,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[],[2],[1],[1,2],[2,1],[2,1,2]],[1,2,3,4,5,8,9],[0,6,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,256,512]
def s22_QM : List Nat := [1,64,128,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [53216]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s24_T : Nat := 157065433632866862
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (255,3,[0,1,2],false) := mkSlice (w := 0) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(43690,4,[1,2,3],true),(3855,3,[0,1,3],false),(255,3,[0,1,2],false),(43605,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,512]
def s24_QM : List Nat := [1,16,64,128,256,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,4,1,2,5,7,6,8,3,10,9]]
def s24_d_2 : List (List Nat) := [[wA,wC,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 1 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[wC,wg,wf,ww],[w1V,wC,wg,ww],[wA,w0,wc,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 1) (nx := s24_x_2) (decHints s24_P 2 [17]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 3 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[wC,wc,wg,ww],[w0,wc,wg,wf,ww],[w1V,w0,wc,wg,ww],[w0,wc,wg,ww,wD]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 3) (nx := s24_x_3) (decHints s24_P 13 [642141387059456]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 4 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 4) (nx := s24_x_4) (decHints s24_P 17 [2551907750747574752,805]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 858511778817641450
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,64,128,256,512,2048]
def s25_QM : List Nat := [1,4,16,1024,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [36832]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s29_T : Nat := 3385069721987198714
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (17476,3,[2,3],false) := mkSlice (w := 2) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s29_B s14_B s14_L (by decide +kernel)
def s29_Z : List SliceD := [(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(17476,3,[2,3],false),(65280,3,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192]
def s29_QM : List Nat := [1,4,256,4096,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s29_d_3 : List (List Nat) := [[w28,w2x,wg,ww],[w0,w28,w1N,wg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w0,w28,wg,ww],[w0,wc,w1N,wg,ww],[w1m,w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 9 [14010098213]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 3 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 3) (nx := s29_x_4) (decHints s29_P 11 [28221294154488288]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s31_T : Nat := 265153473982366638
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (1285,3,[1,3],false) := mkSlice (w := 0) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s31_B s3_B s3_L (by decide +kernel)
def s31_Z : List SliceD := [(21845,4,[1,3,2],false),(1285,3,[1,3],false),(13107,3,[0,3,2],false),(43605,4,[0,1,2],false)]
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
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,32,128,256,512]
def s31_QM : List Nat := [1,16,64,1024,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,4,2,3,5,6]]
def s31_d_3 : List (List Nat) := [[wu,w0,wc,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[wc,wg,ww,w1c],[w0,wc,wg,ww,wt],[w1x,w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 1) (nx := s31_x_3) (decHints s31_P 8 [69271569]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 3 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 3) (nx := s31_x_4) (decHints s31_P 14 [16240916207249663968,1]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s33_T : Nat := 283168147373949934
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s33_B s4_B s4_L (by decide +kernel)
def s33_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32,64,128,256,512]
def s33_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [1504]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 845000773773953978
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
def s34_Z : List SliceD := [(21845,4,[2,3,1],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[],[2]],[1,3,4,5,7,8,9,11],[0,2,6,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,16,32,128,256,512,2048]
def s34_QM : List Nat := [1,4,64,1024,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,wc,wg,ww]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s41_T : Nat := 3162100952939498
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (1431655765,8,[2,3,1,4],false) := mkSlice (w := 0) s41_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (858993459,5,[0,3,2,4],false) := mkSlice (w := 0) s41_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s41_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (2576980377,8,[0,3,2,4],false) := mkEqSlice (src := 0) (dst := 1) s41_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) s41_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_5 : SliceProp true s41_R s41_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s41_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_6 : SliceProp true s41_R s41_T (2290649224,4,[2,3,4],true) := mkSlice (w := 3) s41_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_7 : SliceProp true s41_R s41_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_8 : SliceProp true s41_R s41_T (20560,3,[1,3],false) := mkSlice (w := 4) s41_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_9 : SliceProp true s41_R s41_T (65535,6,[0,2,3,1],false) := mkSlice (w := 0) s41_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_10 : SliceProp true s41_R s41_T (84215045,4,[3,4,1],false) := mkSlice (w := 0) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_11 : SliceProp true s41_R s41_T (3284386755,7,[0,1,3,4],false) := mkEqSlice (src := 1) (dst := 2) s41_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_12 : SliceProp true s41_R s41_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s41_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_13 : SliceProp true s41_R s41_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s41_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_14 : SliceProp true s41_R s41_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s41_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_15 : SliceProp true s41_R s41_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s41_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_16 : SliceProp true s41_R s41_T (4027576335,6,[0,4,1,2],false) := mkEqSlice (src := 2) (dst := 3) s41_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_17 : SliceProp true s41_R s41_T (5570645,5,[1,2,4],false) := mkSlice (w := 0) s41_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_18 : SliceProp true s41_R s41_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s41_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_19 : SliceProp true s41_R s41_T (2857740885,8,[0,1,2,4],false) := mkEqSlice (src := 0) (dst := 3) s41_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_20 : SliceProp true s41_R s41_T (3425946675,6,[0,4,1,2],false) := mkEqSlice (src := 1) (dst := 3) s41_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_21 : SliceProp true s41_R s41_T (16843009,3,[3,4],false) := mkSlice (w := 0) s41_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_22 : SliceProp true s41_R s41_T (2779096485,7,[0,3,1,4],false) := mkEqSlice (src := 0) (dst := 2) s41_B s20_B s20_L (by decide +kernel)
def s41_Z : List SliceD := [(1431655765,8,[2,3,1,4],false),(858993459,5,[0,3,2,4],false),(286331153,4,[3,2,4],false),(2576980377,8,[0,3,2,4],false),(252645135,5,[0,1,3,4],false),(3342387,3,[0,4,2],false),(2290649224,4,[2,3,4],true),(1347440720,4,[1,3,4],false),(20560,3,[1,3],false),(65535,6,[0,2,3,1],false),(84215045,4,[3,4,1],false),(3284386755,7,[0,1,3,4],false),(16711935,6,[0,1,2,4],false),(50529027,4,[0,3,4],false),(3435973836,6,[0,2,3,4],false),(52428,3,[0,2,3],false),(4027576335,6,[0,4,1,2],false),(5570645,5,[1,2,4],false),(13369548,3,[0,2,4],false),(2857740885,8,[0,1,2,4],false),(3425946675,6,[0,4,1,2],false),(16843009,3,[3,4],false),(2779096485,7,[0,3,1,4],false)]
set_option maxRecDepth 16384 in
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_22
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[(0,1,3),(1,4,0)]),(10,[]),(0,[(0,0,2)]),(11,[]),(12,[]),(0,[(0,0,2),(1,4,1)]),(0,[(2,3,0),(1,4,1),(0,0,2),(1,6,1)]),(0,[(2,3,0),(0,0,2),(1,5,1)]),(0,[(0,0,2),(1,4,1),(1,1,3)]),(13,[]),(14,[(1,1,2)]),(15,[]),(3,[(1,1,3)]),(14,[(2,1,2)]),(16,[(2,1,3)]),(3,[(2,3,1)]),(17,[]),(9,[]),(0,[(0,0,2),(1,4,3)]),(9,[(0,1,3)]),(0,[(0,0,2),(1,4,3),(1,1,3)]),(14,[(1,1,3)]),(18,[]),(19,[(0,1,2),(1,4,3)]),(14,[(1,1,3),(2,4,2)]),(14,[(2,1,3)]),(14,[]),(3,[(1,1,2)]),(0,[(1,0,1),(0,0,2)]),(9,[(0,2,3),(0,1,3)]),(3,[(2,1,2)]),(3,[(1,2,3)]),(12,[(1,2,3)]),(3,[(1,2,3),(2,4,1)]),(3,[(2,3,2),(1,4,1)]),(12,[(2,3,2)]),(3,[(2,3,2)]),(0,[(2,3,0),(1,4,1),(0,0,2)]),(0,[(2,3,0),(0,0,2)]),(3,[(0,1,3)]),(19,[(0,1,2)]),(3,[(0,1,3),(1,4,2)]),(0,[(1,1,3),(0,0,2)]),(11,[(1,2,3)]),(14,[(1,2,3)]),(3,[(1,1,3),(0,4,0)]),(3,[(1,1,3),(2,4,2),(0,0,4)]),(3,[(1,1,3),(2,4,0)]),(20,[(2,1,2)]),(3,[(1,1,3),(2,4,0),(0,2,4)]),(3,[(1,1,3),(2,4,0),(2,4,2)]),(3,[(1,1,3),(0,4,2)]),(3,[(1,1,3),(2,4,2)]),(3,[(2,1,3)]),(17,[(0,0,1)]),(17,[(2,0,1)]),(0,[(2,2,0),(1,4,1)]),(0,[(2,2,0)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,4,3)]),(0,[(2,0,2),(1,1,3)]),(17,[(2,1,0)]),(9,[(0,2,3)]),(21,[]),(17,[(1,0,2)]),(0,[(1,1,2)]),(14,[(1,1,2),(2,4,3)]),(22,[]),(22,[(1,1,3)]),(22,[(1,1,3),(2,4,0)]),(22,[(2,3,1)]),(20,[(1,1,3),(2,4,2)]),(17,[(2,0,2)]),(0,[(2,2,1),(1,4,3)]),(9,[(2,3,2)]),(0,[(1,1,3),(2,2,4)]),(0,[(2,2,1)]),(19,[]),(19,[(0,2,3)]),(19,[(0,2,3),(2,1,4)]),(12,[(0,2,3)]),(19,[(0,2,3),(1,4,0)]),(19,[(1,2,3)]),(17,[(1,1,2)]),(19,[(1,2,3),(0,4,1)]),(19,[(1,2,3),(2,4,0),(0,1,4)]),(19,[(1,2,3),(2,4,0)]),(12,[(2,2,3)]),(19,[(2,2,3)]),(17,[(2,2,1)]),(19,[(2,3,2)]),(0,[(0,2,3)]),(17,[(0,0,2)]),(0,[(0,2,3),(1,4,1)]),(0,[(1,2,3)]),(16,[]),(22,[(2,1,3)]),(0,[(1,2,3),(0,4,0)]),(17,[(1,0,2),(0,3,1)]),(0,[(1,2,3),(0,4,0),(1,1,3)]),(0,[(1,2,3),(1,1,3)]),(0,[(2,2,3),(1,4,1)]),(19,[(2,1,3)]),(0,[(2,2,3)]),(0,[(2,2,3),(1,1,3)]),(0,[(2,0,1)]),(0,[(1,0,1)]),(16,[(1,1,3)]),(0,[(2,0,1),(1,4,3)]),(0,[(1,1,3),(2,0,4)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,2,4)]),(17,[(0,1,2)]),(0,[(0,0,3),(1,4,1)]),(0,[(1,0,3)]),(0,[(1,0,3),(2,4,1)]),(0,[(2,0,3)]),(0,[(2,3,0),(1,4,1)]),(0,[(2,3,0)]),(0,[(1,1,3)]),(0,[(1,1,3),(0,4,2)]),(0,[(1,1,3),(1,2,4),(0,5,0)]),(17,[(2,2,0)]),(3,[(1,1,3),(1,0,4)]),(0,[(1,1,3),(0,0,4)]),(0,[(2,3,1)])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,3,5,6,7,8,9,11,12,13,16,17,19],[0,2,4,10,14,15,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [2,8,32,64,128,256,512,2048,4096,8192,65536,131072,524288]
def s41_QM : List Nat := [1,4,16,1024,16384,32768,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 135 135 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[8,4,1,7,6,5,18,2,13,0,20,31,26,10,35,25],[53,12,41,28,52,30,83,33,154,22,44,72,19,34,21,96],[23,3,71,73,9,136,161,149,138,174,27,135,142,148,89,118],[139,140,141,144,145,147,152,153,155,75,29,14,37,84,128,146],[150,151,157,196,269,296,299,11,137,143,156,131,158,17,162,193],[246,304,305,333,82,103,465,133,159,165,175,176,185,186,189,195],[197,198,211,213,215,232,234,236,248,251,252,254,270,92,282,295],[302,306,317,332,337,51,117,164,166,167,168,169,170,171,172,173],[177,24,179,181,184,192,194,199,200,201,207,209,210,216,219,225],[231,233,237,240,247,249,250,263,264,266,268,272,273,274,277,280],[284,290,291,300,318,319,324,330,331,358,81,129,123,107,57,178],[180,182,183,187,188,190,202,203,204,206,212,214,217,218,220,221],[223,224,229,230,239,243,255,77,257,258,262,271,275,276,278,279],[283,104,285,287,289,292,297,298,301,303,308,309,310,311,312,313],[314,316,323,335,336,340,341,342,346,347,353,354,357,47,76,91],[114,487,494,122,124,115,163,191,205,208,222,226,228,235,238,241],[242,244,253,256,259,260,261,265,267,98,281]]
def s41_d_3 : List (List Nat) := [[w0,w2R,w2S,w2T],[w2U,wD,w2V,w2T]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 1 [10]) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
def s41_x_3 := toC16 s41_d_3
theorem s41_n_3 : 2 = s41_d_3.length := rfl
def s41_d_4 : List (List Nat) := [[w2W,wc,w2I,ww,w2X],[wc,w2I,wD,w2V,w2T],[wj,wc,ww,w2Y,w2X],[w2Z,w0,w2R,w2k,w2X],[w0,w2R,wD,w2V,w2T],[w30,w0,wD,w2V,w2T],[w0,wc,w31,w2V,w2T],[w2U,wg,ww,w2V,w2T],[w32,w0,wc,wg,w2X],[w2U,w2o,wD,w2X,w2T],[w33,wj,wc,ww,w2X],[w34,w2o,ww,w35,w2X],[w36,w0,wg,ww,w2X],[w2U,w2o,w37,ww,w2X],[w2Z,w2U,w2o,ww,w2X],[w0,wc,wg,w38,w2T],[w39,wc,w3a,ww,w2X],[w3b,wc,w31,w2X,w2T],[w2U,wc,wg,w3c,w2X],[w0,w3d,wg,ww,w2X],[w3e,w0,wg,ww,w2X],[w3f,wc,w31,w2X,w2T],[w2U,w3g,wg,ww,w2X],[w2U,w3h,wg,ww,w2X],[w3i,wc,w3j,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 2) (nx := s41_x_3) (decHints s41_P 14 [12298393844283658652,1642]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 25 = s41_d_4.length := rfl
def s41_d_5_0 : List (List Nat) := [[wc,w2I,wg,w2k,w2X,w2T],[wc,w2I,wg,ww,w2X,w3k],[wc,w2I,wg,ww,w2X,w3l],[w3m,w3n,wc,w2I,ww,w2X],[w3n,wc,w2I,wg,w2X,w2T],[wc,w2I,ww,wD,w2X,w2V],[wc,w2I,wg,ww,w2V,w2T],[w3o,wc,w2I,wg,ww,w2V],[w3p,wc,w2I,wg,ww,w2X],[wc,w2I,wg,ww,w3q,w2X],[w3r,wc,w2I,wg,ww,w2T],[w3s,wc,w2I,ww,wD,w2X],[w2o,wc,w2I,wD,w2X,w2T],[w2o,wc,w2I,ww,w35,w2X],[w3t,wc,w2I,wg,ww,w2X],[w2Z,w2o,wc,w2I,ww,w2X],[w3u,wc,w2I,wg,ww,w2X],[w0,wc,wg,w2k,w2V,w2T],[w3p,w0,wc,wg,w2k,w2X],[w0,wc,wg,ww,w2X,w3k],[w0,wc,wg,w3q,w2k,w2X],[w3r,w0,wc,wg,w2k,w2T],[w0,wc,w3v,ww,w2k,w2X],[w0,w2o,wc,w35,w2k,w2X],[w0,w2o,wc,ww,w2Y,w2X],[wj,wc,wg,ww,w2X,w3k],[w3t,w0,wc,wg,ww,w2X],[w3w,w0,wc,wg,w2k,w2X],[w0,wc,wg,w35,w2k,w2X],[w0,wc,wg,ww,w2Y,w2X],[w2Z,w0,wc,ww,w2k,w2X],[w0,w2R,wg,w2k,w2X,w2T],[w30,w0,wg,w2k,w2X,w2T],[w0,wc,w37,w2k,w2X,w2T],[w2Z,w0,wc,w2k,w2X,w2T],[w0,w3g,wg,ww,w2X,w3k],[w30,w0,wg,ww,w2X,w3k],[w0,wc,w3x,ww,w2X,w3k],[w2Z,w0,wc,ww,w2X,w3k],[w3p,w0,wc,wg,ww,w2X],[w3p,w0,wc,wg,w2X,w3k],[w0,wc,wg,ww,w3y,w2T],[w3o,w0,wc,wg,ww,w3y],[w3z,w2Z,w0,wc,ww,w2X],[w0,wc,wg,ww,w3l,w2V],[w3r,w0,wc,wg,ww,w3l],[w3n,w0,wc,wg,w2V,w2T],[w3p,w3n,w0,wc,wg,w2X],[w3n,w0,wc,wg,w3q,w2X],[w3n,w3r,w0,wc,wg,w2T],[w2W,w0,w2o,wc,ww,w2X],[w3n,w0,w2o,wc,w35,w2X],[w0,w2o,wc,wD,w2V,w2T],[w3p,wj,wc,wg,ww,w2X],[w0,wc,ww,wD,w2V,w2T],[w0,wc,wD,w2V,w2T],[w0,wc,ww,w3A,w2X,w2V],[w1l,w0,wc,ww,w2V,w2T],[w1l,w3o,w0,wc,ww,w2V],[w0,wc,ww,w31,w2X,w2V],[w0,wc,w3B,ww,w2V,w2T],[w0,wc,w3B,ww,w2X,w3k],[w3p,w0,wc,w3B,ww,w2X],[w3p,w0,wc,wg,w2X,w2T]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_5_0 : LevelN true s41_T 5 s41_d_5_0 := levelStep_fast (nl := 25) (nx := s41_x_4) (decHints s41_P 105 [14609994757902180882,12394226416178874825,10525635945577894300,2965922518440927010,1471342506146147782,10016194743653222803,13308257145080821009,563319767311257608,2483096445]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5_1 : List (List Nat) := [[w0,w2R,wg,ww,w2V,w2T],[w30,w0,wg,ww,w2V,w2T],[w0,wc,w37,ww,w2V,w2T],[w2Z,w0,wc,ww,w2V,w2T],[w0,wc,wg,w3C,w2V,w2T],[w3p,w0,wc,wg,w2V,w2T],[w3D,w3p,w0,wc,wg,w2X],[w0,wc,wg,w3C,w2X,w3k],[w3E,w3p,w0,wc,wg,w2X],[w3p,w0,wc,wg,w1c,w2X],[w3p,wQ,w0,wc,wg,w2X],[w0,wc,wg,w3F,w2X,w2T],[w3s,w0,w2o,wc,w2X,w2T],[w3t,w0,wc,ww,wD,w2X],[w0,w3G,wc,wD,w2X,w2T],[w3t,w0,wc,wD,w2X,w2T],[w0,w2o,w2R,wD,w2X,w2T],[w30,w0,w2o,wD,w2X,w2T],[w1l,w3t,w0,wc,ww,w2X],[w1l,w0,w3u,wc,ww,w2X],[w0,wc,wg,ww,w3H,w2X],[w33,w0,wc,wg,ww,w2X],[wj,wc,w3v,ww,w2X],[w33,w0,w2o,wc,ww,w2X],[w0,w2o,w3I,ww,w35,w2X],[w3J,w0,w2o,ww,w35,w2X],[w0,w2R,wg,ww,w2X,w3k],[w0,wc,w37,ww,w2X,w3k],[w3K,w30,w0,wg,ww,w2X],[wj,w3t,wc,wg,ww,w2X],[w3t,w0,wd,wg,ww,w2X],[w3t,w2d,w0,wg,ww,w2X],[w2Z,w0,w2o,w2R,ww,w2X],[w2U,w2o,wg,ww,w2X,w2T],[w30,w0,w2o,w37,ww,w2X],[w2Z,w30,w0,w2o,ww,w2X],[w0,w2o,wc,w3L,ww,w2X],[w0,wc,w37,ww,w2X,w3M],[w1l,w0,wc,w3N,ww,w2X],[wc,wg,w3O,ww,w2X,w2T],[wc,wg,w3N,w3O,ww,w2X],[w3w,w0,wc,wg,wH,w2X],[w0,wc,wg,w35,wH,w2X],[w0,w2R,wg,wH,w2X,w2T],[w0,w2R,wg,ww,w2X,w3P],[w2d,w0,w3Q,wg,ww,w2X],[w0,wc,w3R,ww,w2X,w3S],[w3T,w0,wg,ww,w3U,w3S],[w3V,w0,wc,ww,w3U,w3S],[w3W,w3w,w0,wg,wt,w2X],[w0,wg,ww,wt,w2X,w3X],[w0,wc,ww,wD,w2X,w3Y],[w0,wc,wr,wD,w2X,w2T],[w3Z,w0,wc,wg,wD,w2T],[w0,wg,ww,wt,w2X,w40],[w3o,w0,w41,wg,wt,w2X],[w0,wc,wr,ww,w35,w2X],[w2Z,w0,wc,wr,ww,w2X],[w0,wc,wg,w42,ww,w2X],[w0,w43,wc,wg,ww,w2X],[w3w,w2r,w0,wc,wg,w2X],[w3w,w0,w44,wg,wt,w2X],[w3Z,w3w,w0,wc,wg,w2X],[w45,w0,wc,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_5_1 : LevelN true s41_T 5 s41_d_5_1 := levelStep_fast (nl := 25) (nx := s41_x_4) (decHints s41_P 73 [17296919392572003933,16095117402775097312,15056435885816768032,5392427693902896541,14040202588724596217,3521758441109320412,6492513171278214203,88919544958450]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5_2 : List (List Nat) := [[w0,wc,ww,wD,w2X,w46],[w0,wc,w2C,wD,w2X,w2T],[w0,wc,wg,w47,ww,w2X],[w0,wc,wg,wD,w48,w2T],[w49,w0,wc,wg,ww,w48],[w0,wc,wg,ww,w38,w2X],[w0,w2R,wg,ww,w48,w2T],[w49,w1V,w0,wg,ww,w4a],[w1V,w0,wg,ww,w4b,w2X],[w0,w4c,wg,ww,w2X,w4d],[w3w,w0,wc,wg,w2X,w4d],[w3w,w1x,w0,w4c,wg,w2X],[w3w,w4e,w0,wc,wg,w2X],[w49,w4f,w0,wc,wg,ww],[w4f,w0,w41,wg,ww,w2X],[w0,wc,ww,w4g,w2X,w3S],[w0,wg,ww,w4h,w2X,w4a],[w0,wc,ww,w31,w2X,w3S],[w3w,w0,wc,w3B,ww,w2X],[w0,wc,wg,w31,w2X,w2T],[w3D,w0,wc,wg,w31,w2X],[wc,w3B,w3a,ww,w2X,w2T],[w3D,wc,w3B,w3a,ww,w2X],[w3b,wc,ww,w31,w2X],[w0,wc,w3B,w31,w2X,w2T],[w3D,w0,wc,w3B,w31,w2X],[w4i,w0,wc,w3B,ww,w2X],[w0,wc,w3B,ww,w2X,w3l],[w4j,w0,wc,w3B,w2X,w2T],[w0,w2R,w3B,ww,w2X,w2T],[w39,w0,wc,w3B,ww,w2X],[w0,wc,w3B,w4k,ww,w2X],[w4f,w0,w2R,wg,w2X,w2T],[w4f,w0,w2R,wg,ww,w2X],[w4f,w0,wc,wg,ww,w4l],[w0,wc,ww,w4m,w2X,w3S],[w0,wc,wg,w4m,w2X,w2T],[w3D,w0,wc,wg,w4m,w2X],[w3w,w0,wc,wg,w4n,w2X],[w0,w2R,wg,w4n,w2X,w2T],[w3W,w2U,wg,ww,w2X,w2T],[w4o,wc,wg,ww,w2X,w4p],[w49,w0,wc,w37,ww,w2T],[w0,w2R,wg,wD,w2X,w4q],[w0,wc,w3x,wD,w2X,w2T],[w0,wc,w4r,wD,w2X,w2T],[w2U,wc,wg,wD,w2X,w2T],[w0,w4s,wc,wD,w2X,w2T],[wc,w37,w3j,wD,w2X,w2T],[w4t,w0,wc,wD,w2X,w2T],[w4u,w0,wc,ww,w2X,w40],[w2Z,w0,w41,wc,ww,w2X],[w0,wc,w4v,wg,ww,w2X],[w0,wc,ww,w4w,w2X,w4x],[w0,wc,w37,ww,w4x,w2T],[w2Z,w0,wc,ww,w4x,w2T],[w3w,w0,wc,wg,w4x,w2T],[w0,wc,wg,w4y,ww,w4x],[w3w,w0,wc,ww,w4w,w2X],[w0,wc,wg,w3c,w2X,w4q],[w30,w0,wc,wg,w3c,w2X],[w1m,w0,w2R,wg,w2X,w4q],[w0,wc,wg,w4z,w2X,w2T],[w4A,w0,wc,wg,w2X,w2T]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_5_2 : LevelN true s41_T 5 s41_d_5_2 := levelStep_fast (nl := 25) (nx := s41_x_4) (decHints s41_P 70 [16086946883393709327,17385601460395523664,13623782790522444896,288933034905555583,179969111309213510,1908306390125251361,7131200]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5_3 : List (List Nat) := [[w1m,w2U,wc,wg,w2X,w2T],[w4B,wc,wg,ww,w4C,w2X],[w4B,wc,wg,w4C,w2X],[w3w,w0,wc,wg,w4h,w2X],[w3w,w0,wc,wg,w4D,w2X],[w3w,w0,wc,w37,w2X,w2T],[w3w,w0,wc,w37,ww,w2X],[w4E,w0,w4F,wg,ww,w2X],[w4G,w0,w44,wg,ww,w2X],[w0,w3I,wg,ww,w4H,w2X],[w4I,w3J,w0,wg,ww,w2X],[w34,wc,wg,ww,w35,w2X],[w2Z,w4J,w0,wc,ww,w2X],[w4K,w0,wg,ww,w2X,w2T],[w0,w2R,w3x,ww,w2X,w2T],[w4L,w0,w2R,wg,ww,w2X],[w4K,w0,w2R,wg,ww,w2X],[w4K,w0,wg,ww,w2X],[w4M,w0,wc,wg,ww,w2X],[w4N,w0,wc,wg,ww,w2X],[w0,w3g,wg,ww,w2X,w4q],[w0,wc,w3x,ww,w2X,w4O],[w0,w4P,wg,ww,w2X,w4q],[w2Z,w0,wc,w3x,ww,w2X],[wc,w3x,w4Q,ww,w2X,w2T],[w0,wc,w3x,w31,w2X,w2T],[w30,w0,w4r,wg,ww,w2X],[w0,wc,w4r,ww,w2X,w4O],[w0,wc,wg,w4n,w48,w2T],[w4R,w2U,wc,wg,w2X,w2T],[w2U,wc,w37,wg,ww,w2X],[w2U,wc,wg,ww,w2X,w4O],[w4S,w2U,wc,wg,ww,w2X],[w2Z,w2U,wc,wg,ww,w2X],[w2Z,w0,w4s,wc,ww,w2X],[w4t,w30,w0,wg,ww,w2X],[w30,w0,w3g,wg,ww,w2X],[w30,w0,w3h,wg,ww,w2X],[wc,wg,w3j,w4C,w2X,w2T],[wc,w37,w3j,ww,w2X,w4O],[w0,w3g,w37,ww,w2X,w2T],[w3i,w0,wc,ww,w2X,w2T],[w3i,w0,wc,w37,ww,w2X],[w3i,w0,wc,ww,w2X],[w2Z,w0,w4P,wc,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_5_3 : LevelN true s41_T 5 s41_d_5_3 := levelStep_fast (nl := 25) (nx := s41_x_4) (decHints s41_P 54 [15987175986845313741,1404919345175610383,17365388540051865823,18027122066433253798,8141594566590248048,3693522077094391]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5 : List (List Nat) := ((s41_d_5_0 ++ s41_d_5_1) ++ (s41_d_5_2 ++ s41_d_5_3))
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := (LevelN_append (LevelN_append s41_l_5_0 s41_l_5_1) (LevelN_append s41_l_5_2 s41_l_5_3))
def s41_x_5 := toC16 s41_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_n_5 : 237 = s41_d_5.length := by decide +kernel
def s41_d_6_0 : List (List Nat) := [[wc,w2I,wg,ww,w2k,w2X],[w3n,wc,w2I,wg,ww,w2X],[wc,w2I,wg,ww,w2X,w2V],[w3r,wc,w2I,wg,ww,w2X],[w2o,wc,w2I,ww,wD,w2X],[w3m,w2o,wc,w2I,ww,w2X],[w2o,wc,w2I,wg,ww,w2X,w2T],[w3o,w2o,wc,w2I,wg,ww,w2X],[w0,wc,wg,ww,w2k,w2X,w2V],[w3r,w0,wc,wg,ww,w2k,w2X],[w0,w2o,wc,ww,wD,w2X],[w3m,w0,w2o,wc,ww,w2k,w2X],[w0,w2o,wc,wg,w2k,w2X,w2T],[w0,w2o,wc,wg,ww,w2X,w3k],[w0,wc,wg,ww,w2k,wD,w2X],[w0,wc,wg,ww,w2k,w2X,w3S],[w3m,w0,wc,wg,ww,w2k,w2X],[w0,wc,wg,ww,w2k,w2X,w2T],[w0,wc,wg,w2k,w2X,w2T],[w3D,w0,wc,wg,w2k,w2X],[w3o,w0,wc,wg,ww,w2k,w2X],[w0,wc,wg,ww,w2k,w2X,w3k],[w0,wc,wg,ww,w2X,w3k],[w4i,w0,wc,wg,ww,w2X],[w4T,w0,wc,wg,ww,w2k,w2X],[w0,wc,wg,ww,w2X,w3y],[w3z,w0,wc,wg,ww,w2X,w2T],[w3z,w3o,w0,wc,wg,ww,w2X],[w0,w2o,wc,wg,ww,w2X,w3l],[w3n,w0,wc,wg,ww,w2X,w2V],[w3n,w3r,w0,wc,wg,ww,w2X],[w3m,w3n,w0,w2o,wc,ww,w2X],[w3n,w0,w2o,wc,wg,w2X,w2T],[w0,w2o,wc,ww,wD,w2X,w2V],[w0,w2o,wc,wg,ww,w2V,w2T],[w3o,w0,w2o,wc,wg,ww,w2V],[w3p,w0,w2o,wc,wg,ww,w2X],[w0,wc,ww,wD,w2X,w2V],[w1l,w0,wc,ww,w2X,w2V],[w0,wc,w3B,ww,w2X,w2V],[w0,wc,wg,ww,w2X,w2V,w2T],[w0,wc,wg,ww,w2V,w2T],[w3D,w0,wc,wg,ww,w2X,w2V],[w3o,w0,wc,wg,ww,w2V],[w0,wc,wg,w3C,ww,w2X,w2V],[w0,wc,wg,ww,w2X,w2V,w3k],[w3E,w0,wc,wg,ww,w2X,w2V],[w3p,w0,wc,wg,ww,w2X,w2V],[w3p,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w3F,w2X],[w4U,w0,wc,ww,wD,w2X],[w4U,w0,wc,wg,ww,w2X,w2T],[w0,w2o,wc,wg,ww,w3q,w2X],[w3r,w0,w2o,wc,wg,ww,w2T],[w3s,w0,wc,wg,ww,w2X],[w3s,w0,w2o,wc,ww,wD,w2X],[w3s,w0,w2o,wc,ww,w2X],[w3s,w0,wc,ww,wD,w2X],[w0,w2o,wc,ww,wD,w2X,w2T],[w0,w2o,wc,wD,w2X,w2T],[w3D,w0,w2o,wc,wD,w2X],[w1l,w0,w2o,wc,ww,w2X,w2T],[w1l,w3o,w0,w2o,wc,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_6_0 : LevelN true s41_T 6 s41_d_6_0 := levelStep_fast (nl := 237) (nx := s41_x_5) (decHints s41_P 888 [14218095075153310690,2462929212854378586,5870198165084688629,16667295723772821777,15553678161856042707,16221530326109105233,707372394369551697,3104902154361712977,15294521874228254037,12798346215562484162,14027632946334191666,1298742194384589868,6689460702257729692,1103623070532623189,3553710998721467743,1294520118068466960,15573993762850815263,11592173223644688635,2257166620454824896,1530167610857640787,2318705226663530946,17434543568607915327,1307539373813990660,12835804660881118545,6182846289125134861,2662793005163123856,17437590651631908081,2672095990283323733,8743135994353399122,13066332504604271225,13266639590190173,3369334575583997362,5713890282885375216,1166787154453616631,9176171172477601615,17687870322017418326,14997547244577697684,491211395183211701,1141613626856567056,2459396345543806909,18306905023826624977,1233514813678669207,10028959261532291887,17370666410319085707,2280213278064585675,1442278960484390228,1161395781102909025,5976479080278344432,17870284483380032017,5701574582279713378,742997126447714092,9177068433850283055,18235165223513063260,1162733501460667826,627160530630463504,147229144325873493,1733792560855154668,15813529196977711088,9174664908727710987,1316222365806359037,18356480907267928371,8753269201181592325,6752392685350163426,5764890446777225488,3447529636295102481,18289273122232369883,16128252569354875511,4940732613754031881,148937719410738217,1080882813073437470,3103261692676739892,1248995960691971349,3424987521268002817,12466835359635832595,47270787755996384,10016047323438184495,6126306050696589568,10018257714714837072,6824388236483541169,72499359320113]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6_1 : List (List Nat) := [[w0,wc,w1r,wg,ww,w2X],[w0,w2o,wc,ww,w4C,w2X],[w0,w2o,wc,w4C,w2X],[w4V,w0,wc,wg,ww,w2X],[w3w,w0,w2o,wc,wg,ww,w2X],[w0,wc,w3v,wg,ww,w2X],[w0,w2o,wc,wg,ww,w35,w2X],[w0,w2o,wc,w3v,ww,w2X],[w0,w2o,wc,ww,w35,w2X],[w0,wc,wg,ww,w4W,w2X],[w0,w2o,wc,ww,w4X,w2X],[w0,w3G,wc,wg,ww,w2X,w2T],[w0,wc,wg,ww,w2X,w2T,w3k],[w3K,w0,wc,wg,ww,w2X,w2T],[w3t,w0,w2o,wc,wg,ww,w2X],[w3t,w0,wc,wg,ww,w2X,w2T],[w3t,w0,wc,wg,ww,w2X],[w0,w2o,w2R,wg,ww,w2X,w2T],[w30,w0,w2o,wg,ww,w2X,w2T],[w0,w2o,wc,w37,ww,w2X,w2T],[w2Z,w0,w2o,wc,ww,w2X,w2T],[w2Z,w0,w2o,wc,ww,w2X],[w0,w4Y,wc,wg,ww,w2X],[w0,w2o,wc,w4Z,ww,w2X],[w0,w2o,w3u,wc,wg,ww,w2X],[w0,w3u,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w50],[wA,w0,wc,wg,ww,w2X,w2T],[w0,wc,wg,w51,ww,w2X,w2T],[w52,w0,wc,wg,ww,w2X,w2T],[w0,wg,ww,w53,w2X,w4a],[w3W,w0,wg,ww,w53,w2X],[w0,wc,wg,ww,w53,w2X,w2T],[w0,wc,wg,ww,w53,w2X,w3M],[w0,wc,wg,ww,w2X,w3M],[w54,w0,wc,wg,ww,w2X],[w1l,w0,wc,ww,w2X,w55],[w3D,w0,wc,wg,ww,w55],[w1l,w2s,w0,ww,w2X,w4a],[w1l,w2s,w0,wc,ww,w2X,w2T],[w2s,w0,wc,ww,w4C,w2X],[w2s,w0,wc,w4C,w2X],[w2s,w0,wc,ww,w35,w2X],[w0,wc,wg,ww,w2X,w2T,w3M],[w0,wc,wg,w3N,ww,w2X,w2T],[w0,wc,wg,w3N,ww,w2X],[w2s,w0,wc,w37,ww,w2X,w2T],[w56,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,wH,wD,w2X],[w0,wc,wg,ww,wH,w2X,w3S],[w3m,w0,wc,wg,ww,wH,w2X],[w0,wc,wg,ww,wH,w2X,w2T],[w0,wc,wg,wH,w2X,w2T],[w3D,w0,wc,wg,wH,w2X],[w3o,w0,wc,wg,ww,wH,w2X],[w0,wc,wg,ww,wH,w2X,w3P]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_6_1 : LevelN true s41_T 6 s41_d_6_1 := levelStep_fast (nl := 237) (nx := s41_x_5) (decHints s41_P 868 [2382986198098987347,3103349652263866913,1780295147851001899,3461219379977657953,3099235963292550113,16252169511210189488,5262659230743141985,6500371159566271124,3542779442322678034,5274620831043559647,3540131746936926537,1374197479079408929,17508794631671640862,17379693410436231875,78548222454999880,2368661484285534020,3445801473893675246,231529954569402545,5788697360361390352,6130334854105290021,3819656481052370176,6007330570301017589,271065904783249488,166428643491055744,270873690064089295,13924582434583802207,5766891194778135989,1382926428953708786,9189867233831165954,14194570896363952383,3039742791014163551,9161726061547368671,13560584437743166963,13141328946124551161,18122208911055327288,4840511649462836292,15208080962296712003,5933854249944478691,5935095949823389989,6147507164147831582,330050369640002017,15789954755963536416,2162448001340146412,12903677012228589897,289356324918347008,1059542199461743364,16351421261289291810,6940137345802954500,382897640647774291,1496023009654360393,2978169424433927172,384250886883578453,1688875683552848,3828753742750372323,5766103203021398501,386941143023116373,2191529058777387792,1233426860693585988,4085747833574325761,14047008726435775235,5282757563637912032,18649917455681935,153124618012475713,10757182013837739301,2666784248580613458,6848621677509955664,6868188233846829240,115704563717507891,1154527091419224900,12731694842580566193,5788703370454834752,13422427838509849344,176]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6_2 : List (List Nat) := [[w0,wc,wg,ww,w2X,w3P],[w57,w0,wc,wg,ww,w2X],[w58,w0,wc,wg,ww,wH,w2X],[w0,wc,wg,ww,w2X,w59,w2T],[w3D,w0,wc,wg,ww,w2X,w59],[w0,wc,wg,ww,w2X,w59,w3P],[w5a,w0,wc,wg,ww,w2X,w59],[w5b,w0,wc,wg,ww,w2X],[w3w,wp,w0,wc,wg,ww,w2X],[wp,w0,wc,wg,ww,w35,w2X],[w0,wc,wg,ww,w5c,w2X],[wp,w0,wc,ww,w4X,w2X],[w0,w5d,wc,wg,ww,w2X,w2T],[w0,wc,wg,ww,w2X,w2T,w3P],[w0,wc,w3Q,wg,ww,w2X,w2T],[w0,wc,w3Q,wg,ww,w2X],[wp,w0,w2R,wg,ww,w2X,w2T],[w5e,w0,wc,wg,ww,w2X],[w3D,w0,w5d,wc,wg,ww,w2X],[w5f,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w48],[w0,wc,wg,ww,w2X,w5g],[w2z,w0,wc,ww,w2X,w3S],[w0,wc,wg,ww,w2X,w3U,w3S],[w0,wc,wg,ww,w3U,w3S],[w3m,w0,wc,wg,ww,w3U],[w0,wc,wg,ww,w2X,w3U,w5h],[w3V,w0,wc,wg,ww,w2X,w3U],[w5i,w0,wc,wg,ww,w2X,w3S],[w5i,w0,wc,wg,ww,w2X],[w3T,w0,w28,wg,ww,w2X,w3S],[w0,wc,w5j,wg,ww,w2X],[w0,wc,wg,ww,w2X,w5k],[w3W,w0,wg,ww,w5l,w2X],[w3W,w2r,w0,wg,ww,w2X],[w3W,w0,wg,ww,wt,wD,w2X],[w3W,w0,wg,ww,wt,w2X,w3S],[w3W,w0,wg,ww,wt,w2X,w2T],[w0,w2a,wg,ww,wt,wD,w2X],[w0,w2a,wg,ww,wt,w2X],[w0,wc,wr,ww,wD,w2X],[w0,wc,ww,wt,wD,w2X,w3S],[w5m,w0,wc,ww,wt,wD,w2X],[w0,wc,wg,wt,wD,w2X,w2T],[w3Z,w0,wc,wg,ww,wD,w2X],[w0,wc,wg,ww,wt,w2X,w4O],[w49,w0,wc,wg,ww,wt,w2X],[w0,w41,wg,ww,wt,w2X],[w0,wc,wg,ww,wt,w2X,w4x],[w1l,wu,w0,wc,ww,w2X],[w1l,w0,wc,ww,wt,w2X,w3S],[w1l,w3o,w0,wc,wg,wt,w2X],[w3Z,w1l,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w3Y],[w3m,w0,wc,wr,ww,w2X],[w0,wc,wr,wg,ww,w2X,w2T],[w3o,w0,wc,wr,wg,ww,w2X],[w5n,w0,wg,ww,wt,w2X],[w0,wc,wg,ww,wt,w4C,w2X],[w0,wc,wg,wt,w4C,w2X],[w5o,w0,wc,wg,ww,w2X],[w2r,w0,wc,wg,ww,w2X,w3S],[w0,wc,wg,w5p,wt,w2X,w3S],[w3w,w0,wc,wg,ww,wt,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_6_2 : LevelN true s41_T 6 s41_d_6_2 := levelStep_fast (nl := 237) (nx := s41_x_5) (decHints s41_P 811 [3622499544835705161,2612813775267146290,795900232068306225,5880322894322506651,11191650289336801713,1382926428953748891,1409480562758977978,3887164261406324831,2328454004398632881,5860680857047663108,6170130768196599809,3131127856519912965,1205282149100896948,4774459134675628296,1549537343863692187,2612813776267310543,6129603264071935282,2469143870201742708,10655605847966290483,795783847399532439,4776429329559209285,1373937863377424706,2842530809324179486,2531893556212208978,13051192191865020609,2388411687820681575,6973372495154018066,2744440787953974118,2973662252217112049,13983999220314743364,5287440595457042016,5923120796116599369,10685006065837413683,17959391124205638804,8593521359490340196,5797618516702339664,17664342768252945698,8229563343806416338,1176043352160019751,13111598445226963249,5860686949251215633,1630570186825150310,2606656399096296709,2442937673092191268,5918034898088961314,6216451599445700671,16502598476337533781,5066854155713510577,11664804570049320085,1892657450284590049,4975509031023127439,10156148155883782687,2374538271210180389,2472758900680893730,82232480054511013,7019601513792539658,99749972983546113,4694251792619573418,2185182951696831765,14671872066961347418,872486675539]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6_3 : List (List Nat) := [[w3w,w0,wc,wg,wt,w2X,w3S],[w3w,w0,wc,wg,wt,w2X],[w3Z,w0,wc,wg,ww,w2X,w3S],[w0,wc,wg,ww,w5q,w2X,w3S],[w0,wc,wg,ww,w5q,w2X],[w0,wc,wg,ww,w5r,wt,w2X],[w5m,w3Z,w0,wc,wg,ww,w2X],[w0,w5s,wg,ww,wt,w2X],[w0,wc,wg,ww,w35,wt,w2X],[w0,wc,w5t,wg,ww,w2X],[w3m,w2r,w0,wc,wg,ww,w2X],[w0,w2R,wg,ww,wt,w2X,w2T],[w0,w2R,wg,ww,wt,w2X],[w2Z,w0,wc,wg,ww,wt,w2X],[w3Z,w0,wc,wg,ww,w2X,w2T],[w3Z,w0,wc,wg,ww,w2T],[w5u,w0,wc,wg,ww,w2X,w2T],[w0,w5v,wg,ww,wt,w2X],[w0,wc,wg,w5w,ww,wt,w2X],[w0,wc,wg,ww,w4n,w2X],[w3Z,w3o,w0,wc,wg,ww],[w0,wc,wg,ww,w2X,w46],[w0,wc,w2C,ww,wD,w2X],[w0,wc,w2C,wg,ww,w2X,w2T],[w3o,w0,wc,w2C,wg,ww,w2X],[w0,wc,wg,ww,wD,w2X,w48],[w0,wc,wg,ww,w2X,w48,w3S],[w5x,w0,wc,wg,ww,w2X,w48],[w0,wc,wg,ww,w2X,w48,w2T],[w0,wc,wg,ww,w48,w2T],[w3o,w0,wc,wg,ww,w48],[w1V,wc,wg,ww,w5y,w2X],[w1V,w0,wg,ww,w5z,w2X],[w1V,w0,wg,ww,wD,w2X,w4a],[w1V,w0,wg,ww,w2X,w4a,w3S],[w1V,w0,wg,ww,w2X,w4a,w2T],[w3W,w1V,w0,wg,ww,w2X,w2T],[w1V,wX,w0,wg,ww,wD,w2X],[w1V,w0,wc,ww,wD,w2X,w3S],[w1V,w0,wc,wg,wD,w2X,w2T],[w1V,w0,wc,wg,ww,w2X,w4O],[w49,w1V,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w5A,w2X,w3S],[w0,wc,wg,ww,w5A,w2X],[w1V,w3w,w0,wc,wg,ww,w2X],[w5B,w0,wc,wg,ww,w2X],[w1V,w0,wc,wg,ww,w35,w2X],[w1V,w0,w2R,wg,ww,w2X,w2T],[w1V,w30,w0,wg,ww,w2X,w2T],[w1V,w2Z,w0,wc,wg,ww,w2X],[w1V,w0,wc,wg,w5w,ww,w2X],[w0,wc,wg,ww,w2X,w5C],[w0,w5D,wc,ww,w2X,w3S],[w3m,w0,w5D,wc,ww,w2X],[w0,w5D,wc,ww,w2X,w5C],[w5E,w0,w5D,wc,ww,w2X],[w0,wc,wg,ww,w2X,w4d,w3S],[w5m,w0,wc,wg,ww,w2X,w4d],[w0,wc,wg,ww,w2X,w4d,w5F],[w5G,w0,wc,wg,ww,w2X,w4d],[w0,wc,wg,w5H,ww,w2X],[w5n,w1x,w0,wg,ww,w2X],[w1x,w0,wc,wg,ww,w4C,w2X],[w1x,w0,wc,wg,w4C,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_6_3 : LevelN true s41_T 6 s41_d_6_3 := levelStep_fast (nl := 237) (nx := s41_x_5) (decHints s41_P 771 [2464351547471049555,14642278745717198795,10712884086840572879,3554847214937658772,2604840993553754705,4982431929930617364,4909971377417758002,2472849020685751442,5136150039329068053,6152626435563608917,736566499922522662,13066508560082686533,8600507545915093749,5029119053820875346,2671503553498544468,5285570485916292514,1301852962745902665,1347336124575102226,15416122541383946789,15415849772651688459,18136248523577937137,1311219374963515356,6560531555148849506,6971113774754243876,5949303145635318614,8104071283034777122,8606502820382197515,6134100759830230852,12844441045436612642,4828430718472831488,1035717782480663331,2453056905636113328,7370502950758702324,2532724350409515190,12980537483007907427,3684582389177627212,4774411957498627154,2716808854843224130,12875987263372337330,1881967756755375250,16334858572124371518,6076580822284249920,5882462261831251323,3542972885397886276,11664740036285180698,8887771931592705441,13066144397606005521,12761530166601127343,1527027003889315759,1655136911476474161,12198643263006748972,1615213531446273609,3630201889025823908,16101901546550534996,2454836731742943312,164001371991639461,11631109720551321802,7379722623423438848,6972066]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6_4 : List (List Nat) := [[w0,wc,w5I,wg,ww,w2X,w3S],[w0,wc,w5I,wg,ww,w2X],[w1x,w0,w4c,wg,ww,w2X,w3S],[w1x,w0,w4c,wg,ww,w2X],[w3w,w1x,w0,wc,wg,w2X,w3S],[w3w,w1x,w0,wc,wg,w2X],[w1x,w0,wc,wg,ww,w5r,w2X],[w5J,w0,wc,wg,ww,w2X],[w2F,w0,wg,ww,w2X,w4a],[w0,wc,wg,ww,w2X,w4a,w4p],[w0,wc,wg,ww,w4a,w4p],[w5K,w0,wc,wg,ww,w2X],[w4u,w0,wc,w1N,ww,w2X],[w0,wc,w3B,ww,wD,w2X],[w4f,w0,wc,wg,ww,wD,w2X],[w49,w0,wc,wg,ww,w4a],[w0,wc,wg,ww,w4b,w2X],[w0,w41,wg,ww,w2X,w4a],[w0,wc,wg,ww,w2X,w4x,w4a],[w0,wc,wg,ww,w4g,w2X],[w1l,w0,wc,ww,w2X,w4a,w3S],[w1l,w4u,w0,wc,ww,w2X],[w1l,w4f,w0,wc,wg,ww,w2X],[w0,w2H,wg,ww,w2X,w4a],[w0,wc,wg,w5L,ww,w2X],[w1m,w0,wc,w3B,ww,w2X],[w0,w4c,wg,ww,w2X,w4a],[w0,wc,w3B,ww,w2X,w3S],[w0,wc,wg,ww,w4a,w3S,w2T],[w4f,w0,wc,wg,ww,w2X,w3S],[w3w,w0,wc,wg,ww,w2X,w4a],[w5m,w3D,w0,wc,wg,ww,w4a],[w5m,w4f,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w31,w2X],[w0,wc,w3B,wg,ww,w2X,w2T],[w3D,w0,wc,w3B,wg,ww,w2X],[wc,w3B,w3a,ww,w2X],[w0,wc,w3B,ww,w31,w2X],[w4j,w0,wc,w3B,ww,w2X],[w0,wc,w3B,ww,w2X,w2T],[w3D,w0,wc,w3B,ww,w2X],[w0,wc,wg,ww,w5M,w2X],[w4u,w0,wc,ww,w5M,w2X],[w4u,w0,wc,w5N,ww,w2X],[w4u,w0,wc,ww,w2X,w2T],[w3D,w4u,w0,wc,ww,w2X],[w0,w2R,wg,ww,w2X,w4a,w2T]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_6_4 : LevelN true s41_T 6 s41_d_6_4 := levelStep_fast (nl := 237) (nx := s41_x_5) (decHints s41_P 920 [2604369840381338929,1243612664910912180,4986563468445857717,2699860757592567642,2675829801304281909,8012817778599421266,14636787711069519026,3669518150462078130,5486506658428341043,3720294635559018752,12596464065233232154,2314326996217953194,154618483724126987,792739848348767264,1589876977679343622,4911532258756809995,2455944287625101666,3689684165120450737,221539764710696036,94927739518260228,18136334422887108880,17095103585733050921,189130307567354175,716566984020019486,1279304525131432002,3612731416627905811,1593907040334673703,4756155396198940337,16962325624627063585,5671180237801792550,4175138263385072543,231447623992829206,17595917032393618206,144717859885880118,10705058673589433952,13846197511135236,306245127437041931,13970515693381530688,4766109267451641877,154621035470151682,8016485063078445328,81010917407535380,4758936928595148043,917806323229594860,10705814303242461285,16238873134594680340,3863864115777172931,9457354708525987291,72491905344975357,10812563262979612448,2009799572244262912,8788052965270610241,16221386600132324252,1442395866866466880,9939745321413315345,4900085685261705695,13145727010035418112,1228099933033933568,17685572024966100847,7682965640512062989,12983727060928541796,10018456528167112472,4927012762232553483,10019101867790950166,16071291530848141067,10705954112932982817,798037682424004276,3553357711874995220,4841381903216143155,12901462595558852163,5063808718432645936,7233964283035770931,4841372945706168324,50630358687041076,663297431609152]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6_5 : List (List Nat) := [[w0,w2R,wg,ww,w2X,w4a],[w4f,w0,wc,wg,ww,w2X,w2T],[w4f,w0,wc,wg,w2X,w2T],[w0,w5O,wg,ww,w2X,w4a],[w3D,w4f,w0,wc,wg,w2X],[w5P,w4f,w0,wc,wg,ww,w2X],[w5Q,w4f,w0,wc,wg,ww,w2X],[w5u,w4f,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w4m,w2X],[w0,wc,w5R,ww,w2X,w3S],[w0,wc,w5R,wg,ww,w2X,w2T],[w3D,w0,wc,w5R,wg,ww,w2X],[w0,wc,wg,ww,w4n,wD,w2X],[w0,wc,wg,ww,w4n,w2X,w3S],[w0,wc,wg,ww,w4n,w2X,w2T],[w0,wc,wg,w4n,w2X,w2T],[w3D,w0,wc,wg,w4n,w2X],[w3W,w0,wc,ww,w5S,w2X],[w0,wc,wg,ww,w5T,w2X],[w5U,w0,wc,wg,ww,w2X],[w3W,w3w,w0,wc,wg,ww,w2X],[w3W,w0,w2R,wg,ww,w2X,w2T],[w3W,w30,w0,wg,ww,w2X,w2T],[w5V,wc,w1N,wg,ww,w2X],[w1l,w5V,wc,wg,ww,w2X],[w1l,w0,wc,w5W,ww,w2X],[w5X,w0,wc,wg,ww,w2X],[w1l,w0,wc,wg,ww,w5Y,w2X],[w5Z,w0,wc,wg,ww,w5Y,w2X],[w0,wc,wg,w60,ww,w2X],[w61,w0,wc,wg,ww,w4p],[w62,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w63],[w0,wc,wg,ww,w2X,w4x],[w0,wc,wg,ww,w2X,w4p,w64],[w65,w0,wc,wg,ww,w2X,w4p],[w1l,w0,wc,ww,w2X,w3S],[w66,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w4w,w2X],[w0,wc,wg,ww,w2X,w3X],[w0,w2a,wc,wg,ww,w2X,w2T],[w0,w4c,wc,ww,wD,w2X],[w0,wc,w37,ww,wD,w2X,w2T],[w0,wc,w37,ww,wD,w2X],[w49,w0,wc,wg,ww,w2T],[w4S,w0,wc,wg,ww,w2X,w2T],[w0,w2R,wc,wg,wD,w2X,w2T],[w0,wc,wg,wD,w2X,w2T,w4q],[w5u,w0,wc,wg,wD,w2X,w2T],[w30,w0,wc,wg,wD,w2X,w2T],[w0,wc,w37,wD,w2X,w2T],[w3w,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w40],[w0,w41,wc,wg,ww,w2X,w2T],[w3o,w0,w41,wc,wg,ww,w2X],[w1l,w0,wc,ww,w2X,w4x,w3S],[w1l,w0,wc,wg,ww,w4x,w2T],[w1l,w3o,w0,wc,wg,ww,w4x],[w1l,w3w,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w4x,w67],[w68,w0,wc,wg,ww,w2X,w4x],[w0,wc,wg,ww,w2X,w4x,w2T],[w0,wc,wg,ww,w4x,w2T],[w3o,w0,wc,wg,ww,w4x]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_6_5 : LevelN true s41_T 6 s41_d_6_5 := levelStep_fast (nl := 237) (nx := s41_x_5) (decHints s41_P 864 [2190352790862198567,17456040881828092763,3108319383303328,12733281726672179268,5815848218617053808,5764707626345210405,16938331889326132291,3110475445493808031,1243629454325532971,9726384386405765650,2062404610771958195,1779196868451565873,6372401430231232923,5033323522146117201,11696958748720734885,2688694066191099392,6003386629460678226,136521226340291406,7639518155219423237,3472871273843925058,10611659403400578386,5846255414547917140,18026261141860451156,2717147276047973337,18212323117610148,51474783615272768,1060281102092403776,3459665444462398208,4911532258542747923,229689151622038546,10667700411809481009,6918676986569434256,5842857575437386832,2612813775182504478,10511437892871853121,811006468395247511,1451325200445756500,5770343758198504286,85959866857841138,4911532258485416753,10705397031116283410,2167108912986465044,8753070360897999123,1589838976127754016,2458722320147350291,3739451498816512731,13598988791272720,16154747287558372656,76842759122609425,16055342580959806750,87734294250909710,7203081422849902639,1094096806444478943,790025381084073887,16152987627089407744,1504280400790258418,1382926428953722113,14579297411993651,7371873412101797671,2328454827873670241,2157887163381456930,7705659233062822067,3688730742337110033,1382043665234400353,8021009270013104133,16071007383724232714,348225]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6_6 : List (List Nat) := [[w3w,w0,wc,wg,ww,w2X,w4x],[w1l,w0,wc,wg,ww,w35,w2X],[w1l,w0,wc,wg,ww,w69,w2T],[w1l,w0,wc,ww,w4w,w2X,w3S],[w1l,w0,wc,ww,w4w,w2X],[w0,wc,ww,w4w,w2X,w3S],[w1l,w3T,w0,wc,ww,w2X,w3S],[w1l,w0,wc,ww,w2X,w3S,w2T],[w1l,w3w,w0,wc,ww,w2X,w3S],[w5m,w1l,w0,wc,ww,w2X,w2T],[w1l,w0,wc,w37,ww,w2X,w2T],[w1l,w2Z,w0,wc,ww,w2X,w2T],[w1l,w2Z,w0,wc,ww,w2X],[w1l,w0,wc,w5w,ww,w2X],[w0,wc,wg,ww,w2X,w6a],[w0,wc,wg,w3c,w2X,w2T],[w1m,w0,w2R,wc,wg,w2X,w2T],[w1m,w0,wc,wg,w2X,w2T,w4q],[w5u,w1m,w0,wc,wg,w2X,w2T],[w1m,w30,w0,wc,wg,w2X,w2T],[w0,wc,wg,ww,w6b,w2X],[w5n,w0,wg,ww,w6b,w2X],[w5n,w0,wg,w6c,ww,w2X],[w0,wc,wg,ww,w4C,w6d,w2X],[w6e,w0,wc,wg,ww,w4C,w2X],[w0,wc,wg,w4C,w6d,w2X],[w6e,w0,wc,wg,w4C,w2X],[w6f,w0,wc,wg,ww],[w0,wc,wg,ww,w4h,w2X,w3S],[w3w,w0,w4c,wc,wg,ww,w2X],[w0,wc,wg,ww,w4h,w2X],[w0,w4c,wc,wg,ww,w2X,w2T],[w0,wc,wg,ww,w4D,w2X,w3S],[w3w,w3T,w0,wc,wg,ww,w2X],[w0,wc,w37,ww,w2X,w3S,w2T],[w0,wc,w37,ww,w2X,w3S],[w3w,w0,wc,wg,ww,w2X,w2T],[w3w,w0,wc,wg,w2X,w2T],[w0,wc,w6g,ww,w2X,w3S],[w3D,w3w,w0,wc,wg,w2X],[w4E,w3w,w0,wc,wg,ww,w2X],[w3w,w0,wc,w4F,wg,ww,w2X],[w4G,w3w,w0,wc,wg,ww,w2X],[w3w,w0,w44,wc,wg,ww,w2X],[w4S,w3w,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w6h,w2X],[w5m,w0,wc,w37,ww,w2X,w2T],[w0,wc,wg,ww,w6i,w2X],[w0,w3I,wc,wg,ww,w35,w2X],[w0,wc,wg,ww,w35,w4H,w2X],[w4I,w0,wc,wg,ww,w35,w2X],[w3J,w0,wc,wg,ww,w35,w2X],[w0,w6j,wc,ww,w4X,w2X],[w6k,w0,wc,ww,w4X,w2X],[w5u,w0,w2R,wg,ww,w2X,w2T],[w4J,w0,wc,wg,ww,w2X,w2T],[w0,w2R,wg,ww,w2X,w2T,w4q],[w0,w2R,wg,ww,w2X,w4q],[w0,w2R,wc,wg,ww,w2X,w4O],[w2Z,w0,w2R,wc,wg,ww,w2X],[w4L,w0,wc,wg,ww,w2X,w2T],[w0,wc,w37,wg,ww,w2X,w4q],[w0,wc,wg,ww,w2X,w4q,w4O],[w4S,w0,wc,wg,ww,w2X,w4q]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_6_6 : LevelN true s41_T 6 s41_d_6_6 := levelStep_fast (nl := 237) (nx := s41_x_5) (decHints s41_P 692 [1259654615954552080,7706524372859294465,16077347312717681457,3825861760911475009,16145404732927909363,4138530788609127409,231283766410461200,14425270452048688,16287153232640300339,5767707128287462916,553700990189184084,6061267038250661998,13133023524271553391,2484149741548436208,4981633478150054482,1157960748166685189,8225021124306162213,5838073722334928727,2738547727291195985,5089737276268233183,7019606187784800774,11532206157561725185,726944357516697356,11666188536861758976,2162256815111498342,1289751405461901795,2642245546834613022,8733165204834308779,3541130389648188025,12887947347802530385,6011583171506776864,3516040097277748802,1224997103165573183,1370636976728834353,2936795686778911,232005525326303283,5769974321251354544,16175579437010387221,5827427303302820945,14642182925939121648,4084523843676591858,10923323700904906699,369947460356816423,2852907425063781637,379808847020254526,4291729986574833908,3685384826416046779,1005769001364157179,5787217185761088291,6170130836920213075,6048334528084385285,17409529778426722575,2685266534748927261,5899534595451039579,1106590676280108024,11179538003539613114,14147481337416801060,12657582586366544163,15903271441629114397,90869267126439358,1]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6_7 : List (List Nat) := [[w2Z,w0,wc,wg,ww,w2X,w4q],[w0,wc,w3x,wg,ww,w2X,w2T],[w0,wc,w3x,ww,w2X,w2T],[w6l,w0,wc,ww,w2X,w2T],[w0,wc,w4r,wg,ww,w2X,w2T],[w5u,w0,wc,wg,w4n,w2X,w2T],[w5u,w0,wc,wg,ww,w48,w2T],[w5u,w30,w0,wg,ww,w2X,w2T],[w5u,w30,w0,wg,ww,w2X],[w5u,w0,wc,wg,ww,w2X,w4O],[w5u,w2Z,w0,wc,wg,ww,w2X],[w0,w2U,wc,wg,ww,w2X,w2T],[w2U,wc,wg,ww,w2X,w2T],[w0,w4s,wc,wg,ww,w2X,w2T],[w30,w0,wc,w37,wg,ww,w2X],[w30,w0,wc,wg,ww,w2X,w4O],[w4S,w30,w0,wc,wg,ww,w2X],[w2Z,w30,w0,wc,wg,ww,w2X],[w0,wc,wg,w3j,ww,w2X,w2T],[wc,w37,wg,w3j,ww,w2X,w2T],[wc,wg,w3j,ww,w2X,w2T],[w4t,w0,wc,wg,ww,w2X,w2T],[w4S,w0,wc,w37,ww,w2X,w2T],[w0,wc,w37,wg,w4C,w2X,w2T],[w0,wc,w37,ww,w2X,w2T,w4O],[w0,wc,w37,ww,w2X,w4O],[w0,w3g,wc,wg,ww,w2X,w2T],[w0,w3g,wg,ww,w2X,w2T],[w6m,w0,wg,ww,w2X,w2T],[w0,w4P,wc,wg,ww,w2X,w2T],[w4S,w0,wc,wg,ww,w4x,w2T],[w4S,w2Z,w0,wc,ww,w2X,w2T],[w4S,w2Z,w0,wc,ww,w2X],[w0,w3h,wc,wg,ww,w2X,w2T]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_6_7 : LevelN true s41_T 6 s41_d_6_7 := levelStep_fast (nl := 237) (nx := s41_x_5) (decHints s41_P 382 [4559345482124615531,8133275655781331203,2161254889879101204,12638274019771080693,1004410328478671979,13406060632562004295,4828706524191500960,12817256635293784899,11471120221880692512,11688562800924363775,12619281883488817394,9592092932650044330,6560350111177867076,12635739025107055451,12684458853452953037,5052463191316579268,2253067408890953951,12996238391232835392,16641292603550117701,11581582062392926687,13552211418489228202,4616220375957574063,7348293353489776898,15903536423961356026,531951712002711038,9664157872694569924,4629771554369167155,2157979589591035977,4805358463383527910,2657378028805952,17438573923673923807,16068970945149117981,16086684004416097633,1036354679677907057,16069250148529997312,17456756036135416433,17439916013580579562,17734594793500963348,12994292321409314870,13563576568732485,15356698723227918347,1567534643307208466,16070463297761079775,6629359253305950833,7052403654816479392,12]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s41_d_6 : List (List Nat) := (((s41_d_6_0 ++ s41_d_6_1) ++ (s41_d_6_2 ++ s41_d_6_3)) ++ ((s41_d_6_4 ++ s41_d_6_5) ++ (s41_d_6_6 ++ s41_d_6_7)))
set_option maxRecDepth 16384 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := (LevelN_append (LevelN_append (LevelN_append s41_l_6_0 s41_l_6_1) (LevelN_append s41_l_6_2 s41_l_6_3)) (LevelN_append (LevelN_append s41_l_6_4 s41_l_6_5) (LevelN_append s41_l_6_6 s41_l_6_7)))
def s41_x_6 := toC16 s41_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_n_6 : 456 = s41_d_6.length := by decide +kernel
def s41_d_7_0 : List (List Nat) := [[w2o,wc,w2I,wg,ww,w2X],[w0,w2o,wc,wg,ww,w2k,w2X],[w0,wc,wg,ww,w2k,w2X],[w3z,w0,wc,wg,ww,w2X],[w3n,w0,w2o,wc,wg,ww,w2X],[w0,w2o,wc,wg,ww,w2X,w2V],[w0,wc,wg,ww,w2X,w2V],[w4U,w0,wc,wg,ww,w2X],[w3r,w0,w2o,wc,wg,ww,w2X],[w0,w2o,wg,wf,ww,w2X],[w0,w2o,wc,wg,ww,wD,w2X],[w0,w2o,wc,ww,wD,w2X],[w1l,w0,w2o,wc,ww,w2X],[w1m,w0,w2o,wc,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_0 : LevelN true s41_T 7 s41_d_7_0 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 775 [2459196440319718114,8227445549065970348,16239155203715240674,2813948368445593301,4476897033590349839,6782747399978911013,2468239646620049745,8266119011728446893,6445778038091157361,5918053304481353588,13987094477921199394,5842237516377014545,15840604811202727699,17685916176671955804,2172642821545991953,16078448869034353305,11396894448611893408,17460991432054298081,5918259450121150976,8235719963921374143,17493091331980005858,18248337290971714273,2823689333765514723,14119595112048763367,2251621835072472034,5693949301078723374,2881303352584777041,506651108833691644,1161931245567147159,12835297056422308530,310488129356177994,7776609945277991697,17307317908437733680,8139552120669466708,2491021073777133647,17447528670827521735,2460974187687322260,16218290297288927719,18167554364576585909,612297732058386914,2172740700798919205,1288594792224296225,8174606714744668642,5136131569757919009,1302123493887919943,4846791695290994976,3545494949117157443,1230349613550211889,5850193590536470988,1375028548882145585,3878359123355500819,17667919427448541427,3819900084314764560,11888587844497790995,3667338773262234609,2256603601937112148,12899306590958892276,1221567609903472152,13048248819414250209,2173922172633567458,5841525993961821713,6085822526722037294,1229224473335624023,3546339374047187025,5769134302886696241,344420602337]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_1 : List (List Nat) := [[w0,w2o,wc,w6n,ww,w2X],[w0,w2o,wc,wg,ww,w2X,w3S],[w3m,w0,w2o,wc,wg,ww,w2X],[w3m,w0,w2o,wc,ww,w2X],[w0,w2o,wc,wg,w6o,ww,w2X],[w0,w2o,wc,wg,ww,w2X,w2T],[w3D,w0,w2o,wc,wg,ww,w2X],[w3o,w0,w2o,wc,wg,ww,w2X],[w1G,w0,wc,wg,ww,w2X],[w3W,w0,wg,wf,ww,w2X],[wA,w0,wc,wg,ww,w2X],[w6p,w0,wc,wg,ww,w2X],[w0,wc,wg,wf,ww,w2X,w2T],[w3D,w0,wc,wg,wf,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_1 : LevelN true s41_T 7 s41_d_7_1 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 877 [4472833849640551393,12817527190760129200,2189560050518560278,4475821311952750176,9371411592529883275,17370719419951682323,1433537831725674832,6391473316061921809,14407357450029858643,3535699369457296450,1382942717609381361,3463302960143995185,3536188906037915953,3910050530554776350,15182163808295485323,3167775186557779766,1383452822690016243,626435252788597775,362742836168271526,17674183568508784117,6135345382048600845,5787176443731849039,17667993326287398224,361788804992946667,14175712062572052565,13380199391231452147,616500279134498185,684304083375485007,2814492424779723291,409985358885758767,4262081058522999216,1781367720643609072,5788074575582663055,10328199078918574080,10319174278043764051,3521632661687833940,3521626570230914910,6365096681755319903,6143742244857861455,153250235711589259,163293015385374655,24105624622269201,3602272816005009181,3389607450767347464,1460458498567458821,4847079854925190295,5136200637062857540,4932628259024618615,4932695534638167095,83078144581317639,8391407195040121090,2626852526112572532,289356576710909986,7008799939671397166,17726243180941357410,3761688977644480104,5063282258616792116,3473228822393107460,10600991043573116976,1162829273142412320,3761689742624686208,316488048394384436,229739669024424004,2726790368282462,5039672100955112002,4471494163892597728,4931637167786049606,6070993383932970023,5787934808980065092,363389693917659312,2862]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_2 : List (List Nat) := [[w0,wc,wg,ww,w53,w2X],[w0,wc,wg,ww,w2X,w55],[w2s,w0,wg,ww,w2X,w4a],[w3W,w2s,w0,wg,ww,w2X],[w2s,w0,wc,ww,wD,w2X],[w1l,w2s,w0,wc,ww,w2X],[w2s,w0,wc,w6n,ww,w2X],[w2s,w3m,w0,wc,ww,w2X],[w2s,w0,wc,wg,ww,w2X,w2T],[w3D,w2s,w0,wc,wg,ww,w2X],[w0,w5d,wc,wg,ww,w2X],[w0,wc,wg,ww,wH,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_2 : LevelN true s41_T 7 s41_d_7_2 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 777 [8088710633877874546,523991238175594327,5919175021480260103,544691256822092324,3473707164960645941,17316346652945162800,8248096454293991253,680174417567839091,2504612859311556980,217301035698364930,72113682821395184,202413509444833347,4775819052772372254,2306406104374068295,8391460049216844256,12780666189030650996,2572755726973028019,2819820586369424206,6478155258268885038,5995703998987198464,6356078066410665267,3833495898587092019,6067244069419169107,5766074477788025667,1374355889588470528,13042448715274862918,6365090753561703730,4674548629999301360,7332693822086853936,300296334434128,72905318308446979,288515162598740016,17294172221958324331,3593928783894777660,5636452722320554782,3330516507769998896,46158463002648112,5543966471165610224,8393178484886743599,17293895420338614276,5981646062359674997,17356685094857736272,1321005309348906325,5787213848617767733,5886298364470775893,384213708366479445,8149054031302979857,5292903240478930756,3117187453878900510,4912094861391475780,3544692753181382471,234432595288404273,4912094770365731300,4806514275830221099,7225537837367248561,5904523007870788674,1372227023502641937,18041150800401471839,9002708793388108725,9688254033983]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_3 : List (List Nat) := [[w0,wc,wg,ww,w2X,w59],[wp,w0,wc,wg,ww,wD,w2X],[w1m,wp,w0,wc,wg,ww,w2X],[wp,w0,wc,wg,ww,w2X,w3S],[w3m,wp,w0,wc,wg,ww,w2X],[wp,w0,wc,wg,w6o,ww,w2X],[wp,w0,wc,wg,ww,w2X,w2T],[w3D,wp,w0,wc,wg,ww,w2X],[w3o,wp,w0,wc,wg,ww,w2X],[w1V,w0,wc,wg,ww,w2X],[w0,wc,wg,w27,ww,w2X],[w2z,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w3U],[w0,w28,wc,wg,ww,w2X,w3S],[w3m,w0,w28,wc,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_3 : LevelN true s41_T 7 s41_d_7_3 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 893 [73205762801023812,1461704265704932356,308008410176094212,1225278234866902082,16788732228989550864,14963399909797853344,17370648826994695707,1382622773069840721,1230648323154932851,17380238685505663763,220978903172532018,1517907761821724931,1153223944679141392,106706912272388883,1473929504513536257,806480651588215089,8378917356308500275,1229680361040192578,18094670660941058835,16145740097062633729,5769143416689857875,12714792543705500496,3550527831237002562,49540352637521136,9961851325232602910,17332274259010674587,4601827460471888856,17706200959114386192,17440665212931232781,12903674968243586579,797507328818547456,4931741449597263627,698251461440717863,17343561541680672879,12685488895141022690,795762766075137520,5120907242813526272,6776140710830948980,12889482318333540362,2464562538372829696,2315451019131363858,2460005708459534110,8248105602348636293,8319337583003006775,2608185763977982835,9449150290661482802,3473455308665456099,10885553891630592051,1230345896002142498,3130565863937216875,3130766002291682087,9404098905419510455,1230220545784636002,7443171118971036136,5446905250067220359,9811235147293702516,12836485041028750114,17854021490465433669,16735322434607978057,14283202361196415048,17393802679255779168,460386645326870057,11471783306617824800,13073741096165997413,13077142452997875635,8788348209258067559,18110799446687245155,6973328284422923771,7250650679634768230,461555632435519494]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_4 : List (List Nat) := [[w2r,w0,wc,wg,ww,w2X],[w3W,w0,wg,ww,wt,w2X],[w0,wc,wg,ww,wt,wD,w2X],[w1l,w0,wc,wg,ww,wt,w2X],[w0,wc,wr,wg,ww,w2X],[wu,w0,wc,wg,ww,w2X],[w0,wc,w6n,wg,ww,wt,w2X],[w0,wc,wg,ww,wt,w2X,w3S],[w5m,w0,wc,wg,ww,wt,w2X],[w3m,w0,wc,wg,ww,wt,w2X],[w0,wc,wg,ww,wt,w2X,w2T],[w3o,w0,wc,wg,ww,wt,w2X],[w3Z,w0,wc,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_4 : LevelN true s41_T 7 s41_d_7_4 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 886 [5999174534800438340,17601640914224763204,5148868328512938269,4951501585884923719,17817493944216799047,1004519644080677901,2645103207157533860,11482017788531713831,5140655871130616760,11480929375027681083,3055251856734573929,5405537835979044130,9823836533708407627,2617187295704942696,17660133155557622212,1099992472233402909,4616132824527177354,11586057323612877379,4919662818015771407,1460048192373366566,9563013738314552852,9837700335953425227,11480540856373892843,4605782875898798590,10465223423038866694,4806514336523870609,3337467773505847585,1230346983386780756,7070072041349788127,10744169288471016929,4910407132002862404,3819955273878688596,4851297378802877699,4634277569025557827,5787656599759696693,2360910145186456688,12279678341731460196,1753699808678663782,1902119201872823829,765645378889650966,8891359636802714291,17599858721749592758,17683008619646366049,12031770423330928746,17384421571386276528,7370901872694273053,6231562853464306759,4230574402909241681,7116468255197283116,13863951460748847631,3045640780521715442,6513363902068507103,8367113768576262995,8049808868386251622,7666150296908337898,5405639291079100010,8571960361560328007,17607740064192011762,17775978250699995321,1947147842817997014,4733763729836209499,8454386997201413211,12639544950284494660,6504328478274922153,9838826191816317247,11936801814700226730,10737234482602968453,1523700212220708164,370865227037291834,6122350084970796100,6076575216872847092,11917646800196289582,9365305083965751775,38920101]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_5 : List (List Nat) := [[w0,wc,wg,w6q,ww,w2X],[w0,wc,w2C,wg,ww,w2X],[w1V,w0,wc,wg,ww,w2X,w48],[w0,wc,wg,ww,w2X,w48],[w5u,w0,wc,wg,ww,w2X],[w1V,w0,wc,wg,ww,w6r,w2X],[w1V,w0,wg,ww,w2X,w4a],[w3W,w1V,w0,wg,ww,w2X],[w1V,w0,wc,wg,ww,wD,w2X],[w1V,w0,wc,wg,ww,w2X,w3S],[w1V,w3m,w0,wc,wg,ww,w2X],[w1V,w0,wc,wg,ww,w2X,w2T],[w1V,w3o,w0,wc,wg,ww,w2X],[w0,wc,wg,w1v,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_5 : LevelN true s41_T 7 s41_d_7_5 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 848 [4870435838769964914,2464070575987308343,9009820830212675,3905800920102744610,2842367313866600499,8266101028908646807,1234620862866569003,2477650919698866466,2157524598930477330,814617921807520053,7071340202281712559,16645499984118067810,4254544990942470689,2356865893733917154,826629777026873122,17975004758359380471,12835454698960331921,7208893289798349344,7517034882429047263,4130327619674663862,5899639696740167435,16301635923601981628,1306663890098221713,11417155646821842722,13051701231018727906,804497402892855083,17345457980381997343,802215924851004701,816248991736062523,7094335385631394629,12685268716313927712,5136152271312461296,13183476427792009031,12989426666158808928,5191448655603741619,2486022052060990340,16301673991945790011,861628324569016068,7148164271221455797,7075791915610188529,5431454751940588831,2749595479715379275,8021437856727561252,13792384230343661144,17562761043056245633,771825489029792269,2531926952892715487,7238543962360126966,16087493800647162726,6804758402361615457,2160520708338901471,3950235161347646134,4931559998415384934,17684424239214803751,7402786726646367773,53066845372049083,18352127733846621103,17457557580668734240,6594523786038522400,4816069776939921288,8027697069472997186,6609238441397968750,300529769761153061,14065504192188164,13569873146681011375,4878730073675399355,10067439656275157691,13500590709245758293,5274914955302397061,4266092145845487924,5207325844703556420,3711867156124680264,3545237474953605891,32999042396210]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_6 : List (List Nat) := [[w0,wc,w1v,ww,w2X],[w0,w5D,wc,wg,ww,w2X],[w0,w5D,wc,ww,w2X],[w0,wc,wg,ww,w2X,w4d],[w1x,w0,wc,w6n,wg,ww,w2X],[w1x,w0,wc,wg,ww,w2X,w3S],[w5m,w1x,w0,wc,wg,ww,w2X],[w3m,w1x,w0,wc,wg,ww,w2X],[w3W,w0,wc,wg,ww,w2X],[w0,wc,wg,w6s,ww,w2X],[w6t,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w6u,w2X],[w0,wc,w1N,wg,ww,w2X,w4a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_6 : LevelN true s41_T 7 s41_d_7_6 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 870 [12985061024434762212,9476764663171007299,1807096909274481411,3104124815196468289,2396676049610222353,9300268727077507393,4688529859983307025,1230718981061547697,1230170851104002328,12988710358998020575,3117251989989536836,5124517489541846036,16737142341434285553,9532788579168990273,5281390417390380164,4946228393495184308,18022988180541842506,8205306352564659997,587975087604490040,264152230889403460,7234372123574211946,765724161514643729,2622260789310277482,7286378235140972022,11999109856305639903,13453588319912027814,1923938275798201146,771929588839379423,2160237111870704309,5136113459900047335,9358207475414428342,12279741372686877249,17474493750019914586,1589819052634028061,16093158363311141968,1004516862553580673,228582059376651286,13847573924728410467,4988332955440170594,4932666697929842602,3919732245499364391,1919442339569331450,12251589177033503546,12008561890904952736,1306663890098221714,8224736761806582306,16301673991752282658,8216003133677372678,4870435838773917479,2464070575987308343,9009820830212675,3711778645839065634,8205632270808331107,3323960068213380121,76896617744105745,506381280371746674,144786311379755527,8102669671269797905,1006965147099330416,2747231440056448102,1955778454136103506,3464681398290461211,367893438716196118,7238985822790332496,7214981055942620788,387503100927014436,17834781602780413957,1460879394358069277,1180137269754902036,5815739340364649238,21771]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_7 : List (List Nat) := [[w0,wc,wg,ww,wD,w2X,w4a],[w1l,w0,wc,wg,ww,w2X,w4a],[w1m,w0,wc,wg,ww,w2X,w4a],[w0,wc,wg,ww,w2X,w4a,w3S],[w5m,w0,wc,wg,ww,w2X,w4a],[w0,wc,w3B,wg,ww,w2X],[w0,wc,w3B,ww,w2X],[w4u,w0,wc,wg,ww,w2X],[w4u,w0,wc,ww,w2X],[w0,wc,wg,ww,w2X,w4a,w2T],[w3D,w0,wc,wg,ww,w2X,w4a],[w4f,w0,wc,wg,ww,w2X],[w0,wc,wg,w6v,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_7 : LevelN true s41_T 7 s41_d_7_7 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 887 [2162220609385558496,288269976544075548,2157718168530968672,17878305359903527864,15572866969760745501,3765084323739278336,17466160444497944624,434911755654068253,10511378858245382497,6944766040308346545,27022011807810288,16947381167107202827,7370455220108890591,6421554743834997831,4923630868899061760,847725228585136,17343656000980585227,13045608719475505437,12683390475775771984,16069406446181555706,16152474456248436881,13564922212363025,10511308808298074591,12321954997392638139,8378684607754883008,1695446963864578,217102974340837921,1288137109739547648,14181151188623495958,4912095001596261058,16253932216793534763,1442282195909783874,7715022270869738514,4473310299912476337,2448851092446876127,2157525178961170737,626301172511215993,4878594777264726495,17488218283284237812,3117251989989336589,5063812097769911316,2216133984104619505,10045874859623287691,4909801288540218515,3690756208662098740,4914346604732953136,4842569936536814403,4215896140694185060,3473172734099447603,16083396895002795523,2179795243734349985,4630743008491553603,12734523858638275643,16070444961150406133,2016193919539510624,11664263789875824048,1993157226790601293,698157026964971999,1946030442153107291,13736506103873372171,800333530327031285,5206760344117348443,2157799559235007559,12836696046954350091,13887165058267763776,5787319791278623496,12799757739566936800,11664053657500524016,815353891282160395,12818538412649864971,3106905447521717136,4918224584720724145,802962207363084475,10107215870889303616,811690524573731908,16072014136569236292,10511325712451763329,18348191598374362619,8587152492021414429,8319337583003005810,2608185763977982835,16366679318268879154,3760843471711646469,1966896]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_8 : List (List Nat) := [[w0,wc,w5R,wg,ww,w2X],[w3W,w0,wc,wg,ww,w4n,w2X],[w0,wc,wg,ww,w4n,w2X],[w3W,w0,wc,wg,w6w,ww,w2X],[w3W,w0,wc,wg,ww,wD,w2X],[w3W,w1m,w0,wc,wg,ww,w2X],[w3W,w0,wc,wg,ww,w2X,w3S],[w3W,w0,wc,wg,ww,w2X,w2T],[w3W,w3D,w0,wc,wg,ww,w2X],[w0,w5V,wc,wg,ww,w2X],[w5V,wc,wg,ww,w2X],[w0,wc,wg,w5W,ww,w2X],[w0,w6x,wc,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_8 : LevelN true s41_T 7 s41_d_7_8 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 838 [1267553937647938418,2451936405316114199,2454780728757592385,1230083041861460497,1255115716216336863,16069144097196335409,2460978742107699121,16656460439592248870,6507177772667183713,8583953616537477206,5374861398514273394,7089413369953207703,11692789687861257506,4185346440666506658,5918476114190546198,15789046121361027551,2482171732905205850,2675752122209952354,2197581655541185054,6502675792067371558,5919512654362304336,1364960135888609370,2317218220962034515,16172340358349529904,4785530902754391154,6147501453905887744,873123636696712704,1527095434864317010,2689692768229851877,280636050686431314,3675218977125060693,13162647280116691299,7711890050318934119,27134224696297216,377746031657501186,1059654333111797,12817148311256433199,1971319491535773179,17909164316622013058,17295076499583342349,13969919870989549430,432410693614183458,13065595993981256966,5791119906595743011,12817056903949406293,13065634417217131869,8006086591784297811,8377823289879187551,8376823127089640564,8376823127086232640,293917342693793353,8248757537353237572,11386233748492416116,12971497242027622884,1016476800432947267,12961461011227614708,3767599962052100529,4847056497776276553,289466657828782644,231585594884613120,230664474002162403,1807096915047945011,1442282195923312193,1157724437988054034,7233081447673828114,12954312872559620]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_9 : List (List Nat) := [[w0,wc,wg,ww,w5Y,w2X],[w61,w0,wc,w1N,wg,ww,w2X],[w1l,w61,w0,wc,wg,ww,w2X],[w2F,w0,wc,wg,ww,w2X],[w1l,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w4p],[w0,wc,w1N,wg,wD,w2X],[w0,wc,w1N,wg,ww,w2X,w3S],[w3m,w0,wc,w1N,wg,ww,w2X],[w0,w2a,wc,wg,ww,wD,w2X],[w0,w2a,wc,wg,ww,w2X],[wX,w0,wc,wg,ww,wD,w2X],[w1l,w0,wc,wg,ww,wD,w2X],[w1l,w0,wc,wg,wD,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_9 : LevelN true s41_T 7 s41_d_7_9 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 763 [308782464745341412,4903083278850065481,4630862275417949195,39439413380648475,2162574016096960779,13266230119974831172,12898393024253599873,4632728331837588994,5140102559250452752,433758721248593734,4685500682543760926,5135230582340317281,2157227855155839604,13969937440219267164,2163989249714622518,2482207071001772038,2468573007032083090,2315463469117351602,17449247476290283294,1591320464765118493,1304092345118513238,13969903343201554708,3106941353665237278,1593729117330811697,6625103181680869864,1153308854831284497,4951993987903815808,2159337341157117953,18166943016510490248,583216237863891556,216475152375939344,16361876526316650984,16383556559408684561,16213265006519721473,13768368152743448882,7292759777970565428,2158086307666665233,8886537831574614317,4403941221485110033,6980318911539426579,1230346253275050291,6787227077479239699,1384066401336244023,3698389742646729928,3832570030876486303,2964216278331438421,4479365438267861287,2603678783942763043,16299125332425957154,3483029661205798386,16362671483343729968,2551312413958803905,2026111601122095584,12898365632099344863,1374445609869651504,7940128724003198483,1383134376812242993,1818012996725642115,6787260956367982849,1238791026780484065,31658259]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_10 : List (List Nat) := [[w0,wc,ww,wD,w2X,w3S],[w5m,w0,wc,ww,wD,w2X],[w0,wc,wg,ww,wD,w2X,w2T],[w0,wc,wg,wD,w2X,w2T],[w3D,w0,wc,wg,wD,w2X],[w0,wc,wg,ww,w2X,w4O],[w49,w0,wc,wg,ww,w2X],[w0,w41,wc,wg,ww,w2X],[w1l,w0,wc,wg,ww,w2X,w4x],[w0,wc,wg,ww,w2X,w4x],[w4S,w0,wc,wg,ww,w2X],[w1l,w0,wc,wg,ww,w69,w2X],[w1l,w0,wc,wg,ww,w2X,w3S],[w1l,w0,wc,ww,w2X,w3S]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_10 : LevelN true s41_T 7 s41_d_7_10 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 707 [12997915482579292131,3330079731031744055,6787028233928850207,1364928306707709496,2176047933727768592,1107938483268235312,6773714203861601386,17871443319117972227,7327362992687923129,15122830127832090140,9223516086090931703,707591807595372672,3579550200562299312,18005590254720942128,16131082412001049885,72335899085377233,16145406526878653230,80503493118517377,11520281446176555016,8871585736260447792,7724291151114992399,3594028855343653699,3748130904580612575,1161419638635233801,16357920346010026112,5477274349176292098,9358198879098370159,17294719989684837901,2173311352767028509,2387510601869369895,2170156824414808866,3327490668391170594,7016979172047159775,1346926061948902901,73149409370969616,1238033785735555856,16275778245563979201,16275831061045424628,99092390618301190,12968447212544847888,7295656574338726148,16275769385704878203,4505016461108808,17307352266126200849,16275736081870073373,2161131746378317836,4693191789997318414,3101642110670020881,1288076783972651696,14181973835485668894,72358178951594244,1166485209165667135,1954281931819476480,16275789683300044846,3535714252527571215,3545199123784335617,3545196449477374238,12759097911681299169,16275728897802638098,16077602115423240212,4013591221163012849,7358709353339891760,17740635533788180603,9777450370756263709,1174121871411]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_11 : List (List Nat) := [[w5m,w1l,w0,wc,ww,w2X],[w1l,w3m,w0,wc,wg,ww,w2X],[w1l,w0,wc,wg,ww,w2X,w2T],[w1l,w3o,w0,wc,wg,ww,w2X],[w0,w2H,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w6y],[w1m,w0,wc,wg,w2X,w2T],[w0,wc,wg,w6z,ww,w2X],[wc,wg,w6z,ww,w2X],[w0,wg,w6A,ww,w2X],[w5n,w0,wc,wg,ww,w2X],[w5n,w0,wg,ww,w2X],[w5m,w0,wc,wg,ww,w2X],[w0,wc,wg,ww,w4C,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_11 : LevelN true s41_T 7 s41_d_7_11 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 766 [5626735442358534625,12683509874549715224,2189277369212087042,17514582990971209312,3535714252527578397,4260145090097512705,1373900333936818111,17993494320800006419,16095335042960076317,1144441305323928289,13240324318181785883,9292249066760352177,2159476634278389599,1375834151649926991,612641221253209587,1017233437251176448,16116749131416875265,2157345296401597409,99337589922848974,17573186556564282867,2963514654706495570,4479365438267861287,2461254734944739875,9647328465374671327,6379407292945784610,208013319301574704,3476940817883661059,288797733513455619,229968561521786883,3459054913875477297,8061671060482809907,18383129568792747504,9223389634107540191,4901092941885412836,1459522539356439556,4690852057750717476,4630896973670716185,1171250381851279428,1158573423944032740,289360691285987344,4629733681526741787,72456722239799360,12803810982485164289,2469066138000200193,2486587397147599378,16655000206491918914,2499253843915711017,153715170855739170,2819343204581724417,206921503611101223,9731706048091396899,72340198717197815,10453208301158117377,76846934099312929,217020634699412241,16213259787790573827,16068861068550356486,743339391611304304,17374329411666742265,5400853231101214916,4624618944255180134,1226697653844046436,85587291061358848,135582982424604955,208334756638]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_12 : List (List Nat) := [[w0,wc,wg,w4C,w2X],[w6B,w0,wc,wg,w2X],[w0,wc,w6n,wg,ww,w3S],[w0,w4c,wc,wg,ww,w2X,w3S],[w0,w4c,wc,wg,ww,w2X],[w3T,w0,wc,wg,ww,w2X,w3S],[w5m,w0,wc,wg,ww,w3S],[w0,wc,wg,ww,w2X,w3S,w2T],[w3D,w0,wc,wg,ww,w2X,w3S],[w0,wc,wg,w5p,ww,w2X,w3S],[w3w,w0,wc,wg,ww,w2X,w3S],[w3w,w0,wc,wg,ww,w2X],[w0,w6C,wc,wg,ww,w2X],[w0,w6D,wc,wg,ww,w2X],[w0,wc,wg,ww,w5r,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_12 : LevelN true s41_T 7 s41_d_7_12 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 745 [13765462272075235520,17733362241483382280,1180418573201727533,1953154979656110096,612507146315139072,1153235969228801200,4026532733622706608,17549984465074774366,3690479503548710957,1155092559806468913,3674946220711953248,3858210698189742883,16326237571378064885,1306663890304770673,13988886478062481954,1737815383087522351,15122864494559223586,206981633761367654,207072206801219676,4842252919846189757,3761737187871109955,3678066713056894750,1289036569089278687,1233478212363084574,16069691322820406803,12350471118767721105,17387840648199015094,13564881426968621,16069145694430068859,15073610077282632210,1633587731545391892,8863138140059808560,12965998787568865616,6775577678638502368,1359814086594199675,12351090418504642564,3679640136870197942,3473255107403938579,3973581251870782,13453991722576204595,3539331361857986410,17973653049032314883,16153834868929669149,8497246498583347,11237778464801284987,17609406536762652980,3561206567002206509,18294148353307540254,17553891154352857011,8879338301457408525,10318793413465428191,8909841874248005567,2026053110828597727,17307386365397383088,4696682330610143533,2180045964363174160,10669347355473489472,10683711788206526868,1375256036882252868,16326237571065778963,17447527844763836019,4765373702946857261,6989606558982345442,5313185125040149,80506280108174849,145243307515770384,1238508593789083140,2162693196927271216]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_13 : List (List Nat) := [[w5m,w3m,w0,wc,wg,ww],[w5m,w0,wc,wg,ww,w2X,w2T],[w5m,w3D,w0,wc,wg,ww,w2X],[w0,w6E,wc,wg,ww,w2X],[w0,w5s,wc,wg,ww,w2X],[w0,wc,wg,ww,w35,w2X],[w0,wg,ww,w6F,w2X],[w6G,w0,wc,wg,ww,w2X],[w6G,w0,wg,ww,w2X],[w0,wc,wg,ww,w4X,w2X],[w0,wc,ww,w4X,w2X],[w6H,w0,wc,wg,ww,w2X],[w6H,w0,wc,ww,w2X],[w0,w2R,wc,wg,ww,w2X,w2T]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_13 : LevelN true s41_T 7 s41_d_7_13 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 715 [3557347694885073681,2189278413680893489,9223542470537511393,15073602383701659648,199896025101500436,12767125698652528384,5858090221100347697,368735874856321025,1412597569029387,14052076786012270595,977807785288794388,4876905835699129374,10674344905330148142,3766192655933125700,2441054600767509652,3019419626580289321,3175846024927388478,16299125332414441506,3483029661205929458,16086419022904669488,16110496539216853792,217103453738192496,18142179761708334463,1360082440813953503,16082093544660197165,13777631669751136290,3473145847596692279,16148530576187568155,289360678536053169,307283265608483556,2601743614996662318,2387509502344832809,2315452887542670370,2450559211158316834,2428041091426165346,8216119459195146274,8079935480082334322,16177071082060673136,16376094588687026307,3616927942701214706,16394003706796061236,16146217766712718083,3797461594044313651,2512760653009008696,4035702111146472241,1806791176324087939,4472656157832974612,1360105861054206227,72358164457066513,76843841671522321,72340366112653585,433664982492709121,9225090581718239240,7137625413710495752,2374279769861064695,576944821658189919,16074465476443746440,2160779903973062977,17465572835771505452,17428857019320906285,8959949801556991853,89188293]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_14 : List (List Nat) := [[w0,w2R,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w2T,w4q],[w5u,w0,wc,wg,ww,w2X,w2T],[w30,w0,wc,wg,ww,w2X,w2T],[w0,wc,w37,wg,ww,w2X,w2T],[w0,wc,w37,wg,ww,w2X],[w0,wc,wg,ww,w2X,w2T,w4O],[w4S,w0,wc,wg,ww,w2X,w2T],[w2Z,w0,wc,wg,ww,w2X,w2T],[w2Z,w0,wc,wg,ww,w2X],[w0,w5O,wc,wg,ww,w2X],[w0,wc,wg,w4Z,ww,w2X],[w0,wc,w6g,wg,ww,w2X],[w0,w6I,wc,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_14 : LevelN true s41_T 7 s41_d_7_14 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 729 [11417225877865525906,2459442730923865058,17448684539020321316,7372993860159595206,10108549012689067621,2512827800490105604,6582931921261702645,18024214876783432159,16128003776507261485,6559968886441492002,2160225938194838239,9507293150480129002,4340346731296726875,16068969847709642224,2160516018180321586,13096098121357909963,3615812299247384389,17668429767754757554,7364194012596526365,383065134091154143,6583017105979006811,11758318126628189120,12828492202133422520,6863520192379686389,13969985613029815730,16087752827213661619,3310148886896440626,3665880816161054643,16069037786221224126,2234140415767740210,13974882932339831996,11179110708289716720,3312012894269141391,12989190036862984115,2157277000353317297,3310285492940038013,3311626626731794416,274786652649288036,4724604774635093248,1230241230593539057,1302686060201575088,1967528117512050238,1238790618540531995,1225311099105910257,16081794630871162625,3311890512326031138,12684461876155965379,17672933079003619077,2165901276242989,34623702209467103,905026716896448991,4818750643679639343,16275925687733371379,7264390874241310202,16073361582233232095,15289153674132067138,12889386022835896396,9223401921476484869,2949910738673726176,8299568014534258160,2164245561032454879,59723256539579139,4121976979437248763,1383479464477078578,3886641538560885555,1134733245133337059,216986004608901918,16329616715848782366,2486587611696734771,16078561925996384754,6364121016316338353,10335255615155834424,16149490664956112436,1383593754295279153,194464243631985459,12687400881642115371,4472659447774194434,2167161678033184790,9574988234869510536,16431524051284057873,3333277527761413130,4630906861493961026,2780382668341321]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_d_7_15 : List (List Nat) := [[w0,w5v,wc,wg,ww,w2X],[w0,wc,wg,w5w,ww,w2X],[w0,wc,w6J,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_7_15 : LevelN true s41_T 7 s41_d_7_15 := levelStep_fast (nl := 456) (nx := s41_x_6) (decHints s41_P 149 [11417225877865525906,16577172031567705058,2315415504583541282,2163241094314766126,3763096384911200693,16112462970179826350,12618510987260571761,3691191596196180019,10466806979391206192,7197070243131163617,1230345884660785182,12954312872300819]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s41_d_7 : List (List Nat) := ((((s41_d_7_0 ++ s41_d_7_1) ++ (s41_d_7_2 ++ s41_d_7_3)) ++ ((s41_d_7_4 ++ s41_d_7_5) ++ (s41_d_7_6 ++ s41_d_7_7))) ++ (((s41_d_7_8 ++ s41_d_7_9) ++ (s41_d_7_10 ++ s41_d_7_11)) ++ ((s41_d_7_12 ++ s41_d_7_13) ++ (s41_d_7_14 ++ s41_d_7_15))))
set_option maxRecDepth 16384 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s41_l_7_0 s41_l_7_1) (LevelN_append s41_l_7_2 s41_l_7_3)) (LevelN_append (LevelN_append s41_l_7_4 s41_l_7_5) (LevelN_append s41_l_7_6 s41_l_7_7))) (LevelN_append (LevelN_append (LevelN_append s41_l_7_8 s41_l_7_9) (LevelN_append s41_l_7_10 s41_l_7_11)) (LevelN_append (LevelN_append s41_l_7_12 s41_l_7_13) (LevelN_append s41_l_7_14 s41_l_7_15))))
def s41_x_7 := toC16 s41_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_n_7 : 209 = s41_d_7.length := by decide +kernel
def s41_d_8_0 : List (List Nat) := [[w0,w2o,wc,wg,ww,w2X],[w0,wc,wg,wf,ww,w2X],[w2s,w0,wc,wg,ww,w2X],[wp,w0,wc,wg,ww,w2X],[w0,w28,wc,wg,ww,w2X],[w0,wc,wg,ww,wt,w2X],[w1V,w0,wc,wg,ww,w2X],[w1x,w0,wc,wg,ww,w2X],[w0,w6K,wc,wg,ww,w2X],[w0,wc,wg,ww,w2X,w4a],[w3W,w0,wc,wg,ww,w2X],[w61,w0,wc,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_8_0 : LevelN true s41_T 8 s41_d_8_0 := levelStep_fast (nl := 209) (nx := s41_x_7) (decHints s41_P 904 [3008678839520249746,8266287788757840492,1115783833191190385,18070736070926625580,2870712377175556816,1635524900871343901,15076683425956213355,1517655980799770873,16496964563856250383,8139293408918516785,7726157940520076099,4269489715011077812,3474023997550891510,1947891636049839664,18140529263439184820,7721833613519036465,13544213805980662799,7722616759031084722,4674581877912707504,12928462822622420850,3323440074522829286,17311625235374935359,238449918836146948,4281596438716413073,7718825299328169649,7740314604372957291,12975786279051150363,12772969591071845138,17385660679148432198,9184230831409131778,8558970660775232757,8410273461279288361,10734370081501378678,9836476791690295426,9666450726544996482,2198797010239760443,5412836267689154550,10681211498908894388,4878589462617761780,4879795899720238008,9520509523630963515,4824400511049092923,5709373514257201167,4734336882179015609,2794362739735083835,12882536684549478252,18284362840221253478,8248098345700356839,8453502209021667084,9490131313788014815,9489470482487650363,10342568700181767983,7281745244868652928,17908199136006079620,9466329989659070245,12988865678344225928,13007667082562942020,9820244377555192644,17622337420202850363,7816315910355259387,16100492304777134743,1954685883422569568,16070728088955855967,9345446539154695136,12948476913577472432,16168030071257412529,18023199255094735283,13015953374508610721,2254407531336703809,12987059846497649594,12948327979477758899,17910667222539574083,12806882080251850581,13165212809106762995,6888521384641394163,5544978167154061752,8557521509503229755,7720805155240352553,17464693233660635382,8133344857508093940,16102181517828944496,8102221467818618992,17560218014977057307,12948888732673897163,6876204335682925489,10672373311244802922,10499046626552902068,1963638735559662409,1953234917752355056,289360682227014408,4878589443548906500,977029584834478512,116421168783]) s41_cfg s41_l_7 s41_n_7 rfl (by decide +kernel)
def s41_d_8_1 : List (List Nat) := [[w0,wc,w1N,wg,ww,w2X],[w0,wc,wg,ww,wD,w2X],[w1l,w0,wc,wg,ww,w2X],[w1m,w0,wc,wg,ww,w2X],[w0,wc,w6n,wg,ww,w2X],[w0,wc,wg,ww,w2X,w3S],[w5m,w0,wc,wg,ww,w2X],[w3m,w0,wc,wg,ww,w2X],[w0,wc,wg,w6o,ww,w2X],[w0,wc,wg,ww,w2X,w2T],[w3D,w0,wc,wg,ww,w2X],[w3o,w0,wc,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_8_1 : LevelN true s41_T 8 s41_d_8_1 := levelStep_fast (nl := 209) (nx := s41_x_7) (decHints s41_P 868 [16106194675394366251,1347334408705848912,9316587855998531627,16723661378909340600,9848519290996100961,17940119387026458648,2201520368313206808,12913143127861341171,4123818661288129332,4554055089885559487,18216927656437875454,10305289070908257253,10448174730715371000,17512792594479350659,9326680983601528821,3647636006438437487,10571002850491207963,9805303300566511041,17554779674210533215,12736938133531586889,5416445734578073954,12472084936019589163,6194285955388489574,7636012594700085494,9772625311013486360,9460718357579698655,152551204923552659,9482874938127466371,4051038668700987824,3387243846314414128,3496657568112104186,1585478211682140208,1809198734898589449,1004433618649481499,2157703291206754421,7715861448435299922,10333526254370688193,1982042270937258756,1117140861302054683,1983536573007469323,1725724944888431025,5472744304151760371,1725884813293060867,9174669715970405647,18275337217741224959,14263954036720120659,13289844710261593075,2234262272966270721,3575638421352244215,10475929150583470584,4251909940625611504,17330162644189906609,107912601652359482,17354355013807333388,7363210568701842957,17368677391239415183,1966648490731442262,7706665063651695344,12804643154493518259,8006136901443744753,1005176944747813689,17802151962361066487,4311650198867021299,9438505999377831155,8787602525153592975,1946035177741556483,5406903425307443227,9259542226619665912,9491477329861202400,90599209478097519,4746521328819569384,378829633632055170,9807573937329045640,12953411423706318875,13279790952501424372,1094648810426806516,5745708227900708019,10311977127036617970,8367114445500691961,18397085859195666911,16221386892018990022,8006092780006500088,18321170061749879805,1983865909386194758,9838544964581189678,2674567019209721915,5418097430864197768,5706621280781985886,13704319464230119411,16096975268012816513,12317503427545512753,12803798728218050992,17301436339261061873,17332106529349530909,577783329046161421,3451156408484957982,4469997486902194313,7390474680]) s41_cfg s41_l_7 s41_n_7 rfl (by decide +kernel)
def s41_d_8 : List (List Nat) := (s41_d_8_0 ++ s41_d_8_1)
theorem s41_l_8 : LevelN true s41_T 8 s41_d_8 := (LevelN_append s41_l_8_0 s41_l_8_1)
def s41_x_8 := toC16 s41_d_8
theorem s41_n_8 : 24 = s41_d_8.length := rfl
def s41_d_9 : List (List Nat) := [[w0,wc,wg,ww,w2X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_9 : LevelN true s41_T 9 s41_d_9 := levelStep_fast (nl := 24) (nx := s41_x_8) (decHints s41_P 26 [7880697713086488041,12484252876904799613,15838523688657865773,1234551377885]) s41_cfg s41_l_8 s41_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 10 := lowSearch s41_B s41_l_9 (by decide +kernel)

def stop_T : Nat := 1258475884457165572
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641477348724495,10,[4,2,0,3,1],false) := mkEqSlice (src := 2) (dst := 5) stop_B s41_B s41_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641477348724495,10,[4,2,0,3,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,8,9,16,17,18,20,21,22,24,25,28,29,33,34,37,40,48,49,50,52,53,54,56,60],[0,1,3,4,5,6,7,10,11,12,13,14,15,19,23,26,27,30,31,32,35,36,38,39,41,42,43,44,45,46,47,51,55,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,256,512,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,268435456,536870912,8589934592,17179869184,137438953472,1099511627776,281474976710656,562949953421312,1125899906842624,4503599627370496,9007199254740992,18014398509481984,72057594037927936,1152921504606846976]
def stop_QM : List Nat := [1,2,8,16,32,64,128,1024,2048,4096,8192,16384,32768,524288,8388608,67108864,134217728,1073741824,2147483648,4294967296,34359738368,68719476736,274877906944,549755813888,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,2251799813685248,36028797018963968,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 549755813887 25 39 549755813888 (ofL [549755813889,144115188076118016,68719476736,18014398509514752,8589934592,2251799813689344,1073741824,281474976711168,134217728,35184372088896,16777216,4398046511112,2097152,549755813889,144115188076118016,68719476736]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_9 : List (List Nat) := [[w0,wc,wg,ww,w2X,w6L]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [200672]) stop_cfg (LevelN_nil true stop_T 8) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 17188268189252386043
def wit : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [16, 15]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 2) (p2 := 6) (p3 := 22) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129036__k12

theorem PEqualNP.Outside.V_meta_129036__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17188268189252386043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17188268189252386043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129036__k12.upper, PEqualNP.Outside.V_meta_129036__k12.lower⟩
