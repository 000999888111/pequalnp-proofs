import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130299__k13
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
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18446462603027742720
def w4 : Nat := 12297829382473034410
def w5 : Nat := 18446650250148948650
def w6 : Nat := 14757170082422194176
def w7 : Nat := 18374873400926579200
def w8 : Nat := 18229723555195321596
def w9 : Nat := 1085097073538173450
def w10 : Nat := 868082074056920076
def w11 : Nat := 18446727516610621680
def w12 : Nat := 17361553176610775200
def w13 : Nat := 17294086455919964160
def w14 : Nat := 18229710309516177648
def w15 : Nat := 1080880403494997760
def w16 : Nat := 225176545447116
def w17 : Nat := 18158790778715962368
def w18 : Nat := 1085086035472220160
def w19 : Nat := 3689480167726754474
def w20 : Nat := 18446725308997431022
def w21 : Nat := 18374950366740541440
def w22 : Nat := 264913582878960
def w23 : Nat := 3689292520605548544
def w24 : Nat := 187647121205930
def w25 : Nat := 67642986148679920
def w26 : Nat := 18442516387075259120
def w27 : Nat := 13889313184910721216
def w28 : Nat := 17361376567555522560
def w29 : Nat := 3472328296227680304
def w30 : Nat := 3472540227093983472
def w31 : Nat := 278159262022908
def w32 : Nat := 17216961135462248174
def w33 : Nat := 3689330050029789730
def w34 : Nat := 18216212550151634124
def w35 : Nat := 1085101488764554766
def w36 : Nat := 18158777584576425984
def w37 : Nat := 3689555226575236846
def w38 : Nat := 17361654726817545468
def w39 : Nat := 14757448241684217084
def w40 : Nat := 13527593556008217258
def w41 : Nat := 3472553472773127420
def w42 : Nat := 17578572591318409890
def w43 : Nat := 14757183328101338124
def w44 : Nat := 3689345503322124336
def w45 : Nat := 12587190073825341102
def w46 : Nat := 18446687779573189836
def w47 : Nat := 17578658688232845552
def w48 : Nat := 18446738554676574970
def w49 : Nat := 17216886076613765802
def w50 : Nat := 6124988953138320640
def w51 : Nat := 18085043209519168250
def w52 : Nat := 17578669726298798842
def w53 : Nat := 17578660895846036210
def w54 : Nat := 4340410370284600380
def w55 : Nat := 1085350949055099120
def w56 : Nat := 12659524727630441130
def w57 : Nat := 5787213827046133840
def w58 : Nat := 18374686483949813760
def w59 : Nat := 18422818335611355050
def w60 : Nat := 70932776479359228
def w61 : Nat := 3674993371882992384
def w62 : Nat := 57496538226377932
def w63 : Nat := 71776849222369450
def w64 : Nat := 17361645896364782836
def w65 : Nat := 18442521884633399280
def w66 : Nat := 17365775344212091050
def w67 : Nat := 14699973487531969536
def w68 : Nat := 217028245160397322
def w69 : Nat := 18226345803934399728
def w70 : Nat := 922126094231669964
def w71 : Nat := 18229445395933298688
def w72 : Nat := 4919131752989213764
def w73 : Nat := 280375465148160
def w74 : Nat := 1012762419733073422
def w75 : Nat := 18446726485818470400
def w76 : Nat := 3472451922566357152
def w77 : Nat := 13889189558572044368
def w78 : Nat := 2459715994191571626
def w79 : Nat := 18442505391958978800
def w80 : Nat := 14757382013288497344
def w81 : Nat := 17651002172490708212
def w82 : Nat := 17578393774649966592
def w83 : Nat := 17361429550272098352
def w84 : Nat := 13889366167627297008
def w85 : Nat := 18229622004988551328
def w86 : Nat := 17365023630445835516
def w87 : Nat := 275908699159280
def w88 : Nat := 262705969688302
def w89 : Nat := 18379095568527895050
def w90 : Nat := 18216198479838769152
def w91 : Nat := 18378255550234013196
def w92 : Nat := 14974198327582591498
def w93 : Nat := 13889317600137102532
def w94 : Nat := 4557361348983324672
def w95 : Nat := 17524614461899665408
def w96 : Nat := 11596945995831746800
def w97 : Nat := 18446739679958006784
def w98 : Nat := 18446475848706886668
def w99 : Nat := 18432385332315749580
def w100 : Nat := 75058848482372
def w101 : Nat := 14757320200119158920
def w102 : Nat := 47851476196393130
def w103 : Nat := 3688724004374379248
def w104 : Nat := 17578674141525180158
def w105 : Nat := 18432294296188922368
def w106 : Nat := 17294100526232829132
def w107 : Nat := 18446550907555369040
def w108 : Nat := 4557407708860328490
def w109 : Nat := 18446654665375329966
def w110 : Nat := 3526372316402430192
def w111 : Nat := 1152640029898506240
def w112 : Nat := 67818908009165040
def w113 : Nat := 795740797412248074
def w114 : Nat := 12731870419501494448
def w115 : Nat := 18084954904991541930
def w116 : Nat := 15982393049595305420
def w117 : Nat := 18446556061516125440
def w118 : Nat := 18446515585744318512
def w119 : Nat := 14974187289516638208
def w120 : Nat := 6148820867675914240
def w121 : Nat := 723401728380766730
def w122 : Nat := 9838263505978427528
def w123 : Nat := 18374403900871474942
def w124 : Nat := 71020685869994224
def w125 : Nat := 217032660386778638
def w126 : Nat := 18442295660115931696
def w127 : Nat := 14757174532008313868
def w128 : Nat := 13889379413306440956
def w129 : Nat := 67555025218437360
def w130 : Nat := 1152651755159227050
def w131 : Nat := 868152717679021132
def w132 : Nat := 1085273682593426090
def w133 : Nat := 17361564214676728490
def w134 : Nat := 1085185378065799770
def w135 : Nat := 4557414331699900464
def w136 : Nat := 868346987639799036
def w137 : Nat := 13889326430589865164
def w138 : Nat := 192062347587246
def w139 : Nat := 6076570103172059216
def w140 : Nat := 57434965575208140
def w141 : Nat := 12659529142856822446
def w142 : Nat := 277953103592652
def w143 : Nat := 17361570837516300464
def w144 : Nat := 15914838024376868060
def w145 : Nat := 17721934948970067440
def w146 : Nat := 88304527626320
def w147 : Nat := 14974412466062085324
def w148 : Nat := 17506321826814554866
def w149 : Nat := 11719107999768421026
def w150 : Nat := 66992066674950382
def w151 : Nat := 70369817935872250
def w152 : Nat := 18432388630850633676
def w153 : Nat := 3617008641903833650
def w154 : Nat := 3684563667122271010
def w155 : Nat := 16208139425533583598
def w156 : Nat := 14974202742808972814
def w157 : Nat := 1139215877683498702
def w158 : Nat := 17582038629927088890
def w159 : Nat := 1152656445263515374
def w160 : Nat := 1085172132386655822
def w161 : Nat := 17524616806951809570
def w162 : Nat := 17307527092219457584
def w163 : Nat := 18442240478376099840
def w164 : Nat := 14757174497648575492
def w165 : Nat := 18428987789845523136
def w166 : Nat := 278107722415344
def w167 : Nat := 3746751529407685290
def w168 : Nat := 18374878898484719360
def w169 : Nat := 868077658830538760
def w170 : Nat := 71963766199134890
def w171 : Nat := 868260890725363374
def w172 : Nat := 3689557434188427504
def w173 : Nat := 14757434996005073136
def w174 : Nat := 287948901242044416
def w175 : Nat := 70932724939751664
def w176 : Nat := 12731852758595969184
def w177 : Nat := 13474957005206628864
def w178 : Nat := 18215934597048041472
def w179 : Nat := 16204198715729174752
def w180 : Nat := 17216698429492559872
def w181 : Nat := 18446537661876225092
def w182 : Nat := 275951648832250
def w183 : Nat := 14757412919873166556
def w184 : Nat := 14757324615345540236
def w185 : Nat := 17577817561837401072
def w186 : Nat := 13902824189954408688
def w187 : Nat := 18446518678120772352
def w188 : Nat := 14771525306237779968
def w189 : Nat := 93458488382720
def w190 : Nat := 18446740762289765628
def w191 : Nat := 57646071807790284
def w192 : Nat := 71209853409623292
def w193 : Nat := 14757170958595522764
def w194 : Nat := 14757451334060670924
def w195 : Nat := 3746767223218188528
def w196 : Nat := 3689517697150995660
def w197 : Nat := 1085099281151364108
def w198 : Nat := 9838301035402668714
def w199 : Nat := 12605204747216924398
def w200 : Nat := 71777149870080240
def w201 : Nat := 17216890491840147118
def w202 : Nat := 2459565876494606882
def w203 : Nat := 11574427654092267680
def w204 : Nat := 9982943851654580874
def w205 : Nat := 14771469222554815742
def w206 : Nat := 913681716079365294
def w207 : Nat := 18445336677350834170
def w208 : Nat := 18445899635894321148
def w209 : Nat := 3688504376926679856
def w210 : Nat := 17149969068787297792
def w211 : Nat := 1224997790627664128
def w212 : Nat := 13522827173100698538
def w213 : Nat := 287965316607053550
def w214 : Nat := 18158778684088054016
def w215 : Nat := 4539891208725524224
def w216 : Nat := 17524630877264674542
def w217 : Nat := 230544421344710382
def w218 : Nat := 4498076300475130
def w219 : Nat := 14758239692487904462
def w220 : Nat := 18442259238793253136
def w221 : Nat := 14757262802176201812
def w222 : Nat := 4557553411330911918
def w223 : Nat := 287960626502765226
def w224 : Nat := 18158783082134566144
def w225 : Nat := 4539820839981330176
def w226 : Nat := 3472522566188458208
def w227 : Nat := 13889118914949943312
def w228 : Nat := 3675198980557434368
def w229 : Nat := 14699767878857527552
def w230 : Nat := 18379099983754276366
def w231 : Nat := 17365868063966098686
def w232 : Nat := 3743462099854258930
def w233 : Nat := 1152740059686853370
def w234 : Nat := 4222167601315850
def w235 : Nat := 940370290675604940
def w236 : Nat := 15042266627162824140
def w237 : Nat := 3544603318706828784
def w238 : Nat := 17076700843710652656
def w239 : Nat := 4557384438727513344
def w240 : Nat := 17578482835091837184
def w241 : Nat := 17510173476177093120
def w242 : Nat := 864793383237868800
def w243 : Nat := 18226253101360261280
def w244 : Nat := 220397148788687370
def w245 : Nat := 14920295869529950730
def w246 : Nat := 18226327868150967456
def w247 : Nat := 14920370636320656906
def w248 : Nat := 71851908070851822
def w249 : Nat := 17294090853966476288
def w250 : Nat := 1080876005448485632
def w251 : Nat := 17294091146024252484
def w252 : Nat := 18442417087431352480
def w253 : Nat := 71865153749995770
def w254 : Nat := 18378919646667409930
def w255 : Nat := 17365874643855997690
def w256 : Nat := 14757362144769781422
def w257 : Nat := 18446528831423462460
def w258 : Nat := 66228395719740
def w259 : Nat := 18172077483387531312
def w260 : Nat := 3472552596599798832
def w261 : Nat := 18154286010856438512
def w262 : Nat := 4679329005649809648
def w263 : Nat := 845281080519625386
def w264 : Nat := 12734949026290180266
def w265 : Nat := 18446740556131335372
def w266 : Nat := 18216199304472490176
def w267 : Nat := 17348143721773857996
def w268 : Nat := 14974465448778661116
def w269 : Nat := 217070189811019824
def w270 : Nat := 57699054524366076
def w271 : Nat := 18446641419696186018
def w272 : Nat := 17361656934430736126
def w273 : Nat := 17433980550169882864
def w274 : Nat := 17650997757264326896
def w275 : Nat := 14757450449297407742
def w276 : Nat := 15914683491453522000
def w277 : Nat := 940140767623253260
def w278 : Nat := 1085091533030360320
def w279 : Nat := 14757357729543400106
def w280 : Nat := 17361623820232876256
def w281 : Nat := 18374948167717285376
def w282 : Nat := 18374892092624255744
def w283 : Nat := 13889330845816246480
def w284 : Nat := 18374961361856821760
def w285 : Nat := 1080874905936857600
def w286 : Nat := 17294091953478104320
def w287 : Nat := 17361646978696541680
def w288 : Nat := 17361553520208158960
def w289 : Nat := 16927529800487840426
def w290 : Nat := 13816949832134142634
def w291 : Nat := 18229498378649874480
def w292 : Nat := 18374311181117467306
def w293 : Nat := 12370168451504515754
def w294 : Nat := 18229446478265057532
def w295 : Nat := 12587185658598959786
def w296 : Nat := 12297833797699415726
def w297 : Nat := 18157293974023023274
def w298 : Nat := 13455254486976735914
def w299 : Nat := 17289225145645247146
def w300 : Nat := 18388250265551646768
def w301 : Nat := 13546733854428998314
def w302 : Nat := 17582036387954159856
def w303 : Nat := 14700027294882266352
def w304 : Nat := 1085089334007104256
def w305 : Nat := 17221671151218961066
def w306 : Nat := 18230554734446506224
def w307 : Nat := 14771737443262513392
def w308 : Nat := 17294099650059500544
def w309 : Nat := 17510259238084079616
def w310 : Nat := 12682042725772536490
def w311 : Nat := 18086362279875422890
def w312 : Nat := 14700026264090115072
def w313 : Nat := 2459707163738808994
def w314 : Nat := 12610265876550167040
def w315 : Nat := 17365032426538859772
def w316 : Nat := 3688501078391795760
def w317 : Nat := 868085372591804172
def w318 : Nat := 17216886368671541998
def w319 : Nat := 18229710361055785212
def w320 : Nat := 18084955248588925690
def w321 : Nat := 1157442765409226768
def w322 : Nat := 1229764173535182848
def w323 : Nat := 4629771061636907072
def w324 : Nat := 289360691352306692
def w325 : Nat := 4919056694140731392
def w326 : Nat := 13527405908887011328
def w327 : Nat := 14468034567615334600
def w328 : Nat := 18084767257870336000
def w329 : Nat := 361695345157406720
def w330 : Nat := 10127624197330734220
def w331 : Nat := 5787125522518507520
def w332 : Nat := 12659337080509235200
def w333 : Nat := 9857404096456984780
def w334 : Nat := 12321567108377804800
def w335 : Nat := 15987159432502824140
def w336 : Nat := 9838338564826909900
def w337 : Nat := 17723336826295808240
def w338 : Nat := 11574515958619894000
def w339 : Nat := 16927600444109941482
def w340 : Nat := 13889101254044418048
def w341 : Nat := 18446674533894045888
def w342 : Nat := 211930866303168
def w343 : Nat := 6076574518398440532
def w344 : Nat := 217017207094444032
def w345 : Nat := 868068828377776128
def w346 : Nat := 13245679143948
def w347 : Nat := 13455272147882261178
def w348 : Nat := 3472275313511104512
def w349 : Nat := 52982716575792
def w350 : Nat := 18446686903399861248
def w351 : Nat := 3746713415867891712
def w352 : Nat := 6148895926524396612
def w353 : Nat := 17361588498421825728
def w354 : Nat := 12297904441321516782
def w355 : Nat := 14973571339666640844
def w356 : Nat := 13892690936171643084
def w357 : Nat := 18446479095702163200
def w358 : Nat := 17365598692207165440
def w359 : Nat := 723578337436019370
def w360 : Nat := 18229670572478745804
def w361 : Nat := 868294004923223244
def w362 : Nat := 6148909172203540560
def w363 : Nat := 12297917687000660730
def w364 : Nat := 11574438692158220970
def w365 : Nat := 18422724877122972330
def w366 : Nat := 18432332555757604044
def w367 : Nat := 17361657973812822000
def w368 : Nat := 17361377598347673840
def w369 : Nat := 18446744069414584320

def s0_T : Nat := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w32,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w32,w0],[w32,w0],[w202,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 16782920098433788136
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64,128]
def s1_QM : List Nat := [1,2,4,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w2,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w32,w0],[w121,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7957419012188434030
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,64]
def s3_QM : List Nat := [1,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_1 : List (List Nat) := [[w149,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w203,w4,w2],[w121,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9114861777597660798
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1],[0,1],[0,1,0],[0],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64]
def s4_QM : List Nat := [1,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 6 2 4 1365 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,4,8,1,5,3,2,11,6,7,14,17]]
def s4_d_2 : List (List Nat) := [[w122,w32,w0],[w4,w2,w148],[w204,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 3 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w122,w4,w2,w0],[w4,w2,w32,w0],[w121,w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 3) (nx := s4_x_2) (decHints s4_P 4 [8448]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 3 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 12 [205163978892336]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 16755898088346413192
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,128,2048,8192,16384,32768]
def s5_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w4,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [736]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 242635132242887518
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[1,0,2],false)]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[]),(3,[(1,0,2)]),(2,[(1,0,1)]),(1,[]),(3,[]),(0,[]),(0,[(2,0,1)]),(2,[(1,0,2)]),(1,[(2,0,1)]),(3,[(1,0,1)]),(2,[(2,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[0,2],[]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,64,256,512]
def s6_QM : List Nat := [1,32,128,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 13 13 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[5,2,7,6,1,3,8,0,14,23,4,13,25,29,35,22],[24,17,26,9,27,19,28,10,34,15,16,39,20,21,43,18],[49,50,30,11,36,38,40,37,45,46,42,48,51,52,53,12],[44,33,54]]
def s6_d_3 : List (List Nat) := [[w150,w2,w0,w59],[w151,w2,w0,w59],[w4,w205,w0,w1],[w4,w8,w59,w65],[w60,w2,w0,w59],[w8,w59,w65],[w60,w0,w8,w59],[w60,w4,w8,w65],[w206,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 8 [1950830919]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 9 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w4,w32,w0,w8,w1],[w4,w2,w0,w123,w1],[w150,w4,w2,w0,w1],[w4,w0,w8,w1,w152],[w153,w4,w2,w0,w1],[w4,w2,w0,w1,w207],[w151,w4,w2,w0,w1],[w154,w4,w2,w0,w1],[w4,w0,w8,w1,w59],[w102,w2,w0,w8,w1],[w4,w2,w0,w59,w65],[w60,w4,w2,w0,w1],[w4,w0,w8,w123,w1],[w154,w2,w0,w1,w59],[w0,w8,w1,w59],[w102,w0,w8,w1],[w4,w8,w1,w65],[w4,w0,w8,w1,w208],[w60,w4,w0,w8,w1],[w102,w10,w0,w1],[w209,w4,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 9) (nx := s6_x_3) (decHints s6_P 79 [2715692035913812762,121710100791705657,11193898596364429233,6225468146987010901,1306806146989511093,7384897003889759617,288715]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 21 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w4,w2,w32,w0,w1],[w4,w2,w0,w51,w1],[w4,w2,w0,w8,w1],[w4,w0,w8,w1],[w102,w2,w0,w1],[w4,w2,w0,w1,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 21) (nx := s6_x_4) (decHints s6_P 137 [3292131377538932736,16264190397978818,775247099065995280,12700472947777473584,13984260555820243971,2167318065502627116,6647559084974195732,3250843641300722213,3806621801696697861,10867199108720057694,1373905553312519873,275]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 6 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w4,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 6) (nx := s6_x_5) (decHints s6_P 28 [1134537739379804848,1380390029849969209,12635]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 4611193429701836798
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]
def s7_QM : List Nat := [1,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 7 13 3 8 78536544841 549755813887 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := [[w4,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [53216]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 1724342018700613614
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(6148914691236517205,4,[1,3,2],false),(1085102592571150095,5,[0,1,3],false),(3689348814741910323,4,[0,3,2],false),(18374966859414961920,4,[0,1,2],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(1,[(2,0,2)]),(0,[]),(1,[(2,1,2)]),(3,[]),(2,[(1,0,1)]),(4,[]),(3,[(2,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[1,2,3,5,6,7,8,9,10,12],[0,4,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,256,512,1024,4096]
def s8_QM : List Nat := [1,16,2048,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 10 10 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,1,4,8,6,10,7,5,14,11,12,13,0,3,16,15],[9]]
def s8_d_2 : List (List Nat) := [[w122,w155,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [27]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w4,w2,w155,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 1 [5]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w61,w4,w32,w0,w1],[w74,w4,w2,w32,w1],[w4,w2,w210,w0,w1],[w211,w4,w2,w0,w1],[w15,w4,w2,w32,w1],[w4,w212,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 11 [128780870004753]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 6 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w4,w2,w32,w0,w1],[w61,w4,w2,w0,w1],[w15,w4,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 6) (nx := s8_x_4) (decHints s8_P 60 [4927241118623547873,9658870588693938277,4991116624620729521,13224538856066597940,24117]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 3 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w4,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 3) (nx := s8_x_5) (decHints s8_P 19 [3755448017270882641,10674324]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 4539134736135503614
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s9_QM : List Nat := [1,256,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 15 12 4 16 18764998447377 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w4,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1504]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 16764905425042204840
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w4,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [992]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 2233256542012841726
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s11_QM : List Nat := [1,256,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w4,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1248]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 16918030148870662856
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w4,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 234010150715743998
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3674993371882992384,4,[0,4,2],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (9838263505978427528,4,[2,3,4],true) := mkSlice (w := 3) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (1229782938247303441,4,[2,4,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (280375465148160,4,[1,0,2],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (23925738098196565,5,[1,2,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (6148820867675914240,4,[1,2,3],true) := mkSlice (w := 16) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (361700864190383365,4,[1,4,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (12297829382473034410,5,[2,3,1,4],true) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (12297641735351828480,4,[1,2,3],true) := mkSlice (w := 17) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (281470681808895,5,[1,0,2,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (14757395258967641292,5,[4,2,3,0],true) := mkSlice (w := 2) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_17 : SliceProp true s13_R s13_T (3689348814741910323,5,[0,4,2,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_18 : SliceProp true s13_R s13_T (17361641481138401520,4,[3,4,1,0],true) := mkSlice (w := 4) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_19 : SliceProp true s13_R s13_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
def s13_Z : List SliceD := [(3674993371882992384,4,[0,4,2],false),(9838263505978427528,4,[2,3,4],true),(1080880403494997760,4,[0,1,4],false),(56294136361779,4,[0,2,3],false),(1229782938247303441,4,[2,4,3],false),(6124988953138320640,4,[1,2,4],false),(280375465148160,4,[1,0,2],false),(23925738098196565,5,[1,2,4],false),(6148820867675914240,4,[1,2,3],true),(361700864190383365,4,[1,4,3],false),(12297829382473034410,5,[2,3,1,4],true),(12297641735351828480,4,[1,2,3],true),(18374966859414961920,7,[0,1,2,4],false),(71777214294589695,6,[0,1,2,4],false),(6148914691236517205,7,[1,2,3,4],false),(281470681808895,5,[1,0,2,3],false),(14757395258967641292,5,[4,2,3,0],true),(3689348814741910323,5,[0,4,2,3],false),(17361641481138401520,4,[3,4,1,0],true),(1085102592571150095,5,[0,1,4,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_19
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[(1,0,2)]),(3,[(0,1,2)]),(4,[]),(5,[]),(6,[]),(7,[(3,0,2),(3,3,1)]),(6,[(1,0,1)]),(7,[(0,0,2),(1,0,2)]),(8,[]),(9,[(0,1,2)]),(7,[(1,1,2)]),(7,[]),(10,[]),(7,[(2,0,1)]),(11,[]),(9,[]),(12,[]),(13,[]),(14,[]),(2,[]),(7,[(3,1,2)]),(3,[(0,0,2)]),(15,[]),(3,[]),(7,[(0,1,2)]),(12,[(2,1,2),(1,0,3)]),(7,[(2,1,2)]),(7,[(3,0,2)]),(7,[(0,0,2)]),(7,[(2,0,2)]),(14,[(3,0,3),(1,4,1)]),(14,[(1,0,1),(3,4,3)]),(7,[(1,0,2)]),(12,[(1,0,3),(1,4,1)]),(7,[(3,0,2),(1,3,1)]),(12,[(1,0,3),(1,4,2)]),(12,[(1,0,3),(2,4,1)]),(12,[(1,0,3),(2,4,2)]),(2,[(2,0,2)]),(16,[]),(0,[]),(9,[(0,0,2)]),(17,[]),(18,[]),(12,[(1,1,2),(1,2,3)]),(6,[(1,0,2)]),(19,[]),(13,[(2,1,2),(3,4,3)]),(7,[(2,1,2),(1,3,0)]),(13,[(3,2,3),(3,4,1)]),(14,[(1,0,1)]),(2,[(1,0,1)]),(7,[(2,0,2),(1,3,1)]),(7,[(0,0,1)]),(4,[(0,1,2)]),(13,[(0,1,2)]),(14,[(1,0,1),(0,4,3)]),(12,[(1,0,3)]),(12,[(1,1,2),(1,0,3)]),(12,[(2,0,3),(2,1,2)]),(14,[(3,0,3)]),(14,[(3,1,3)]),(12,[(1,0,3),(1,2,3)]),(12,[(2,0,3),(1,1,2)]),(14,[(1,0,1),(3,0,3)]),(7,[(1,0,1)]),(14,[(1,0,1),(2,4,2)]),(0,[(2,0,1)]),(12,[(1,1,2)]),(12,[(1,2,3)]),(12,[(1,1,3),(2,4,2)]),(12,[(1,1,2),(2,4,3)]),(13,[(3,2,3)]),(12,[(1,2,3),(1,4,1)]),(7,[(3,0,1)]),(12,[(1,2,3),(2,4,1)]),(12,[(1,0,1),(1,0,3)]),(12,[(1,0,1),(2,4,2)]),(12,[(1,0,1),(1,4,3)]),(12,[(1,0,1),(2,4,3)]),(13,[(0,2,3)]),(12,[(1,0,2),(1,0,3)]),(12,[(1,0,2),(2,4,1)]),(12,[(1,0,2),(2,4,3)]),(14,[(3,2,3)]),(12,[(2,0,3)]),(12,[(1,1,2),(2,4,0)]),(14,[(3,1,3),(1,0,1)]),(12,[(1,1,3),(2,4,0)]),(12,[(1,1,3)]),(12,[(1,2,3),(2,4,0)]),(12,[(1,0,1)]),(12,[(1,0,2)]),(12,[(2,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,14,16,18,19,20,21,24,25],[0,8,13,15,22,23,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,16384,65536,262144,524288,1048576,2097152,16777216,33554432]
def s13_QM : List Nat := [1,256,8192,32768,4194304,8388608,67108864,134217728,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 96 96 2047 19 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,262272]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,536870911]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,14,4,44,24,13,10,41,48,19,17,25,42,20,6,18],[21,16,45,0,5,2,30,31,29,22,3,59,12,67,70,34],[47,39,63,71,8,23,52,15,9,37,62,112,119,28,96,97],[111,115,126,131,32,252,404,91,98,99,121,36,73,101,106,107],[114,118,120,125,100,103,105,113,134,192,109,110,122,123,136,139],[203,65,76,397,102,127,128,135,138,141,159,174,175,177,184,38],[202,60,225,231,250,320,370,386,77,87,104,116,117,133,145,154],[161,162,164,167,168,169,171,176,180,182,183,185,186,189,191,195],[196,211,212,213,230,237,336,396,398,108,124,129,132,137,142,144],[150,151,153,155,172,179,190,198,200,208,210,214,56,226,228,239],[240,242,244,247,251,256,301,302,326,357,384,385,390,403,408,416],[426,26,143,146,148,149,152,156,160,163,166,170,173,178,187,194],[197,199,201,204,205,40,207,215,54,227,229,232,243,246,248,257],[258,262,266,274,289,292,296,297,298,299,300,306,311,315,319,335],[342,355,415,417,432,11,130,140,147,157,165,181,193,206,209,55],[218,219,224,234,238,245,249,253,254,255,265,267,282,283,286,287],[291,295,305,307,310,312,316,317,321,327,328]]
def s13_d_2 : List (List Nat) := [[w124,w35,w6],[w35,w103,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w41,w0,w36,w5],[w37,w0,w36,w5],[w37,w0,w85,w1],[w35,w6,w14,w7],[w213,w6,w0,w5],[w125,w6,w0,w7],[w124,w6,w0,w20],[w6,w156,w0,w7],[w35,w30,w6,w7],[w6,w12,w104,w1],[w6,w0,w104,w7],[w37,w0,w7,w105],[w37,w0,w214,w5],[w37,w215,w0,w5],[w0,w216,w1,w5],[w217,w0,w1,w5],[w37,w0,w66,w1],[w25,w35,w6,w1],[w35,w6,w7,w26],[w25,w35,w6,w7],[w103,w0,w7,w20],[w157,w6,w0,w7],[w9,w6,w86,w7],[w62,w25,w9,w6],[w9,w2,w7,w126],[w9,w127,w7,w26],[w218,w2,w0,w7],[w87,w219,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 10 [21826737068018493,139]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 28 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w2,w0,w1,w220,w5],[w88,w2,w0,w1,w89],[w6,w0,w8,w21,w5],[w41,w0,w14,w1,w5],[w6,w0,w36,w8,w5],[w19,w6,w221,w0,w1],[w0,w90,w8,w1,w5],[w31,w2,w13,w65,w5],[w31,w2,w0,w1,w89],[w2,w0,w42,w1,w75],[w19,w222,w0,w1,w5],[w10,w9,w6,w0,w7],[w6,w0,w7,w91,w5],[w33,w0,w1,w91,w3],[w33,w0,w7,w91,w3],[w2,w12,w158,w1,w3],[w9,w2,w14,w7,w3],[w68,w2,w0,w7,w3],[w2,w92,w0,w7,w3],[w9,w30,w2,w7,w3],[w2,w12,w52,w1,w3],[w2,w0,w52,w7,w3],[w76,w2,w52,w1,w3],[w30,w2,w0,w36,w5],[w77,w2,w14,w1,w5],[w19,w2,w0,w85,w1],[w37,w0,w14,w1,w5],[w6,w12,w14,w1,w20],[w35,w6,w14,w1,w5],[w6,w0,w36,w5,w20],[w6,w0,w85,w1,w20],[w125,w6,w0,w1,w5],[w6,w0,w14,w7,w20],[w9,w6,w2,w14,w7],[w223,w6,w2,w0,w5],[w68,w6,w2,w0,w7],[w124,w6,w2,w0,w5],[w76,w6,w0,w1,w20],[w19,w2,w92,w0,w1],[w6,w2,w92,w0,w7],[w30,w19,w2,w0,w7],[w6,w156,w0,w1,w5],[w30,w37,w0,w1,w5],[w30,w6,w12,w1,w20],[w35,w30,w6,w1,w5],[w30,w6,w0,w7,w20],[w9,w30,w6,w2,w7],[w6,w2,w12,w52,w1],[w6,w2,w0,w52,w7],[w77,w6,w0,w1,w20],[w35,w19,w6,w0,w1],[w19,w2,w0,w7,w105],[w76,w6,w2,w52,w1],[w19,w6,w2,w0,w224],[w19,w225,w6,w2,w0],[w68,w77,w2,w1,w5],[w6,w0,w104,w1,w5],[w37,w6,w12,w0,w1],[w37,w6,w0,w7],[w226,w37,w0,w1,w5],[w37,w0,w104,w1,w5],[w125,w37,w0,w1,w5],[w37,w227,w0,w1,w5],[w228,w37,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 28) (nx := s13_x_3) (decHints s13_P 80 [13308289995325148075,1005350249504112687,18285985375683628400,15919551923152018832,10516947123370395935,17362203439461348864,15891834038899388320,15784889073803919583,4681696055781289997,1085258508998253724]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w37,w229,w0,w1,w5],[w37,w13,w0,w1,w5],[w15,w37,w0,w1,w5],[w0,w90,w1,w5,w20],[w159,w6,w0,w1,w5],[w6,w0,w66,w1,w20],[w160,w6,w12,w0,w1],[w35,w6,w12,w0,w1],[w35,w6,w0,w7,w1],[w35,w6,w0,w7],[w25,w6,w0,w1,w20],[w6,w0,w7,w105,w20],[w6,w0,w7,w26,w20],[w25,w6,w0,w7,w20],[w9,w93,w6,w0,w7],[w62,w9,w6,w0,w7],[w9,w6,w2,w7,w26],[w25,w9,w6,w2,w7],[w103,w2,w0,w1,w5],[w6,w0,w86,w7,w5],[w62,w25,w6,w0,w5],[w103,w2,w0,w7,w5],[w33,w106,w0,w1,w5],[w16,w0,w161,w1,w5],[w16,w33,w0,w66,w1],[w16,w9,w2,w7,w26],[w16,w25,w9,w2,w7],[w2,w0,w1,w126,w5],[w2,w0,w7,w126,w5],[w25,w35,w2,w1,w3],[w2,w0,w7,w230,w3],[w35,w2,w7,w26,w3],[w25,w35,w2,w7,w3],[w2,w0,w231,w7,w3],[w2,w66,w53,w1,w3],[w62,w0,w53,w7,w3],[w33,w0,w86,w7,w3],[w232,w2,w0,w7,w3],[w9,w2,w89,w26,w3],[w157,w2,w0,w7,w3],[w9,w2,w86,w7,w3],[w9,w2,w162,w7,w3],[w62,w25,w9,w2,w3],[w25,w9,w2,w26,w3],[w9,w2,w7,w163,w26],[w87,w9,w2,w7,w26],[w9,w233,w2,w7,w3],[w127,w0,w1,w26,w5],[w127,w0,w7,w26,w5],[w87,w234,w2,w0,w7],[w24,w41,w0,w17,w3],[w4,w128,w0,w17,w3],[w31,w94,w4,w0,w17],[w78,w41,w0,w17,w3],[w41,w4,w0,w36,w3],[w45,w0,w95,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 28) (nx := s13_x_3) (decHints s13_P 93 [14005453615884783647,1126177050529497309,15352756831100907522,10055202034649369350,10018451232986775452,8316022805168237,4278939371410879005,17325612543158382655,5834620091764486058,13965768413956508525,17921790677892136913,4191923702545]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := (s13_d_4_0 ++ s13_d_4_1)
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append s13_l_4_0 s13_l_4_1)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 120 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w74,w2,w0,w7,w3],[w88,w2,w0,w1,w65,w5],[w88,w129,w2,w0,w1,w5],[w6,w0,w81,w1,w5],[w164,w0,w1,w5],[w4,w2,w0,w82,w1,w107],[w235,w4,w2,w0,w1,w3],[w4,w2,w236,w0,w1,w3],[w237,w4,w2,w0,w1,w3],[w4,w2,w238,w0,w1,w3],[w96,w4,w2,w14,w1,w3],[w239,w4,w2,w0,w1,w3],[w4,w2,w0,w240,w1,w3],[w4,w2,w12,w14,w1,w3],[w4,w2,w0,w14,w7,w3],[w9,w2,w0,w7,w3],[w108,w2,w0,w7,w1,w3],[w108,w2,w0,w7,w3],[w54,w0,w1,w3,w5],[w9,w27,w2,w0,w7,w3],[w2,w0,w1,w165,w3,w5],[w2,w0,w7,w165,w3,w5],[w19,w0,w8,w1,w3],[w6,w0,w8,w1,w5,w11],[w22,w6,w0,w8,w1,w5],[w6,w0,w14,w8,w1,w5],[w30,w6,w0,w8,w1,w5],[w41,w6,w0,w1,w5],[w19,w6,w0,w8,w1],[w6,w13,w0,w8,w1,w5],[w15,w6,w0,w8,w1,w5],[w2,w0,w8,w1,w5,w75],[w31,w2,w13,w0,w1,w5],[w31,w15,w2,w0,w1,w5],[w2,w0,w17,w3,w5,w11],[w2,w0,w8,w21,w3,w5],[w22,w2,w0,w17,w3,w5],[w31,w2,w0,w1,w65,w5],[w31,w129,w2,w0,w1,w5],[w6,w0,w1,w109],[w2,w13,w0,w1,w3,w109],[w15,w2,w0,w1,w3,w109],[w2,w12,w0,w42,w1,w3],[w9,w2,w0,w42,w1,w3],[w2,w0,w42,w7,w1,w3],[w2,w0,w42,w7,w3],[w63,w2,w0,w42,w3],[w2,w0,w42,w53,w1,w3],[w2,w13,w0,w42,w1,w3],[w15,w2,w0,w42,w1,w3],[w2,w0,w241,w42,w1,w3],[w242,w2,w0,w42,w1,w3],[w10,w19,w0,w1,w5],[w10,w6,w12,w0,w1,w5],[w10,w9,w6,w0,w1,w5],[w10,w6,w0,w7,w5],[w10,w33,w12,w0,w1,w3],[w10,w33,w0,w7,w1,w3],[w10,w33,w0,w7,w3],[w10,w2,w0,w1,w5,w75],[w10,w9,w2,w0,w7,w3],[w2,w0,w1,w91,w3,w5],[w2,w0,w7,w91,w3,w5],[w29,w2,w0,w21,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 120) (nx := s13_x_4) (decHints s13_P 276 [2335961273244324181,13308735231391498813,12760914491481406984,1225079794441071508,2769360492061629243,774625018732732827,11175184552513511982,13678006438061023328,155577661805895864,2585110931865338402,10027580130748145904,794334907122133643,13113318811121990159,1081064569019851704,10232715673091387146,11177981556466346162,6168589114829443328,1089876959037852555,2306444506685374651,17295621434552672290,4679242111766268900,17294011697734877323,17726180300425702401,6849846669274518192,13158137881021444491,2739]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w2,w12,w69,w1,w3,w5],[w9,w2,w69,w1,w3,w5],[w166,w2,w0,w69,w1,w5],[w2,w0,w243,w1,w3,w5],[w244,w2,w0,w1,w3,w5],[w2,w245,w0,w1,w3,w5],[w9,w110,w2,w1,w3,w5],[w2,w0,w158,w1,w3,w5],[w167,w2,w12,w0,w1,w3],[w2,w0,w246,w1,w3,w5],[w2,w247,w0,w1,w3,w5],[w22,w2,w0,w14,w1,w5],[w2,w12,w14,w1,w3,w5],[w9,w2,w14,w1,w3,w5],[w2,w0,w36,w14,w3,w5],[w2,w0,w85,w1,w3,w5],[w68,w2,w0,w1,w3,w5],[w2,w0,w14,w7,w3,w5],[w2,w92,w0,w1,w3,w5],[w9,w30,w2,w1,w3,w5],[w30,w2,w0,w7,w3,w5],[w2,w0,w52,w1,w3,w5],[w19,w2,w12,w0,w1,w3],[w9,w19,w2,w0,w1,w3],[w19,w2,w0,w7,w3],[w76,w19,w2,w0,w1,w3],[w19,w2,w0,w52,w1,w3],[w68,w19,w2,w0,w1,w3],[w19,w77,w2,w0,w1,w3],[w6,w0,w38,w1,w5],[w6,w2,w0,w21,w5],[w9,w6,w2,w0,w7,w3],[w30,w2,w0,w14,w1,w5],[w19,w2,w0,w14,w1,w5],[w6,w0,w14,w1,w5,w20],[w6,w2,w12,w14,w1,w5],[w9,w6,w2,w14,w1,w5],[w6,w2,w0,w36,w14,w5],[w6,w2,w0,w36,w5],[w6,w2,w0,w85,w1,w5],[w68,w6,w2,w0,w1,w5],[w6,w2,w0,w14,w7,w5],[w76,w6,w2,w0,w1,w5],[w6,w2,w92,w0,w1,w5],[w30,w19,w2,w0,w1,w5],[w30,w6,w0,w1,w5,w20],[w30,w6,w2,w12,w1,w5],[w9,w30,w6,w2,w1,w5],[w30,w6,w2,w0,w7,w5],[w6,w2,w0,w52,w1,w5],[w77,w6,w2,w0,w1,w5],[w19,w6,w0,w1,w20],[w19,w6,w2,w12,w0,w1],[w9,w19,w6,w2,w0,w1],[w19,w6,w2,w0,w7],[w76,w19,w6,w2,w0,w1],[w19,w6,w2,w0,w52,w1],[w68,w19,w6,w2,w0,w1],[w19,w77,w6,w2,w0,w1],[w76,w19,w2,w0,w1,w5],[w19,w2,w0,w52,w1,w5],[w68,w19,w2,w0,w1,w5],[w19,w77,w2,w0,w1,w5],[w37,w6,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 120) (nx := s13_x_4) (decHints s13_P 394 [4984690128009384293,14201486723626258987,4815547480065531217,5968318112613018401,953567901828428955,463115348828293813,17587669320432701681,17730953354032455683,12393999674682117907,2451003161591156144,3293171474299314420,13308741828610339332,4304222139283670632,1089426613990184507,4784512122503610613,4313076391843339556,14416010252976780029,2234430964362119129,17920337146745725954,13482998603475291024,18139295029139290939,1142700149156055936,13320437900026558418,1584053619004934323,13975246952362805456,10118939238527488,1017755190663705183,2235477971630682628,17437997122745741820,1102172110912353399,11284951881817797623,15528200411221590562,17921195248763273743,17518785973444119877,4548914397232249818,4260634985452509170,17439449839610100351,18437090026644429520,12948418886526505485,2386677085985305101,13868254689706650911,278281]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w37,w0,w1,w5],[w6,w13,w0,w1,w5,w20],[w15,w6,w0,w1,w5,w20],[w6,w12,w0,w1,w20],[w35,w6,w0,w1,w5],[w6,w0,w7,w1,w20],[w6,w0,w7,w20],[w6,w0,w64,w1,w5],[w6,w64,w1,w5],[w2,w0,w90,w1,w5],[w130,w6,w2,w0,w1,w5],[w6,w2,w0,w66,w1,w5],[w131,w6,w12,w0,w1,w5],[w9,w6,w2,w12,w0,w1],[w9,w93,w6,w0,w1,w5],[w9,w6,w2,w0,w7,w1],[w9,w6,w2,w0,w7],[w6,w2,w0,w1,w26,w5],[w25,w6,w2,w0,w1,w5],[w6,w2,w0,w7,w105,w5],[w62,w6,w0,w7,w5],[w6,w2,w0,w7,w26,w5],[w25,w6,w2,w0,w7,w5],[w2,w13,w38,w1,w3,w5],[w15,w2,w38,w1,w3,w5],[w2,w106,w0,w1,w3,w5],[w2,w83,w0,w38,w1,w5],[w16,w33,w13,w0,w1,w5],[w16,w15,w33,w0,w1,w5],[w2,w106,w0,w1,w5],[w16,w130,w2,w0,w1,w5],[w16,w2,w0,w66,w1,w5],[w16,w9,w2,w12,w0,w1],[w16,w9,w2,w0,w7,w1],[w16,w9,w2,w0,w7],[w16,w2,w0,w1,w26,w5],[w16,w25,w2,w0,w1,w5],[w16,w2,w0,w7,w26,w5],[w16,w25,w2,w0,w7,w5],[w159,w2,w0,w1,w3,w5],[w2,w0,w66,w1,w3,w20],[w160,w2,w12,w0,w1,w3],[w35,w2,w12,w0,w1,w3],[w35,w2,w0,w7,w1,w3],[w35,w2,w0,w7,w3],[w25,w2,w0,w1,w3,w20],[w2,w0,w7,w26,w3,w20],[w25,w2,w0,w7,w3,w20],[w248,w2,w0,w7,w3],[w2,w13,w64,w1,w3,w5],[w15,w2,w64,w1,w3,w5],[w2,w249,w64,w1,w3,w5],[w250,w2,w64,w1,w3,w5],[w2,w251,w0,w1,w3,w5],[w2,w13,w53,w1,w3,w5],[w15,w2,w53,w1,w3,w5],[w2,w12,w0,w53,w1,w3],[w2,w12,w53,w1,w3],[w2,w0,w53,w7,w1,w3],[w2,w0,w53,w7,w3],[w2,w0,w161,w1,w3,w5],[w33,w2,w0,w66,w1,w3],[w131,w33,w12,w0,w1,w3],[w25,w33,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 120) (nx := s13_x_4) (decHints s13_P 453 [2299384472271321183,14213116336023390671,6049152301319584201,7205670402528313564,8499452627413597660,9507909119052201984,4549233760686726912,37137688799737080,13857184630029980656,10660262883190638845,2277891197817096960,13854181709034289614,738359500528915965,6773951166285750411,10057091984852191202,13312217443080022962,13528175236314018019,12752771426866486083,4268005274230730251,4251401286115508720,4679240244503971387,184438882663739136,12626695822988282802,6874247008835995837,12721467780449044666,861226271281042427,12698757042170886320,10025627504854645512,6048973153219848374,4841094992355077695,6189063785261085899,3672064272674556875,459479740394261680,17443831478809758494,12745015079402668600,12705692509208087388,12631598534413849848,17994334892182729055,7389199660591763347,7930615674391453696,10804324780716559126,17405029589141638988,1779413338282889141,12828046179140896353,10019216909875088232,17294086516408129717,1081129855229103944,17298608309661661856,7691796384268279876,17677912608706871126,5316658]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w62,w33,w0,w7,w3],[w33,w2,w0,w7,w26,w3],[w25,w33,w2,w0,w7,w3],[w0,w34,w1,w3,w5,w11],[w70,w0,w1,w3,w5,w48],[w70,w9,w0,w1,w3,w5],[w111,w2,w0,w1,w5,w48],[w9,w111,w2,w0,w1,w5],[w132,w2,w0,w7,w3],[w55,w2,w0,w1,w5],[w2,w28,w0,w21,w5],[w9,w2,w28,w0,w7,w3],[w2,w133,w0,w7,w3],[w18,w9,w2,w0,w7,w3],[w9,w2,w12,w0,w7,w3],[w134,w2,w0,w1,w3],[w134,w2,w12,w1,w3],[w2,w0,w1,w252,w3,w5],[w2,w12,w1,w79,w3,w5],[w2,w12,w1,w26,w3,w5],[w2,w12,w7,w26,w3,w5],[w25,w2,w12,w7,w3,w5],[w2,w0,w7,w26,w3,w48],[w25,w2,w0,w7,w3,w48],[w253,w2,w0,w7,w3],[w9,w2,w0,w168,w3],[w9,w134,w2,w0,w1,w3],[w169,w9,w2,w0,w7,w3],[w9,w93,w2,w0,w7,w3],[w9,w2,w1,w26,w3,w5],[w2,w0,w1,w254,w3,w5],[w9,w2,w1,w79,w3,w5],[w112,w9,w2,w1,w3,w5],[w170,w9,w2,w0,w1,w3],[w25,w9,w2,w1,w3,w5],[w9,w2,w7,w26,w3,w5],[w25,w9,w2,w7,w3,w5],[w9,w2,w0,w7,w89,w3],[w62,w9,w2,w0,w7,w3],[w9,w2,w0,w7,w26,w3],[w9,w2,w7,w26,w3],[w25,w9,w2,w0,w7,w3],[w25,w9,w2,w7,w3],[w2,w0,w255,w1,w3,w5],[w87,w2,w0,w1,w26,w5],[w2,w0,w86,w7,w3,w5],[w2,w162,w0,w7,w3,w5],[w62,w25,w2,w0,w3,w5],[w25,w2,w0,w26,w3,w5],[w2,w0,w7,w163,w26,w5],[w87,w2,w0,w7,w26,w5],[w25,w2,w0,w7,w89,w3],[w24,w41,w0,w8,w1,w3],[w24,w6,w0,w17,w8,w3],[w24,w31,w2,w0,w17,w3],[w24,w31,w60,w2,w0,w3],[w171,w0,w1,w152,w3],[w24,w2,w0,w36,w14,w3],[w256,w0,w1,w3],[w4,w128,w0,w8,w1,w3],[w94,w4,w0,w17,w8,w3],[w31,w94,w4,w0,w8,w1],[w54,w4,w0,w17,w3],[w31,w54,w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 120) (nx := s13_x_4) (decHints s13_P 315 [310579052389134412,17745024460325448704,2065663102257201240,1059389472093481141,2478778275459215632,7398283869338102442,5766407863328290431,6225447370882659253,765911048376721681,13741919161097149024,7983402960353841514,7354830344193522587,383105062899724768,3121046219114158688,6464332235437685483,2044524189760970421,10018134045239971819,2300102591162290928,14118786063327520453,7606413260417314895,13051150433882808092,10310131732027717230,11958795663075725594,13923834187759351119,6138357882366753014,12360400205513883333,11021105691367161542,17298149210472594422,795767873206411509,8525157853880246939,16069324744351348303,15136]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w54,w4,w0,w1,w3,w257],[w258,w54,w4,w0,w1,w3],[w4,w27,w8,w21,w3],[w31,w4,w27,w0,w17,w3],[w135,w4,w2,w0,w21,w3],[w30,w49,w0,w8,w1,w3],[w78,w41,w0,w8,w1,w3],[w78,w6,w0,w17,w8,w3],[w41,w4,w0,w14,w1,w3],[w4,w6,w0,w36,w8,w3],[w41,w4,w6,w0,w17,w3],[w41,w4,w0,w17,w1,w3],[w41,w4,w0,w17,w3],[w4,w0,w90,w8,w1,w3],[w172,w4,w0,w8,w1,w3],[w4,w6,w0,w8,w21,w3],[w4,w173,w0,w8,w1,w3],[w31,w4,w6,w0,w17,w3],[w4,w0,w95,w8,w1,w3],[w23,w4,w0,w8,w21,w3],[w136,w4,w2,w0,w17,w3],[w4,w43,w0,w17,w8,w3],[w4,w43,w0,w17,w3],[w4,w137,w0,w17,w3],[w4,w2,w0,w71,w1,w97],[w4,w2,w0,w17,w71,w97],[w31,w4,w2,w0,w17,w97],[w31,w174,w4,w2,w0,w17],[w4,w0,w259,w8,w1,w3],[w260,w4,w0,w8,w1,w3],[w54,w45,w0,w1,w3],[w138,w2,w13,w0,w1,w3],[w138,w15,w2,w0,w1,w3],[w23,w45,w13,w0,w1,w3],[w15,w23,w45,w0,w1,w3],[w4,w0,w34,w1,w3,w98],[w4,w2,w0,w82,w21],[w10,w4,w0,w95,w1,w3],[w10,w4,w34,w1,w3,w11],[w2,w49,w0,w36,w14,w3],[w2,w49,w0,w36,w3],[w78,w2,w0,w36,w14,w3],[w30,w4,w2,w0,w36,w3],[w139,w4,w2,w0,w36,w3],[w175,w139,w4,w2,w0,w3],[w4,w0,w34,w14,w1,w3],[w4,w39,w0,w14,w1,w3],[w4,w0,w36,w34,w14,w3],[w140,w4,w0,w36,w14,w3],[w141,w2,w13,w0,w1,w3],[w129,w141,w2,w0,w1,w3],[w4,w0,w38,w34,w1,w3],[w113,w176,w2,w0,w1,w3],[w113,w177,w2,w0,w1,w3],[w40,w2,w0,w261,w1,w3],[w262,w40,w2,w0,w1,w3],[w263,w40,w2,w0,w1,w3],[w264,w40,w2,w0,w1,w3],[w4,w0,w95,w1,w3,w265],[w4,w0,w178,w34,w1,w11],[w142,w4,w0,w34,w1,w11],[w4,w0,w266,w34,w1,w3],[w4,w267,w0,w34,w1,w3],[w142,w18,w4,w0,w34,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 120) (nx := s13_x_4) (decHints s13_P 119 [6620869759745044475,13208783168927915099,8065248676247779255,598699132753514736,17363047821646430643,9256897640450341009,6628167314614367835,18121107607538830875,5768142590894082825,10374907117222213643,1953248440986835836,6567108013480287131,10465023125080775451,219277277559]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w55,w44,w4,w2,w0,w1],[w44,w4,w2,w28,w0,w21],[w55,w4,w2,w0,w21],[w55,w4,w2,w268,w0,w1],[w269,w55,w4,w2,w0,w1],[w4,w80,w0,w1,w99,w3],[w4,w80,w0,w21,w99,w3],[w44,w4,w0,w21,w99,w3],[w140,w44,w4,w0,w21,w3],[w4,w128,w39,w0,w1,w3],[w270,w4,w39,w0,w1,w3],[w43,w0,w1,w271],[w55,w56,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 120) (nx := s13_x_4) (decHints s13_P 8 [68607448852153]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := ((s13_d_5_0 ++ (s13_d_5_1 ++ s13_d_5_2)) ++ (s13_d_5_3 ++ (s13_d_5_4 ++ s13_d_5_5)))
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append s13_l_5_0 (LevelN_append s13_l_5_1 s13_l_5_2)) (LevelN_append s13_l_5_3 (LevelN_append s13_l_5_4 s13_l_5_5)))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 333 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w114,w2,w32,w0,w1,w3],[w45,w2,w0,w1,w3],[w74,w57,w2,w0,w1,w3],[w96,w2,w32,w0,w1,w3],[w74,w50,w2,w0,w1,w3],[w6,w32,w0,w1,w5],[w2,w179,w0,w1,w3,w5],[w74,w2,w0,w1,w3,w5],[w2,w180,w0,w1,w5],[w88,w2,w0,w1,w5],[w2,w49,w0,w1,w3],[w2,w32,w12,w0,w1,w3],[w2,w32,w0,w7,w3],[w74,w23,w4,w0,w1,w3],[w35,w4,w2,w0,w1,w3],[w4,w2,w0,w272,w1,w3],[w40,w2,w0,w1,w3],[w4,w2,w0,w273,w1,w3],[w2,w0,w81,w1,w3,w5],[w4,w6,w0,w81,w1,w3],[w23,w4,w0,w81,w1,w3],[w114,w2,w0,w1,w3,w5],[w4,w2,w0,w274,w1,w3],[w2,w0,w1,w181,w5],[w4,w2,w0,w64,w1,w3],[w4,w2,w64,w1,w3],[w4,w2,w143,w1,w3],[w72,w6,w0,w1,w5],[w2,w12,w51,w1,w3],[w182,w2,w0,w1,w5],[w2,w0,w115,w1,w3],[w2,w0,w51,w7,w3],[w4,w2,w0,w82,w51,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 737 [230549611038711339,3543736334342103313,16625719316747886766,1302209975199449378,1239336667890135263,7710256734235481370,1230139566565990672,11606099819534297899,153313840365398817,844928281812797154,11191746212076368510,3110616405616256082,2513363065699520786,1242180690180587041,6791957507500794898,16304405582081929537,12961744705641589525,9086544128862180572,3532480300696383787,1270315953368248323,16164925817467785494,1428170075930631761,13143388160004068325,8243683193987210838,7052965907911533175,2924160765021090603,7383219897986258562,7715423910463189474,15632599206428042930,16249295957495735931,16437641379077362363,3978776412891033877,5281398088185131287,17107802978597872776,5843058471048700162,3680072102851222427,3471767539501115170,3692395782711914931,13164498569055467264,6528901225507894886,12288917237139589732,1237103074349277547,13022514680727420468,12826816896356091028,13025501938125384546,16221510527340562616,3103738673859990196,2189279044479889937,3543736449206891705,16226998727877963950,3108080115882275114,8566670172220433074,9082556177085152800,1578538155922821608,11664358680541469278,193955135702601970,16221554507809677662,4473737020709281281,207480051305984299,6248294460147237349,1243751190880182590,10]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w4,w275,w0,w1,w3],[w4,w164,w0,w1,w3],[w56,w2,w0,w1,w3],[w4,w6,w144,w0,w1,w3],[w18,w4,w2,w144,w0,w1,w3],[w2,w0,w1,w107,w5],[w10,w4,w2,w0,w1,w3,w107],[w4,w183,w0,w1,w3],[w4,w184,w0,w1,w3],[w9,w57,w2,w0,w1,w3],[w57,w4,w2,w0,w82,w1,w3],[w4,w2,w276,w0,w1,w3],[w57,w4,w2,w0,w14,w1,w3],[w10,w4,w116,w0,w1,w3],[w277,w4,w2,w0,w1,w3],[w4,w2,w116,w28,w0,w1,w3],[w18,w4,w2,w116,w0,w1,w3],[w2,w0,w145,w1,w3,w5],[w4,w6,w2,w0,w145,w1,w3],[w96,w2,w0,w1,w3,w5],[w96,w4,w6,w2,w0,w1,w3],[w2,w0,w1,w117,w5],[w4,w27,w2,w0,w1,w3,w117],[w10,w4,w2,w0,w1,w3,w117],[w278,w4,w2,w0,w1,w3],[w9,w50,w2,w0,w1,w3],[w50,w4,w2,w0,w14,w1,w3],[w108,w4,w2,w0,w1,w3],[w4,w27,w2,w0,w7,w3],[w4,w2,w0,w42,w1,w3],[w10,w33,w4,w0,w1,w3],[w10,w4,w2,w0,w7,w3],[w4,w2,w0,w14,w1,w3,w5],[w4,w6,w2,w12,w0,w1,w3],[w9,w4,w6,w2,w0,w1,w3],[w4,w6,w2,w0,w7,w3],[w4,w2,w0,w53,w1,w3],[w4,w2,w28,w0,w7,w3],[w18,w4,w2,w0,w7,w3],[w4,w2,w12,w0,w7,w3],[w2,w12,w0,w1,w3,w5],[w9,w4,w2,w0,w7,w3],[w63,w9,w4,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 945 [16648222370343551975,1110386064899858089,13695981236061937193,11797775459311333675,2306448917733434427,2406949112679794466,144157933270692647,4473946493659357665,7643366204900250086,12529422222235152911,16226998453067619953,27354087970189610,1900917828872776465,2788329264008610205,9571433985348274,13022487296284496674,1236718769287534484,807120839638479393,4148707148023530167,8768585872295901559,8594301379596678423,2184245957250927119,1521676168324666667,1094156678249599317,5360457101276946434,1558620409333654241,13048163368304586837,9040540557577990,5900030638409507074,3604307646807232878,1031106282016273307,3653186417992054578,11063456747686048631,12758698919742315368,6917927162833188020,10570400884954560438,8291464129337633611,2534166740402411281,1158865602475991074,626083842370128885,17956097523895956671,1652825145137009421,12754523047673736736,1378666643575669026,12940166337907466771,8243683060574466738,2306408396350404727,10376318784540578053,14699753265629351116,8055846824978418880,6322789178307324673,12690997590633608347,9485440577505245713,4015579613269298959,7282343732216205879,6917634993081221141,908230942839255136,6917734642472716699,3133145277846141792,3546437166002344625,11787244833461041009,7716184684708129594,10835685924497942198,1636279041327209228,14512312069358179857,7401221126518184368,1513555951481142118,16168310884858684689,7491268942238617875,5841189470520895103,16259712378436082331,16165158581666714017,73840355959410961,1591483802358714721,1534413240568558048,1233429265896621766,1794429251118422]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w9,w56,w2,w0,w1,w3],[w9,w4,w93,w2,w0,w1,w3],[w9,w2,w0,w1,w3,w5],[w2,w0,w7,w3,w5],[w108,w2,w0,w1,w3,w5],[w27,w0,w8,w1,w3,w5],[w9,w27,w2,w0,w1,w3,w5],[w27,w2,w0,w7,w1,w3,w5],[w27,w2,w0,w7,w3,w5],[w63,w27,w2,w0,w3,w5],[w6,w0,w8,w1,w3,w5],[w6,w0,w8,w1,w5],[w2,w13,w0,w8,w1,w3,w5],[w15,w2,w0,w8,w1,w3,w5],[w2,w0,w8,w1,w3,w5,w11],[w22,w2,w0,w8,w1,w3,w5],[w2,w0,w17,w3,w5],[w2,w0,w71,w1,w5],[w31,w2,w0,w1,w5],[w73,w2,w0,w8,w1,w3,w5],[w2,w0,w1,w3,w109],[w2,w0,w42,w1,w3,w5],[w2,w0,w42,w1,w3],[w10,w29,w0,w1,w3,w5],[w10,w6,w0,w1,w5],[w10,w33,w0,w1,w3,w5],[w10,w2,w13,w0,w1,w3,w5],[w10,w15,w2,w0,w1,w3,w5],[w10,w2,w12,w0,w1,w3,w5],[w10,w9,w2,w0,w1,w3,w5],[w10,w2,w0,w7,w1,w3,w5],[w10,w2,w0,w7,w3,w5],[w63,w10,w2,w0,w3,w5],[w2,w0,w1,w118,w5],[w2,w119,w0,w1,w5],[w29,w2,w0,w1,w3,w5,w11],[w73,w29,w2,w0,w1,w3,w5],[w2,w0,w69,w1,w3,w5],[w110,w2,w0,w1,w3,w5],[w167,w2,w0,w1,w3,w5],[w67,w2,w12,w0,w1,w3,w5],[w9,w67,w2,w0,w1,w3,w5],[w2,w0,w185,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 895 [5671073957320712218,7350051745060463782,11191746340738630512,7358320645780489627,2162186411202777370,2189282694410404325,2383060960258937569,4806102049818476816,17297492868302831650,12300754492858695872,6776241421119652026,4275358877669654562,4562147163593577787,13911900979042409153,10046754559626055434,10018461574126128112,1169640931822448670,13447934236083027969,2477243725089843968,28831396974763275,18240176628225847472,626716268282515954,9046477662438166351,17922091946930634720,801424384730270625,4268101668642817291,13524040303628038239,12731784967426688579,5899825716789710752,1584053187031588926,4746887811185107195,16149410315004559902,6801668952572313153,4589726435479913136,13043844737707004146,144680347324077507,2251254465057388066,16581710558201952435,153705205803929105,13060984333496549634,913986919240849849,9609040282783263,2450556469592989698,10055207490255049200,12649357394395050815,207361481194385597,12817397517826131215,2235159838568874160,47272302957551148,831911390007047519,628815858466447360,4895542471690478080,5040406747667177984,13051520472926890784,17366033133567369043,4821049157812945,16930658230846112241,17303052906197661010,3035439674667277,267510859816308213,13970356130508706064,9152509878351145994,13310873281344833724,7366481652808059656,626949264069689403,16200307617087327006,7686424905650405447,761824628957290,5107094200984396843,812475337261424766,2460197209097630202,816892258407501856,6152746008200445707,1290268538865861643,4490651938801538879,13065473561393252964,11678156380278618784,13065312321498511423,17595372301612044978,18039800893034877075,17334161706602928855,17003328570496517491,7369548154850640384,22822260996]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w186,w2,w0,w1,w3,w5],[w2,w0,w1,w187,w5],[w2,w188,w0,w1,w5],[w61,w2,w0,w1,w3,w5,w11],[w22,w61,w2,w0,w1,w3,w5],[w2,w0,w14,w1,w3,w5],[w30,w2,w0,w1,w3,w5],[w19,w2,w0,w1,w3,w5],[w19,w2,w0,w1,w3],[w6,w0,w1,w5,w46],[w16,w6,w0,w1,w5],[w6,w2,w0,w1,w5,w11],[w22,w6,w2,w0,w1,w5],[w6,w2,w12,w0,w1,w3,w5],[w9,w6,w2,w0,w1,w3,w5],[w6,w2,w0,w7,w3,w5],[w16,w2,w0,w1,w5],[w6,w2,w0,w14,w1,w5],[w30,w6,w2,w0,w1,w5],[w19,w6,w2,w0,w1,w5],[w19,w6,w2,w0,w1],[w19,w2,w0,w1,w5],[w6,w0,w1,w5,w20],[w100,w6,w0,w1,w5],[w6,w2,w13,w0,w1,w5],[w15,w6,w2,w0,w1,w5],[w6,w2,w12,w0,w1,w5],[w9,w6,w2,w0,w1,w5],[w6,w2,w0,w7,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 907 [4790186754252802,16509639126573645904,136830179977724929,16441328678358934814,5900874405249942561,10040305191339810958,2460197607000724405,4558843161908232224,13381690031013977931,3406045069698120115,2610718841361395985,11842948956380856482,12847127214945313508,15272749386304890019,18026549629363627067,12845490691319283467,7214837249625440946,16425866167604084772,229406179364650752,17343931721224750000,16410185615010778884,6985122890960798785,4270576709335646386,136146219856552990,17448110585506958190,16408441114874798628,13422493117662494817,433020712104780867,13111732675556016738,442584354543516518,10051990386255360,13190872039309964866,4587302853750832736,17583851893487043086,17406203807738380072,12710089874486542245,376908588447900403,2164754415925265328,17310541996324028518,4918036600604474164,14630755014350649058,1089381036351765307,3445847400814350158,4270578543758474542,14263944072022740795,13227025857489350203,4908395970508939507,17592276135736974907,2386670923310974176,13326924508459274018,17667372986524745311,5054197924695465787,2451000788933099967,9579164443806682882,4630738609317015611,10164057625728536354,4774974745214570719,12834761195039695454,16099228142501232642,13672595178648370384,684300862491571123,4313041214168498690,2994652474492640059,18234494376179516060,17304793263243230192,10732351622621880552,11494015427571230944,9079794168483585568,13014855347850234683,13483982905287785283,10048361706200502018,13312359827691486011,2610745571089821923,17297116412601676288,9068857924616175117,13524560076390690699,13782410343056621667,3233829860986090738,12817500656997233120,11885809365786276795,13771447241880499200,11888293225903948329,17429076773900185696,17313789703030308949,17516610525200470,17939209693998088843,13527519095051762432,16157508392808299323,3867569]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w6,w2,w0,w7,w5],[w63,w6,w2,w0,w5],[w2,w13,w0,w1,w3,w5,w46],[w15,w2,w0,w1,w3,w5,w46],[w2,w0,w38,w1,w3,w5],[w2,w83,w0,w1,w3,w5],[w16,w2,w13,w0,w1,w3,w5],[w16,w15,w2,w0,w1,w3,w5],[w6,w2,w0,w1,w5],[w16,w2,w0,w38,w1,w5],[w16,w2,w83,w0,w1,w5],[w16,w101,w0,w1,w5],[w16,w33,w0,w1,w5],[w16,w2,w13,w0,w1,w5],[w16,w15,w2,w0,w1,w5],[w16,w2,w12,w0,w1,w5],[w16,w9,w2,w0,w1,w5],[w16,w2,w0,w7,w1,w5],[w16,w2,w0,w7,w5],[w16,w63,w2,w0,w5],[w2,w0,w47,w1,w3,w5],[w84,w2,w0,w1,w3,w5],[w279,w2,w0,w1,w3],[w101,w2,w13,w0,w1,w3,w5],[w15,w101,w2,w0,w1,w3,w5],[w2,w13,w0,w1,w3,w5,w20],[w15,w2,w0,w1,w3,w5,w20],[w2,w12,w0,w1,w3,w20],[w2,w280,w0,w1,w3,w5],[w35,w2,w0,w1,w3,w5],[w2,w0,w7,w1,w3,w20],[w2,w0,w7,w3,w20],[w2,w0,w281,w3,w5],[w2,w0,w64,w1,w3,w5],[w2,w64,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 863 [17563580305828458592,7346180262607928089,12817408310365319904,391582320380849147,12695149468390240315,12889367012835352579,5815560293015330312,4768383677011184443,8008075659131101248,13086223922604227064,7353083042564431936,11842948954700645410,11991585687576289280,5961628059850290858,12999151806322550895,7370901237013371068,7935379960714511284,2662234173262733856,2747912185900626466,14656555467017430046,17447620469003598651,16305890145323905682,6919441332768023139,503879988867926923,2749376132406175920,8008005831472064038,12842924174910994617,1048154731132484792,14628477881358112203,66625678995327883,10073368446806776816,6164173601509157042,13763016727279116290,13597414782066677950,189256764949405800,752043118060858882,459479475924135726,18209095341377191968,17314634127994183846,6198411462231588953,16082387240577146917,11460738255331046401,434791131994370052,14690184901958108646,6481489978000212447,360822358642395312,17152153292886457182,19205424146547202,4612267668204534197,16454634974748991520,4916699617659195681,4806514276558717408,6791960074820395042,13153642680535044613,8282313827185479760,5507935282731991222,12344744818660651957,6917567283910197871,17466301588342574735,2405229648164577787,4784048327300931616,1233988609096966625,8787333498220951989,11485886592274792449,6997469978598248727,5480881815791993377,2368666964543209951,16579089850407261379,17761635508088938001,18303155878390587540,134877168257527837,16147112210478472812,2189282811224006225,144680703490937313,1287781073193755138,13050888452021205169,2315171133900741049,9570833754234912,1287901448392012769,82438213806923364]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := [[w2,w143,w0,w1,w3,w5],[w2,w143,w1,w3,w5],[w2,w0,w282,w3,w5],[w100,w2,w13,w0,w1,w3,w5],[w100,w15,w2,w0,w1,w3,w5],[w2,w0,w53,w1,w3,w5],[w283,w2,w0,w1,w3,w5],[w33,w2,w13,w0,w1,w3,w5],[w15,w33,w2,w0,w1,w3,w5],[w33,w2,w12,w0,w1,w3],[w33,w2,w0,w7,w1,w3],[w33,w2,w0,w7,w3],[w0,w34,w1,w3,w5],[w70,w0,w1,w3,w5],[w2,w0,w1,w5,w75],[w111,w2,w0,w1,w5],[w130,w2,w0,w1,w3,w5],[w2,w13,w0,w1,w3,w5,w11],[w2,w13,w0,w1,w3,w5,w48],[w9,w2,w13,w0,w1,w3,w5],[w2,w0,w66,w1,w3,w5],[w15,w2,w0,w1,w3,w5,w11],[w15,w2,w0,w1,w3,w5,w48],[w15,w9,w2,w0,w1,w3,w5],[w132,w2,w0,w1,w3,w5],[w132,w2,w0,w1,w3],[w2,w28,w0,w1,w5,w11],[w9,w2,w28,w0,w1,w3,w5],[w2,w28,w0,w7,w3,w5],[w2,w0,w21,w3,w5],[w39,w0,w1,w3,w5],[w43,w0,w1,w3,w5],[w22,w18,w2,w0,w1,w5],[w22,w2,w0,w58,w1,w5],[w2,w133,w0,w1,w3,w5],[w2,w133,w0,w1,w3],[w18,w2,w12,w0,w1,w3,w5],[w18,w9,w2,w0,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 921 [13047210841043239426,12369341014931293609,2314885535176419946,13442013632516981280,1319011420911085226,3319190317925990914,16507633401485205072,4296735170327813617,17661627949292586181,2386917375002520457,16100683085525229057,11212643697153738769,17442459706918741573,1229518556957044764,1235295015936524330,5810172022013075456,6033241432109355487,12815849712075342773,1287977944979188573,15127610783539354295,653549166591483915,17293889579216054784,7360812374919602359,12682700272380792593,12826944362446663177,17595523392880397837,1454494296086534978,6043844091686354961,2440720118833874181,2458395436583898624,301572793733393627,5899817379078202654,12850265546622521374,12829385394707388960,13405986720903274672,16099899321870884768,16548581980067158800,7667974670911680097,5959778419240954474,13424757579517809333,18022932784282443952,10048322630476317,12818675469412602274,13802396795640949586,6155328148740921037,13090736734103188943,14321910954427326211,16069887923351526574,17302881108900144417,1287888884767637005,13066366022992345885,6173113831333908826,6535069764985402694,13048515493641272145,1347139439146281753,3110760586499805873,7657322281207292388,7185048587833067466,16409564987490280507,13405821515526747201,13322839172057022944,7233981368782004400,17742887600982305951,11486367783041263321,7398400691632356270,7755026717685821637,7377940983007558502,13111700759043083771,10256357550217647590,12302334036065408342,12829152258583037606,2747866615214975520,11991585698991530598,2461188658022490294,4270550491390058314,16621171817889613482,13115623358114869427,4264146544989936489,820783241419318374,5019742351593114470,5052656851475966884,16880536194561734203,4806543574143459510,12270728676670088235,201168863505318]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := [[w18,w2,w0,w7,w3,w5],[w131,w2,w12,w0,w1,w3,w5],[w9,w2,w12,w0,w1,w3,w5],[w9,w2,w12,w0,w1,w3],[w2,w12,w0,w1,w3,w48],[w2,w12,w1,w3,w48],[w2,w12,w0,w58,w1,w3,w5],[w2,w12,w0,w7,w1,w3,w5],[w2,w12,w0,w7,w3,w5],[w63,w2,w12,w0,w3,w5],[w2,w0,w7,w1,w3,w48],[w2,w0,w7,w3,w48],[w2,w0,w284,w3,w5],[w183,w0,w1,w3,w5],[w184,w0,w1,w3,w5],[w2,w0,w168,w3,w5],[w146,w9,w2,w0,w1,w3],[w169,w9,w2,w0,w1,w3,w5],[w9,w93,w2,w0,w1,w3,w5],[w285,w9,w2,w0,w1,w3,w5],[w9,w2,w286,w0,w1,w3,w5],[w9,w2,w0,w58,w1,w3,w5],[w9,w2,w0,w7,w1,w3,w5],[w9,w2,w0,w7,w1,w3],[w9,w2,w0,w7,w3,w5],[w9,w2,w0,w7,w3],[w189,w9,w2,w0,w1,w3],[w63,w9,w2,w0,w3,w5],[w2,w0,w1,w79,w3,w5],[w112,w2,w0,w1,w3,w5],[w170,w2,w0,w1,w3,w5],[w2,w0,w1,w26,w3,w5],[w25,w2,w0,w1,w3,w5],[w62,w2,w0,w7,w3,w5],[w2,w0,w7,w26,w3,w5],[w25,w2,w0,w7,w3,w5],[w2,w0,w287,w1,w3,w5],[w2,w288,w0,w1,w3,w5],[w24,w6,w0,w8,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 975 [4274954833182326843,7186274287142003638,1154722759053111070,274664661549502961,1346875401578148321,13407681159656155665,7046463264008071786,7686424908940571050,11542193544321112682,1166959066844150443,13067894660919071206,11796520575261406531,12329321955470293845,6153389389957305824,3593664823622223606,11175148921986881125,1159078842379639723,7688173867549218401,2084300335421144577,2166765859826110955,2018423789198750107,7015783474524781007,2184773679641850142,5900030392636675040,12302178437192569198,11880810706312522411,1162493990816194593,2168103522829836334,16149435336618807782,17501386630946106899,3593614482865492765,18064238963848257018,11961747600293597981,4538968448442112,6254018632414460351,6823418320155679723,4248114061914288607,6168589392711477807,1230118077697702715,13446406238846910572,386944228217435854,16979871622123753136,6995900802465185466,12737605941747674810,77370556351338067,2048968798223155679,13614909623560662062,4281810901142515985,30938012639260651,17532246645015579775,18230236949960941654,7971348955579105759,11649429902641032990,6465393422446747313,16628868089901358597,1924820865659198736,795754021879439840,4995964599249666562,6031416367288109748,1260150597406178133,1882016345651041691,4923854180254424561,16114442577003258618,3104558297679248193,7353081134234907989,6759734441578968331,16069408987117477460,6151571110704837104,17072124482921756879,12759740814798485060,7218806575215945049,8046617190613494346,11911173298970435062,12347380495116053077,4746702559307809253,12398708857258620174,8573376312053072064,15487961534690096096,2160249024180671749,13039422416001032016,16135546233541227861,2161382252196197185,4280149306474511125,6141568401935027980,7366582011792457900,14074275574913645371,2159088073918337216,2158731992632516592,17600594645991141203,144209382525477917,12978900332701876226,3315214840147874921,6132264508842042625,2459003145374785958,154845618906505728,7034171940642]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := [[w24,w23,w0,w8,w1,w3],[w24,w2,w0,w8,w1,w3,w11],[w24,w2,w0,w17,w8,w3],[w24,w60,w2,w0,w8,w3],[w24,w31,w2,w0,w8,w1,w3],[w171,w2,w0,w1,w3],[w24,w2,w0,w14,w1,w3],[w24,w2,w0,w38,w1,w3],[w24,w2,w0,w47,w1,w3],[w24,w44,w2,w0,w1,w3],[w24,w2,w39,w0,w1,w3],[w24,w39,w0,w1,w3],[w24,w43,w0,w1,w3],[w2,w289,w0,w1,w3],[w4,w43,w0,w1,w3],[w290,w2,w0,w1,w3],[w94,w4,w0,w8,w1,w3],[w54,w4,w2,w0,w1,w3],[w4,w27,w2,w0,w17,w3],[w54,w4,w2,w1,w3],[w54,w4,w0,w8,w1,w3],[w54,w4,w0,w1,w3],[w4,w27,w8,w1,w3,w11],[w4,w27,w0,w17,w8,w3],[w31,w4,w27,w0,w8,w1,w3],[w135,w4,w2,w0,w1,w3,w11],[w135,w4,w2,w0,w1,w3],[w4,w27,w2,w0,w21,w3,w11],[w4,w27,w2,w0,w21,w3],[w10,w4,w2,w0,w17,w3],[w4,w119,w0,w8,w1,w3],[w41,w4,w2,w0,w1,w3],[w4,w6,w2,w0,w17,w3],[w6,w49,w0,w8,w1,w3],[w78,w6,w0,w8,w1,w3],[w4,w6,w0,w14,w8,w1,w3],[w30,w4,w6,w0,w8,w1,w3],[w41,w4,w6,w0,w8,w1,w3],[w41,w4,w6,w0,w1,w3],[w41,w4,w0,w8,w1,w3],[w4,w6,w13,w0,w8,w1,w3],[w15,w4,w6,w0,w8,w1,w3],[w4,w6,w0,w8,w1,w3,w11],[w22,w4,w6,w0,w8,w1,w3],[w4,w6,w0,w17,w8,w1,w3],[w4,w6,w0,w17,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 951 [162374803699941599,135677671704144430,4757037311445870126,779575957528364,5899434225857929439,6553014101008763909,699255168773874160,5776999152227716592,950504737195731184,12611240042881216571,11953149217502207477,1007129965702012706,2171545060010412628,12949049467648258603,11185704891381052483,2462099768686298523,10365300787990643238,13390433444158985837,290995346488285648,11192645413024833568,16167925643690788251,12700331615294997537,2164589861615478272,2595768835248949770,11574431775733777730,17303689520425730174,2171269789461274792,7343856031617405407,3103745272861286686,4477114858405650049,16001824244738761254,16429696598248960299,8794226342351316001,1953354003592476683,9275264051742189619,13641929986159222264,5447353834298061074,586175449515051339,3978709506027107122,5787327880731564935,4366089322880950384,8194158448425941275,3594536586426675639,4477109222758030110,2177334159090065952,11531310887214979867,16509621977614759987,9174359591135943543,6564870960342048770,16720482359385906955,6809621105093910561,8899722040829483787,12733285521154607195,6582897190483899191,4357146937435553928,5899535076487027547,8582554100631188924,5899437901092877999,17848687467710193151,8589122133309474333,12931867850570958899,8882820268267440288,13093301103231415579,13143114890402444727,386002412339838899,1962610075442158366,2002976001679667641,18121107330340860391,8192530649125486752,1237182625957316487,2195869081329169195,6283426598220865538,12734805386819489792,10498956549471017841,3618391023990978423,2306654462513528431,2449995731646284594,17523562342868972451,7052500665848526365,18079405053933646648,16084331611600139025,2537342104865192545,1960057726010793739,17293953527406868595,2160428058592429341,4423062054048069574,15400196595361363384,7052416430135959425,470361226121966015,17301522842929460059,6558738451058357789,7052490102263200859,104109969060771708]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := [[w60,w4,w6,w0,w8,w3],[w31,w4,w6,w0,w8,w1,w3],[w4,w6,w0,w8,w1,w3],[w4,w2,w0,w291,w1,w3],[w16,w4,w2,w0,w17,w3],[w4,w84,w8,w1,w3],[w4,w39,w0,w1,w3],[w23,w4,w13,w0,w8,w1,w3],[w15,w23,w4,w0,w8,w1,w3],[w23,w4,w0,w8,w1,w3,w11],[w22,w23,w4,w0,w8,w1,w3],[w70,w4,w0,w8,w1,w3],[w4,w2,w0,w8,w1,w3,w75],[w18,w4,w2,w13,w8,w1,w3],[w4,w2,w13,w0,w1,w3,w190],[w31,w4,w2,w13,w0,w1,w3],[w31,w15,w4,w2,w0,w1,w3],[w136,w4,w2,w0,w8,w1,w3],[w136,w4,w2,w0,w1,w3],[w4,w2,w28,w0,w17,w8,w3],[w4,w2,w28,w0,w17,w3],[w4,w80,w0,w8,w1,w3],[w4,w2,w0,w17,w3,w11],[w4,w2,w0,w71,w1,w11],[w4,w2,w0,w14,w1,w3],[w4,w2,w0,w8,w21,w3],[w4,w43,w0,w8,w1,w3],[w22,w4,w2,w0,w17,w8,w3],[w22,w4,w2,w0,w17,w3],[w4,w137,w0,w8,w1,w3],[w4,w2,w0,w38,w1,w3],[w18,w4,w2,w0,w17,w3],[w31,w18,w4,w2,w0,w1],[w4,w2,w0,w8,w1,w3,w97],[w4,w2,w0,w17,w71,w1,w3],[w31,w4,w2,w0,w17,w1,w3],[w4,w2,w0,w17,w8,w3,w97],[w174,w4,w2,w0,w17,w8,w3],[w4,w2,w0,w17,w71,w3],[w31,w4,w2,w0,w17,w3],[w31,w60,w4,w2,w0,w3],[w2,w0,w292,w1,w3],[w293,w2,w0,w1,w3],[w4,w2,w0,w47,w1,w3],[w191,w4,w0,w8,w1,w3],[w4,w2,w8,w1,w79,w3],[w112,w4,w2,w8,w1,w3],[w192,w4,w2,w0,w8,w1,w3],[w192,w4,w2,w0,w1,w3],[w4,w193,w0,w8,w1,w3],[w4,w2,w0,w294,w8,w1,w3],[w10,w29,w45,w0,w1,w3],[w138,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelN true s13_T 6 s13_d_6_8 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 978 [16172901367335215536,8194149006400226753,3996312939185337799,3682664127353856627,9336033602138935,368865583788843810,4365590816324262736,13218540767234455835,11952586885621576113,6582867918104066160,11416807437387294475,1971319324557600232,3990314472954092380,9803182030253683167,12849421417502180067,1988669138500530976,13368716287071533342,1004786190217077685,17345432936427232226,13358161949456303117,1220675659443967153,9814311566756636089,8661179727302914527,8328480319778338935,6593516925560163127,6175686193598087304,1974828094442505648,6598252605453595063,3606013702420781947,7041293592079072055,2052510054176570102,18112101642914962267,12810906506607098715,5226269056238465971,4905177743399549764,13022606597970572771,7734568939330778289,13236749866744097933,8205547654579667173,13373359652465600435,3691656725593768375,3682681719827247586,1970076281722745655,8121785299416543711,24136160346730975,8205307125752508853,17849376224784528822,6570007882020629781,8878621480412445470,12731871523350524699,2469128300482392503,1960021189595410731,13080556222803437083,13220170588497838087,1006971761903661495,1008454153736387492,6969033843732601764,9743088600366889094,1974953642214422795,13338419403403261111,13364743174468607476,1222569594908677297,18104716222417584310,512130295967749917,18425268169690536748,12817349770490525469,1971304893724870415,13362706878921538427,8174560189278607231,8615865239534795611,1114489928673849344,2159396544952344049,5416723095122730919,12804215014721221088,5899434040654497653,16221411393473567751,16437640690284109313,13695978710743342609,6791960100636635435,8607350268915527979,4072261991996341051,795786368740440094,4940934306168226610,8876791726905953803,10635595198030875403,11578957193574841156,5285987002142645128,1237101157559797556,17634174826783930667,14034544050746116880,3678045688098316466,3710246871557606178,8295743289686147895,3620456353098312825,49541465028893488,18406738802192227554,425298748048888845]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := [[w45,w6,w0,w1,w3],[w23,w45,w0,w1,w3],[w45,w2,w13,w0,w1,w3],[w15,w45,w2,w0,w1,w3],[w295,w2,w0,w1,w3],[w4,w6,w0,w1,w98],[w4,w2,w13,w0,w1,w3,w98],[w15,w4,w2,w0,w1,w3,w98],[w296,w2,w0,w1,w3],[w2,w0,w297,w1,w3],[w4,w2,w0,w82,w1,w11],[w10,w54,w4,w0,w1,w3],[w10,w23,w4,w13,w0,w1,w3],[w10,w15,w23,w4,w0,w1,w3],[w10,w4,w0,w34,w1,w3],[w10,w4,w2,w0,w1,w3,w75],[w10,w4,w2,w13,w1,w3,w11],[w10,w44,w4,w0,w1,w3],[w10,w4,w2,w0,w21,w3],[w10,w4,w39,w0,w1,w3],[w10,w4,w194,w0,w1,w3],[w298,w2,w0,w1,w3],[w4,w2,w0,w58,w1,w118],[w2,w299,w0,w1,w3],[w29,w4,w2,w0,w14,w1,w3],[w29,w4,w2,w0,w38,w1,w3],[w29,w4,w2,w0,w21,w3,w11],[w29,w4,w2,w0,w21,w3],[w4,w2,w0,w1,w300,w3],[w29,w4,w2,w1,w79,w3],[w4,w2,w69,w1,w3,w11],[w22,w4,w2,w69,w1,w3],[w166,w4,w2,w0,w69,w1,w3],[w110,w4,w2,w1,w3,w11],[w301,w2,w0,w1,w3],[w4,w2,w0,w302,w1,w3],[w195,w4,w2,w0,w1,w3,w11],[w195,w4,w2,w0,w1,w3],[w4,w303,w2,w0,w1,w3],[w4,w67,w39,w0,w1,w3],[w304,w4,w2,w0,w1,w3],[w2,w305,w0,w1,w3],[w4,w2,w0,w306,w1,w3],[w4,w2,w307,w0,w1,w3,w11],[w2,w49,w0,w14,w1,w3],[w30,w2,w49,w0,w1,w3],[w2,w49,w13,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelN true s13_T 6 s13_d_6_9 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 893 [9093298445330818019,16149908426534805936,2306408166814004022,6803746005397307142,17806655816628703762,11564977877298645507,14601156026116479914,11651290524405539260,13794285899446923450,1349920022121333489,4482739822080700715,1974796680354031842,12914104870427289118,13022715824707778177,16249468105086560608,170681457846399277,16231569267762520322,3103740872668341169,12989572352117521985,8303295518914098103,12930857298915357235,12804264852792220465,6349501256777654449,11664420297581206407,16076603487336036181,13220186998230332289,6248475339782193025,17849797629772706742,13092385484118417933,12913622715249750193,8867142893717959537,10933835527536466773,5196577515420154683,14757271214650805499,826261687968529403,8691959813730143067,12817257208445344542,3999390423812895153,16761959292931399966,9833440487454809669,2167556014640356187,11613396645070128608,13195392097680865851,7740370268563387185,13356423694524069301,13093572839480735333,12766573938506593727,6591432619312483090,8596047415907423067,811785977273736011,13065136813509653259,10699216497553911989,6174637096867285396,6600318871617100597,6576481604889939467,13127283923735580851,2059048115487081600,6147728320542301081,2180275491415700779,3103738690824955202,12989427735183438913,9910339528692550551,5416441856763480420,15200978174680320887,17420451921111108427,6578363822890888146,5425597961221486455,3316256471195936409,6969170938554682123,12759460486319485110,11063456747630065458,2180275611667340904,5959717327327875553,4905177742910284846,4907546199758936859,9842981246547499387,1302140892780546409,13223095464542024516,8012436098750356977,16437605596361010750,4733762879495237425,2427915401633181748,13524786548288762145,122647983244469825]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_10 : List (List Nat) := [[w15,w2,w49,w0,w1,w3],[w78,w2,w0,w14,w1,w3],[w4,w6,w0,w38,w1,w3],[w30,w4,w2,w0,w14,w1,w3],[w4,w6,w2,w0,w36,w14,w3],[w4,w6,w2,w0,w36,w3],[w139,w4,w2,w0,w14,w1,w3],[w4,w2,w13,w0,w14,w1,w3],[w22,w4,w2,w0,w14,w1,w3],[w4,w2,w0,w36,w14,w1,w3],[w4,w2,w0,w36,w14,w3],[w175,w4,w2,w0,w14,w3],[w40,w6,w2,w0,w1],[w196,w4,w2,w0,w1],[w196,w4,w0,w1,w3],[w4,w2,w0,w90,w1,w3],[w4,w6,w0,w34,w1,w3],[w172,w4,w2,w0,w1,w3],[w4,w6,w2,w0,w21,w3],[w4,w2,w173,w0,w1,w3],[w4,w6,w39,w0,w1,w3],[w197,w4,w2,w13,w0,w1,w3],[w141,w2,w0,w1,w3],[w4,w2,w83,w0,w38,w1,w3],[w23,w4,w0,w38,w1,w3],[w4,w2,w13,w0,w38,w1,w3],[w4,w2,w13,w38,w1,w3],[w15,w4,w2,w38,w1,w3],[w4,w2,w308,w0,w38,w1,w3],[w16,w40,w2,w0,w1],[w4,w2,w106,w0,w1,w3],[w16,w4,w0,w34,w1,w3],[w40,w2,w0,w47,w1,w3],[w40,w84,w2,w0,w1,w3],[w113,w4,w2,w0,w1,w3],[w176,w40,w2,w0,w1,w3],[w113,w40,w2,w0,w1,w3],[w177,w40,w2,w0,w1,w3],[w40,w2,w13,w0,w1,w3],[w15,w40,w2,w0,w1,w3],[w198,w2,w0,w47,w1,w3],[w4,w84,w2,w0,w47,w1,w3],[w4,w2,w13,w0,w47,w1,w3],[w4,w2,w13,w47,w1,w3],[w15,w4,w2,w47,w1,w3],[w22,w4,w2,w0,w47,w1,w3],[w4,w2,w0,w309,w47,w1,w3],[w4,w2,w0,w95,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_10 : LevelN true s13_T 6 s13_d_6_10 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 975 [1998220663001853955,2464047458394916452,12805390997804724779,11176697692176643137,2472303444109444507,3924431541143744050,17418377304530095923,1953252692044249117,1953319918748991967,1968554108360178613,12948900470830341051,13527027802346860769,13524794985978469265,2157807726669050289,5445100110587121592,17895947345497177423,6420755702919934849,10745008373718971771,1948121297047198491,12948097107857709947,12948649045474259379,13569235157484286689,13093565983705117619,16461912143464709699,3594468692126211701,6782952232240155422,12889497847172543971,2314885544094511537,13106665803162009152,1005353511440003515,13344655398930168734,5411984364828472219,5447591636351268019,22997074248813339,2270019949835918160,3997255949581255096,7455201969262983027,4072261991995503411,6209972122620478566,16624460670612977334,13356423694490514865,7380198846600699747,8535240565869733435,8302179252235532131,7124769620016542905,852579415272326922,7454362787112136888,11187187015820970855,483820381628577611,8874657490383527710,4120630271700330091,6918130674724924211,12909558944766477110,15634368300731314609,1971466246842210547,8884277270967712539,12919502639298887055,13960471899027912628,3581250060596590517,6784469558521199435,12948896445030597095,13600796093660730040,1016566341516737724,8760825883066059612,8194329380484285847,8578424906286477753,12950073533073981556,4523520791131203,16437641074126808900,12989423350824269681,1237213549940121106,1259673856081441977,8584350632290422257,1451933364083601682,8584350175145480464,15286991419365765394,12684020106735325467,18281960127997637139,2157507081145514269,15797253126118642009,13197043583801846635,10032678408573268605,1025490736471817019,2995420494963620827,12999151856494293623,8134553952947884989,4277984514996875264,3995225418473227323,13351901014593861511,12686481886932857779,13021230009446543587,13021959635063780279,12949176811038983095,8895647991230368628,12766318174852954955,2159358931383808947,5437168234604116393,266754273617595287]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_11 : List (List Nat) := [[w23,w4,w2,w0,w21,w3],[w4,w2,w0,w34,w1,w3,w11],[w18,w4,w2,w0,w34,w1,w3],[w4,w0,w34,w1,w3,w11],[w18,w4,w0,w34,w1,w3],[w4,w0,w178,w34,w1,w3],[w142,w4,w0,w34,w1,w3],[w199,w2,w0,w1,w3],[w70,w199,w0,w1,w3],[w70,w4,w0,w1,w3,w11],[w310,w2,w0,w1,w3],[w44,w4,w2,w13,w0,w1,w3],[w56,w2,w13,w0,w1,w3],[w4,w2,w147,w13,w0,w1,w3],[w2,w0,w311,w1,w3],[w15,w44,w4,w2,w0,w1,w3],[w15,w56,w2,w0,w1,w3],[w15,w4,w2,w147,w0,w1,w3],[w55,w4,w2,w0,w1,w3],[w4,w2,w28,w0,w21,w3],[w44,w4,w2,w28,w0,w1,w11],[w55,w4,w2,w0,w1,w11],[w55,w4,w2,w0,w1],[w4,w2,w28,w0,w21,w11],[w55,w4,w2,w1,w3],[w4,w80,w2,w0,w21,w1,w3],[w4,w80,w2,w0,w21,w3],[w44,w4,w2,w0,w21,w1,w3],[w44,w4,w2,w0,w21,w3],[w200,w44,w4,w2,w0,w3],[w18,w4,w2,w0,w21,w3],[w4,w2,w0,w1,w99,w3,w11],[w4,w2,w0,w21,w99,w3,w11],[w140,w4,w2,w0,w21,w3,w11],[w4,w43,w39,w0,w1,w3],[w4,w312,w39,w0,w1,w3],[w18,w4,w39,w0,w1,w3],[w4,w39,w0,w58,w1,w3],[w2,w201,w0,w1,w3],[w43,w201,w0,w1,w3],[w313,w43,w0,w1,w3],[w18,w55,w4,w2,w0,w1],[w22,w18,w56,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_11 : LevelN true s13_T 6 s13_d_6_11 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 962 [8888810806522373813,17502742516058381115,13143258378001921821,13290605303467341923,8193456993087895111,14944205094755185079,13972518002420417957,2160480834746604677,13338702340691189705,1624564322474897,11426159432271512922,17907940107668232987,5764703933714637837,9808700054587246011,10906694347725518619,9583756061009582875,8726599039866483327,8624332941868859399,1289469939114538439,16502001704001278494,2184777219853413281,2355982823004877539,801166543707825442,9846458269893331770,12806297328361898168,13066369570709209525,16509705736293788498,5421092652418670145,4317570788366420857,4317545466813876821,4299314372628691626,340462365175756603,16509652955445715230,3121756868698250817,12326769150454895333,5072366251696390155,1988223835008383573,9548906881669075243,11856472486863747464,7241982506378643956,5226507118051702854,3343189810430166628,13814158262137154975,13140260958668995429,12630333843550135731,9180037116745762952,7361729484821126020,17555558061318714971,2207297844653279773,12733277799609967080,6586104276633460357,7329145754082745846,4277112580583695978,12962602632763574340,13094660899776381408,6579307591000776597,12819098010241416059,12734322651369961399,7306616194876160404,7591816171456279990,9952383026169871198,14176539202919378790,11197808853996496561,13237739684357675878,12949351302720869991,7329990527899644863,17754978890922294062,5422579786885585437,11664158236804871606,7549876530289555655,16139648060860315062,11676331929621346465,818260433768588962,1953255482541369179,1005112406423528283,6969170938554702627,3521633882002124982,8578137519435785650,9633399373558292959,7519751384821557896,801184052490734216,9635551608875472887,1202995512120924939,13410489516667102014,3617353013341693601,1991077166111924398,16299150158442445418,6821232829349879656,11839015502356185574,9634425868733647690,11836773505699195012,994721972]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_12 : List (List Nat) := [[w314,w56,w2,w0,w1,w3],[w4,w2,w0,w315,w1,w3],[w316,w4,w2,w0,w1,w79,w3],[w317,w4,w2,w0,w1,w3],[w2,w318,w0,w1,w3],[w4,w2,w0,w319,w1,w3],[w2,w0,w320,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_12 : LevelN true s13_T 6 s13_d_6_12 := levelStep_fast (nl := 333) (nx := s13_x_5) (decHints s13_P 163 [7210728885940257083,23947024465461578,797894884041898987,1980232584362431282,5148903777787754875,13195390711903238411,5425596698845163794,2175772395250607673,2441265810029556197,1347110013003046481,1959973180669997355,5412002499782183707,2184774815488309579,11664637847005975008,7761]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((s13_d_6_0 ++ (s13_d_6_1 ++ s13_d_6_2)) ++ (s13_d_6_3 ++ (s13_d_6_4 ++ s13_d_6_5))) ++ ((s13_d_6_6 ++ (s13_d_6_7 ++ s13_d_6_8)) ++ ((s13_d_6_9 ++ s13_d_6_10) ++ (s13_d_6_11 ++ s13_d_6_12))))
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 (LevelN_append s13_l_6_1 s13_l_6_2)) (LevelN_append s13_l_6_3 (LevelN_append s13_l_6_4 s13_l_6_5))) (LevelN_append (LevelN_append s13_l_6_6 (LevelN_append s13_l_6_7 s13_l_6_8)) (LevelN_append (LevelN_append s13_l_6_9 s13_l_6_10) (LevelN_append s13_l_6_11 s13_l_6_12))))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 504 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w72,w2,w32,w0,w1,w3],[w57,w2,w32,w0,w1,w3],[w50,w2,w32,w0,w1,w3],[w2,w32,w0,w1,w3,w5],[w4,w6,w32,w0,w1,w3],[w23,w4,w32,w0,w1,w3],[w4,w2,w179,w0,w1,w3],[w4,w2,w0,w123,w1,w3],[w74,w4,w2,w0,w1,w3],[w321,w4,w2,w0,w1,w3],[w4,w2,w180,w0,w1,w3],[w4,w2,w0,w1,w3,w20],[w88,w4,w2,w0,w1,w3],[w322,w4,w2,w0,w1,w3],[w4,w2,w32,w28,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 930 [1536032397674499627,3697986419039475377,2441321624152518197,13072632394695777105,6128883754188623382,2369651042319160593,16212994303090249760,17660498570066075091,6248018421881656077,1492191989338531179,6247988992840754507,7719703033076919125,5428334608840196128,7718696331867671317,2328396332964898078,1373600223363248677,1536037599923740494,7053185621515647761,1005795935553198863,17396110596977516516,16497060829532905792,12835869376921015633,12889982929368984354,2531953323706884646,8246696435751789347,1953360983747949170,13216770142998260667,3110631037863669362,13979209510716647399,17430908244336837135,13671180029242435568,9327278868110161510,2384675248755183915,3130988151429996833,2821267089925519160,10974010845378451239,13165629094941452424,6781231237251863990,16675473110033396075,7757092448449991185,1807268023131805969,2390041301947388180,13198769725793965265,10541559702164149026,1234574615039337026,17377437207474589970,2821267064149320352,7757373923549737586,16281653906130126778,1807264286584082802,9936940643938014737,4689008173227338590,2387225641698935567,3751855774843879713,8246779702349611703,5207364810277603188,2178353644988287817,6779656961850283492,5482871856436813334,1289801927880626399,12795167575983992344,3108066572922198292,3109509228543414571,2460604228056561451,2454770917294418216,1302145784470446449,2819554817861554795,18209873154621777703,1251557255277384973,9300426847109058769,16002434691681792401,13450666874182035220,11613554947901844390,13166052760747731882,12286243276396267558,5072297120709807608,47967756614219178]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w18,w4,w2,w32,w0,w1,w3],[w323,w4,w2,w0,w1,w3],[w72,w4,w2,w0,w81,w1,w3],[w4,w2,w0,w81,w1,w3],[w324,w4,w2,w0,w1,w3],[w72,w4,w114,w2,w0,w1,w3],[w4,w114,w2,w0,w1,w3],[w325,w4,w2,w0,w1,w3],[w4,w2,w0,w1,w3,w181],[w100,w4,w2,w0,w1,w3],[w4,w326,w2,w0,w1,w3],[w72,w2,w0,w1,w3,w5],[w72,w4,w6,w0,w1,w3],[w23,w72,w4,w0,w1,w3],[w57,w2,w0,w51,w1,w3],[w50,w2,w0,w51,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 937 [8589123911303654187,7070846114721382979,16625613801942391638,13167013373357242304,6587539259869850502,1239300694646088811,11029679514709989656,3089805662881931537,1373899043916783153,1635117902519212606,2383161951362552171,1953173568828418867,7738991042794711915,2383162939471434259,13557258823555748139,194622539701617457,1226087614355877943,7713443168575495073,5412001959014084794,12973576085240330619,1373964097031681712,1232038724764244929,13405776910996476182,4400349350811278241,1275048251417017505,2166989170756989211,11191747109851369747,13448223696313018970,2580898017927310214,4544714842782636058,1237143577796221473,9694149401035639169,3472328330643190920,7740292528024434816,1085669949729476891,1807264286584082710,16437606056194859329,1302123111153840437,6994848958990082322,217020518751756978,8082662478799111731,16594668531013321395,5433925418313213570,15496637911336793750,5425449490867297823,16226998739549623473,12996933196597571882,1373926926813315346,4918234335910433298,13007569140171584273,1820778384809542726,4842551587358573329,1216734841192258363,4257398354060054289,16231502048332436753,17776311499898233047,13309569829087354913,7734459438666771288,12912439217569747221,9094688712229595954,10242085722809642550,2169336317553549163,8070568619880965739,8102101841424613419,217281328057626736,2314885407339196464,1953395685197881376,16243189092591234011,1635111577706619569,2163135540391700497,1518084607759945259,6163428339235494430,6128883744367793333,136518529599231339,6249425776006802206,5866816016383036245,30]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w2,w0,w51,w1,w3,w5],[w10,w4,w2,w0,w51,w1,w3],[w4,w327,w2,w0,w1,w3],[w153,w4,w2,w0,w1,w3],[w4,w6,w2,w0,w51,w1,w3],[w18,w4,w2,w0,w51,w1,w3],[w4,w2,w0,w328,w1,w3],[w4,w2,w0,w1,w3,w48],[w182,w4,w2,w0,w1,w3],[w329,w4,w2,w0,w1,w3],[w4,w2,w144,w0,w1,w3],[w330,w4,w2,w0,w1,w3],[w331,w4,w2,w0,w1,w3],[w4,w2,w0,w1,w3,w107],[w146,w4,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 963 [4468978549605274080,11935472357526909409,1536538865026821030,9292647952664574737,1537615769500111585,1230078818548783647,1669475572708979378,7084895943294849329,2891313746100269554,2450557020746752898,1237135989091116986,2387225643259597491,3112886610451046689,4122116694614684339,6820951238552793139,13195004535890471707,10896225595150504210,5149698462258525367,2423500793443348759,12026759343864025601,3117913670302506846,2314900928460927265,2532010882484011040,10460434190635793,12817810182988564274,1231368035911080715,3110661752398983866,11212646624848331030,7740465689450293381,12287657831538846634,73371125037841003,3118694437182611873,1460311152757117620,51583894088097953,11724141051381694475,4950664667799897118,1598239304887570713,12046587055117833822,2189167330605906555,1491055522729791889,3143971109992114714,13471298308508459066,11869969686116612746,1880992820065573451,12110004689116469930,383051171509608730,1788229349332878854,1491132797754087185,5035047327452205387,1662239360590002718,2387331194863823729,16683336449185095969,8607138543434167733,5158674862844619635,9707609626680715127,3542984590722515519,3653282494741026001,10613634892701578039,1239388281258574643,16362175658175107608,9347251264757445506,1229965069030307947,1808214152832946557,9317350873809334603,1161442617150529566,1880840699579031659,1237259641408151834,14466107915246119846,245168417183652609,3136344173011557255,10829865376916093030,6859511312183858358,1491055737425723666,16249797803698624913,136900767765135782]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := [[w4,w332,w2,w0,w1,w3],[w57,w2,w0,w1,w3,w5],[w10,w57,w4,w2,w0,w1,w3],[w57,w4,w6,w2,w0,w1,w3],[w18,w57,w4,w2,w0,w1,w3],[w4,w2,w116,w0,w1,w3],[w333,w4,w2,w0,w1,w3],[w4,w2,w0,w145,w1,w3],[w96,w4,w2,w0,w1,w3],[w4,w2,w0,w1,w3,w117],[w4,w334,w2,w0,w1,w3],[w50,w2,w0,w1,w3,w5],[w50,w4,w27,w2,w0,w1,w3],[w10,w50,w4,w2,w0,w1,w3],[w50,w4,w6,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 976 [1237155865874731700,4689401811408785424,4807650276988424516,10685710083237315654,16429325004097749265,1361362832435207041,4257397957295411217,1449628081963750673,16230415606021655934,17573445584464557314,3103350770671964625,12876373054346527246,4751968663762380930,17896040173846098728,9404087941977913537,17438273247199109640,2816428735104885194,3116601696490365491,2460850101931913505,6354050766969250336,13152237154304414363,7061682366738142898,9385372467425155928,7730543502676232203,6378932950334482570,2185570916890913614,17431069749416382953,8644509413870049077,5128356124249209207,7740357289872680823,6103700562801234751,3688504417292342603,3689214779038706584,5902352498652623664,16374687142472144133,5902261342631042705,2203585315400395662,12684300433940315989,986040477366841401,10572617556251545707,6983311275758762315,6103706060359373979,16805314467266778443,7532318294541046449,10512953928718829704,9836011486332278046,2198857258029806057,10760624731439059433,13054578889071088958,459168505613998516,8086688533926447999,11207684749601997723,5445613814244030478,4950911029187678905,16815971195740665163,8391389310566619473,13342925740026659892,49552350120594324,6046397243154383337,6149805295571128405,16525385017772390783,5410148429403084097,2184296482174030304,13034899406936827499,664597665238267220,757580224103881138,12763530145296220712,16285614532961839906,2315890769869977857,3141580850899097906,5444889481913176338,3888580240223906123,828383227410920231,8479579737956875,2966072393817260066,2497229341523931955,2390042171411218532,16285053773976577714,2306569463096575474,8706]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := [[w50,w4,w2,w28,w0,w1,w3],[w18,w50,w4,w2,w0,w1,w3],[w120,w2,w0,w1,w3,w5],[w4,w27,w2,w0,w1,w3,w5],[w10,w4,w2,w0,w1,w3,w5],[w4,w6,w2,w0,w1,w3,w5],[w4,w6,w2,w0,w1,w5],[w16,w4,w2,w0,w1,w5],[w4,w101,w2,w0,w1,w3],[w33,w4,w2,w0,w1,w3],[w4,w2,w28,w0,w1,w3,w5],[w18,w4,w2,w0,w1,w3,w5],[w4,w2,w12,w0,w1,w3,w5],[w4,w2,w12,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 995 [13369229524189231723,12288819838149303209,13414844582792480356,144861458620656146,5379170125229636010,11055010750364597145,9766634047761195,17358767050021639778,7253758273458498355,6604170947127438150,76843842953440107,6129787587156599057,4620206135404678699,5900030269527380449,3108014468052898900,2318827284483715361,5774212994827296800,1373917995669410459,9743311165618384929,1945813358004271744,1234287749492777392,7229011120355455666,1004339082679231298,207730740459397865,3977294395585208834,15560161543374970631,4695920369300675328,2480113546020209329,4775012011641677490,6096565774036647490,3757163457527153732,28134742812669447,12684176160656346751,2500098413029497601,2446266178757346347,153687682371944994,2460131034094773316,13526317528659395104,16297167103713850291,12876392158359069363,2459002917951147554,10073152836182606368,3527181810479975307,1301878053153092275,3683401474187072018,10613634892707345155,7939902712793183027,1948763461703643952,8579653157866904422,8680547198379823403,3110613474627505017,14011005279508329143,2310910804269994527,15813983818192155132,795841960270296111,1347749929849326438,12011920528084577044,13133657727786697835,7224992728419972704,17742885832496532092,3110661630902101751,4773888940305367316,13144717191164500822,11837349242990914406,11835660347218216900,7387018548263749252,3144270107883320923,11606234809829077265,2382872706797379857,5019742344318279712,18031878990970759979,118695969890234727,9788592668645802225,1263529041760163883,8662703201752586778,409928207920822328,13279859113661433407,4504869254793300356,392559298694]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := [[w9,w4,w2,w0,w1,w3,w5],[w9,w4,w2,w0,w1,w3],[w4,w2,w0,w7,w3,w5],[w4,w2,w0,w7,w3],[w63,w4,w2,w0,w3,w5],[w27,w2,w0,w1,w3,w5],[w2,w0,w8,w1,w3,w5],[w10,w2,w0,w1,w3,w5],[w29,w2,w0,w1,w3,w5],[w67,w2,w0,w1,w3,w5],[w61,w2,w0,w1,w3,w5],[w6,w2,w0,w1,w3,w5],[w6,w2,w0,w1,w5],[w2,w0,w1,w3,w5,w46],[w16,w2,w0,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelN true s13_T 7 s13_d_7_5 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 931 [9766645003367094,11829596424182124818,1590076406078902401,1237928122186293526,13911776610977162848,15102242095155068694,17800199879750623512,13237406181218128664,622264394062732980,14614727360058794241,1714185845033867799,16712977027510546442,8893033284770701408,6130900017850640107,2162102883000341781,7054047556757488101,1433561895647047966,6170480033676846411,1058158244630183573,2202366268880260479,2168010334008668031,7615808731018813541,1253426784750637797,1608030693304373605,12762744144969326638,49735675573906965,4778513484181361152,12763483584534554123,144127429521228784,12158032351688925698,804156459421055659,2359757565438091038,1741136828760098,17523225473464925759,4103147644257709922,4259856251339792395,6873020955661193228,7129391728485729291,795765752295633743,2669239452063571968,1202473349945647284,2634355027605532175,3103225344097902603,793232033558175755,10055348251491696818,13226791549496505999,9869832119429296608,1038282761568802,3167189464357274629,12384974798085689344,12961372559049931435,13065123801181059760,4494415773220951376,2760518904413705558,144713469207269408,526672715373995266,6147464415829918960,1006077726212575343,5860689243726275981,2186462779090853973,7949381156946165515,5535169426367993168,6072043366446587716,17307281553181504228,8931768367652582115,4253128689278186532,8017789371949532190,4916597859735367683,17448145295371751227,5323500228195135346,1007646192377771067,144683975682491086,12949096916249628418,11486131790781830899,314700840407430897,11476372380939484148,12889379531109151666,23890490974481920,12718992592855937104,11485907774402658562,6224602940691146275,2315613347118784512,4629708316493226016,10877235132975030370,812337198125703348,153797489182065126]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := [[w16,w2,w0,w1,w5],[w23,w2,w0,w1,w3,w5],[w101,w2,w0,w1,w3,w5],[w2,w0,w1,w3,w5,w20],[w100,w2,w0,w1,w3,w5],[w33,w2,w0,w1,w3,w5],[w2,w13,w0,w1,w3,w5],[w15,w2,w0,w1,w3,w5],[w2,w28,w0,w1,w3,w5],[w2,w0,w1,w3,w5,w11],[w22,w2,w0,w1,w3,w5],[w18,w2,w0,w1,w3,w5],[w2,w12,w0,w1,w3,w5],[w2,w0,w1,w3,w5,w48],[w146,w2,w0,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelN true s13_T 7 s13_d_7_6 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 939 [12888161716414542578,144725837981322024,11504146322352636418,17294669052831643828,10016122072291295261,9231803384146100703,4991188728832324676,50067885204483396,16437640827490198574,1229557731382533633,12826341898891296946,12876392426822051072,2314862440568849410,1225276788769292832,13547354944533491713,51334755077109344,742926675882279184,16127423186603147566,2192692126705120032,16213273062520397297,16075773769122127346,1230628248010756881,12750078767460858645,1287837207505208033,5873008336061799958,1806470468313299729,2314885530834247009,17366690503781367650,7052951901176564508,1287748026523509022,16612577318469644,4612442667832328272,751934975568568493,4824533039608566016,1162455372991083727,16071551570656931841,5788621939820007969,3673342634523055567,17613361885705776223,2157452075061554985,7270282410740273104,6152512975259640287,18027435167277470997,3341002062340274873,816647136010757388,1537211080867396437,12351386203040904533,11499651855621009893,3242030842265858997,12392203808605623503,14332080169365252923,838866572507632976,6968206748031171083,4991188728822382774,11797745601219780398,4661127357900059707,4268117827433806622,12734929649078942276,16593062194587627699,4268209514024558770,4892673251266744223,7299877877754258974,6973326379725369823,461233457185827662,4944091157042115039,3145313911100368292,837866960182450710,7234591413063584571,1942289784426969630,7234587289889433252,4903087662137256510,2158038222037009734,801154615217348499,12623099251744202932,4916598996583231297,8954347085433205684,720589010467029178,3958852120337241584,17365933068380139743,6489986275679006749,11724640433328503723,11542623537475006251,14921181386955733675,18027692640455221021,2158422550326424605,2008793095686787412,8065081384775847982,16223124682326482539,18226609687286055666,12777012945681994721,5627264321854704659,1964096111683837424,5900010434665227249,16145718090990895583,1632179633688423963,1895472173200564014]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_7 : List (List Nat) := [[w9,w2,w0,w1,w3,w5],[w2,w0,w58,w1,w3,w5],[w73,w2,w0,w1,w3,w5],[w2,w0,w7,w1,w3,w5],[w2,w0,w7,w3,w5],[w189,w2,w0,w1,w3,w5],[w63,w2,w0,w3,w5],[w2,w0,w1,w3,w5],[w24,w27,w2,w0,w1,w3],[w24,w2,w0,w8,w1,w3],[w24,w10,w2,w0,w1,w3],[w24,w29,w2,w0,w1,w3],[w24,w6,w2,w0,w1,w3],[w24,w2,w0,w1,w3,w46],[w24,w16,w2,w0,w1,w3],[w24,w23,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_7 : LevelN true s13_T 7 s13_d_7_7 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 899 [1203779543811113439,16085569496560652049,12622290915731394897,11534150292188992,18414944825275058063,11457456536404582502,14924472523226007245,2108211365132843771,16083794589951087071,2157529539278664785,827673219021368437,12818438955758605598,10745014031588133696,17430148489947717109,5931767814277690540,4998485091366032430,6128085521099110117,5959778418577200053,16568940181167232337,2184780484288659941,16520299776821322676,6147504684890674530,17561031129088461648,1774154391899562009,2158848328854772208,7366575126877496789,5899467911625563963,4984168345214721523,1535944443496315733,2237514225532584421,8572970632195540229,17299190243404455776,5792156839637754397,14921905369834219727,16196463076245102367,7052449345002552913,5849988253295269201,16149435336669618021,16081810999435341331,864756366080628561,881410555875363899,17559685511691448076,4251697145496690859,17763637226650942310,12704666646498828258,5769397558158480464,3391672264469855035,12737223256547022416,71532792557281506,2675746974478819851,6821232296648123940,11719136037742714379,13559155140211770034,12252608116197166018,2335945464851341058,3217293765022981616,6153638869301126906,16355305152760117680,12972203239926926160,16078451767753073136,792912959388723553,4778920204332417762,3521571520898015842,12450996176802242093,194404836175821323,732444249985032746,12252529114571590174,11685154539660813317,12173429809443111426,2647597195905251103,4946674175665523412,2469174655302522020,4747835125110023855,7089336938127565406,2316647576585838592,13025223908100415520,7639805244209415091,11197366701492954123,6921999827175911906,2501219568845080623,16312641628948026018,14644364357501330501,15050836184108648036,3441590282623107631,16088061027824153147,6072148919503309921,144311202295587908,26531094046368770]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_8 : List (List Nat) := [[w24,w2,w28,w0,w1,w3],[w24,w2,w0,w1,w3,w11],[w24,w22,w2,w0,w1,w3],[w24,w18,w2,w0,w1,w3],[w4,w2,w335,w0,w1,w3],[w336,w4,w2,w0,w1,w3],[w4,w2,w0,w337,w1,w3],[w338,w4,w2,w0,w1,w3],[w120,w4,w6,w2,w0,w1],[w16,w120,w4,w2,w0,w1],[w4,w2,w339,w0,w1,w3],[w10,w4,w27,w0,w1,w3],[w10,w4,w2,w0,w1,w3],[w29,w4,w27,w2,w1,w3],[w29,w4,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_8 : LevelN true s13_T 7 s13_d_7_8 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 837 [11844091201207288810,2164857736716661220,4919413251320882148,12278684410119340522,11989349797810825894,12948053488972752427,16096540590952825280,16477063833114619233,11197472280380065379,16873768044620079862,2161272484444921903,6504394619648862966,12732215365319961018,12268964976303198387,224604370999067812,11795747707197833402,4910124308284032059,838870559316723014,4297483108558617099,3130308579708674788,4693068712869279505,8664490819532710401,10901935654849416055,13025174497268542327,3113225686379447219,3688504380650893793,8298789636869404984,2387225643259704115,16263815680388841761,1270297688302446145,11646610701718102298,8085650939612651841,1244686748014571574,7594276666214071201,13009322809714062923,4047471494220244546,13279859113664739448,72823439994096004,12277166221636931969,16737069466169056897,4806548969260213318,10252241435234694187,4775150567866778667,2315446398484488798,17439875389843448363,289360691943908482,1377173170614710242,12768006613813303390,2531906461650063634,12795026893031178531,12110497230974176020,3654357867452475560,2459163180300624771,13107739214650488883,12912159679759200737,3797461619914453682,9378779433545380665,1960055274389681122,13261836155457943011,3977438727934960048,18316740034547299815,3130407953511619329,10901935654844970871,2443263766108268407,9455152595401187360,12803933750588306291,437]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_9 : List (List Nat) := [[w4,w340,w2,w0,w1,w3],[w4,w2,w0,w1,w3,w341],[w342,w4,w2,w0,w1,w3],[w94,w4,w2,w0,w1,w3],[w4,w27,w2,w0,w8,w1,w3],[w4,w27,w2,w8,w1,w3],[w4,w27,w0,w8,w1,w3],[w4,w27,w2,w0,w1,w3,w11],[w73,w4,w27,w2,w0,w1,w3],[w343,w4,w2,w0,w1,w3],[w10,w4,w2,w0,w8,w1,w3],[w10,w4,w2,w8,w1,w3],[w29,w4,w0,w8,w1,w3],[w4,w67,w2,w0,w8,w1,w3],[w4,w6,w2,w0,w8,w1,w3],[w4,w6,w0,w8,w1,w3],[w16,w4,w2,w0,w8,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_9 : LevelN true s13_T 7 s13_d_7_9 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 936 [12910467121933267635,3739146721601401138,3696105869893253166,16455740599198561177,7360612594937438769,806534325291656802,3702862911756153731,9694098810618655606,13155830651844724840,3544670121321261412,5420425421213872939,16293603315495285939,12978923225889251939,12876988992488150082,9531384290269938482,2458465413836261704,12915835213584018051,1959544678227844592,9549983622539457587,9378807191900991048,8205403984708511602,2175435480679783221,13273079466486362999,2157706956519250817,3966387828565964647,16366679447046666078,3976176536250343282,4072131591507489651,17302865092167606760,17902335770986848802,9477887552628430621,17907916203669877215,13238082570879018781,12733865402926069169,144854853024331185,9549467086741864632,2159489108592652767,831061158507284647,12808078972415226040,10633561844150022581,8301008850865822523,13046394906840774711,13356284629209541462,12804972106684097713,3106939354450342325,1232791313757311345,6994531447938847019,7934149442077278481,2840407039101313387,13433009304262015495,4049787349253698278,8587837492801155867,13201027370068095490,13218204662183801313,3132503614083002801,8300734463271139811,4499625686991779635,14048388992679507832,16751262671736566248,2699118678093037173,3870624216631685920,3978709398610709303,13207819045803603763,3603763093840827572,2449996092381017020,12914104879122199347,8319119873962875697,5196575314200179571,2157848088178006903,8554341339613360728,17581559265072522928,16084467391152548594,16116164224008292481,8606860144814013313,17345648166107935539,16071409665090641876,7425154381489336721,3616871819253342847,10511247063851455282,9701159429413685,8302137661589676834,8390682982294347547,118]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_10 : List (List Nat) := [[w23,w4,w0,w8,w1,w3],[w4,w2,w13,w0,w8,w1,w3],[w15,w4,w2,w0,w8,w1,w3],[w4,w2,w28,w0,w8,w1,w3],[w4,w2,w0,w8,w1,w3,w11],[w22,w4,w2,w0,w8,w1,w3],[w18,w4,w2,w0,w8,w1,w3],[w4,w2,w0,w17,w8,w1,w3],[w4,w2,w0,w17,w8,w3],[w4,w2,w0,w17,w3],[w60,w4,w2,w0,w8,w3],[w4,w2,w0,w71,w8,w1,w3],[w4,w2,w0,w71,w1,w3],[w4,w2,w0,w1,w3,w190],[w31,w4,w2,w0,w8,w1,w3],[w31,w4,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_10 : LevelN true s13_T 7 s13_d_7_10 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 952 [8322474504045431527,16153974123485099447,11033246290627927542,13339082355443194972,6632525299101503967,11758799282357406556,13297015965285054579,2160688913028253825,2159576633914722457,9836919007586859241,10715389201233397679,169778045202497339,12805338320925471520,6578518345690878865,6319970276520724555,9807533226137243436,12806708879525524920,13373359609498573697,11664177055741031860,3362090813487088562,9275312447391545867,4187776491759295368,13261840553504711135,6582606758504061824,7756436895746662879,9272947016560080570,5718264793710359007,3997540568954117629,10241431272199780279,9952376591526967307,2158485891983309659,8466621593872217754,11664176990775370614,9261797527390761403,9839417265994823730,2208936845406374667,6583005366765265807,9633402776876712415,16869909974013119262,792634300102356571,11664095124447247298,826207629637824703,17907088037296844667,1012020905112212749,13235848456180367544,16115020724111412103,4663393532218028465,5773654489893862244,8607354547486318679,2159260909471905203,14389782679127820041,12816975671514478515,17984909724099850947,14106056177036512029,8464363173797852098,13194974545387057888,2193694881249215975,2159203305853319980,13203559863891753818,8624920143259890372,6303264726821941727,17678259173123549534,9358267369093818141,7646533727363915636,10498418402995511775,12804269595561222174,1962473873995051445,3315466293452334908,2158885976419033567,8888833922225596201,11112428468663223,50067872595839776,12963391337485791415,8894806659547689136,8587268392458062603,12949951958877937143,1004433590849314419,17587730001402130595,12698765750336535325,13189669203830916099,8121973059595220080,3784246294604105588,5268729573654404667,2193785695292929099,8174797583771789792,12974298456126289518,10923232849132906107,177457565921801399,4015167092379513632,536704274563100856,8205400767422652535,8120525761859759740,8769035531904842619,7198735150973128951,9184655357867200555,9671087633429063539,8576955502744090262,13111667779069567072,8121973031721173094,1085640942435071846,16585382981802794481,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_11 : List (List Nat) := [[w344,w4,w2,w0,w1,w3],[w4,w2,w0,w8,w58,w1,w3],[w73,w4,w2,w0,w8,w1,w3],[w10,w45,w2,w0,w1,w3],[w4,w45,w2,w0,w1,w3],[w45,w2,w0,w1,w3],[w10,w149,w2,w0,w1,w3],[w4,w27,w2,w0,w1,w3],[w4,w2,w0,w8,w1,w3],[w345,w4,w2,w0,w1,w3],[w4,w2,w0,w1,w3,w98],[w346,w4,w2,w0,w1,w3],[w4,w2,w0,w82,w1,w3],[w10,w29,w4,w2,w0,w1,w3],[w10,w29,w4,w2,w1,w3],[w10,w29,w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_11 : LevelN true s13_T 7 s13_d_7_11 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 934 [13218483484703027895,13220736384029848242,2194510419451409588,6791960100639491552,13549959135531587253,12803929113051251392,2157421518201925813,8899589711903176683,12736706461928906507,2159207163094090432,11037365504936184604,13885836016071949387,3602916744658739635,8900170452988032812,4294067293004798075,5886680460925649375,1971199138585818475,11037226591105855067,12732914511465102411,3675750020301238705,3690333976757744051,4481682011943199499,1948754831320924639,1239018891923819294,1234286606595199265,12768005252291039521,3103561865189468946,2382757770141413777,158227570731721489,1382160499492037050,3318891319217230354,17510843087618228703,13970038629338217501,7740293218430988729,3806160827940801291,3689911792614751278,2453193106041549622,13405912283351760434,12906783318845561761,16293603314152190258,3797541032449679539,4049654377922925387,2342847287286687902,2314886985050172280,8299697848502174208,9454031124062231351,8761595537721243675,7455506423264016203,1383364965110057847,3328919557275107807,4843960818879509887,2169501591220920803,2748926567796323812,12889572708608008806,3581218432480586594,3919036351046365979,13969998244955762531,6967885475284627901,7579101557902829416,17380282795686270539,17501880041432415261,10607300158329951130,16366686318994088761,2243674654249982826,945179864280080171,16445775512999772852,3982087257245027123,16089184655742448411,4877875256851189169,5423658389951290868,2159251974862877588,12930735726844326743,3974188125192919857,8289843470847293235,3978774016122038327,13261836155458369335,3596104749379711792,3612454120808900407,2159525628064176990,3996841546084197271,4069126177618506523,830782707517327155,9269046781203718632,117492616030]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_12 : List (List Nat) := [[w10,w4,w6,w0,w1,w3],[w10,w23,w4,w0,w1,w3],[w10,w4,w2,w13,w0,w1,w3],[w10,w15,w4,w2,w0,w1,w3],[w10,w4,w2,w0,w1,w3,w11],[w22,w10,w4,w2,w0,w1,w3],[w73,w10,w4,w2,w0,w1,w3],[w4,w347,w2,w0,w1,w3],[w348,w4,w2,w0,w1,w3],[w29,w4,w2,w0,w1,w3,w118],[w4,w2,w0,w1,w3,w118],[w349,w4,w2,w0,w1,w3],[w29,w4,w2,w119,w0,w1,w3],[w4,w2,w119,w0,w1,w3],[w29,w4,w67,w2,w0,w1,w3],[w29,w4,w6,w2,w0,w1,w3],[w16,w29,w4,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_12 : LevelN true s13_T 7 s13_d_7_12 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 1021 [4264730965711987507,9096358512596073790,4057235162464827618,2164857147382182323,2157236466697838107,1959544638456071052,803623183392661683,1977557113088969607,12691179072280277771,16076473244138343200,1968548789394388177,14419268533472730618,5425460187603108275,9369804015587422649,9465754944732422026,17417022716946528371,9714791619454582045,13603260242149357579,8409543540171577649,1953344108189824409,12746508255020943445,160752912630397329,12804632829127668512,17705814763104155777,16072814363978288232,839278879500371153,827267637075185259,17585261735522863963,12732629931897593117,13259162499398966775,3976875343869608112,9779515873933785015,11321477428341159947,17345763616428358427,12474398685570550301,11581107054488073095,12733940625647778315,9275340129239937205,10428234863761995192,3682697345052130195,1980407218960539650,13046394906874460211,10646757687979730609,4269894471384648523,796604261983783691,3321423918875417355,3104969240073625114,1491132454559461761,8248362101005979979,12153149035887358578,8994215222637436523,5438510165914728305,16149488144133747895,16455738417333354049,8482348996133679217,2315026131414616894,9448137739493472112,536059315033411163,12218089910313847304,13222852979094953990,3924719358671522672,9694098827798591095,15933161838161070184,12819297780366742246,8590606905434534258,16674429687560894840,7343293399084048001,8506028864521570078,2843754297411722104,16660838818297552896,6564870618171537281,4806474881456375927,9314205077454577473,16441503163747444896,12735106040739428146,4068799353785355120,10685710083243394148,16467491776641075063,3690484628036338610,13189769297980078487,9465215331748487728,3707363487458046835,10511180696605383479,8534804097369101173,2449997176854557236,1959544692351562547,2159250859596411763,9443518399014708024,3690461470041780659,3611889406846923191,30924026679]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_13 : List (List Nat) := [[w29,w4,w2,w0,w1,w3,w11],[w18,w29,w4,w2,w0,w1,w3],[w29,w4,w2,w0,w58,w1,w3],[w73,w29,w4,w2,w0,w1,w3],[w4,w2,w0,w69,w1,w3],[w110,w4,w2,w0,w1,w3],[w4,w2,w0,w1,w3,w350],[w351,w4,w2,w0,w1,w3],[w4,w67,w2,w0,w1,w3,w11],[w22,w4,w67,w2,w0,w1,w3],[w4,w2,w0,w185,w1,w3],[w4,w186,w2,w0,w1,w3],[w4,w2,w0,w1,w3,w187],[w4,w2,w188,w0,w1,w3],[w61,w4,w2,w28,w0,w1,w3],[w61,w4,w2,w0,w1,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_13 : LevelN true s13_T 7 s13_d_7_13 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 958 [9635552044709882024,144866768883254406,801224805670456200,12889828928955723960,16105075151895377329,3995716102486961777,9982375572303558667,5217520798193421194,830272569311103912,1953167350319986056,8122028751299393943,16097470993885927691,801652838031388113,13092439864752152330,16275740066078732465,13092163908724591492,6574014733067792609,8295633225277356347,1953167007511066679,13338284667432253109,17560761342375531700,12733278915388710885,5959763327454327217,8877533108658052757,8481601324959619891,11041821954163815401,7934768280024087307,835781929418811659,2203398658490066868,4001312699000443573,7532438926673570123,6872305146276432008,12901460436531557205,16827850511369125520,5958796005316582993,3596418081227090773,10909041518047540067,7967068429180134942,6076118518506035531,4950347879603102175,4948925976555501383,6796751298482510212,10426689885984608745,16470703877637026590,363396751920086673,6781848952263871237,7245178605548342027,17346011326795790662,12733277846749822493,13092158424337561392,5443809151716987104,17344973603716029195,8481290797952065053,13333763435624587743,822934674909926580,795850834116130846,818260154257181576,16504297745089780491,17677166564414411446,3582457061297181958,13194208341761569975,11067514409918589297,7040845036540705099,16513386272398414875,13202396163666681495,11046086011489110900,16823063883748501640,2198857717699547569,1006085377059869161,1969528057504130445,8315745492078784951,7386719357859477067,11066671300463163014,2158443765366888779,6133502355008828687,4951483620277673797,8593406238612212595,10971967099270350708,4508635865567284121,12806417697280014010,6583005371068813744,13042618397404213432,13092165564434002000,11027923828026487008,12012993625540201227,7208868306067413851,17418068921102223686,12704744458568806173,12733284969211803056,10109337311332327605,5987147]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_14 : List (List Nat) := [[w22,w61,w4,w2,w0,w1,w3],[w18,w61,w4,w2,w0,w1,w3],[w4,w2,w49,w0,w1,w3],[w6,w2,w49,w0,w1,w3],[w2,w49,w0,w1,w3],[w78,w6,w2,w0,w1,w3],[w16,w4,w6,w0,w1,w3],[w16,w4,w2,w0,w1,w3],[w4,w6,w2,w0,w14,w1,w3],[w4,w2,w0,w14,w1,w3],[w30,w4,w6,w2,w0,w1,w3],[w30,w4,w2,w0,w1,w3],[w23,w4,w6,w2,w0,w1],[w23,w4,w2,w0,w1,w3],[w4,w6,w2,w0,w1,w46],[w4,w6,w0,w1,w3,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_14 : LevelN true s13_T 7 s13_d_7_14 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 885 [10788403151212231064,1960674936048910425,13442219682039401227,830269509731067574,13092160752167838731,835770355035452848,51115244410641179,12901536883461655296,11578958375011532977,13293354517849074539,16192042514426249392,1314508005782369713,1445956819889492497,3652719649475334673,1231756703908901426,1448211506878026002,5454336043410174251,3689206956287214694,3689839935662322143,3328779438269870875,5035620543889768927,3883261880521380900,2607637167772545553,17378021731836436769,7730131750962814749,3679214621306864747,16477899473023087395,3835434348033556017,16363815176598926235,3617338562761057094,3778019748893371198,3595124795454644798,3545093074107610238,10629396286134233905,16293521196527072435,5468254103202570821,17519924371893001755,16299151513378504477,4175363925245730626,17528884074935611871,16410404687232333853,12618510293953274690,3982381507790626587,1707623892232381218,9651806783431111346,5359810415123452916,8625307881970039603,12905963804173655859,12817734861002585136,17428724876737754183,16076525876732243455,17760864973828174082,2171925908645539613,4071780958980403679,3617591656594006973,1005467252778398175,12818263915404412062,4747788094395325233,9331883630816598835,4264689183291355947,7527934227266443315,5344121188985817224,9455451679758290426,1983909351214226232,16079952135767475688,16660841092792349186,4012203563671838261,1661009619035495246,8636529643805682551,8206569296335705991,3739115798271230839,3708489389113914231,8494736966987920308,16103433156666729267,1977985332979577602,144680551334668062,8534917537320682498,7225875257914245984,2180782021359698655,8522532608133199430,209767]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_15 : List (List Nat) := [[w4,w6,w2,w13,w0,w1,w3],[w15,w4,w6,w2,w0,w1,w3],[w4,w6,w2,w0,w1,w3,w11],[w22,w4,w6,w2,w0,w1,w3],[w352,w4,w2,w0,w1,w3],[w16,w4,w2,w0,w1,w46],[w23,w4,w0,w1,w3,w46],[w4,w2,w13,w0,w1,w3,w46],[w15,w4,w2,w0,w1,w3,w46],[w4,w2,w353,w0,w1,w3],[w197,w4,w2,w0,w1,w3],[w4,w354,w2,w0,w1,w3],[w4,w6,w2,w0,w1,w3],[w16,w4,w2,w0,w38,w1,w3],[w4,w2,w0,w38,w1,w3],[w16,w4,w2,w83,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_15 : LevelN true s13_T 7 s13_d_7_15 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 931 [1968553932266519477,13001676323620527035,16121509635880498099,17428800341815276802,5425460187603108285,12925381489686983097,2169392646009976625,4304049379190512571,10786602389661024795,12804212540132407579,17428679574335930811,17562826591559818070,9347141978191248214,17560020457483448761,1998220663438646145,17610873776335250446,5208334233747211302,5724125662118392923,5131348642321686717,7385953924469089380,3311379378805519899,4914385556054958992,11864368611122176438,2159586268453037668,9358273572062397679,12817601211907989695,9300321431861663506,1590528856003228049,2819652358221409041,17636221654258886439,16383643314523448589,16366898387299281790,13220106080532437879,4747832145737965058,2829077633062594334,8308108618954829856,12807345391687972684,5536262810866266547,5519046396210812006,5185978650231376651,5446199732989865464,3602916749021598905,10693318841904247671,795830465800288523,12948329163149068399,8899601947527537585,8575330555251103672,729162588114922368,8324749432663509514,8121973031728347015,9842700019022962294,6969470386036029544,865499341176660150,801204275524602721,13020105193839884147,536069863662422928,51240566260106758,824359991678564107,16103658603951908619,7352983041712044096,16222776347665228043,1734187883655532837,1807264286583624209,3617008644033417515,7832236650941063730,12910468897130591070,4775045010194379058,4049639310556783789,13633367186515118905,2548546876746188515,206952522179359523,7141356281360736061,12913630143309636834,2464708428735865265,2408065870957294115,4176568252176100139,2158129889297178098,3967141252205064974,17344321977974895387,1360069692633636909,16576361742594060720,12805055049204887729,810848488170166196,15000913334799375206,1954066370869279151,16366885846737367475,1953233358722642790,102]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_16 : List (List Nat) := [[w4,w2,w83,w0,w1,w3],[w4,w2,w0,w1,w3,w46],[w16,w23,w4,w2,w0,w1],[w16,w23,w4,w0,w1,w3],[w16,w4,w2,w13,w0,w1,w3],[w16,w15,w4,w2,w0,w1,w3],[w23,w40,w2,w0,w1,w3],[w4,w40,w2,w0,w1,w3],[w40,w2,w0,w1,w3],[w23,w198,w2,w0,w1,w3],[w23,w4,w2,w0,w47,w1,w3],[w4,w2,w0,w47,w1,w3],[w23,w4,w84,w2,w0,w1,w3],[w4,w84,w2,w0,w1,w3],[w23,w4,w2,w13,w0,w1,w3],[w15,w23,w4,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_16 : LevelN true s13_T 7 s13_d_7_16 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 990 [16724165051484221987,4225146083550570529,1961374276384929667,5443025879908626867,3351953034556572856,8294335338454091867,5053043188579828279,8319119480033735351,1953380462780232563,7368085697854858445,17811231539418855796,3543755076820742189,3882699045608042983,2540080717511924574,7162480439438024752,5136152259373164387,4485620551211234119,2002788898028854075,1360028931883905461,206914385551235892,12806416665403272703,12691193029203177700,18210090399477764860,12948660055572697389,12745666771717763505,12924023729762188476,1953244734337653553,13266226887949529528,3602928981164903317,12999149653142385527,12745675939122222844,17575063381795257523,13220159673408643373,16654361950011750259,5253179715772247554,1662127458878758459,1295929620856699921,12759096940412605361,3310446447565410578,4724640036338864513,8246779701908673201,7267467551963227940,1806751690679280710,4700380403957633759,824359989995287217,3312035924815409335,1359870740319303473,537172364017494861,6316148811432716045,144932432128735671,16648433930600579586,1359813815408933704,1359909508064675702,5132823432535400319,8318350234623279623,12949946927615619959,235387510999725123,12754961399735242871,2157294843822408375,826141479333240192,13189766984804535159,16069456937398006896,4909537085682331938,13349282772601200507,17760864973828109491,537119381281845805,18379998744456663775,12819480043984509725,8305771317987588981,12804212816042199838,4269947958158705715,8077253766932874299,12320705365965662215,8590765219338810244,9692742026152085895,8613267456975668360,6570337389648066315,18281154623432835816,10938464307204833581,4283969234146276281,12764009494375282841,11041434627714089907,4268007283165436699,11033246292422155123,12804773551084392927,12949087269728399795,4277178931749958065,8295633225277225307,13062237977476537143,4275388549356715443,4268042652688300237,13668901753436476856,13029441114404533181,122637043190838193]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_17 : List (List Nat) := [[w23,w4,w2,w0,w1,w3,w11],[w22,w23,w4,w2,w0,w1,w3],[w4,w2,w0,w34,w1,w3],[w4,w0,w34,w1,w3],[w70,w4,w2,w0,w1,w3],[w70,w4,w0,w1,w3],[w4,w2,w0,w1,w3,w75],[w111,w4,w2,w0,w1,w3],[w4,w2,w13,w0,w1,w3,w11],[w18,w4,w2,w13,w0,w1,w3],[w4,w2,w355,w0,w1,w3],[w4,w356,w2,w0,w1,w3],[w4,w2,w0,w1,w3,w357],[w4,w2,w0,w358,w1,w3],[w15,w4,w2,w0,w1,w3,w11],[w15,w18,w4,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_17 : LevelN true s13_T 7 s13_d_7_17 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 941 [9546371473103828548,7566855945670313396,4903216157556745286,4919694918214382406,4879117372850304571,8602754908051862630,4927982646035788647,3615819187085405028,16088096212112487556,6216170645231811729,6133503924987308974,8601063812047000912,8503604759692408553,13220118207606742903,3312523067692847988,8392902896776309122,6133504553818486391,16815629532384286159,2205113311025094529,10935353387078515004,2187943336542909726,12912791323527424811,3905528612787034516,6147612854777173043,3884780412292952883,9275197039400127283,3843226544047778059,806341277283881439,16813444424231981541,6796469548534128513,12890799797058228713,16134460092449510738,7162802783218403025,9684067857826586263,11066666899846284875,3665741335913666123,3779773754682056272,10716765337925600440,17606068381026543947,2204524161649697309,9505208222598730212,2512879237769853098,10314051840586735495,13006144327003217400,9549467087489150449,13275273083758328635,6578515203474174403,6530838345746319435,14428155772287185333,5425530556349383608,3312577539430058121,12646310113761425538,7519754110762016647,6573997870352283720,2203356616992142053,10906344430220169301,11058390374693398334,8603976762512872633,6148175584215544297,10760519344885065003,13373847335297299353,3693852620534401940,1954159693518811995,6133504553818120377,16552226944241573462,16822693339377049233,5433703685523451489,7951555167077578473,3121756791859598635,4746993385088346453,13007209493837334339,6576545947223541828,13442845461305726020,6582867904768485046,10706661993796187272,11478368455490844235,12805903840578326991,13284358552575406519,5447025938912740789,6578515063487182009,12012993888495692107,13008747970252462859,16135055323117804389,8299555449409353266,12746512653069523771,13237121322824796563,1609940669586309]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_18 : List (List Nat) := [[w4,w2,w0,w115,w1,w3],[w2,w28,w0,w115,w1,w3],[w2,w0,w115,w1,w3],[w359,w2,w28,w0,w1,w3],[w4,w2,w0,w360,w1,w3],[w361,w4,w2,w0,w1,w3],[w22,w4,w2,w28,w1,w3],[w22,w4,w2,w0,w1,w3],[w18,w4,w2,w28,w0,w1],[w18,w4,w2,w0,w1,w3],[w4,w2,w28,w0,w1,w3,w11],[w4,w2,w28,w0,w1,w11],[w4,w2,w28,w1,w3,w11],[w362,w4,w2,w0,w1,w3],[w4,w80,w2,w0,w1,w3,w11],[w4,w80,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_18 : LevelN true s13_T 7 s13_d_7_18 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 823 [16258295375817937153,1270315541061505443,18542657495203848,9982935221028984852,1448211506878026890,9261798208400699691,9359638958690265099,9635601329472846382,9791985170545895496,288423937460699312,7747801437258744939,12975638170591435336,11666712868541843126,12963655557386069022,9838597522893717984,16653820937890187397,104347051524358273,832735420906210334,13284355761467454583,10901935654846335877,12916518020439308103,9454027462300217650,3707363625971004307,802799791305253699,9538115706628748322,4733762904866797595,11810723713551350504,9359638958688166942,9419305112733672510,10029297049855293571,16890901605573691678,2199069891412762241,5181468768127900427,16466429865576253028,16192103253644156577,4905701012271304321,5063229555841706795,12014065079108782921,9503839477496981611,9635484671051041547,7749150026894706779,5367433843456902794,795879340180105802,6595663175078929992,9635595636191823288,7328594938101360731,16899858094117958367,818260257899445889,16099957668997106523,5225779655410055986,12008203776574021467,12007692177204438150,9360202143828034694,5052561812359472260,12768005607974798310,5410144289429722642,135436816182587793,1007291195528930017,16620150586379193029,6560482948265944610,827384747383856139,6968869671021196006,7040920907773063903,3680332810795836955,17573927694849159986,10613634892706296663,4008730555405525811,821356205974959726,1795611]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_19 : List (List Nat) := [[w44,w4,w2,w0,w1,w3,w11],[w44,w4,w2,w0,w1,w3],[w22,w4,w2,w0,w1,w11],[w18,w4,w2,w0,w1,w3,w11],[w18,w4,w2,w1,w3,w11],[w4,w2,w0,w58,w1,w3,w11],[w4,w2,w0,w21,w1,w3,w11],[w4,w2,w0,w21,w3,w11],[w4,w2,w0,w21,w3],[w200,w4,w2,w0,w3,w11],[w4,w363,w2,w0,w1,w3],[w22,w4,w2,w39,w0,w1,w3],[w22,w4,w39,w0,w1,w3],[w4,w2,w39,w0,w1,w3],[w4,w39,w0,w1,w3],[w22,w4,w43,w2,w0,w1,w3],[w22,w4,w43,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_19 : LevelN true s13_T 7 s13_d_7_19 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 790 [13092465802104710762,6930586143566479813,17755008807423424432,7008409576611947309,3759932649861432031,17575063837071292262,5437172510241577757,12538838537965369239,16685025119278293471,16128231594194237286,9274706794706416946,6818986529092141566,5648613574841840104,4662363912267019844,12007794964865201243,4936477014688456886,7329155681970533960,6801198506960259131,2189281711565464548,5362457048921301476,4661423961912141382,12809512464683506532,7329120511538381891,7226980774045979716,4818582656428960362,3310647965663740085,2038014626488084211,7377941165300747387,13360295964034418788,7374193934721256549,2026089832140206559,17502708287134909151,8871005145780323373,3311243945731062668,6797733161628591684,17795223249378169321,10583986465203266015,16817054494885076766,2203459644957076977,13314251032698973030,7619218203875369445,16598996621348739942,16598969990467445170,16258805569884677043,3105250733840339365,1807264286583624369,6775666200704782635,9980119601925105832,3510701242382317342,9972634683814819976,2187375587278871358,12143965777166878308,9634299883242577800,4513143519942564744,16725913705260821158,8174797496724696679,16581679747617527595,8609424395384397424,3312247285684822495,8590466237940070304,7455488831080675223,6967271381893757047,11574436449645691062,17834525133001399792,16101977889787325725,17899657348867586562,9981584720936281133,9524533460887604098,7740467749754876904,6560437386047284714,7327556364235458148,9811242045651060766,9836340871106675423,11666762467776039003,12733277799619143230,199311760997]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_20 : List (List Nat) := [[w4,w43,w2,w0,w1,w3],[w4,w43,w0,w1,w3],[w4,w2,w28,w0,w1,w3],[w4,w2,w0,w1,w3,w11],[w22,w18,w4,w2,w0,w1,w3],[w22,w18,w4,w2,w0,w1],[w22,w18,w4,w2,w1,w3],[w22,w4,w2,w0,w58,w1,w3],[w18,w4,w56,w2,w0,w1,w3],[w18,w56,w2,w0,w1,w3],[w4,w56,w2,w0,w1,w3],[w56,w2,w0,w1,w3],[w18,w364,w2,w0,w1,w3],[w4,w2,w147,w0,w1,w3],[w4,w137,w2,w0,w1,w3],[w2,w0,w1,w365,w3],[w4,w2,w0,w1,w366,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_20 : LevelN true s13_T 7 s13_d_7_20 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 967 [12910479014697710259,2892018162339098930,4049641230204799806,3690193265467018041,3690756230136935223,807048351734510363,13141979493710922168,9503771634623705649,17482118499607980074,1961384303652112157,7519746630287241651,9419312300543750328,11666601409859059073,2199871561044059166,13279858690353274379,2180279072981551492,11989825113792473706,13238355481302579782,3910923879066569600,9549983639722669686,10829865630319394376,9814152012156855478,831094648468966026,13421932347393607691,6577578397802341446,11650612436989937076,6594508213986231460,16107201464280974776,3313047237498371906,13008226084478166021,2198295509883050821,16088619185043364619,9693550037581860402,12008468699209942598,7306621883700166214,4903042747246440630,7587240893218196550,14935737683482986052,5213906558828364874,5640270780762970971,4662356099725042705,822763581538057030,4281581203563969643,13152394060477097067,4937146319390849927,12989511916077204554,4878599317688333376,8893338688368085828,16191536234536581995,373221405715275333,8939944400778040036,1418934582158803217,8147347151770424337,1806701546949488913,1346905128880615755,7272086043653070337,10804553389472900170,7722288060864736753,4614782999270043947,3311187728986490544,4919820528345592931,7224411796948684156,11581644456025764948,838764900421659147,4297483108558617099,13193061111901233892,5653155526957990258,8589181713879103243,8751821510676017335,4268061344381761396,795804573385568991,16293514595695536948,3718552599740330565,8301140489389970291,1972083651301819187,12988575612982215395,2184783483414200753,7740352836882688772,5959717326480027284,2185008146631747950,8392151625881834832,12732814340700367134,8208174918856710464,20253734731]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_21 : List (List Nat) := [[w191,w4,w2,w0,w1,w3],[w4,w2,w0,w1,w79,w3],[w112,w4,w2,w0,w1,w3],[w4,w2,w194,w0,w1,w3],[w4,w193,w2,w0,w1,w3],[w4,w2,w0,w367,w1,w3],[w4,w2,w368,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_21 : LevelN true s13_T 7 s13_d_7_21 := levelStep_fast (nl := 504) (nx := s13_x_6) (decHints s13_P 438 [16083262024287408821,10716679911360377426,16815971187287083833,4517637312796996945,5267837810919074099,13051033581459344139,6166868189522908498,16094470866506068149,17513223186829710561,10105677389020738861,5417430428928983785,7472795725219543449,4047379622886328411,11046086011489122424,2203919705243550904,13970034469295480661,4509241269883078784,13066397509267047144,11066845140670299730,7054676162733011431,11067442508571572343,8410273788470802763,3121532251910381207,16513383397455688533,3718167159865941657,10716765577086840307,3707389607972936011,3702860395308106207,7949391052451552915,4275357047944729899,4265953072715773269,4280173498434532279,10716765267496908521,4878724731338725707,8443677921069912553,4275357041812001461,16798012659122537813,10716679520443065265,9817447535462811785,24476485766]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := ((((s13_d_7_0 ++ s13_d_7_1) ++ (s13_d_7_2 ++ (s13_d_7_3 ++ s13_d_7_4))) ++ ((s13_d_7_5 ++ (s13_d_7_6 ++ s13_d_7_7)) ++ (s13_d_7_8 ++ (s13_d_7_9 ++ s13_d_7_10)))) ++ (((s13_d_7_11 ++ s13_d_7_12) ++ (s13_d_7_13 ++ (s13_d_7_14 ++ s13_d_7_15))) ++ ((s13_d_7_16 ++ (s13_d_7_17 ++ s13_d_7_18)) ++ (s13_d_7_19 ++ (s13_d_7_20 ++ s13_d_7_21)))))
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_0 s13_l_7_1) (LevelN_append s13_l_7_2 (LevelN_append s13_l_7_3 s13_l_7_4))) (LevelN_append (LevelN_append s13_l_7_5 (LevelN_append s13_l_7_6 s13_l_7_7)) (LevelN_append s13_l_7_8 (LevelN_append s13_l_7_9 s13_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_11 s13_l_7_12) (LevelN_append s13_l_7_13 (LevelN_append s13_l_7_14 s13_l_7_15))) (LevelN_append (LevelN_append s13_l_7_16 (LevelN_append s13_l_7_17 s13_l_7_18)) (LevelN_append s13_l_7_19 (LevelN_append s13_l_7_20 s13_l_7_21)))))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 339 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := [[w4,w2,w32,w0,w1,w3],[w72,w4,w2,w0,w1,w3],[w4,w2,w0,w51,w1,w3],[w57,w4,w2,w0,w1,w3],[w50,w4,w2,w0,w1,w3],[w4,w2,w0,w1,w3,w5],[w2,w0,w1,w3,w5],[w24,w2,w0,w1,w3],[w120,w4,w2,w0,w1,w3],[w4,w27,w2,w0,w1,w3],[w4,w2,w0,w8,w1,w3],[w10,w4,w2,w0,w1,w3],[w29,w4,w2,w0,w1,w3],[w4,w67,w2,w0,w1,w3],[w61,w4,w2,w0,w1,w3],[w4,w6,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelN true s13_T 8 s13_d_8_0 := levelStep_fast (nl := 339) (nx := s13_x_7) (decHints s13_P 1044 [3326820005361565227,3165233580505705293,2851045000097198654,17506231660938666231,17479960149678731505,17721930499322081584,13164056196453225741,4407850916240905686,7860206045993442859,6102741551901044799,15471851614145744665,3103537469821346495,3468320725943911182,7740292830068077808,13262958151236760843,3110717604881298098,6845667080652634655,16070456387126824720,17658098496698146384,1824344493757490445,12470205957845334603,16505118050687589407,17376558676218220331,5430097663822524592,17423009361912485041,16335913413335018465,9287187139528458483,7711076624251766256,7735072576603970384,11362469240254936501,6888706977868382105,9194545451596047029,16336758044598907579,4543616859649520819,7713680029863403268,10439180572515493040,17357645718205097150,8642656973936798481,16336630687766154795,17354620198428865013,6982820499059396691,8138357409676527423,17755511146972313584,16281023861577367443,1799558334854331199,12767505986035060783,6856996719636308660,4603787947434365946,1005304461927592703,928009046918844363,10328148466830786316,5978405179485046261,17350556857739321100,16568778087765838891,16354106223118119871,1007837676722675247,18001133306223195533,17717994145080328027,6985617327779687394,17081573879326772720,17740226476352356849,18314896459334849915,5767704507496472320,13061124329364017328,2500418519395750835,3063329764638666383,3188504496723598120,10734603436263781311,4114965374225168431,832026416344248479,11239383566472962271,12905963804528490227,13278573623250520880,13548921266692534448,17306060199868500928,2517718950364323597,13809440400169983932,17883643965842876153,8010205052771417974,18415050632776097656,13811861605921140505,11498991288171092988,8409543224829168501,17771051305528204793,8790955519798898717,13843487096972562236,16079772479102190047,80488027280031489,12806320968231941743,2157427215507868468,3824082798044377905,17445577572713702178,3510079969434006149,16096179466797511535,17658035467257247505,833480336023555571,2157701078024253619,795796816785247169,152542031782399771,1233413931006996727,8409831770171610360,14925525073018837835,441879782242295669,11957233622552969335,2159317113162986746,8561203382353780577,13284360827373746011,8024282033084538757,6798626437255108027,1030010798767152715,5472469455072590233,14959146181166994617,12939937628177481527,788325530709199664,11049911066337261775,10678562042126054073,17985489688947974041,5901041407366896028,10716064013538888693,14924449166927801931,5416416593977744890,3593816409548960542,17453154116358318894,12840873650540196496,18320616853976416033,14961788587132383987,3693478515634642749,13345645497958660255,17076927721839998129,13400761816639810035,10672967956647588275,12806620920021295859,4746728165210332657,1135719501]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := [[w4,w2,w0,w1,w3,w46],[w16,w4,w2,w0,w1,w3],[w23,w4,w2,w0,w1,w3],[w4,w2,w13,w0,w1,w3],[w15,w4,w2,w0,w1,w3],[w4,w2,w28,w0,w1,w3],[w4,w2,w0,w1,w3,w11],[w22,w4,w2,w0,w1,w3],[w18,w4,w2,w0,w1,w3],[w4,w2,w0,w58,w1,w3],[w73,w4,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelN true s13_T 8 s13_d_8_1 := levelStep_fast (nl := 339) (nx := s13_x_7) (decHints s13_P 800 [3388402392583505776,3131144626182844259,13189759865165454832,5401667659644210032,1521648569817740535,12733471315430723021,840474839972388336,13227266402940113375,12919417548255050100,17522141721487597346,16101808996930138018,16110816176096884817,7573729888045709905,2788346248239641775,357824387336286827,3719747271375397199,12639967194673527967,2160973417734336692,13141714071023459301,440772407934214320,17361648306596438495,8886129508112608106,18428587216606198175,8409268851625125405,1112489152500808523,12753085566358450290,13010070290691982339,824360066734604144,14203773487079583559,16085515941298655711,4951177801561491809,3140577638936230715,6188215620085081497,11340591199445555605,3425444234304315871,4746545842238270713,9664160002995461626,10408346064548077131,12896220143414271897,3139541899735932408,10696576440666265945,11046082922538983321,16534717514771799545,17705151088645235893,2157757165682679702,7052625050453794740,13290649558058767545,13403268974055464437,18118508684743682944,17882623269031036701,4561776598907004993,12727036882051549432,11497533576491507184,12461659939540807049,13366824392739303604,2160653913341789365,2158492917730490424,6578685173901131608,7401221126521316411,7375759590801454699,17834781614430811691,791964829987159878,7405076643424734348,7602603421689602527,16116164200654399135,17902335788523387777,14192557618918017053,5708345479215249439,10417353207200620029,14511924187006865887,10110308442874311864,10085859392349788715,17839285241558438367,12186170571652462647,16138359857403892191,7591744630219705745,12135976942585117775,13809531150892710538,13094444081614682214,2159033201063042549,14192802822252509366,7361729494820321199,17627615857208374363,17853147736050719261,16072091376991042077,2277165481435547809,4950504162516260088,853746573325712203,9797512130214984797,17960160223104285564,13744717012307770456,811403345650248176,8205342171606152203,9185932907900579657,3140668394101312244,5447433133456095577,17344863354678797497,11214490398030236537,795802209783423455,11430663197361674644,16138682198999667897,5425594985691693729,2159925908840223417,1953992251474024954,5901045144259262873,8022411904290802526,4259925546702408949,5421038980567874406,189625]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := (s13_d_8_0 ++ s13_d_8_1)
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := (LevelN_append s13_l_8_0 s13_l_8_1)
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 27 = s13_d_8.length := rfl
def s13_d_9 : List (List Nat) := [[w4,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 27) (nx := s13_x_8) (decHints s13_P 42 [17089996389035490603,2243059491067874091,17514412085929374393,14996788073704869696,17632919467270926549,13823534200091918083,4919796]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def s14_T : Nat := 1663903041328734204
def s14_R : List Nat := [0,1,2,3,4,5]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (4294967295,10,[3,1,2,0,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(4294967295,10,[3,1,2,0,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,4,5,8,9,12,14,16,28,42,49,50],[0,13,21,30,34,37,51,54])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,16,32,256,512,4096,16384,65536,268435456,4398046511104,562949953421312,1125899906842624]
def s14_QM : List Nat := [1,8192,2097152,1073741824,17179869184,137438953472,2251799813685248,18014398509481984]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 12 8 256 (ofL [72340172838076673,269488144]) (ofL [1152921504606846975,68719476735]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_10 : List (List Nat) := [[w4,w2,w0,w1,w3,w369]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_10 : LevelN true s14_T 10 s14_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [200672]) s14_cfg (LevelN_nil true s14_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 11 := lowSearch s14_B s14_l_10 (by decide +kernel)

def T_raw : Nat := 16782841032380817411
def wit : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s14_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 34) (p3 := 42) (by decide +kernel) (by decide +kernel) s14_B (by change LowN true s14_R s14_T 11; exact s14_L) h hlt

end PEqualNP.Outside.V_meta_130299__k13

theorem PEqualNP.Outside.V_meta_130299__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16782841032380817411 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16782841032380817411 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130299__k13.upper, PEqualNP.Outside.V_meta_130299__k13.lower⟩
