import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127875__k14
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
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 71776119077928960
def w5 : Nat := 12295108391841366000
def w6 : Nat := 17361376567555522560
def w7 : Nat := 6148820867675914240
def w8 : Nat := 14754017507706719424
def w9 : Nat := 18420003886491303920
def w10 : Nat := 18446462603027742720
def w11 : Nat := 1085086035472220160
def w12 : Nat := 11574515958619894000
def w13 : Nat := 12286100986426097600
def w14 : Nat := 18429010879589711808
def w15 : Nat := 18226345803934399728
def w16 : Nat := 3692670220326862848
def w17 : Nat := 18446687728033582272
def w18 : Nat := 18442521884633399280
def w19 : Nat := 12303552709864128512
def w20 : Nat := 18428729679490842624
def w21 : Nat := 12295089631424212704
def w22 : Nat := 12297904441321516782
def w23 : Nat := 6148895909344527424
def w24 : Nat := 12297904424141647594
def w25 : Nat := 14771750431243619520
def w26 : Nat := 9838338564826909900
def w27 : Nat := 14757170082422194176
def w28 : Nat := 15987159432502824140
def w29 : Nat := 18413248332429852620
def w30 : Nat := 38281473014890700
def w31 : Nat := 18432388630850633676
def w32 : Nat := 57421771435671756
def w33 : Nat := 3689292520605548544
def w34 : Nat := 6845487927871409920
def w35 : Nat := 14719113785952750592
def w36 : Nat := 18374686483949813760
def w37 : Nat := 18398892232440938240
def w38 : Nat := 12250071364765024000
def w39 : Nat := 4539697694678990592
def w40 : Nat := 4557361348983324672
def w41 : Nat := 13889313184910721216
def w42 : Nat := 12153241756550888700
def w43 : Nat := 18229445395933298688
def w44 : Nat := 14974187289516638208
def w45 : Nat := 15948877959487933440
def w46 : Nat := 3526372316402430192
def w47 : Nat := 3746713415867891712
def w48 : Nat := 14699973487531969536
def w49 : Nat := 12288352837779914700
def w50 : Nat := 17348130476094714048
def w51 : Nat := 1084258154755919628
def w52 : Nat := 18432107379212156928
def w53 : Nat := 57420895262343168
def w54 : Nat := 8598835140628919040
def w55 : Nat := 14771525306237779968
def w56 : Nat := 18432387754677305088
def w57 : Nat := 1152640029898506240
def w58 : Nat := 3688504376926679856
def w59 : Nat := 18442240478376099840
def w60 : Nat := 6869413300897386240
def w61 : Nat := 17365598692207165440
def w62 : Nat := 1080880403494997760
def w63 : Nat := 18442520853841248000
def w64 : Nat := 13889326430589865164
def w65 : Nat := 14699974363705298124
def w66 : Nat := 6143003626529903936
def w67 : Nat := 281200098869184
def w68 : Nat := 4557430618215890688
def w69 : Nat := 14757394382794312704
def w70 : Nat := 13907046108447621312
def w71 : Nat := 6076481798644432896
def w72 : Nat := 14771749606609898496
def w73 : Nat := 6144035793070718976
def w74 : Nat := 6076570103172059216
def w75 : Nat := 6144129251559101696
def w76 : Nat := 6147507294877799760
def w77 : Nat := 14753792382700879872
def w78 : Nat := 3688729501932519408
def w79 : Nat := 18442296759627559728
def w80 : Nat := 225176545447116
def w81 : Nat := 225125005839552
def w82 : Nat := 6147413492792033280
def w83 : Nat := 3602876266761420
def w84 : Nat := 16204198715729174752
def w85 : Nat := 1012762419733073422
def w86 : Nat := 17216698429492559872
def w87 : Nat := 17721934948970067440
def w88 : Nat := 11596945995831746800
def w89 : Nat := 12321567108377804800
def w90 : Nat := 12297641735351828480
def w91 : Nat := 14757320200119158920
def w92 : Nat := 71776849222369450
def w93 : Nat := 17723336826295808240
def w94 : Nat := 18229723555195321596
def w95 : Nat := 868082074056920076
def w96 : Nat := 3472328296227680304
def w97 : Nat := 3674993371882992384
def w98 : Nat := 17294086455919964160
def w99 : Nat := 67555025218437360
def w100 : Nat := 18446742978492890880
def w101 : Nat := 6076574518398440532
def w102 : Nat := 6144129543616877892
def w103 : Nat := 17216886076613765802
def w104 : Nat := 4919056694140731392
def w105 : Nat := 18229710309516177648
def w106 : Nat := 868068828377776128
def w107 : Nat := 6148895926524396612
def w108 : Nat := 17361588498421825728
def w109 : Nat := 1085099281151364108
def w110 : Nat := 18374910784321932288
def w111 : Nat := 71776995251257548
def w112 : Nat := 18374967735588290508
def w113 : Nat := 6148909172203540560
def w114 : Nat := 14757382013288497344
def w115 : Nat := 12297917687000660730
def w116 : Nat := 18374967890207113200
def w117 : Nat := 18374702976624234240
def w118 : Nat := 6148914326164296960
def w119 : Nat := 12297922840961417130
def w120 : Nat := 17361657973812822000
def w121 : Nat := 17361377598347673840
def w122 : Nat := 12321754755499010730
def w123 : Nat := 17216961135462248174
def w124 : Nat := 4919131752989213764
def w125 : Nat := 18085043209519168250
def w126 : Nat := 5787213827046133840
def w127 : Nat := 18422818335611355050
def w128 : Nat := 6124988953138320640
def w129 : Nat := 18446650250148948650
def w130 : Nat := 18446687779573189836
def w131 : Nat := 18446727516610621680
def w132 : Nat := 264913582878960
def w133 : Nat := 280375465148160
def w134 : Nat := 9838263505978427528
def w135 : Nat := 7378697629483820646
def w136 : Nat := 17506321826814554866
def w137 : Nat := 18384537154654240546
def w138 : Nat := 15046755950319947984
def w139 : Nat := 15924971278159633664
def w140 : Nat := 17651002172490708212
def w141 : Nat := 18394107449893519172
def w142 : Nat := 12731870419501494448
def w143 : Nat := 13474975696904305408
def w144 : Nat := 2459565876494606882
def w145 : Nat := 11574427654092267680
def w146 : Nat := 14902075604643794638
def w147 : Nat := 14178673876263027908
def w148 : Nat := 15914838024376868060
def w149 : Nat := 10127624197330734220
def w150 : Nat := 12587190073825341102
def w151 : Nat := 11719107999768421026
def w152 : Nat := 13455272147882261178
def w153 : Nat := 9982943851654580874
def w154 : Nat := 723401728380766730
def w155 : Nat := 3435973836
def w156 : Nat := 18446462603011031040
def w157 : Nat := 14757395258954219520
def w158 : Nat := 17072280789786094828
def w159 : Nat := 17072280789770567680
def w160 : Nat := 5497853135693827148
def w161 : Nat := 18446546492317256780
def w162 : Nat := 18446744073692774400
def w163 : Nat := 15046755950311526480
def w164 : Nat := 9982943851646159370
def w165 : Nat := 8608480567723294720
def w166 : Nat := 225176558816460
def w167 : Nat := 18446612720716908680
def w168 : Nat := 18446744069414584320
def w169 : Nat := 18446744073692839680
def w170 : Nat := 18446742978476179200
def w171 : Nat := 3689348814738554880
def w172 : Nat := 18446687779569847500
def w173 : Nat := 15987178197200404480
def w174 : Nat := 18446500132437500450
def w175 : Nat := 17005851681654631424
def w176 : Nat := 3974950124
def w177 : Nat := 260498371964140
def w178 : Nat := 18446723101382995180
def w179 : Nat := 12948890938003993344
def w180 : Nat := 18446744072417751808
def w181 : Nat := 12898506148373639936
def w182 : Nat := 18396162471486049356
def w183 : Nat := 2459715994191571626
def w184 : Nat := 3472540227093983472
def w185 : Nat := 12297829380182385186
def w186 : Nat := 17361641477904543792
def w187 : Nat := 18446546489314135116
def w188 : Nat := 12948890938003947520
def w189 : Nat := 83889306225740
def w190 : Nat := 3732415143318664140
def w191 : Nat := 12964935256505103340
def w192 : Nat := 1390507602412835660
def w193 : Nat := 3689517697150995660
def w194 : Nat := 17072196900484849824
def w195 : Nat := 12948953854991658220
def w196 : Nat := 1374526200899390540
def w197 : Nat := 3689348817318890700
def w198 : Nat := 12948890938975775980
def w199 : Nat := 1374463284883508300
def w200 : Nat := 11574427655372336364
def w201 : Nat := 16131858542889848012
def w202 : Nat := 9259542123278814412
def w203 : Nat := 6872295447290727500
def w204 : Nat := 11574511543398493420
def w205 : Nat := 4957412933946328268
def w206 : Nat := 5832250510525092080
def w207 : Nat := 6196747256688559308
def w208 : Nat := 12249977906276641280
def w209 : Nat := 12297679264767156770
def w210 : Nat := 4557430888794685440
def w211 : Nat := 18446674533889917120
def w212 : Nat := 14974415777468252160
def w213 : Nat := 18446515585730752560
def w214 : Nat := 2497847057451721386
def w215 : Nat := 14757432788394110702
def w216 : Nat := 14757245141261763652
def w217 : Nat := 14757448241687362812
def w218 : Nat := 14757183328088755212
def w219 : Nat := 768438411859724970
def w220 : Nat := 922126094231669964
def w221 : Nat := 1152654100208028876
def w222 : Nat := 17361429550259515440
def w223 : Nat := 9838263505969479680
def w224 : Nat := 2459565876503554730
def w225 : Nat := 13889313184898088960
def w226 : Nat := 3472328296240312560
def w227 : Nat := 15046755950322053360
def w228 : Nat := 9982943851656686250
def w229 : Nat := 14700010870927322624
def w230 : Nat := 3675142905464404736
def w231 : Nat := 17361606159325253840
def w232 : Nat := 12297794060659886730
def w233 : Nat := 47888859591746218
def w234 : Nat := 67607801776582896
def w235 : Nat := 14700026264090115072
def w236 : Nat := 3675204478115574528
def w237 : Nat := 2459565879930580718
def w238 : Nat := 12948834643879362688
def w239 : Nat := 9187201949576744012
def w240 : Nat := 17072055613240647712
def w241 : Nat := 2314885534254427372
def w242 : Nat := 18446744072837188608
def w243 : Nat := 18389041707765399552
def w244 : Nat := 18446744070270235392
def w245 : Nat := 14771750698387243008
def w246 : Nat := 18446744072850505728
def w247 : Nat := 3435921408
def w248 : Nat := 18446687775278235648
def w249 : Nat := 4294954188
def w250 : Nat := 18446744070273564672
def w251 : Nat := 18446462602168762368
def w252 : Nat := 18446462599591821312
def w253 : Nat := 71777214277877760
def w254 : Nat := 18446462598732840960
def w255 : Nat := 4294901760
def w256 : Nat := 18389322302270537472
def w257 : Nat := 14699973488387620608
def w258 : Nat := 57646071807790284
def w259 : Nat := 72057589742960640
def w260 : Nat := 14757170958595522764
def w261 : Nat := 57421774858276044
def w262 : Nat := 14757395258954271744
def w263 : Nat := 281470681808640
def w264 : Nat := 14699973487545339084
def w265 : Nat := 225179981368524
def w266 : Nat := 280379743338240
def w267 : Nat := 14757395258967588864
def w268 : Nat := 18374966859414896640
def w269 : Nat := 71777214294589440
def w270 : Nat := 14757170082422246604
def w271 : Nat := 12948693356635160576
def w272 : Nat := 18446744070694653004
def w273 : Nat := 15987178193777856768
def w274 : Nat := 18446744073374067712
def w275 : Nat := 18446744073389473792
def w276 : Nat := 3974889472
def w277 : Nat := 18446462599052853248
def w278 : Nat := 66688592875678956
def w279 : Nat := 17072279776173812736
def w280 : Nat := 17072280789770628096
def w281 : Nat := 17005851681670098156
def w282 : Nat := 260502331387116
def w283 : Nat := 17072280789786034176
def w284 : Nat := 17072020291429657836
def w285 : Nat := 5548237924044111872
def w286 : Nat := 18446546492328987724
def w287 : Nat := 18446744072429436928
def w288 : Nat := 3014852608
def w289 : Nat := 18446744073709486080
def w290 : Nat := 14757395255531667456
def w291 : Nat := 18446462600012890112
def w292 : Nat := 12948890935000825856
def w293 : Nat := 18446744072850558156
def w294 : Nat := 18432332555757604044
def w295 : Nat := 12948890169216578304
def w296 : Nat := 5548237925324180556
def w297 : Nat := 14771750701823216844
def w298 : Nat := 18446687778714209484
def w299 : Nat := 12948890938015678464
def w300 : Nat := 5498050717074345036
def w301 : Nat := 17050888365133589664
def w302 : Nat := 12943542831852598176
def w303 : Nat := 6872316418335970048
def w304 : Nat := 3689348813882916864
def w305 : Nat := 11595903641628503276
def w306 : Nat := 21475987536235596
def w307 : Nat := 6872316419611033600
def w308 : Nat := 17072280789781114016
def w309 : Nat := 5497853135688846336
def w310 : Nat := 18446639212076769440
def w311 : Nat := 17050888365138570476
def w312 : Nat := 11574511544673561836
def w313 : Nat := 83890581294156
def w314 : Nat := 17072280789786075296
def w315 : Nat := 5497853135693807616
def w316 : Nat := 14719114078010526788
def w317 : Nat := 17316604797659443280
def w318 : Nat := 3472328299663654140
def w319 : Nat := 14974415774045700864
def w320 : Nat := 2488276762212442760
def w321 : Nat := 9809552620260591650
def w322 : Nat := 3512861311358742720
def w323 : Nat := 13848780169779658800
def w324 : Nat := 187647132347050
def w325 : Nat := 264913598607600
def w326 : Nat := 12259548201515919906
def w327 : Nat := 17307597460963651632
def w328 : Nat := 2459678464767330440
def w329 : Nat := 9838150917705703970
def w330 : Nat := 3472487244377407680
def w331 : Nat := 13889154236760993840
def w332 : Nat := 2459565878212593800
def w333 : Nat := 9838263504260440610
def w334 : Nat := 3472328298653073600
def w335 : Nat := 13889313182485327920
def w336 : Nat := 12252792698994076170
def w337 : Nat := 14703351238792891404
def w338 : Nat := 17216961135460011212
def w339 : Nat := 4919131752998161612
def w340 : Nat := 2459565876492369920
def w341 : Nat := 9838263505980664490
def w342 : Nat := 3472328296224522240
def w343 : Nat := 13889313184913879280
def w344 : Nat := 18229723555192163532
def w345 : Nat := 868082074069552332
def w346 : Nat := 15046755400564133968
def w347 : Nat := 9982943301898766858
def w348 : Nat := 15046755950311559248
def w349 : Nat := 9982943851646192138
def w350 : Nat := 150117705877640
def w351 : Nat := 211930878886080
def w352 : Nat := 12297791853046565000
def w353 : Nat := 37529426469410
def w354 : Nat := 17361588498418680000
def w355 : Nat := 52982719721520
def w356 : Nat := 15046755950319915088
def w357 : Nat := 9982943851654547978
def w358 : Nat := 9259542123273814144
def w359 : Nat := 8102099357864587376
def w360 : Nat := 18374836017531226112
def w361 : Nat := 71776703193481352
def w362 : Nat := 8608349214746279936
def w363 : Nat := 18446744071705233544
def w364 : Nat := 18408462892744638208
def w365 : Nat := 9799982327017832192
def w366 : Nat := 18446744072648442048
def w367 : Nat := 18446744070223048752
def w368 : Nat := 17908837185407744136
def w369 : Nat := 9869789184413698296
def w370 : Nat := 17940239237504338056
def w371 : Nat := 9838387132317104376
def w372 : Nat := 14757183328101338124
def w373 : Nat := 17940362861956597896
def w374 : Nat := 868082077290777804
def w375 : Nat := 9838263507864844536
def w376 : Nat := 18413117198488340616
def w377 : Nat := 8608480056630015744
def w378 : Nat := 8608480567723325184
def w379 : Nat := 9871759539308103816
def w380 : Nat := 18446612718720419976
def w381 : Nat := 8608480567731093504
def w382 : Nat := 2314885530818453536
def w383 : Nat := 18446500132451983906
def w384 : Nat := 15986934255957377024
def w385 : Nat := 18446744069987246626
def w386 : Nat := 15987178193492639744
def w387 : Nat := 18374966855136706560
def w388 : Nat := 4278255360
def w389 : Nat := 281470681743360
def w390 : Nat := 15046791272130998512
def w391 : Nat := 17361641480599425232
def w392 : Nat := 17216735958916801058
def w393 : Nat := 17447774138291909154
def w394 : Nat := 2518113565017252594
def w395 : Nat := 17506092235042726434
def w396 : Nat := 2459795468266435314
def w397 : Nat := 17506321823311208994
def w398 : Nat := 2459565879997952754
def w399 : Nat := 18384294162584445474
def w400 : Nat := 15987177248027172096
def w401 : Nat := 15987178197200461056
def w402 : Nat := 2521772795535434274
def w403 : Nat := 18446500128729735714
def w404 : Nat := 15987178197214887936
def w405 : Nat := 17072020291429597184
def w406 : Nat := 66429108131463404
def w407 : Nat := 260498356497644
def w408 : Nat := 17072280785811144704
def w409 : Nat := 18396359284067467084
def w410 : Nat := 17072245467975044300
def w411 : Nat := 5497994422938029260
def w412 : Nat := 14757311369666396288
def w413 : Nat := 3689327842416599072
def w414 : Nat := 18374862405810298880
def w415 : Nat := 71776806272696480
def w416 : Nat := 16131837570565786828
def w417 : Nat := 9259626012575059148
def w418 : Nat := 14757395257687572608
def w419 : Nat := 3689348814421893152
def w420 : Nat := 14757395259506617580
def w421 : Nat := 14757395256811736140
def w422 : Nat := 16131858542571080908
def w423 : Nat := 9259542124553882828
def w424 : Nat := 18401707390224367360
def w425 : Nat := 11529390972207169280
def w426 : Nat := 6866968313454157644
def w427 : Nat := 11595820078744772844
def w428 : Nat := 2315026818062655648
def w429 : Nat := 6872295447291972684
def w430 : Nat := 11574511543393512684
def w431 : Nat := 12948869965690413216
def w432 : Nat := 9259577445084864672
def w433 : Nat := 858980352
def w434 : Nat := 17072280788506026144
def w435 : Nat := 11574427653553291392
def w436 : Nat := 6872316419297266764
def w437 : Nat := 11574427651936362528
def w438 : Nat := 12948890937695707296
def w439 : Nat := 18419899089289257120
def w440 : Nat := 6872316011595390720
def w441 : Nat := 3689348595698578176
def w442 : Nat := 14757451334060670924
def w443 : Nat := 18432388629994982604
def w444 : Nat := 6872316419611057920
def w445 : Nat := 3689348814738567936
def w446 : Nat := 11601168184901673120
def w447 : Nat := 18446639210482933920
def w448 : Nat := 6872316419617259520
def w449 : Nat := 3689348814741897216
def w450 : Nat := 14757451553103989964
def w451 : Nat := 17207390840222969548
def w452 : Nat := 14757395257813403648
def w453 : Nat := 3689348814453350912
def w454 : Nat := 16915778314696714944
def w455 : Nat := 13416428008381659696
def w456 : Nat := 6196766167144350924
def w457 : Nat := 12249977907430878924
def w458 : Nat := 12249977907634567920
def w459 : Nat := 18437117630362799308
def w460 : Nat := 38505773387009228
def w461 : Nat := 13901135314323947754
def w462 : Nat := 3511172435728281786
def w463 : Nat := 47851476196393130
def w464 : Nat := 14757395257822281728
def w465 : Nat := 3689348814455570432
def w466 : Nat := 14757395259540294860
def w467 : Nat := 14757395256677027020
def w468 : Nat := 16927554084232937664
def w469 : Nat := 13455119822572105776
def w470 : Nat := 13889171897666519104
def w471 : Nat := 14757245141270676548
def w472 : Nat := 3472469583471882416
def w473 : Nat := 13889359544787725034
def w474 : Nat := 3472480621537835706
def w475 : Nat := 4629771063792812224
def w476 : Nat := 4919131755279862988
def w477 : Nat := 12731870417345589296
def w478 : Nat := 16927600443402535104
def w479 : Nat := 13455272145557925936
def w480 : Nat := 14757395259540303598
def w481 : Nat := 14757395256676992068
def w482 : Nat := 18446687779000536268
def w483 : Nat := 225178836061388
def w484 : Nat := 13889313185618127594
def w485 : Nat := 3472328298552015546
def w486 : Nat := 14699973488113544874
def w487 : Nat := 3674993374175869866
def w488 : Nat := 17294086456098880170
def w489 : Nat := 3038287259199220266
def w490 : Nat := 18374897590182395904
def w491 : Nat := 71776943711649984
def w492 : Nat := 18392700053530672896
def w493 : Nat := 13835269165792952064
def w494 : Nat := 18428941610357145792
def w495 : Nat := 4557430888794701568
def w496 : Nat := 13907046379026432192
def w497 : Nat := 18446674532832952512
def w498 : Nat := 4557430888798814208
def w499 : Nat := 18388477864458649392
def w500 : Nat := 14916149568230969088
def w501 : Nat := 18446515585744318512
def w502 : Nat := 14974415773995368448
def w503 : Nat := 9982979173465631402
def w504 : Nat := 12297829381934058122
def w505 : Nat := 18229498378649874480
def w506 : Nat := 18388250265551646768
def w507 : Nat := 14974414888423640832
def w508 : Nat := 14974415777468305152
def w509 : Nat := 3530594505465016368
def w510 : Nat := 18446515582257868848
def w511 : Nat := 14974415777481818112
def w512 : Nat := 14699973488353017072
def w513 : Nat := 14757395259776105724
def w514 : Nat := 14757395255733783564
def w515 : Nat := 9847833801217706154
def w516 : Nat := 13902824189954408688
def w517 : Nat := 12297829380180156928
def w518 : Nat := 17361641477901398016
def w519 : Nat := 3674993375119995888
def w520 : Nat := 15046614663075745872
def w521 : Nat := 9982802564410378762
def w522 : Nat := 9838301035402668714
def w523 : Nat := 13889366167627297008
def w524 : Nat := 12297829381900372104
def w525 : Nat := 17361641480329937088
def w526 : Nat := 1152657617735912652
def w527 : Nat := 5787213829202038992
def w528 : Nat := 723401730536671882
def w529 : Nat := 17294086456134663372
def w530 : Nat := 18216212550151634124
def w531 : Nat := 14757395258752942080
def w532 : Nat := 3689348814688235520
def w533 : Nat := 18433176980687932620
def w534 : Nat := 54268372086475980
def w535 : Nat := 14757395258765475840
def w536 : Nat := 3689348814691368960
def w537 : Nat := 14757395259776093388
def w538 : Nat := 14757395255733832908
def w539 : Nat := 9838122218734225416
def w540 : Nat := 2459707163738808994
def w541 : Nat := 578721384860518536
def w542 : Nat := 11719107997612515874
def w543 : Nat := 18446687778764737740
def w544 : Nat := 225179779255500
def w545 : Nat := 14767002937602273006
def w546 : Nat := 14718964544429114436
def w547 : Nat := 38430714538526856
def w548 : Nat := 12259398667934507554
def w549 : Nat := 54255126407332032
def w550 : Nat := 17307386354731069488
def w551 : Nat := 14770959040569474300
def w552 : Nat := 14703140132560309260
def w553 : Nat := 12297829382461849600
def w554 : Nat := 17361641481122611200
def w555 : Nat := 17216960989433360076
def w556 : Nat := 4919132337104766156
def w557 : Nat := 9838262921862875136
def w558 : Nat := 2459566460610159274
def w559 : Nat := 13889312360277000192
def w560 : Nat := 3472329120861401328
def w561 : Nat := 18229723349036891340
def w562 : Nat := 868082898690641100
def w563 : Nat := 17216923752066895086
def w564 : Nat := 4919281286570626116
def w565 : Nat := 18229670778637176060
def w566 : Nat := 868293180289502220
def w567 : Nat := 14766965554777353966
def w568 : Nat := 14719114075728790596
def w569 : Nat := 14770906264816647420
def w570 : Nat := 14703351235571616780
def w571 : Nat := 17216961135460019916
def w572 : Nat := 4919131752998126796
def w573 : Nat := 9838263505969514496
def w574 : Nat := 2459565876503519914
def w575 : Nat := 13889313184898138112
def w576 : Nat := 3472328296240263408
def w577 : Nat := 18229723555192175820
def w578 : Nat := 868082074069503180
def w579 : Nat := 17207390840225197806
def w580 : Nat := 4957412933937415236
def w581 : Nat := 2497847057442808354
def w582 : Nat := 3526372316389847088
def w583 : Nat := 18216212550154779900
def w584 : Nat := 922126094219086860
def w585 : Nat := 14757432788964536046
def w586 : Nat := 14757245138980062276
def w587 : Nat := 150119987579016
def w588 : Nat := 12297679262485455394
def w589 : Nat := 211934100111552
def w590 : Nat := 17361429547038289968
def w591 : Nat := 14757448242492669180
def w592 : Nat := 14757183324867529740
def w593 : Nat := 17216961135462239436
def w594 : Nat := 4919131752989248716
def w595 : Nat := 9838263505978392576
def w596 : Nat := 2459565876494641834
def w597 : Nat := 13889313184910671872
def w598 : Nat := 3472328296227729648
def w599 : Nat := 18229723555195309260
def w600 : Nat := 868082074056969420
def w601 : Nat := 17216923606038015726
def w602 : Nat := 4919281870686143556
def w603 : Nat := 18229670572478758140
def w604 : Nat := 868294004923173900
def w605 : Nat := 18413248040372076424
def w606 : Nat := 8574984534393648896
def w607 : Nat := 9838113388281462784
def w608 : Nat := 18446612720724707464
def w609 : Nat := 2290649224
def w610 : Nat := 8608480565726806016
def w611 : Nat := 17361641477096079360
def w612 : Nat := 4042322160
def w613 : Nat := 2459528347070365696
def w614 : Nat := 572662306
def w615 : Nat := 18420003542893920160
def w616 : Nat := 6845575888801652480
def w617 : Nat := 11574251045037015040
def w618 : Nat := 18446639212082995360
def w619 : Nat := 6872211557990727680
def w620 : Nat := 18446744072109465760
def w621 : Nat := 2694881440
def w622 : Nat := 6872316418017198080
def w623 : Nat := 18446744072266754560
def w624 : Nat := 14766965554206919918
def w625 : Nat := 18398611856975790080
def w626 : Nat := 17216923606038006988
def w627 : Nat := 4919281870686178508
def w628 : Nat := 5787390436101386480
def w629 : Nat := 18446744072277852160
def w630 : Nat := 2863267840
def w631 : Nat := 14757432788391882478
def w632 : Nat := 17361464872083148880
def w633 : Nat := 187647121205930
def w634 : Nat := 17216961134889585868
def w635 : Nat := 5787213829741015280
def w636 : Nat := 12297829379609722880
def w637 : Nat := 2863311530
def w638 : Nat := 17361641478443520080
def w639 : Nat := 18446462600164474880
def w640 : Nat := 13889101254044418048
def w641 : Nat := 18446674533894045888
def w642 : Nat := 3233857728
def w643 : Nat := 4557430887737720832
def w644 : Nat := 3472275313511104512
def w645 : Nat := 808464432
def w646 : Nat := 12288259087233755784
def w647 : Nat := 12297791853048793224
def w648 : Nat := 12297679264776069666
def w649 : Nat := 17361429550272098352
def w650 : Nat := 2459565878785256106
def w651 : Nat := 3472328299461538032
def w652 : Nat := 9838263506551089834
def w653 : Nat := 13889313185719185648
def w654 : Nat := 18446744073441177600
def w655 : Nat := 14770906264011328764
def w656 : Nat := 18378908608601456640
def w657 : Nat := 723578337436019370
def w658 : Nat := 18229670572478745804
def w659 : Nat := 868294004923223244
def w660 : Nat := 18446744073456844800
def w661 : Nat := 4042260480
def w662 : Nat := 12297652773417781770
def w663 : Nat := 14757448241684217084
def w664 : Nat := 723401731075648170
def w665 : Nat := 18229723554386857164
def w666 : Nat := 12297829379778152970
def w667 : Nat := 18446462598985482240
def w668 : Nat := 48038393173158570
def w669 : Nat := 67818908009165040
def w670 : Nat := 12297828652328593920
def w671 : Nat := 17361640450346250240
def w672 : Nat := 12297642465496268970
def w673 : Nat := 47851479048563370
def w674 : Nat := 67555029245030640
def w675 : Nat := 12297829382461893120
def w676 : Nat := 17361641481122672640
def w677 : Nat := 12249977906287782570
def w678 : Nat := 17294086455935693040
def w679 : Nat := 187649984473770
def w680 : Nat := 264917625139440
def w681 : Nat := 12297829382472990720
def w682 : Nat := 17361641481138339840
def w683 : Nat := 12297641735351872170
def w684 : Nat := 17361376567555584240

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

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(51,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2170205185142300190
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (85,3,[1,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(85,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16]
def s2_QM : List Nat := [1,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [736]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7668058320836127338
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (204,3,[0,2],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(204,3,[0,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64]
def s3_QM : List Nat := [1,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [736]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 551699372617238440
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(3855,4,[3,0,1],false)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,128,256,512,1024]
def s4_QM : List Nat := [1,2,4,16,64,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,1,0]]
def s4_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 8 [32993439517665]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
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
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 16928163402653428460
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s6_QM : List Nat := [1,2,16,256,1024,4096]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 209983536720642794
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64,128,512]
def s7_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 12159662646760557760
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,22,23),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (2863311530,5,[1,4,2,3],false) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (4294901760,5,[3,1,2,0],true) := mkSlice (w := 16) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (4026593280,3,[0,1,4],false) := mkSlice (w := 12) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (168430090,3,[1,4,3],false) := mkSlice (w := 1) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (5242960,3,[1,4],false) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (4456516,3,[2,4],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (67372036,3,[3,4],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(1431655765,6,[1,2,3,4],false),(2863311530,5,[1,4,2,3],false),(4294901760,5,[3,1,2,0],true),(4026593280,3,[0,1,4],false),(168430090,3,[1,4,3],false),(5242960,3,[1,4],false),(4456516,3,[2,4],false),(67372036,3,[3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_7
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(5,[]),(6,[]),(4,[]),(0,[]),(1,[]),(2,[]),(3,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[6,7,10,11,14,15,16,17,18,19,20,21,23,27,29,31],[0,1,2,3,4,5,8,9,12,13,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,128,1024,2048,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608,134217728,536870912,2147483648]
def s8_QM : List Nat := [1,2,4,8,16,32,256,512,4096,8192,4194304,16777216,33554432,67108864,268435456,1073741824]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 8 8 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,1,0,6,5,7,3,4,8,9,30,14,15,22,23,13],[21,11,16,19,20,25,27,29,40,46,65,10,12,17,18,24],[26,28,31,33,34,36,37,38,39,32,35,41,43,44,45,47],[51,57,58,63,66,75,77,83,85,86,87,92,93,102,42,49],[50,52,53,54,55,56,59,60,61,62,64,67,70,71,76,79],[84,89,90,95,96,98,100,101,48,68,69,72,73,74,78,80],[81,82,88,91,94,97,99,103,104,106,105,107,108,109,110,111],[112,113,114]]
def s8_d_3 : List (List Nat) := [[w4,w5,w1,w6],[w4,w7,w8,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w5,w1,w2,w9,w10],[w11,w7,w1,w9,w10],[w7,w12,w8,w3,w10],[w13,w1,w2,w3,w10],[w13,w1,w2,w14,w10],[w7,w8,w2,w14,w10],[w11,w7,w1,w14,w10],[w4,w7,w1,w15,w10],[w5,w1,w6,w3,w10],[w4,w5,w1,w2,w10],[w16,w7,w1,w2,w3],[w7,w8,w2,w3,w17],[w16,w7,w8,w2,w3],[w7,w8,w6,w3,w10],[w4,w7,w8,w2,w10],[w4,w7,w1,w6,w18],[w19,w1,w2,w14,w10],[w0,w8,w2,w20,w10],[w21,w1,w2,w3,w10],[w22,w8,w2,w3,w10],[w23,w8,w2,w3,w10],[w24,w8,w2,w3,w10],[w4,w0,w8,w6,w10],[w0,w8,w25,w2,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 8 [2575931520]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 24 = s8_d_4.length := rfl
def s8_d_5_0 : List (List Nat) := [[w26,w0,w27,w2,w3,w10],[w7,w27,w28,w2,w3,w10],[w7,w1,w2,w3,w29,w10],[w30,w7,w1,w2,w3,w10],[w7,w26,w2,w3,w31,w10],[w32,w7,w26,w2,w3,w10],[w7,w26,w27,w2,w3,w10],[w33,w7,w26,w2,w3,w10],[w7,w1,w2,w3,w9,w10],[w7,w1,w2,w9,w10],[w7,w34,w1,w2,w10],[w7,w12,w1,w3,w18,w10],[w11,w7,w12,w1,w3,w10],[w7,w35,w1,w2,w3,w10],[w7,w1,w2,w36,w37,w10],[w4,w7,w1,w2,w37,w10],[w4,w7,w38,w1,w2,w10],[w7,w1,w2,w3,w14,w10],[w7,w1,w2,w14,w10],[w39,w7,w1,w2,w10],[w40,w7,w1,w2,w3,w10],[w40,w7,w1,w2,w3],[w11,w7,w41,w1,w3,w10],[w7,w42,w1,w2,w3,w10],[w42,w1,w2,w3,w10],[w7,w1,w2,w43,w3,w10],[w7,w1,w44,w2,w3,w10],[w7,w1,w45,w2,w3,w10],[w7,w1,w15,w3,w10],[w46,w7,w1,w3,w10],[w47,w7,w1,w2,w3,w10],[w47,w7,w1,w2,w3],[w4,w7,w48,w1,w2,w10],[w7,w49,w1,w2,w3,w10],[w49,w1,w2,w3,w10],[w7,w1,w50,w3,w10],[w51,w7,w1,w3,w10],[w7,w1,w2,w3,w52,w10],[w53,w7,w1,w2,w3,w10],[w32,w4,w7,w1,w2,w10],[w7,w54,w1,w2,w3,w10],[w7,w1,w55,w2,w3,w10],[w7,w1,w2,w3,w56,w10],[w57,w7,w1,w2,w3,w10],[w7,w5,w1,w2,w3,w10],[w5,w1,w2,w3,w10],[w7,w8,w1,w2,w3,w10],[w7,w8,w2,w3,w10],[w58,w7,w2,w3,w10],[w7,w1,w6,w3,w18,w10],[w4,w7,w1,w2,w18,w10],[w7,w1,w2,w3,w59,w10],[w7,w60,w1,w2,w3,w10],[w7,w1,w2,w61,w3,w10],[w7,w1,w2,w61,w3],[w4,w62,w7,w1,w2,w10],[w7,w1,w2,w3,w63,w10],[w4,w7,w1,w6,w2,w3],[w7,w64,w1,w2,w3,w10],[w7,w65,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_0 : LevelN true s8_T 5 s8_d_5_0 := levelStep_fast (nl := 24) (nx := s8_x_4) (decHints s8_P 115 [135831542652134912,78448015899886654,154442773586699790,1432761167791399090,1009680557152460958,12760534003889528934,869476461597344023,1563058826713432289,3110971074728235697,627881596028475]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_1 : List (List Nat) := [[w0,w1,w2,w3,w20,w10],[w66,w1,w2,w14,w10],[w0,w8,w2,w14,w10],[w11,w0,w1,w14,w10],[w0,w1,w2,w20,w14,w10],[w67,w0,w1,w2,w14,w10],[w68,w0,w1,w2,w3,w10],[w0,w41,w69,w2,w3,w10],[w0,w70,w1,w2,w3,w10],[w0,w41,w65,w2,w3,w10],[w71,w1,w2,w43,w3,w10],[w4,w0,w1,w15,w10],[w4,w0,w1,w72,w2,w10],[w73,w1,w2,w3,w52,w10],[w74,w27,w1,w2,w3,w10],[w0,w64,w27,w2,w3,w10],[w75,w27,w1,w2,w3,w10],[w0,w65,w27,w2,w3,w10],[w76,w27,w1,w2,w3,w10],[w0,w77,w1,w2,w3,w10],[w78,w0,w1,w2,w3,w10],[w0,w8,w27,w2,w3,w10],[w22,w1,w2,w3,w18,w10],[w0,w1,w2,w3,w79,w10],[w80,w76,w1,w2,w3,w10],[w80,w0,w8,w2,w3,w10],[w16,w0,w1,w2,w3,w10],[w4,w0,w8,w1,w2,w10],[w0,w77,w8,w2,w3,w10],[w0,w8,w2,w3,w10,w17],[w81,w0,w8,w2,w3,w10],[w16,w0,w8,w2,w3,w10],[w0,w8,w6,w3,w10],[w4,w0,w8,w2,w10],[w4,w0,w1,w6,w18,w10],[w82,w1,w2,w3,w59,w10],[w83,w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_1 : LevelN true s8_T 5 s8_d_5_1 := levelStep_fast (nl := 24) (nx := s8_x_4) (decHints s8_P 135 [1523312888425492064,6536165747977819406,13118441118329089541,1504291203410059370,23098544574304689,4689373916328632805,2462910174036287931,2450181746317854896,16285116368690680064,1347105283998621200,279881392544]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5 : List (List Nat) := (s8_d_5_0 ++ s8_d_5_1)
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := (LevelN_append s8_l_5_0 s8_l_5_1)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 97 = s8_d_5.length := rfl
def s8_d_6_0 : List (List Nat) := [[w0,w1,w84,w3,w10],[w85,w0,w1,w3,w10],[w0,w1,w86,w2,w3,w10],[w0,w1,w87,w3,w10],[w88,w0,w1,w3,w10],[w0,w89,w1,w2,w3,w10],[w7,w1,w2,w3,w10],[w90,w27,w1,w2,w3,w10],[w4,w90,w1,w2,w3,w10],[w0,w91,w1,w2,w3,w10],[w92,w0,w1,w2,w3,w10],[w26,w0,w1,w2,w3,w10],[w0,w1,w2,w3,w37,w10],[w7,w0,w27,w1,w2,w3,w10],[w4,w7,w0,w1,w2,w3,w10],[w7,w1,w28,w2,w3,w10],[w7,w26,w1,w2,w3,w10],[w7,w1,w2,w93,w3,w10],[w7,w12,w1,w2,w3,w10],[w7,w1,w2,w3,w37,w10],[w7,w38,w1,w2,w3,w10],[w7,w41,w1,w2,w3,w10],[w7,w1,w2,w94,w3,w10],[w95,w7,w1,w2,w3,w10],[w96,w7,w1,w2,w3,w10],[w7,w48,w1,w2,w3,w10],[w7,w1,w2,w3,w31,w10],[w32,w7,w1,w2,w3,w10],[w97,w7,w1,w2,w3,w10],[w7,w27,w1,w2,w3,w10],[w33,w7,w1,w2,w3,w10],[w7,w1,w98,w2,w3,w10],[w7,w1,w2,w3,w18,w10],[w99,w7,w1,w2,w3,w10],[w62,w7,w1,w2,w3,w10],[w7,w1,w6,w2,w3,w10],[w11,w7,w1,w2,w3,w10],[w7,w1,w2,w36,w3,w10],[w4,w7,w1,w2,w3,w10],[w0,w1,w2,w3,w14,w10],[w0,w1,w2,w14,w10],[w39,w0,w1,w2,w10],[w40,w0,w1,w2,w3,w10],[w11,w0,w41,w1,w3,w10],[w0,w41,w1,w2,w3,w10,w100],[w4,w0,w41,w1,w2,w3,w10],[w101,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_0 : LevelN true s8_T 6 s8_d_6_0 := levelStep_fast (nl := 97) (nx := s8_x_5) (decHints s8_P 736 [16275446446461820896,9089461279834234958,63017263480839904,4891206080660374654,3162685892521434628,16167414555250647086,16252931807520099892,1022564634431718193,6774379218861962464,16429147177462138085,9761468023988225,2162858427800358436,4468701164510446565,10402791775516250180,4629946928495336992,12736216102667682318,1948733849117855238,1590067953583658214,16216971747362289454,2383460980328455712,12889317843218772519,8336924052037856005,4467821648134815795,13034101650568197089,7791477093656831434,2468089556366385867,1371561455491400316,6782741215229911329,11255372887167492384,1504289973945114854,14704502501818818988,289387121219736028,2436977766790267088,481955736054672670,5404373338954994190,21994686957016288,10378335202721402675,16956316621879836683,2163102517494493664,2188995860684086019,7028762314714122210,63456051775738902,11597051722594783010,1376711141141959649,423920226224972518,16370042449923469586,1014963997738077952,15051363173236270733,5197527612863014,1306502498632393117,3882522903782556462,1297582113540227102,5610078088227468065,11385349464237374720,16149389162696060997,2681297595636180262,1293907878501883854,3409276740774791906,1000465471532687441,16290613640450416725,1234532816014937616,12475801313933844787,1522706104149037346,135112378846330369]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_1 : List (List Nat) := [[w0,w1,w2,w43,w3,w10],[w0,w1,w44,w2,w3,w10],[w0,w1,w15,w3,w10],[w46,w0,w1,w3,w10],[w47,w0,w1,w2,w3,w10],[w4,w0,w48,w1,w2,w10],[w102,w1,w2,w3,w10],[w0,w1,w50,w3,w10],[w51,w0,w1,w3,w10],[w0,w1,w2,w3,w52,w10],[w53,w0,w1,w2,w3,w10],[w32,w4,w0,w1,w2,w10],[w0,w1,w55,w2,w3,w10],[w0,w27,w1,w103,w2,w3,w10],[w104,w0,w27,w1,w2,w3,w10],[w0,w27,w1,w2,w105,w3,w10],[w106,w0,w27,w1,w2,w3,w10],[w0,w27,w1,w2,w3,w56,w10],[w0,w1,w2,w3,w56,w10],[w53,w0,w27,w1,w2,w3,w10],[w0,w27,w1,w2,w3,w18,w10],[w11,w0,w27,w1,w2,w3,w10],[w4,w0,w27,w1,w2,w3,w10],[w107,w1,w2,w3,w10],[w0,w1,w108,w3,w10],[w109,w0,w1,w3,w10],[w0,w1,w2,w110,w10],[w111,w0,w1,w2,w10],[w22,w1,w2,w3,w10],[w0,w27,w1,w2,w3,w10],[w0,w1,w2,w3,w112,w10],[w80,w0,w1,w2,w3,w18,w10],[w57,w0,w1,w2,w3,w10],[w76,w1,w2,w3,w10],[w0,w8,w1,w2,w3,w10],[w0,w8,w2,w3,w10],[w58,w0,w2,w3,w10],[w0,w1,w6,w3,w18,w10],[w4,w0,w1,w2,w18,w10],[w0,w1,w2,w3,w59,w10],[w0,w1,w2,w61,w3,w10],[w4,w62,w0,w1,w2,w10],[w0,w1,w2,w3,w63,w10],[w4,w0,w1,w6,w2,w3,w10],[w113,w1,w2,w3,w10],[w0,w114,w1,w2,w3,w10],[w115,w1,w2,w3,w10],[w0,w1,w2,w3,w116,w10],[w0,w1,w2,w116,w10],[w0,w1,w2,w117,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_1 : LevelN true s8_T 6 s8_d_6_1 := levelStep_fast (nl := 97) (nx := s8_x_5) (decHints s8_P 458 [12545307328547845088,16234955353373655522,1449998662454090443,14619209965084871678,16202612272086781388,16352078847712435984,6786326628742856799,3422179235839487456,5643109154892796485,5764854974636944128,4680894009044172814,17448079653521462752,369051158613987938,6797022900865297925,5917395680536748112,14789300142845534161,2514061945918906401,13478020763353854,3450373865178325470,3331226242238119424,3469776268317032930,242633500337037406,513179489694253886,1081130554773144865,431800231506521633,16212959693309350372,3746271569723322447,1091594211514259759,17302796241592255009,2237744889959997840,12823122197847450361,3030902937892288225,16263044909934109022,16289855344776126497,1738109618880663120,4472951917820910623,2509335113808038959,16239432767437287393,15002352388254074205,2009433307097206792,4242708545024454165,16216968444803146030,18312742339129458213,2946460417168368386,2589010009832432622,31523582]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_2 : List (List Nat) := [[w0,w64,w1,w2,w3,w10],[w4,w0,w1,w2,w3,w10],[w118,w1,w2,w3,w10],[w0,w69,w1,w2,w3,w10],[w119,w1,w2,w3,w10],[w0,w1,w120,w3,w10],[w0,w1,w121,w3,w10],[w4,w0,w122,w1,w2,w3,w10],[w4,w0,w65,w1,w2,w3,w10],[w0,w65,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_2 : LevelN true s8_T 6 s8_d_6_2 := levelStep_fast (nl := 97) (nx := s8_x_5) (decHints s8_P 97 [3229384271300515041,208573018759581186,2166762682468142820,16150490046652089827,15997891988927941332,4530760029354098657,6126390846989283298,5621091647531119840,231792829]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6 : List (List Nat) := ((s8_d_6_0 ++ s8_d_6_1) ++ s8_d_6_2)
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := (LevelN_append (LevelN_append s8_l_6_0 s8_l_6_1) s8_l_6_2)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 107 = s8_d_6.length := rfl
def s8_d_7_0 : List (List Nat) := [[w0,w1,w123,w2,w3,w10],[w124,w0,w1,w2,w3,w10],[w0,w1,w2,w125,w3,w10],[w126,w0,w1,w2,w3,w10],[w0,w1,w2,w3,w127,w10],[w128,w0,w1,w2,w3,w10],[w90,w1,w2,w3,w10],[w0,w1,w2,w3,w10,w129],[w7,w0,w1,w2,w3,w10],[w7,w1,w2,w3,w10],[w0,w41,w1,w2,w3,w10],[w0,w1,w2,w94,w3,w10],[w95,w0,w1,w2,w3,w10],[w96,w0,w1,w2,w3,w10],[w0,w48,w1,w2,w3,w10],[w0,w1,w2,w3,w31,w10],[w32,w0,w1,w2,w3,w10],[w97,w0,w1,w2,w3,w10],[w0,w27,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_0 : LevelN true s8_T 7 s8_d_7_0 := levelStep_fast (nl := 107) (nx := s8_x_6) (decHints s8_P 499 [2967354207759261664,16176405454610882574,18312832371891658280,16248424711258890241,2454780921863201358,1306345312233596641,16213801040101433918,4902447540405813407,2030585433301509120,5395749979365061601,16149381300920130528,3536225168395534769,2170930613219915699,1013313090880418272,3328193320745902819,16468327793466532668,16144922738260315664,5148818838731900786,1027074763554834292,1013313239152336419,4955150647674606386,14631762826700899499,4308484459097671626,3683153881329421507,3220249530527333677,16303294663477906814,784213346880643632,10234165196919001826,431829266881007143,3327563299755720417,16319922440183621601,16198925458989977647,6786589161251988021,5622956065103424736,17357211482423432913,126372238982439344,16184861794488944574,16324790184020156463,1350520297174814210,143555597050306590,15123106382680678652,16285562581956017673,2233959227680762574,1954006857385181262,17370931460818361139,2517845356339929377,16289013939916955899,13633243929517238992]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_1 : List (List Nat) := [[w0,w1,w2,w3,w10,w130],[w80,w0,w1,w2,w3,w10],[w33,w0,w1,w2,w3,w10],[w0,w1,w98,w2,w3,w10],[w0,w1,w2,w3,w18,w10],[w99,w0,w1,w2,w3,w10],[w62,w0,w1,w2,w3,w10],[w0,w1,w6,w2,w3,w10],[w0,w1,w2,w3,w10,w131],[w132,w0,w1,w2,w3,w10],[w11,w0,w1,w2,w3,w10],[w0,w1,w2,w36,w3,w10],[w0,w1,w2,w3,w10,w100],[w133,w0,w1,w2,w3,w10],[w4,w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_1 : LevelN true s8_T 7 s8_d_7_1 := levelStep_fast (nl := 107) (nx := s8_x_6) (decHints s8_P 408 [16155244058120503008,4824729873830526519,4481190433108718816,1023758796198919380,7926585882737511985,3593905637829771746,5756266834769883182,4314673765681155584,1184412462720353762,16244782794189706062,2368944109086929652,17366690992591335905,69490295302172034,16226717478641793505,3450076246523878952,16221439315772575952,16177476182242053645,2273772728398966815,3389801090734088729,16365554383886290474,1239596118417018384,12822561082399739415,16343021964225553123,3395992168557625844,2584540489947618860,3391459619240084734,1572087627079921183,18308133118742306654,3450039880546073867,3882470119486644976,6985152515397857342,13001996356476945,4481329217760276705,16173235656802057775,229142892630982425,4989707152162423790,8355935556977623109,6779571165654540581,17294129401216840571,1085370859475763392,16361035499203326225,768]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7 : List (List Nat) := (s8_d_7_0 ++ s8_d_7_1)
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := (LevelN_append s8_l_7_0 s8_l_7_1)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 34 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 34) (nx := s8_x_7) (decHints s8_P 42 [5436345489480456071,11208118259388887223,7834957867529218907,14614121180140391115,3720203467]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 1844252188463339928
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (240,3,[0,1],true) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3840,3,[0,1],true) := mkSlice (w := 8) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(240,3,[0,1],true),(3840,3,[0,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,7,8,11,12],[0,1,2,5,6,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128,256,2048,4096]
def s9_QM : List Nat := [1,2,4,32,64,512,1024,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,4,9,10,3,5,7,8,6,11,12,17,18,13],[14,15,16,19,20,21,22]]
def s9_d_3 : List (List Nat) := [[w134,w123,w2,w3],[w135,w0,w2,w3],[w135,w1,w2,w3],[w135,w134,w2,w3],[w135,w123,w2,w3],[w0,w1,w136,w137],[w0,w1,w138,w139],[w0,w1,w140,w141],[w0,w142,w143,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 9 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w144,w134,w1,w2,w3],[w144,w0,w1,w2,w3],[w124,w134,w0,w2,w3],[w124,w0,w1,w2,w3],[w134,w0,w123,w2,w3],[w134,w1,w123,w2,w3],[w134,w123,w2,w3],[w144,w0,w123,w2,w3],[w124,w1,w123,w2,w3],[w134,w0,w1,w2,w3],[w0,w1,w123,w2,w3],[w144,w0,w1,w136,w3],[w144,w0,w1,w138,w3],[w144,w0,w1,w2,w137],[w144,w0,w1,w139,w2],[w144,w124,w0,w2,w3],[w144,w124,w1,w2,w3],[w124,w0,w1,w140,w3],[w124,w0,w142,w1,w3],[w124,w0,w1,w2,w141],[w124,w0,w143,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 9) (nx := s9_x_3) (decHints s9_P 48 [12048819021844385824,1159836335400419842,5769133460790785680]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 21 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w134,w0,w1,w2,w3],[w0,w1,w123,w2,w3],[w144,w0,w1,w2,w3],[w124,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 21) (nx := s9_x_4) (decHints s9_P 78 [2993206070840750946,1157426505858717859,6561186865838338561,3117054420611149841,11172877282042819899,3121839770093400081,59]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 4 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 4) (nx := s9_x_5) (decHints s9_P 21 [1153204148083192674,3014928]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 1844430446786034616
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,7,8,9,11,12,13,15,19,20,23,24,27,28],[0,1,2,6,10,14,16,17,18,21,22,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,128,256,512,2048,4096,8192,32768,524288,1048576,8388608,16777216,134217728,268435456]
def s10_QM : List Nat := [1,2,4,64,1024,16384,65536,131072,262144,2097152,4194304,33554432,67108864,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_7 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [102368]) s10_cfg (LevelN_nil true s10_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 9114861777597660798
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64]
def s11_QM : List Nat := [1,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 3 6 2 4 1365 4095 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s11_d_2 : List (List Nat) := [[w134,w123,w2],[w0,w1,w136],[w0,w1,w138],[w0,w1,w140],[w0,w142,w1],[w145,w1,w125],[w0,w146,w2],[w0,w147,w2],[w0,w148,w2],[w149,w0,w2],[w0,w41,w94],[w150,w1,w2],[w151,w1,w2],[w152,w1,w2],[w153,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_2 : 15 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w134,w0,w1,w2],[w0,w1,w123,w2],[w144,w0,w1,w2],[w124,w0,w1,w2],[w145,w0,w1,w2],[w0,w1,w2,w125],[w154,w0,w1,w2],[w126,w0,w1,w2],[w0,w41,w1,w2],[w0,w1,w2,w94],[w95,w0,w1,w2],[w96,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 15) (nx := s11_x_2) (decHints s11_P 18 [802390081202897664,3877659]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 12 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 12) (nx := s11_x_3) (decHints s11_P 12 [196441185604656]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 3097397906265352956
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,64,128,512,2048,8192]
def s12_QM : List Nat := [1,2,256,1024,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [36832]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 1997939870835284922
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
def s13_Z : List SliceD := [(13107,5,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,7,8,9,11,12],[0,2,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,128,256,512,2048,4096]
def s13_QM : List Nat := [1,4,64,1024,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [36832]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 9150891124380827390
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s14_B s11_B s11_L (by decide +kernel)
def s14_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def s14_QM : List Nat := [1,256,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 7 13 3 8 78536544841 549755813887 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [53216]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 3097960864808839934
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,9,11,13],[0,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,2048,8192]
def s15_QM : List Nat := [1,256,1024,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 12163282290579646668
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 10995706271387654296
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (240,3,[0,1],true) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(240,3,[0,1],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,128]
def s17_QM : List Nat := [1,2,4,32,64]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [480]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 3182967604875373612
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (170,3,[1,2],false) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(170,3,[1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32]
def s18_QM : List Nat := [1,2,16,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 31 3 5 32 1057 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [480]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def stop_T : Nat := 5497908875777684018
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,17,25),(4,9,25),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[2,4,3,5,1],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,9,[0,4,3,5,1],true) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[5,1,0,2,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294901760,7,[1,3,0,2],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4278255360,7,[1,4,0,2],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71776119077928960,7,[1,5,0,2],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (280375465148160,6,[5,0,2,1],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18374966855136706560,6,[1,4,0,2],false) := mkSlice (w := 40) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (281470681743360,6,[0,1,2,3],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (723401728380766730,6,[4,3,5,1],true) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (5787213827046133840,6,[4,3,5,1],true) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (9838263505978427528,5,[5,3,4,2],false) := mkSlice (w := 3) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (11574427654092267680,5,[4,1,3,5],true) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71777214277877760,5,[1,0,2,4],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (13889313184910721216,5,[5,3,4,0],false) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,4,3,1],true) := mkSlice (w := 33) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,4,3,1],true) := mkSlice (w := 36) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1431633920,4,[1,3,2],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (22518341739479120,4,[4,1,5],true) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (5787125522518507520,4,[3,5,1],true) := mkSlice (w := 20) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (2814792717434890,4,[4,1,5],true) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (64424509455,3,[5,0,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (365072220245,3,[5,2,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (45036683478958240,3,[4,1,5],true) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (167774720,3,[1,4],true) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (168427520,3,[1,3],true) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1342197760,3,[1,4],true) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[2,4,3,5,1],true),(17361641481138401520,9,[0,4,3,5,1],true),(71777214294589695,8,[5,1,0,2,4],false),(4294901760,7,[1,3,0,2],false),(4278255360,7,[1,4,0,2],false),(71776119077928960,7,[1,5,0,2],false),(280375465148160,6,[5,0,2,1],false),(18374966855136706560,6,[1,4,0,2],false),(281470681743360,6,[0,1,2,3],false),(723401728380766730,6,[4,3,5,1],true),(5787213827046133840,6,[4,3,5,1],true),(9838263505978427528,5,[5,3,4,2],false),(11574427654092267680,5,[4,1,3,5],true),(71777214277877760,5,[1,0,2,4],false),(13889313184910721216,5,[5,3,4,0],false),(12297829379609722880,4,[2,4,3,1],true),(17361641477096079360,4,[0,4,3,1],true),(1431633920,4,[1,3,2],false),(22518341739479120,4,[4,1,5],true),(5787125522518507520,4,[3,5,1],true),(2814792717434890,4,[4,1,5],true),(64424509455,3,[5,0,1],false),(365072220245,3,[5,2,1],false),(45036683478958240,3,[4,1,5],true),(167774720,3,[1,4],true),(168427520,3,[1,3],true),(1342197760,3,[1,4],true)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,0,4)]),(1,[]),(1,[(0,1,4)]),(0,[(0,0,4)]),(25,[]),(0,[(1,0,4)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(1,[(3,2,4)]),(0,[(3,2,4)]),(6,[(0,1,3)]),(0,[(1,2,4)]),(0,[(2,1,4)]),(1,[(2,1,4)]),(1,[(1,3,4)]),(0,[(2,3,4)]),(26,[]),(0,[(1,3,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(1,[(2,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(1,[(0,2,4)]),(1,[(1,2,4)]),(1,[(2,2,4)]),(8,[(2,0,1)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(2,1,2)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(24,[]),(5,[(3,1,3)]),(5,[(1,0,2)]),(6,[(0,2,3)]),(3,[(3,0,1)]),(5,[(1,0,3)]),(5,[(2,0,3)]),(3,[(1,0,3)]),(0,[(0,1,2),(1,3,5)]),(0,[(3,1,4)]),(1,[(0,0,4),(0,1,4)]),(17,[]),(0,[(0,3,4)]),(9,[]),(1,[(3,3,4),(0,0,4)]),(0,[(1,0,1),(0,4,5)]),(0,[(0,0,4),(0,1,4)]),(0,[(3,3,4),(0,0,4)]),(1,[(1,1,4)]),(5,[(0,0,2)]),(1,[(2,3,4)]),(0,[(0,2,4),(1,3,5)]),(1,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(1,2,3)]),(1,[(0,2,4),(1,2,3)]),(1,[(3,2,4),(2,1,5)]),(0,[(3,2,4),(0,1,2)]),(1,[(3,2,4),(0,1,2)]),(1,[(2,1,3),(0,4,5)]),(1,[(3,3,4),(2,1,5)]),(0,[(3,3,4),(1,2,3)]),(1,[(3,3,4),(1,2,3)]),(0,[(3,3,4),(3,2,3)]),(0,[(3,3,4),(0,1,3)]),(1,[(3,3,4),(0,1,3)]),(0,[(0,1,2),(2,4,5)]),(0,[(0,1,2),(2,3,5)]),(0,[(1,1,2),(0,4,5)]),(1,[(1,1,2),(0,4,5)]),(0,[(3,1,2),(2,4,5)]),(0,[(0,2,3),(2,4,5)]),(0,[(1,2,3),(0,4,5)]),(1,[(1,2,3),(0,4,5)]),(1,[(1,2,3),(0,1,5)]),(0,[(1,2,3),(0,1,5)]),(0,[(1,2,3),(3,1,5)]),(0,[(3,2,3),(2,4,5)]),(0,[(0,1,3),(1,2,5)]),(0,[(0,1,3),(2,2,5)]),(0,[(1,1,3),(0,4,5)]),(1,[(1,1,3),(0,4,5)]),(19,[]),(0,[(1,1,3),(0,2,5)]),(0,[(1,1,3),(3,2,5)]),(0,[(3,1,3),(2,4,5)]),(0,[(3,0,4),(3,2,4)]),(0,[(0,2,4),(3,0,4)]),(0,[(3,0,4),(3,1,4)]),(0,[(0,3,4),(3,0,4)]),(6,[(2,1,3),(2,2,4)]),(0,[(3,0,4)]),(12,[]),(1,[(3,3,4),(0,2,4)]),(5,[(3,0,2)]),(1,[(1,2,4),(0,1,5)]),(1,[(2,2,4),(1,3,5)]),(1,[(2,2,4),(2,3,5)]),(1,[(1,1,4),(0,2,5)]),(1,[(1,1,4),(3,2,5)]),(1,[(1,1,4),(0,3,5)]),(1,[(1,1,4),(3,3,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(3,3,4),(3,2,3)]),(1,[(2,3,4),(1,2,5)]),(1,[(2,3,4),(2,2,5)]),(6,[(2,1,3)]),(10,[]),(1,[(0,1,2),(2,4,5)]),(1,[(0,1,2),(1,3,5)]),(1,[(0,1,2),(2,3,5)]),(1,[(3,1,2),(2,4,5)]),(1,[(0,2,3),(2,4,5)]),(1,[(1,2,3),(3,1,5)]),(1,[(3,2,3),(2,4,5)]),(1,[(0,1,3),(1,2,5)]),(1,[(0,1,3),(2,2,5)]),(1,[(1,1,3),(0,2,5)]),(1,[(1,1,3),(3,2,5)]),(1,[(3,1,3),(2,4,5)]),(0,[(1,0,4),(0,1,5)]),(0,[(1,0,4),(3,3,5)]),(5,[(0,2,3),(2,0,4)]),(0,[(3,0,4),(1,2,5)]),(0,[(3,0,4),(2,2,5)]),(0,[(3,0,4),(1,1,5)]),(0,[(3,0,4),(2,3,5)]),(1,[(3,0,4)]),(1,[(3,0,4),(0,1,4)]),(1,[(3,3,4),(3,0,4)]),(0,[(3,0,4),(0,1,2)]),(0,[(3,0,4),(1,1,2)]),(0,[(3,1,2),(3,0,4)]),(0,[(2,1,2),(3,0,4)]),(0,[(3,0,4),(0,2,3)]),(0,[(3,0,4),(1,2,3)]),(0,[(2,2,3),(3,0,4)]),(0,[(3,2,3),(3,0,4)]),(1,[(3,0,4),(0,1,3)]),(0,[(3,0,4),(1,1,3)]),(1,[(2,1,3),(3,0,4)]),(0,[(3,1,3),(3,0,4)]),(0,[(1,0,1),(0,2,5)]),(0,[(1,0,1),(3,2,5)]),(0,[(3,0,3),(2,4,5)]),(0,[(3,0,3),(1,2,5)]),(0,[(3,0,3),(2,2,5)]),(0,[(1,2,4),(3,0,5)]),(6,[(0,1,2)]),(0,[(2,2,4),(1,0,5)]),(0,[(1,1,4),(3,0,5)]),(0,[(1,3,4),(3,0,5)]),(0,[(3,3,4),(1,0,5)]),(0,[(2,3,4),(1,0,5)]),(0,[(1,1,2),(3,0,5)]),(0,[(1,2,3),(3,0,5)]),(0,[(1,1,3),(3,0,5)]),(5,[]),(4,[]),(6,[(2,2,3)]),(1,[(3,1,4)]),(1,[(0,3,4)]),(5,[(0,0,3)]),(1,[(3,0,4),(3,2,4)]),(1,[(3,0,4),(0,2,4)]),(1,[(3,0,4),(3,1,4)]),(1,[(3,0,4),(0,3,4)]),(6,[(2,2,3),(2,1,4)]),(0,[(3,3,4),(0,2,4)]),(0,[(1,2,4),(0,1,5)]),(5,[(3,0,3)]),(0,[(2,2,4),(1,3,5)]),(0,[(2,2,4),(2,3,5)]),(0,[(1,1,4),(0,2,5)]),(0,[(1,1,4),(3,2,5)]),(0,[(1,1,4),(0,3,5)]),(0,[(1,1,4),(3,3,5)]),(0,[(2,1,4),(1,3,5)]),(0,[(1,3,4),(0,1,5)]),(0,[(2,3,4),(1,2,5)]),(0,[(2,3,4),(2,2,5)]),(3,[(2,0,3)]),(0,[]),(0,[(1,1,4)]),(0,[(2,1,4),(1,0,5)]),(11,[]),(0,[(3,3,4),(0,2,4),(1,2,3)]),(0,[(0,2,4),(1,2,3),(0,1,6)]),(1,[(0,2,4),(1,2,3),(0,1,6)]),(22,[]),(0,[(3,2,4),(0,1,2),(1,3,6)]),(7,[(0,0,2)]),(8,[(0,0,1)]),(0,[(3,3,4),(1,2,3),(0,1,6)]),(1,[(3,3,4),(1,2,3),(0,1,6)]),(0,[(0,1,2),(1,3,5),(3,4,6)]),(2,[(0,0,1)]),(2,[(2,0,1)]),(0,[(1,2,3),(0,1,5),(1,3,6)]),(1,[(1,2,3),(0,1,5),(1,3,6)]),(0,[(1,2,3),(0,1,5),(3,4,6)]),(5,[(3,0,2),(2,3,4)]),(0,[(3,0,4),(2,1,5)]),(0,[(3,0,4),(1,3,5)]),(1,[(3,3,4)]),(1,[(3,3,4),(0,2,4),(1,2,3)]),(7,[(3,0,2)]),(1,[(0,1,2),(1,3,5),(0,4,6)]),(1,[(0,1,2),(1,3,5),(3,4,6)]),(0,[(1,2,3),(0,1,5),(2,4,6)]),(1,[(1,2,3),(0,1,5),(2,4,6)]),(1,[(1,2,3),(0,1,5),(1,4,6)]),(23,[]),(5,[(0,2,3),(1,0,4)]),(0,[(3,0,4),(2,2,5),(1,3,6)]),(0,[(3,0,4),(2,2,5),(2,3,6)]),(0,[(3,2,4),(3,0,4),(2,2,6)]),(0,[(3,0,4),(2,2,5),(1,2,3)]),(0,[(0,1,4),(3,0,4),(1,1,6)]),(0,[(3,0,4),(2,1,5),(1,3,6)]),(0,[(3,0,4),(2,1,5),(3,3,6)]),(1,[(3,0,4),(2,1,5)]),(0,[(0,1,4),(3,0,4),(2,1,6)]),(0,[(3,1,4),(3,0,4),(2,1,6)]),(0,[(1,1,3),(3,0,4),(2,1,6)]),(0,[(2,1,3),(3,0,4),(2,1,6)]),(1,[(3,0,4),(1,3,5)]),(0,[(0,3,4),(3,0,4),(1,3,6)]),(0,[(3,3,4),(3,0,4),(1,3,6)]),(0,[(3,0,4),(1,3,5),(0,1,6)]),(0,[(3,3,4),(3,0,4),(2,3,6)]),(0,[(3,0,4),(0,2,4),(1,3,6)]),(0,[(3,3,4),(3,0,4),(0,2,4)]),(0,[(3,0,4),(0,2,4),(1,2,3)]),(0,[(3,2,4),(2,1,5)]),(0,[(3,0,4),(3,2,4),(2,1,6)]),(0,[(3,2,4),(3,0,4),(0,1,2)]),(0,[(0,1,4)]),(1,[(0,1,4),(1,3,5)]),(0,[(0,1,4),(1,3,5)]),(0,[(3,0,4),(0,1,4),(1,3,6)]),(0,[(2,1,3),(0,4,5)]),(0,[(3,0,4),(2,1,3),(0,4,6)]),(1,[(2,1,4),(1,3,5)]),(0,[(3,3,4)]),(0,[(3,3,4),(2,1,5)]),(0,[(3,0,4),(3,3,4),(2,1,6)]),(0,[(3,3,4),(3,0,4),(1,2,3)]),(0,[(3,3,4),(3,2,3),(3,0,4)]),(0,[(3,3,4),(3,0,4),(0,1,3)]),(1,[(3,3,4),(2,1,3)]),(0,[(3,3,4),(2,1,3)]),(0,[(3,3,4),(2,1,3),(3,0,4)]),(0,[(3,0,4),(0,1,2),(2,4,6)]),(0,[(3,0,4),(0,1,2),(1,3,6)]),(0,[(3,0,4),(0,1,2),(2,3,6)]),(1,[(3,0,4),(1,1,2),(3,5,6)]),(0,[(3,0,4),(1,1,2),(0,4,6)]),(0,[(3,0,4),(3,1,2),(2,4,6)]),(0,[(3,0,4),(0,2,3),(2,4,6)]),(1,[(3,0,4),(1,2,3),(3,5,6)]),(0,[(3,0,4),(1,2,3),(0,4,6)]),(1,[(3,0,4),(1,2,3),(0,1,6)]),(1,[(3,0,4),(1,2,3),(3,1,6)]),(0,[(3,0,4),(3,2,3),(1,5,6)]),(1,[(3,0,4),(3,2,3),(2,4,6)]),(0,[(3,0,4),(0,1,3),(1,5,6)]),(1,[(0,1,3),(2,4,5)]),(0,[(0,1,3),(2,4,5)]),(1,[(3,0,4),(0,1,3),(2,4,6)]),(1,[(3,0,4),(0,1,3),(1,2,6)]),(0,[(3,0,4),(0,1,3),(2,2,6)]),(1,[(3,0,4),(1,1,3),(3,5,6)]),(0,[(3,0,4),(1,1,3),(0,4,6)]),(0,[(3,0,4),(1,1,3),(0,2,6)]),(1,[(3,0,4),(1,1,3),(3,2,6)]),(0,[(3,0,4),(3,1,3),(1,5,6)]),(0,[(3,0,4),(3,1,3),(2,4,6)]),(5,[(0,2,3)]),(7,[(0,2,3)]),(8,[(0,0,2)]),(0,[(0,1,2),(1,3,5),(3,0,6)]),(0,[(1,2,3),(0,4,5),(3,0,6)]),(0,[(1,1,3),(0,4,5),(3,0,6)]),(5,[(2,0,1)]),(3,[]),(8,[(0,0,3)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(5,[(2,0,2)]),(6,[]),(7,[]),(20,[]),(14,[]),(21,[]),(7,[(0,0,3)]),(8,[(0,1,2)]),(1,[(1,2,3),(0,1,5),(3,4,6)]),(5,[(3,0,3),(2,2,4)]),(7,[(3,0,3)]),(8,[(3,1,2)]),(0,[(0,1,2),(1,3,5),(0,4,6)]),(0,[(1,2,3),(0,1,5),(1,4,6)]),(8,[(0,1,3)]),(8,[(0,2,3)]),(18,[]),(7,[(1,0,2)]),(15,[]),(7,[(2,0,2)]),(2,[(2,0,1),(0,0,1)]),(7,[(1,0,3)]),(16,[]),(7,[(2,0,3)]),(8,[(1,0,1)]),(8,[(3,0,1)]),(8,[]),(8,[(1,1,2)]),(8,[(2,1,2)]),(0,[(3,3,4),(0,2,4),(1,2,3),(0,1,7)]),(2,[(0,0,1),(0,0,4)]),(8,[(2,0,1),(2,2,4)]),(1,[(3,3,4),(0,2,4),(1,2,3),(0,1,7)]),(0,[(1,2,3),(0,1,5),(1,3,6),(0,4,7)]),(1,[(1,2,3),(0,1,5),(1,3,6),(0,4,7)]),(13,[]),(0,[(3,0,4),(2,2,5),(1,3,6),(3,5,7)]),(0,[(3,2,4),(3,0,4),(2,2,6),(1,3,7)]),(0,[(3,0,4),(2,2,5),(1,2,3),(0,1,7)]),(0,[(3,3,4),(3,0,4),(0,2,4),(1,2,3)]),(0,[(0,2,4),(3,0,4),(1,2,3),(3,6,7)]),(0,[(3,0,4),(0,2,4),(1,2,3),(0,1,7)]),(1,[(3,2,4),(0,1,2),(1,3,6)]),(0,[(3,2,4),(3,0,4),(0,1,2),(1,3,7)]),(0,[(0,1,4),(3,0,4)]),(0,[(3,0,4),(3,3,4)]),(0,[(3,3,4),(3,0,4),(1,2,3),(3,6,7)]),(0,[(3,3,4),(3,0,4),(1,2,3),(0,1,7)]),(1,[(3,3,4),(0,1,3),(1,2,6)]),(0,[(3,3,4),(0,1,3),(1,2,6)]),(0,[(3,3,4),(3,0,4),(0,1,3),(1,2,7)]),(0,[(3,0,4),(0,1,2),(1,3,6),(3,5,7)]),(0,[(3,0,4),(1,2,3),(0,1,6),(1,3,7)]),(0,[(3,0,4),(1,2,3),(0,1,6),(2,4,7)]),(0,[(3,0,4),(1,2,3),(0,1,6),(1,4,7)]),(0,[(0,1,2),(1,3,5),(3,0,6),(2,4,7)]),(0,[(1,2,3),(0,1,5),(1,4,6),(3,0,7)]),(5,[(1,0,1)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(3,[(2,0,1),(1,0,1)]),(8,[(0,0,3),(2,1,4)]),(3,[(2,0,1),(2,2,4)]),(5,[(2,0,1),(2,2,4)]),(8,[(3,1,2),(2,0,4)]),(3,[(1,1,3)]),(8,[(0,1,3),(1,0,1)]),(8,[(0,1,3),(3,0,1)]),(4,[(2,0,1),(1,0,1)]),(8,[(0,1,3),(1,1,2)]),(8,[(0,1,3),(2,1,2)]),(8,[(0,2,3),(2,1,4)]),(3,[(2,0,1),(2,3,4)]),(5,[(2,0,1),(2,3,4)]),(7,[(3,0,2),(2,3,4)]),(7,[(3,0,3),(2,2,4)]),(3,[(0,0,1)]),(1,[(1,1,4),(0,2,5),(1,2,3),(0,1,7)]),(0,[(3,3,4),(3,0,4),(0,2,4),(1,2,3),(0,1,8)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,4,5,9,12,13,17,20,21,26,27,30,33,34,35,36,37,38,39,41,42,43,44,45,46,50,51,54,58,59,62],[0,2,3,6,7,8,10,11,14,15,16,18,19,22,23,24,25,28,29,31,32,40,47,48,49,52,53,55,56,57,60,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,16,32,512,4096,8192,131072,1048576,2097152,67108864,134217728,1073741824,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,1125899906842624,2251799813685248,18014398509481984,288230376151711744,576460752303423488,4611686018427387904]
def stop_QM : List Nat := [1,4,8,64,128,256,1024,2048,16384,32768,65536,262144,524288,4194304,8388608,16777216,33554432,268435456,536870912,2147483648,4294967296,1099511627776,140737488355328,281474976710656,562949953421312,4503599627370496,9007199254740992,36028797018963968,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 389 389 8589934591 31 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[4,16,314,52,336,179,65,63,313,178,128,206,311,306,326,210],[345,113,312,103,315,299,191,71,115,265,183,300,2,301,213,34],[321,305,317,225,222,319,367,233,143,258,234,341,374,1,203,324],[17,202,332,181,12,378,386,230,182,3,13,389,212,322,169,61],[130,31,14,231,64,96,6,320,316,60,95,227,10,310,58,87],[53,9,8,390,393,89,93,0,394,335,228,127,289,101,148,129],[59,15,391,392,309,55,62,69,90,94,288,102,7,72,35,328],[395,338,180,66,204,33,396,323,308,355,70,334,412,420,473,262],[98,697,192,18,208,405,408,410,411,413,423,430,434,471,477,479],[325,511,68,80,57,23,26,32,40,43,44,381,397,216,400,401],[209,406,229,409,232,414,415,416,425,428,429,307,472,474,475,481],[488,494,502,354,260,117,135,11,371,402,407,417,421,424,427,431],[432,433,435,436,447,452,458,461,467,476,478,480,337,497,505,527],[81,266,272,91,92,106,133,673,19,25,27,29,30,37,28,343],[398,211,214,399,404,352,418,419,422,426,438,443,449,453,455,456],[457,460,464,465,466,469,482,483,484,489,490,492,493,498,499,500],[503,504,506,508,509,510,518,519,525,150,73]]
def stop_d_5 : List (List Nat) := [[w155,w0,w48,w1,w138,w156],[w0,w157,w1,w138,w3,w156],[w155,w0,w48,w158,w2,w156],[w0,w1,w159,w2,w3,w156],[w155,w160,w0,w48,w2,w156],[w0,w1,w2,w3,w161,w162],[w155,w153,w48,w1,w2,w156],[w153,w157,w1,w2,w3,w156],[w0,w157,w1,w163,w3,w156],[w164,w157,w1,w2,w3,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [4726256]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 10 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w155,w134,w0,w48,w1,w2,w156],[w165,w0,w157,w1,w2,w3,w10],[w134,w0,w157,w1,w2,w3,w156],[w166,w0,w1,w2,w3,w167,w168],[w155,w0,w48,w1,w138,w10,w169],[w0,w48,w1,w138,w156,w168],[w32,w0,w1,w138,w10,w162],[w155,w0,w1,w138,w3,w156],[w155,w0,w1,w138,w10,w170],[w0,w157,w1,w138,w3,w10,w168],[w0,w157,w1,w138,w3,w10,w162],[w171,w0,w1,w138,w3,w10,w162],[w0,w1,w138,w3,w156,w162],[w166,w0,w1,w138,w3,w10,w168],[w0,w1,w138,w3,w156,w172,w168],[w166,w0,w1,w138,w3,w156,w168],[w155,w144,w0,w48,w1,w2,w156],[w171,w0,w1,w173,w2,w3,w10],[w0,w1,w173,w2,w3,w156],[w144,w0,w157,w1,w2,w3,w156],[w0,w1,w2,w3,w174,w172,w168],[w155,w0,w48,w158,w2,w10,w169],[w0,w48,w1,w158,w2,w156,w168],[w32,w0,w1,w158,w2,w10,w162],[w155,w0,w1,w158,w2,w3,w156],[w155,w0,w1,w158,w2,w10,w170],[w0,w1,w175,w158,w2,w156,w168],[w176,w0,w1,w158,w2,w3,w156],[w176,w0,w1,w158,w2,w10,w170],[w0,w1,w159,w2,w3,w10,w168],[w0,w1,w159,w2,w3,w10,w162],[w0,w1,w158,w2,w3,w156,w162],[w166,w0,w158,w2,w3,w10,w168],[w177,w0,w1,w2,w3,w10,w168],[w0,w158,w2,w3,w156,w172,w168],[w166,w0,w158,w2,w3,w156,w168],[w0,w1,w2,w3,w156,w178,w168],[w177,w0,w1,w2,w3,w156,w168],[w0,w179,w1,w2,w3,w10,w180],[w32,w160,w0,w1,w2,w10,w180],[w160,w0,w181,w1,w2,w156,w168],[w155,w160,w0,w48,w2,w10,w169],[w0,w179,w48,w1,w2,w10,w168],[w160,w0,w48,w1,w2,w156,w168],[w32,w0,w1,w2,w182,w10,w168],[w32,w160,w0,w1,w2,w10,w162],[w183,w184,w160,w1,w3,w10,w168],[w160,w185,w1,w186,w3,w10,w168],[w155,w0,w179,w1,w2,w3,w10],[w155,w160,w0,w1,w2,w3,w156],[w155,w0,w1,w2,w3,w10,w187],[w155,w160,w0,w1,w2,w10,w170],[w0,w188,w1,w2,w3,w10,w168],[w0,w188,w1,w2,w3,w10,w162],[w160,w0,w1,w2,w3,w156,w162],[w0,w1,w2,w3,w10,w161,w168],[w166,w160,w0,w2,w3,w10,w168],[w0,w1,w2,w3,w156,w161,w168],[w189,w0,w1,w2,w3,w156,w168],[w160,w0,w2,w3,w156,w172,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 176 [68874236314304993,5404584664010657355,1085664434943418430,585195827041934864,16226076989779418699,2158122320916189441,1491055707570573157,901274430972622654,602100466203974491,10454456015403726639,54263299928764169,17877691690111746320,16069060202880677149,3522270458060864849,9297400582542532081,1468700290992435641,16069285428529683251,690772529175722081,1901046040062275860,17308315366920166897,50717]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w166,w160,w0,w2,w3,w156,w168],[w190,w0,w191,w1,w2,w10,w168],[w192,w190,w0,w1,w2,w10,w168],[w155,w145,w0,w48,w1,w2,w156],[w193,w0,w1,w194,w2,w3,w168],[w193,w0,w195,w1,w2,w3,w168],[w196,w193,w0,w1,w2,w3,w168],[w197,w0,w198,w1,w2,w3,w10],[w199,w197,w0,w1,w2,w3,w10],[w197,w200,w0,w1,w2,w3,w10],[w0,w1,w201,w2,w3,w10,w162],[w202,w0,w1,w2,w3,w10,w162],[w145,w0,w157,w1,w2,w3,w156],[w203,w0,w1,w2,w3,w156,w168],[w204,w0,w1,w2,w3,w156,w168],[w155,w205,w0,w1,w2,w156],[w205,w0,w1,w2,w156,w172,w168],[w166,w205,w0,w1,w2,w156,w168],[w155,w206,w0,w1,w2,w156],[w206,w0,w1,w2,w156,w172,w168],[w166,w206,w0,w1,w2,w156,w168],[w207,w0,w1,w2,w156,w172,w168],[w166,w208,w0,w1,w2,w172,w168],[w166,w208,w209,w1,w2,w156,w168],[w155,w0,w41,w48,w1,w2,w156],[w210,w0,w157,w1,w2,w3,w10],[w0,w41,w157,w1,w2,w3,w156],[w166,w0,w1,w2,w3,w211,w168],[w155,w153,w48,w1,w2,w10,w169],[w153,w48,w1,w2,w156,w168],[w32,w153,w1,w2,w10,w162],[w155,w153,w1,w2,w3,w156],[w155,w153,w1,w2,w10,w170],[w153,w157,w1,w2,w3,w10,w168],[w153,w157,w1,w2,w3,w10,w162],[w171,w153,w1,w2,w3,w10,w162],[w153,w1,w2,w3,w156,w162],[w166,w153,w1,w2,w3,w10,w168],[w153,w1,w2,w3,w156,w172,w168],[w166,w153,w1,w2,w3,w156,w168],[w155,w96,w0,w48,w1,w2,w156],[w171,w0,w1,w212,w2,w3,w10],[w0,w1,w212,w2,w3,w156],[w96,w0,w157,w1,w2,w3,w156],[w0,w1,w2,w3,w213,w172,w168],[w155,w214,w0,w1,w2,w156],[w214,w0,w1,w2,w156,w172,w168],[w166,w214,w0,w1,w2,w156,w168],[w155,w46,w0,w1,w2,w156],[w46,w0,w1,w2,w156,w172,w168],[w166,w46,w0,w1,w2,w156,w168],[w0,w48,w1,w215,w2,w156,w168],[w0,w48,w216,w1,w2,w156,w168],[w166,w0,w48,w1,w2,w172,w168],[w0,w48,w1,w217,w2,w156,w168],[w0,w48,w218,w1,w2,w156,w168],[w155,w219,w0,w1,w2,w156],[w155,w220,w0,w1,w2,w156],[w219,w0,w1,w2,w156,w172,w168],[w166,w219,w0,w1,w2,w156,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 262 [17406965816296349168,15428752885894112541,3712406420199509083,9156915016029838832,2125654974965864445,2818679082682575873,135404881585385051,12758715727653962014,5124517860990727605,6560651749859909392,1013561383260457996,16230414387918082528,3315178551364346322,4544664946577803281,130903585522823643,3536802579737550097,5399884370764579854,16553897284385766207,17370630418685738002,2234334282751489309,5827758780861231360,455390357408046848,1562779586374078721,8205277873972911601,13194970408083201529,14347887922405667295,16145657258667216475,1010760016976544017,63339499485004001,100055827984385]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w220,w0,w1,w2,w156,w172,w168],[w166,w220,w0,w1,w2,w156,w168],[w166,w0,w1,w98,w2,w172,w168],[w221,w0,w1,w2,w156,w172,w168],[w166,w0,w1,w98,w222,w156,w168],[w0,w157,w1,w163,w3,w10,w168],[w164,w157,w1,w2,w3,w10,w168],[w223,w0,w157,w1,w2,w3,w156],[w0,w157,w1,w163,w3,w10,w162],[w224,w0,w157,w1,w2,w3,w156],[w0,w225,w157,w1,w2,w3,w156],[w164,w157,w1,w2,w3,w10,w162],[w226,w0,w157,w1,w2,w3,w156],[w171,w0,w1,w227,w3,w10,w162],[w171,w228,w1,w2,w3,w10,w162],[w0,w229,w1,w215,w2,w156,w168],[w230,w0,w216,w1,w2,w156,w168],[w0,w1,w231,w3,w156,w172,w168],[w166,w0,w1,w2,w110,w172,w168],[w232,w1,w2,w3,w156,w172,w168],[w233,w0,w1,w2,w156,w172,w168],[w234,w0,w1,w2,w156,w172,w168],[w0,w235,w1,w217,w2,w156,w168],[w236,w0,w218,w1,w2,w156,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 74 [2818679078085618763,16069379061201694976,579938799514140529,15398019810698588527,6554056162847802807,1154523362060425996,4523189248721105,16382691925817405531,5552]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 144 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w155,w237,w134,w1,w2,w3,w10,w168],[w0,w238,w1,w2,w3,w10,w168],[w239,w0,w1,w2,w3,w10,w168],[w155,w134,w0,w48,w1,w2,w10,w169],[w134,w0,w48,w1,w2,w156,w168],[w32,w134,w0,w1,w2,w10,w162],[w155,w134,w0,w1,w2,w3,w156],[w155,w134,w0,w1,w2,w10,w170],[w134,w0,w157,w1,w2,w3,w10,w168],[w165,w0,w1,w2,w3,w10,w162],[w134,w0,w157,w1,w2,w3,w10,w162],[w171,w134,w0,w1,w2,w3,w10,w162],[w134,w0,w1,w2,w3,w156,w162],[w166,w134,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w156,w167,w168],[w134,w0,w1,w2,w3,w156,w172,w168],[w166,w134,w0,w1,w2,w3,w156,w168],[w0,w1,w240,w2,w3,w10,w168],[w155,w241,w0,w1,w2,w3,w10,w168],[w241,w0,w1,w2,w3,w10,w168],[w155,w237,w0,w1,w136,w3,w10,w168],[w0,w1,w138,w3,w10,w168,w242],[w155,w0,w48,w1,w138,w3,w10,w168],[w0,w48,w1,w138,w10,w168,w169],[w0,w1,w138,w3,w52,w10,w168],[w0,w1,w138,w3,w243,w10,w168],[w32,w0,w1,w138,w36,w10,w168],[w0,w1,w138,w3,w10,w168,w244],[w0,w1,w138,w3,w10,w244],[w0,w1,w245,w138,w3,w10],[w0,w1,w138,w3,w10,w168,w246],[w247,w0,w1,w138,w3,w10,w168],[w0,w1,w138,w110,w10,w168],[w111,w0,w1,w138,w10,w168],[w0,w1,w138,w3,w10,w248],[w249,w0,w1,w138,w3,w10],[w0,w1,w138,w3,w10,w168,w250],[w0,w1,w138,w3,w251,w10,w168],[w0,w1,w138,w3,w252,w10,w168],[w155,w0,w1,w138,w3,w10,w169],[w155,w253,w0,w1,w138,w3,w10],[w155,w0,w1,w138,w3,w254,w10],[w155,w255,w0,w1,w138,w3,w10],[w0,w1,w138,w256,w10,w168],[w0,w257,w1,w138,w10,w168],[w258,w0,w1,w138,w3,w10,w168],[w0,w1,w138,w3,w10,w168,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 144) (nx := stop_x_6) (decHints stop_P 458 [16288964481636142625,1242442840049458717,16361097157493592245,1217293379730873874,16649263446858241265,12817559566433652497,11033283078916043491,4345435631634157339,3320051093466779966,1706602453721485147,6790335392491781182,16077307404098733031,4254725093639198561,1221007355570691902,4262359156490561310,14101809538389839710,9333744364332713699,1013527310562718448,1289092588557754675,8282416906038399199,7787006351212863804,17883532372621352468,16480044584605392657,1004790641894810000,64107126352568285,13271856778562336561,1072175435445136897,1212560284206572126,10516201456370847166,2418979560305050593,16257473356674174620,431810946863317039,9300531566542188776,18346540073624884209,16199500533482785536,16144573424762609841,13177653512840420853,16843585622953034980,18302751902875386095,17429069143683800098,11208909089868220445,16171945972953964718,17371014938780769780,940423298425086353,16216908232895028031,2458416761193766912,15195183488988966673,13826365351215112400,287792976162520608,16843476955883490024,15157691434713316994,607453649133428768]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w1,w138,w3,w10,w162],[w259,w0,w1,w138,w3,w10],[w0,w69,w1,w138,w3,w10,w168],[w0,w260,w1,w138,w3,w10,w168],[w261,w0,w1,w138,w3,w10,w168],[w0,w262,w1,w138,w3,w10,w168],[w0,w1,w138,w3,w156,w10,w168],[w0,w1,w138,w3,w156,w168],[w263,w0,w1,w138,w3,w168],[w0,w264,w1,w138,w3,w10,w168],[w265,w0,w1,w138,w3,w10,w168],[w0,w1,w138,w10,w170,w168],[w266,w0,w1,w138,w10,w168],[w0,w267,w1,w138,w3,w10,w168],[w0,w1,w138,w268,w10,w168],[w269,w0,w1,w138,w10,w168],[w0,w270,w1,w138,w3,w10,w168],[w144,w160,w271,w1,w2,w3,w10,w168],[w144,w160,w1,w2,w3,w10,w168,w272],[w155,w144,w145,w1,w186,w3,w10,w168],[w155,w144,w0,w48,w1,w2,w10,w169],[w144,w0,w48,w1,w2,w156,w168],[w32,w144,w0,w1,w2,w10,w162],[w0,w1,w273,w2,w3,w10,w244],[w155,w144,w0,w1,w2,w3,w156],[w155,w144,w0,w1,w2,w10,w170],[w0,w1,w173,w2,w3,w10,w168],[w144,w0,w157,w1,w2,w3,w10,w168],[w0,w1,w173,w2,w3,w10,w162],[w144,w0,w157,w1,w2,w3,w10,w162],[w144,w171,w0,w1,w2,w3,w10,w162],[w144,w0,w1,w2,w3,w156,w162],[w0,w1,w2,w3,w10,w174,w168],[w166,w144,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w156,w174,w168],[w144,w0,w1,w2,w3,w156,w172,w168],[w166,w144,w0,w1,w2,w3,w156,w168],[w0,w1,w158,w2,w3,w10,w168,w242],[w155,w0,w48,w158,w2,w3,w10,w168],[w0,w48,w1,w158,w2,w10,w168,w169],[w0,w1,w158,w2,w3,w243,w10,w168],[w32,w0,w1,w158,w2,w36,w10,w168],[w0,w1,w158,w2,w3,w10,w168,w246],[w247,w0,w1,w158,w2,w3,w10,w168],[w0,w1,w158,w2,w3,w252,w10,w168],[w155,w0,w1,w158,w2,w3,w10,w169],[w155,w253,w0,w1,w158,w2,w3,w10],[w155,w0,w1,w158,w2,w3,w254,w10],[w155,w255,w0,w1,w158,w2,w3,w10],[w0,w1,w158,w2,w3,w10,w168,w274],[w0,w1,w175,w158,w2,w10,w168,w169],[w0,w1,w158,w2,w3,w10,w168,w275],[w276,w0,w1,w158,w2,w3,w10,w168],[w0,w1,w158,w2,w3,w277,w10,w168],[w176,w0,w1,w158,w2,w3,w10,w169],[w176,w253,w0,w1,w158,w2,w3,w10],[w176,w0,w1,w158,w2,w3,w254,w10],[w176,w255,w0,w1,w158,w2,w3,w10],[w258,w0,w1,w158,w2,w3,w10,w168],[w258,w0,w158,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 144) (nx := stop_x_6) (decHints stop_P 531 [10012040493232345064,13866192782222101773,16843867089719281401,11386195752733511727,17249031824167887071,1144195909544889988,12775305859235316912,58629259789238052,137858832964706798,17632122307934675262,1963321036920273181,5626244146871140862,2167885159235399648,8024870758219914208,16146247001162645009,16725977993740665039,16248426601694232751,1720479082014966063,17365051130582597646,4091732470982970893,1016212154189143858,15127896191258399459,17501358759953491121,5425611531602878868,1765658574838804712,13371561063639657201,17357272021664137713,16481370216229178881,16221486600388132864,1716117186225967920,16484776716168967153,2169133161197276689,7358302417229794823,16221527251183100383,5476628711194631667,18383486934063496161,2250397378567242074,5484951017062597104,5497900217122306846,10015758473025081215,142794683075091212,17705251863512150030,1004605296891467878,5828017394178645965,16282752089397694741,5698378177634438640,9087368144901510347,5693110752619312311,5439817087775674128,1066511917369454639,5498459601769469121,13957660059647402318,3579588662247327483,9292264205718962455,3320469785006946735,10992529518216813647,323700626886792265,17438534032147894048,8009007296531206822,17442823024856138763,9164490084851910,4484740]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w278,w0,w1,w2,w3,w10,w168],[w0,w1,w158,w2,w3,w10,w168,w162],[w0,w1,w158,w2,w3,w10,w162],[w259,w0,w1,w158,w2,w3,w10],[w0,w69,w1,w158,w2,w3,w10,w168],[w0,w1,w279,w158,w2,w3,w10,w168],[w0,w1,w279,w2,w3,w10,w168],[w0,w260,w1,w158,w2,w3,w10,w168],[w261,w0,w1,w158,w2,w3,w10,w168],[w0,w262,w1,w158,w2,w3,w10,w168],[w0,w1,w280,w158,w2,w3,w10,w168],[w0,w1,w280,w2,w3,w10,w168],[w0,w1,w158,w2,w3,w156,w10,w168],[w0,w1,w158,w2,w3,w156,w168],[w263,w0,w1,w158,w2,w3,w168],[w0,w264,w1,w158,w2,w3,w10,w168],[w0,w264,w158,w2,w3,w10,w168],[w0,w1,w281,w158,w2,w3,w10,w168],[w265,w0,w1,w158,w2,w3,w10,w168],[w265,w0,w158,w2,w3,w10,w168],[w282,w0,w1,w158,w2,w3,w10,w168],[w282,w0,w1,w2,w3,w10,w168],[w0,w1,w158,w2,w10,w170,w168],[w266,w0,w1,w158,w2,w10,w168],[w0,w267,w1,w158,w2,w3,w10,w168],[w0,w1,w283,w158,w2,w3,w10,w168],[w0,w1,w283,w2,w3,w10,w168],[w0,w1,w158,w2,w268,w10,w168],[w269,w0,w1,w158,w2,w10,w168],[w0,w270,w1,w158,w2,w3,w10,w168],[w0,w1,w284,w158,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w168,w180],[w160,w0,w1,w2,w3,w10,w180],[w160,w285,w0,w1,w2,w3,w10],[w32,w160,w0,w181,w1,w2,w10,w168],[w160,w0,w181,w1,w2,w10,w168,w169],[w160,w0,w27,w1,w2,w3,w286,w168],[w160,w0,w1,w2,w3,w10,w168,w287],[w288,w160,w0,w1,w2,w3,w10,w168],[w96,w160,w0,w271,w1,w3,w10,w168],[w160,w0,w271,w27,w1,w2,w3,w168],[w80,w160,w0,w271,w1,w2,w3,w168],[w160,w0,w271,w1,w2,w3,w168,w289],[w255,w160,w0,w271,w1,w2,w3,w168],[w96,w160,w0,w1,w3,w10,w168,w272],[w160,w0,w290,w1,w2,w3,w10,w272],[w155,w160,w0,w1,w2,w3,w10,w272],[w160,w0,w1,w2,w3,w291,w10,w168],[w155,w160,w0,w292,w1,w2,w3,w10],[w160,w0,w1,w2,w3,w10,w168,w242],[w160,w0,w48,w2,w3,w10,w168,w293],[w155,w160,w0,w48,w2,w3,w10,w168],[w160,w0,w48,w1,w2,w10,w168,w169],[w160,w0,w1,w2,w3,w52,w10,w168],[w160,w0,w1,w2,w3,w243,w10,w168],[w32,w160,w0,w1,w2,w36,w10,w168],[w160,w0,w1,w2,w3,w10,w168,w244],[w160,w0,w1,w2,w3,w10,w244],[w160,w0,w1,w245,w2,w3,w10],[w155,w97,w160,w0,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 144) (nx := stop_x_6) (decHints stop_P 377 [4904860090947849704,9116096046035155696,17505427760005153103,1319282012184134858,7928275638864053758,1797532272526626785,16158985849695839257,1337556933849833856,17595028399802162767,16231473274189426646,1152379375619870209,12029149652144160736,18162476408589129184,18166964474155622462,3450188726851856414,16203720648863874560,1233665577774723819,1004553065929609164,6777476597368809662,16203685484307580641,16203811926560480796,16203686254495262461,9214610303814168446,1004433623445856320,5417564213824424735,17327388521262870592,6849401872805482253,1004706297539927756,17356591768483716991,11461080801438918328,8858826409984146951,3584599153944953102,2364123657611955347,3678895949558444257,6849676924190415707,12692432441381574896,17586235528610644195,10982300440840372253,4914308310850723611,17133074236405850849,1865069159553253649,16370042458719185022,33]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w183,w160,w27,w1,w2,w3,w10,w168],[w184,w160,w0,w27,w1,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w168,w246],[w247,w160,w0,w1,w2,w3,w10,w168],[w160,w0,w238,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w110,w10,w168],[w111,w160,w0,w1,w2,w10,w168],[w160,w0,w1,w2,w3,w10,w248],[w249,w160,w0,w1,w2,w3,w10],[w160,w0,w1,w2,w3,w10,w168,w250],[w160,w0,w1,w2,w3,w251,w10,w168],[w155,w160,w185,w1,w2,w3,w10,w168],[w155,w160,w0,w1,w186,w3,w10,w168],[w160,w0,w1,w2,w3,w252,w10,w168],[w155,w160,w0,w1,w2,w3,w10,w169],[w155,w253,w160,w0,w1,w2,w3,w10],[w155,w160,w0,w1,w2,w3,w254,w10],[w155,w255,w160,w0,w1,w2,w3,w10],[w160,w239,w0,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w256,w10,w168],[w160,w0,w257,w1,w2,w10,w168],[w0,w1,w2,w3,w182,w10,w168],[w160,w0,w2,w3,w294,w10,w168],[w258,w160,w0,w1,w2,w3,w10,w168],[w258,w160,w0,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w168,w162],[w160,w0,w1,w2,w3,w10,w162],[w259,w160,w0,w1,w2,w3,w10],[w160,w0,w295,w1,w2,w3,w10,w168],[w0,w295,w1,w2,w3,w10,w168],[w160,w0,w69,w1,w2,w3,w10,w168],[w160,w0,w260,w1,w2,w3,w10,w168],[w261,w160,w0,w1,w2,w3,w10,w168],[w160,w0,w179,w1,w2,w3,w10,w168],[w0,w179,w1,w2,w3,w10,w168],[w160,w0,w262,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w156,w10,w168],[w160,w0,w1,w2,w3,w156,w168],[w263,w160,w0,w1,w2,w3,w168],[w160,w296,w0,w1,w2,w3,w10,w168],[w160,w0,w297,w2,w3,w10,w168],[w160,w0,w264,w1,w2,w3,w10,w168],[w160,w0,w264,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w187,w168],[w0,w1,w2,w3,w10,w187,w168],[w160,w0,w2,w3,w10,w298,w168],[w265,w160,w0,w1,w2,w3,w10,w168],[w265,w160,w0,w2,w3,w10,w168],[w160,w0,w1,w2,w10,w170,w168],[w266,w160,w0,w1,w2,w10,w168],[w160,w0,w299,w1,w2,w3,w10,w168],[w0,w299,w1,w2,w3,w10,w168],[w160,w0,w267,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w268,w10,w168],[w269,w160,w0,w1,w2,w10,w168],[w160,w300,w0,w1,w2,w3,w10,w168],[w160,w0,w270,w1,w2,w3,w10,w168],[w155,w96,w145,w185,w1,w3,w10,w168],[w0,w1,w301,w2,w3,w10,w168,w293],[w155,w0,w1,w301,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 144) (nx := stop_x_6) (decHints stop_P 675 [16478965125594651424,16077292134993465089,2158350602741875969,9575696161679991408,584942282695303246,16338500764360240576,10233554109104000530,1010751060008899298,4620166415482838748,1156879902125990624,1009443982801432833,301185971011786895,6582911432971190751,18082057782633542111,17301987400735546112,10024435389985487645,135689759119930370,3326154951295589920,1360858978477547745,15897291684183138318,16289039704048025630,9489103306365214337,9489667015296981275,9820077825776827230,4901210739219501535,221203714033338032,2199132875679392014,14719114189949226188,16072849053774372676,9806008643885105937,5658457845218084864,16149367380786418912,1014119505111027216,6776476327843533279,6998014379615775153,8150935890160707329,1405437475615227393,1361082222258172686,5395753386485341966,10317994428807975936,410727934498566964,2158511960107326961,1202775509298342859,16225968209010564594,18352695462201351734,16118697461745071256,17535032540427860753,3680355342178257949,7931366910641041632,13915555577331588067,16072790373621956833,2162333527726763281,16132208261158940178,1014967215457373713,4467819187338613215,2170473198936518657,1264957218942220259,1237932316786042592,153649199931523088,2158596485271380318,5622428772539162402,3611309803022719203,17132599744050114785,16072814770328431811,16071296965695902753,64495013327668513,209145467762564206,16407422778126307392,8596813466430361222,16365662891614019056,17879817247327809047,2440670682714047005,72517318495710745,2262952939]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w190,w145,w0,w1,w2,w10,w168],[w155,w145,w0,w48,w1,w2,w10,w169],[w145,w0,w48,w1,w2,w156,w168],[w32,w145,w0,w1,w2,w10,w244],[w32,w145,w0,w1,w2,w10,w162],[w155,w0,w302,w1,w2,w3,w10,w168],[w303,w0,w1,w2,w3,w10,w244],[w0,w27,w1,w194,w2,w3,w130,w168],[w183,w184,w145,w1,w3,w10,w168],[w193,w145,w0,w27,w1,w2,w3,w168],[w193,w145,w0,w1,w2,w3,w168],[w197,w145,w0,w1,w2,w3,w10],[w155,w304,w200,w0,w1,w2,w3,w10],[w200,w0,w1,w2,w3,w10,w169],[w253,w200,w0,w1,w2,w3,w10],[w145,w185,w1,w186,w3,w10,w168],[w155,w197,w145,w0,w1,w2,w3,w10],[w155,w145,w0,w1,w2,w256,w10],[w155,w145,w0,w1,w2,w3,w156],[w155,w145,w0,w1,w2,w10,w170],[w258,w305,w0,w1,w2,w3,w10,w168],[w306,w258,w0,w1,w2,w3,w10,w168],[w145,w0,w157,w1,w2,w3,w10,w168],[w307,w0,w1,w2,w3,w10,w162],[w145,w0,w157,w1,w2,w3,w10,w162],[w171,w145,w0,w1,w2,w3,w10,w162],[w145,w0,w1,w2,w3,w156,w162],[w0,w262,w1,w308,w2,w3,w10,w168],[w309,w0,w262,w1,w2,w3,w10,w168],[w166,w145,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w156,w310,w168],[w145,w0,w1,w2,w3,w156,w172,w168],[w166,w145,w0,w1,w2,w3,w156,w168],[w0,w264,w1,w311,w2,w3,w10,w168],[w265,w312,w0,w1,w2,w3,w10,w168],[w313,w265,w0,w1,w2,w3,w10,w168],[w0,w267,w1,w314,w2,w3,w10,w168],[w315,w0,w267,w1,w2,w3,w10,w168],[w155,w205,w0,w1,w2,w10,w169],[w205,w0,w1,w2,w156,w168],[w155,w206,w0,w1,w2,w10,w169],[w206,w0,w1,w2,w156,w168],[w155,w208,w0,w1,w2,w156],[w208,w0,w1,w2,w156,w172,w168],[w166,w208,w0,w1,w2,w156,w168],[w0,w316,w1,w2,w10,w162],[w0,w1,w317,w2,w10,w162],[w155,w318,w0,w41,w1,w3,w10,w168],[w155,w0,w41,w48,w1,w2,w10,w169],[w0,w41,w48,w1,w2,w156,w168],[w32,w0,w41,w1,w2,w10,w162],[w155,w0,w41,w1,w2,w3,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 144) (nx := stop_x_6) (decHints stop_P 778 [801222652414664184,13984009045336304430,16203687987814404332,13380210208978669362,4482464495148193017,2182934056521306897,13443019564590706913,12889497714035659236,1290300251795669482,1288045457346455582,1988636178232987406,1273105474448268812,5913523737897865699,3351208915899862732,5408291311703943180,10050049649747559438,16068881336109285134,16911826605305493185,17635815630879993345,2441001656648851547,14757188825326293294,16149376929351516441,616711735224598032,16217053320905102400,1504415585361246449,16293463668036410881,1360862328538738962,890338472766623502,17857017774067297326,1025289306096499981,2157407787876978220,7358302215858348171,13271610152766038495,7712054287713978769,16126333150144098667,16164913077408287681,2440685169867350720,16196035029384248974,17433716481803209731,57645249560350495,17376278113456014776,3594091181162750219,2178845979377004769,1506929942952456977,3683700262198522702,2157663145978522475,15489199955693277147,7933546607886514575,1998485657622625836,14122232814874187504,10375200558386577425,13774524172300521481,76568759266031297,7711039933749661296,3665950863088870832,9212103966144167726,18316264888687746621,16417865567685148429,16153949100396739569,17510805958410972720,12758926306899059672,10312690894403083769,572867435324608013,3340399831791232366,16694595363221650831,13554457594175885625,13554457521531111615,17023516075944435518,18248319724892041649,13957132841743552519,8205310495801471467,12811922842766611249,2203088916137971945,12391313248746155628,3388941673507774591,2264893936290031305,12817721626531365602,4254492090691387879,5655146758342238222,16307107081913350368,1052591288944304128,16145012405647815137,9361210453206652658,16730310641197376302,12618752942557685780,3740169252718391530,16700171018452218222,13899011093520256497,487]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w155,w0,w41,w1,w2,w10,w170],[w0,w41,w157,w1,w2,w3,w10,w168],[w210,w0,w1,w2,w3,w10,w162],[w0,w41,w157,w1,w2,w3,w10,w162],[w171,w0,w41,w1,w2,w3,w10,w162],[w0,w41,w1,w2,w3,w156,w162],[w166,w0,w41,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w156,w211,w168],[w0,w41,w1,w2,w3,w156,w172,w168],[w166,w0,w41,w1,w2,w3,w156,w168],[w155,w318,w152,w1,w2,w3,w10,w168],[w153,w1,w2,w3,w10,w168,w242],[w155,w153,w48,w1,w2,w3,w10,w168],[w153,w48,w1,w2,w10,w168,w169],[w153,w1,w2,w3,w52,w10,w168],[w153,w1,w2,w3,w243,w10,w168],[w32,w153,w1,w2,w36,w10,w168],[w153,w1,w2,w3,w10,w168,w244],[w153,w1,w2,w3,w10,w244],[w153,w1,w245,w2,w3,w10],[w153,w1,w2,w3,w10,w168,w246],[w247,w153,w1,w2,w3,w10,w168],[w153,w1,w2,w110,w10,w168],[w111,w153,w1,w2,w10,w168],[w153,w1,w2,w3,w10,w248],[w249,w153,w1,w2,w3,w10],[w153,w1,w2,w3,w10,w168,w250],[w153,w1,w2,w3,w251,w10,w168],[w153,w1,w2,w3,w252,w10,w168],[w155,w153,w1,w2,w3,w10,w169],[w155,w253,w153,w1,w2,w3,w10],[w155,w153,w1,w2,w3,w254,w10],[w155,w255,w153,w1,w2,w3,w10],[w153,w1,w2,w256,w10,w168],[w153,w257,w1,w2,w10,w168],[w258,w153,w1,w2,w3,w10,w168],[w153,w1,w2,w3,w10,w168,w162],[w153,w1,w2,w3,w10,w162],[w259,w153,w1,w2,w3,w10],[w153,w69,w1,w2,w3,w10,w168],[w153,w260,w1,w2,w3,w10,w168],[w261,w153,w1,w2,w3,w10,w168],[w153,w262,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 144) (nx := stop_x_6) (decHints stop_P 387 [5620859580025155196,7201786930124419299,8570603250192071966,16725942465721077550,941014814984533747,2878012117205548094,890446626633582651,16701293758182004451,14087041600648449521,7796593045612587447,18343059002727546420,4151926864234557346,18316666469707840622,72354995038642973,2457814146512044304,9358882574674547681,1730203333881622813,16283029498077722097,14173367613469597221,14631615643703450314,3017770128869826606,1512658623743656190,85533972545679336,4474359171656780798,575903182717218333,3386145000264855522,215799098450669538,2107148192547110411,340831762358602606,2168516158153444142,16222213479582547485,17424937815079980545,16272103591790909469,3320418536842468612,2157824356533674720,16214363975052238360,138145836436451887,2094594402453298461,2169855556359811101,14431205425446525920,16036683979911066090,2210244999986048684,16194399108058935264,498968133206533301,1576486939881692942,1490696630886793246,94]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w153,w1,w2,w3,w156,w10,w168],[w153,w1,w2,w3,w156,w168],[w263,w153,w1,w2,w3,w168],[w153,w264,w1,w2,w3,w10,w168],[w265,w153,w1,w2,w3,w10,w168],[w153,w1,w2,w10,w170,w168],[w266,w153,w1,w2,w10,w168],[w153,w267,w1,w2,w3,w10,w168],[w153,w1,w2,w268,w10,w168],[w269,w153,w1,w2,w10,w168],[w153,w270,w1,w2,w3,w10,w168],[w155,w96,w0,w48,w1,w2,w10,w169],[w96,w0,w48,w1,w2,w156,w168],[w32,w96,w0,w1,w2,w10,w162],[w0,w1,w319,w2,w3,w10,w244],[w155,w96,w0,w1,w2,w3,w156],[w155,w96,w0,w1,w2,w10,w170],[w0,w1,w212,w2,w3,w10,w168],[w96,w0,w157,w1,w2,w3,w10,w168],[w0,w1,w212,w2,w3,w10,w162],[w96,w0,w157,w1,w2,w3,w10,w162],[w96,w171,w0,w1,w2,w3,w10,w162],[w96,w0,w1,w2,w3,w156,w162],[w0,w1,w2,w3,w10,w213,w168],[w166,w96,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w156,w213,w168],[w96,w0,w1,w2,w3,w156,w172,w168],[w166,w96,w0,w1,w2,w3,w156,w168],[w155,w214,w0,w1,w2,w10,w169],[w214,w0,w1,w2,w156,w168],[w155,w46,w0,w1,w2,w10,w169],[w46,w0,w1,w2,w156,w168],[w320,w190,w0,w1,w2,w10,w168],[w190,w321,w0,w1,w2,w10,w168],[w322,w190,w0,w1,w2,w10,w168],[w190,w0,w323,w1,w2,w10,w168],[w155,w0,w48,w1,w2,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 144) (nx := stop_x_6) (decHints stop_P 571 [12857246912668284897,12981796837044228,792092437772000797,6338783349701484431,2161762872532787531,1368536702760383457,16266440971565207521,4603039415518297601,12397563155295870464,16143995648206037086,16146246992574447759,2378148534633021679,17524047046300909791,11177393285133586324,3593976085224512350,13382937496152659699,9705093304927782115,13903097556689765880,2216046649060485150,13912439182210473483,8858830186571763941,3842383103011272623,17857017980742124979,16153866635512347917,5183651288045723122,2159020683088420880,10079157193699353446,16406751688684142750,13906006796379369088,6773947935397679039,6655403385151668456,12978805961497768463,13902840477322031195,17705251907798757646,16992326647891901435,3842383104423359280,16410587033567648915,14932173644817567219,9292298558328681920,1872621746267994544,11205227329563262161,16721711447202920255,16556604642698157104,13554566170752781876,75105502932255183,9209118041153952785,3320251559438631349,8350232320927669765,18149794438679980017,18438263866641698708,11016200452089515805,16370027391535288606,16368881510086741489,17356838291117367386,699130159247486806,1015704556081946398,801097272432625698,12731984564230336782,10511739227154461872,10441611274852635065,3718736895176225209,1019189673154742289,15392840761640325352,17298145195751487460,18054707834021426461,5563385858458858781,6582901403544511774,5899545216189144653,1582164982]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w324,w0,w48,w1,w2,w156,w168],[w0,w48,w1,w2,w156,w172,w168],[w166,w0,w48,w1,w2,w156,w168],[w325,w0,w48,w1,w2,w156,w168],[w326,w0,w1,w2,w10,w162],[w0,w1,w327,w2,w10,w162],[w183,w193,w0,w1,w2,w3,w168],[w184,w193,w0,w1,w2,w3,w168],[w328,w193,w0,w27,w1,w2,w3,w168],[w193,w329,w0,w27,w1,w2,w3,w168],[w330,w193,w0,w27,w1,w2,w3,w168],[w193,w0,w331,w27,w1,w2,w3,w168],[w328,w193,w0,w1,w2,w3,w168],[w193,w329,w0,w1,w2,w3,w168],[w330,w193,w0,w1,w2,w3,w168],[w193,w0,w331,w1,w2,w3,w168],[w332,w197,w0,w1,w2,w3,w10],[w197,w333,w0,w1,w2,w3,w10],[w334,w197,w0,w1,w2,w3,w10],[w197,w0,w335,w1,w2,w3,w10],[w197,w185,w0,w1,w2,w3,w10],[w197,w0,w1,w186,w2,w3,w10],[w155,w332,w197,w0,w1,w2,w3,w10],[w155,w197,w333,w0,w1,w2,w3,w10],[w155,w334,w197,w0,w1,w2,w3,w10],[w155,w197,w0,w335,w1,w2,w3,w10],[w155,w219,w0,w1,w2,w10,w169],[w155,w220,w0,w1,w2,w10,w169],[w155,w0,w1,w98,w2,w156],[w219,w0,w1,w2,w156,w168],[w220,w0,w1,w2,w156,w168],[w0,w1,w98,w2,w156,w172,w168],[w166,w0,w1,w98,w2,w156,w168],[w336,w0,w1,w2,w10,w162],[w0,w337,w1,w2,w10,w162],[w223,w0,w157,w1,w2,w3,w10,w168],[w224,w0,w157,w1,w2,w3,w10,w168],[w0,w225,w157,w1,w2,w3,w10,w168],[w226,w0,w157,w1,w2,w3,w10,w168],[w0,w1,w338,w2,w3,w10,w162],[w339,w0,w1,w2,w3,w10,w162],[w223,w0,w157,w1,w2,w3,w10,w162],[w224,w0,w157,w1,w2,w3,w10,w162],[w0,w225,w157,w1,w2,w3,w10,w162],[w226,w0,w157,w1,w2,w3,w10,w162],[w171,w0,w157,w1,w2,w3,w10],[w0,w157,w1,w2,w3,w156],[w340,w171,w0,w1,w2,w3,w10,w162],[w171,w341,w0,w1,w2,w3,w10,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 144) (nx := stop_x_6) (decHints stop_P 775 [5425448750504037709,15123451895583388879,1016456827137561316,16275934347948844800,1958216747327886111,15271957950615145774,13222316799725227278,12768569042997592497,16802678936735660001,7789938792650172097,2183416886794306511,2183417418680162175,13100860931081614563,17518449372350344441,13357239892914262870,7707540426280826339,2193784871642955323,792074868127112827,16189027440297831087,16697342439744399281,12891757489270415540,2357365535867289825,2441019283957014558,4891596047535251936,15793714412095213058,826129541451867918,17055669106476377867,12745202488410513008,2449995584478511339,4467834373303837408,16190695051578450145,6071099735241981968,3522410847681804001,153123555798736974,797456955801133614,16216088379212832993,16370062240567404402,16150222772464983556,16145701923392069152,6558616606944013840,16225914139936404383,9002817730765729280,17173896649281429615,16238636588222906625,17705848189314029042,6849502128862297357,2297027231825663973,2163056923448833200,1216075330415887263,17325081676366339902,16248127504432943004,13839592380564250264,17357354958455545083,3311249368995422163,6853104891776913664,80596340870066614,1231485947904844976,580700666472173312,14928988693349906015,17415901753620887240,8207070410146868370,13691478329880469598,3339102595266249191,3599752350988172859,2169396070700694318,1072406352744881787,207150122236252093,15438167945992343314,85618910586008059,12747229698715258655,13105561907863877091,16407427353007158195,4260005153855783925,4561831897394836494,4255501554278445284,1117438914516098875,16136943098284559122,14921747243243455746,9867934886027558171,12736602156003478768,1121446867831299845,16088164217393754860,16103645341096065601,17616810312197454401,8283438840735023149,17631532019424228527,8871604310927967517,2159566042982311035,8871604311000539013,2159566040482440315,8897738771004444549,16463888232721806308,12738997654767550215,2806029201393542901,773596755121]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w342,w171,w0,w1,w2,w3,w10,w162],[w171,w0,w343,w1,w2,w3,w10,w162],[w0,w1,w2,w344,w3,w10,w162],[w345,w0,w1,w2,w3,w10,w162],[w0,w69,w1,w346,w3,w10,w168],[w347,w69,w1,w2,w3,w10,w168],[w0,w262,w1,w348,w3,w10,w168],[w349,w262,w1,w2,w3,w10,w168],[w350,w166,w0,w1,w2,w3,w10,w168],[w166,w209,w0,w1,w2,w3,w10,w168],[w351,w166,w0,w1,w2,w3,w10,w168],[w166,w0,w1,w222,w2,w3,w10,w168],[w0,w1,w215,w2,w3,w156,w168],[w0,w216,w1,w2,w3,w156,w168],[w352,w0,w1,w2,w3,w156,w172,w168],[w353,w0,w1,w2,w3,w156,w172,w168],[w166,w0,w1,w2,w3,w172,w168],[w0,w1,w354,w2,w3,w156,w172,w168],[w355,w0,w1,w2,w3,w156,w172,w168],[w0,w1,w2,w110,w156,w172,w168],[w350,w166,w0,w1,w2,w3,w156,w168],[w166,w209,w0,w1,w2,w3,w156,w168],[w351,w166,w0,w1,w2,w3,w156,w168],[w166,w0,w1,w222,w2,w3,w156,w168],[w0,w1,w217,w2,w3,w156,w168],[w0,w218,w1,w2,w3,w156,w168],[w0,w267,w1,w356,w3,w10,w168],[w357,w267,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 144) (nx := stop_x_6) (decHints stop_P 359 [2160323603709247967,535923913507594164,10268424544594100608,16952076000712933855,16157534282737129969,1218292779960166352,9787140363611335037,2196945182556020494,6777320671931141089,18308451919579921995,7845823481932434180,7810351284858461396,17357216075958419700,15050799185288748301,17367270285489683997,17501429881529032964,17357187445449367044,17158593483643117060,2242264719754730997,4540116345259232798,3312801067967780732,4547443789274029024,16920711952815886716,12469934620205539138,13565381751549552116,18176383179585679643,4691901721140461869,3313459392985624764,16263799105992984337,16069427172557575152,16488489346851079041,2183435188444154352,1692465256819646960,7789903618459632577,10311954948297325268,580684509897326846,1165863668812569651,6700848133231737315,2158035245312449011,11470168604798815971,11461152946811449825,7203846334626804449,17538132125273764702,16845679421052478307,426372880140099077,2010206]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 436 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[w144,w134,w27,w1,w2,w3,w10,w168],[w155,w144,w134,w1,w2,w3,w10,w168],[w358,w0,w27,w1,w2,w3,w10,w168],[w33,w358,w0,w1,w2,w3,w10,w168],[w358,w0,w1,w2,w3,w10,w168,w293],[w155,w358,w0,w1,w2,w3,w10,w168],[w359,w0,w27,w1,w2,w3,w10,w168],[w155,w359,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w360,w10,w168],[w361,w134,w0,w1,w2,w10,w168],[w362,w0,w41,w1,w2,w3,w10,w168],[w80,w362,w0,w1,w2,w3,w168],[w0,w41,w1,w2,w3,w10,w168,w363],[w0,w290,w1,w2,w3,w10,w363],[w134,w0,w1,w2,w364,w10,w168],[w365,w134,w0,w1,w2,w10,w168],[w40,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w10,w168,w366],[w134,w0,w41,w27,w1,w2,w3,w10,w168],[w155,w134,w0,w41,w1,w2,w3,w10,w168],[w134,w0,w1,w44,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 429 [18099718567649551479,5641706909542377394,16698812021089444839,9509419955958517281,16649263435519943185,7970113431566944660,12894404861470441625,1010183664767503134,2514336936039747083,16478918099714591550,801082047327247878,12962049062810607886,16150717633524794848,5636221252588032080,4468945099360707040,4818626656141380,10024462118373417250,570183506005647374,16840331395003747166,279537684979588612,13276433628353192286,2382454874370355936,8074923022901845522,13107452929473645518,13033611866124857315,18341874902229848040,16150504797094469888,7969979408620775864,16665543062328352992,3347837747340554287,4472884464574151393,4665695258059820555,16190616450963103713,18309068437055405590,16216902056474970884,215746040304488054,16482023107696919010,3316589636815556100,4479076662060916363,2585117007962575584,1059173854050201090,14915990220936711819,2200853109756965358,22037640419259104,2162359539658870332,48254539]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w134,w0,w1,w2,w3,w10,w168,w367],[w134,w0,w1,w2,w3,w10,w168,w242],[w155,w134,w0,w48,w1,w2,w3,w10,w168],[w134,w0,w48,w1,w2,w10,w168,w169],[w134,w0,w1,w2,w3,w52,w10,w168],[w134,w0,w1,w2,w3,w243,w10,w168],[w32,w134,w0,w1,w2,w36,w10,w168],[w134,w0,w1,w2,w3,w10,w168,w244],[w134,w0,w1,w2,w3,w10,w244],[w134,w0,w1,w245,w2,w3,w10],[w183,w134,w27,w1,w2,w3,w10,w168],[w184,w134,w0,w27,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w10,w168,w246],[w247,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w110,w10,w168],[w111,w134,w0,w1,w2,w10,w168],[w134,w0,w1,w2,w3,w10,w248],[w249,w134,w0,w1,w2,w3,w10],[w134,w0,w1,w2,w3,w10,w168,w250]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 423 [16412208231133098209,783976027876876467,16234980081552908622,4354452864139191233,9299611133573057505,4329050717127934945,16225960261979308785,4254513331061242257,3371892217162436894,17370044157605778352,4336627302272393617,16225918938106481438,4603063695722995888,4524747574419002160,2301584798565314785,17316307355517766526,2246798195703619089,12732717253227582177,2586119796872320492,16251325142348837138,2164874881621772693,16192377235567416035,18319321720260718103,796640215911287552,18319374495053134766,8110949179227782146,16275569591754558286,16767445421457534665,13021005271114091331,12817260529851609268,14988233608471970820,3331712036291676119,4341040679205990880,11402056599079027175,3346707026577384527,9007232737848361232,17830963816928948349,13612110336156231492,18319339746266167008,18341839716799662850,1157399501409149184,16194073369788810238,16647272442645380630,841833856004653311,65024012983372686,16192379932101247520,805709891752111617,814715993058185278]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w134,w0,w1,w2,w3,w251,w10,w168],[w155,w134,w185,w1,w2,w3,w10,w168],[w155,w134,w0,w1,w186,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w252,w10,w168],[w155,w134,w0,w1,w2,w3,w10,w169],[w155,w253,w134,w0,w1,w2,w3,w10],[w155,w134,w0,w1,w2,w3,w254,w10],[w155,w255,w134,w0,w1,w2,w3,w10],[w134,w0,w1,w2,w256,w10,w168],[w134,w0,w257,w1,w2,w10,w168],[w0,w1,w2,w368,w3,w10,w168],[w369,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w370,w3,w10,w168],[w371,w0,w1,w2,w3,w10,w168],[w134,w0,w372,w1,w2,w3,w10,w168],[w0,w1,w2,w373,w3,w10,w168],[w374,w134,w0,w1,w2,w3,w10,w168],[w375,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 372 [16191814083599670795,13034475819268255233,16192102082781541088,1220113654436528384,2211575159094054411,12732205157986483246,15551228654259740176,16682442474388967431,351596354920378368,17831614630854780686,14403831092961797993,4484477956479916515,16217281036633039115,1319799953603093442,13900111837797035838,1648615689978901443,16222561865848514318,5827409934475599472,1013841806757731860,5827382918589702400,16658282029374389781,13886583627392082882,14988515151185060579,8619659278452459479,14879577669189990903,18309349857957080587,16190475739241439251,1656867471775038998,16226129764127845899,1011917972583637215,16575496323477872609,16251241447592866143,16230563069062342833,792209040165224050,14681290478889721355,7953957168152307550,12740655986921397963,6967041191553564640,16658272853132239294,16214364263474401829,16239429491134423110,111]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w1,w2,w3,w376,w10,w168],[w258,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w10,w168,w162],[w134,w0,w1,w2,w3,w10,w162],[w259,w134,w0,w1,w2,w3,w10],[w377,w0,w1,w2,w3,w10,w168],[w134,w0,w69,w1,w2,w3,w10,w168],[w134,w0,w260,w1,w2,w3,w10,w168],[w261,w134,w0,w1,w2,w3,w10,w168],[w378,w0,w1,w2,w3,w10,w168],[w134,w0,w262,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w156,w10,w168],[w134,w0,w1,w2,w3,w156,w168],[w263,w134,w0,w1,w2,w3,w168],[w379,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 388 [17055237220406911153,8206615233024353204,12890462180694302526,16406679670938712803,12485169254211238016,63414656298598904,4347072250381938192,12952684839031869758,4340363089168699136,8422779005220034289,7942958327421919694,13899155102278033099,18306916136399384803,17056184154858601440,13682977383215041265,18307674219951650540,9587588458710360079,855344214435188959,16239430425253052926,210737689465352271,2166488841483313470,6806034931815160351,11488249320304553675,6808285643783696616,16834242123006271775,17719234681874394642,16248437347945144729,6776683864040661335,4903573494281813985,2251259668890261219,21319646948757739,6778472890402267467,4524761086361121969,1054112662221246012,8409038482081887457,2194067468366648503,16374547178540719676,10511170723808636432,16258269599254187539,2168799390738653438,6048863489541910347,16232930055107387361,16070811668750073459,16191056254134514016,1144108918490856979,458256]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w134,w0,w264,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w380,w168],[w265,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w10,w170,w168],[w266,w134,w0,w1,w2,w10,w168],[w381,w0,w1,w2,w3,w10,w168],[w134,w0,w267,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w268,w10,w168],[w269,w134,w0,w1,w2,w10,w168],[w134,w0,w270,w1,w2,w3,w10,w168],[w382,w0,w27,w1,w2,w3,w10,w168],[w155,w382,w0,w1,w2,w3,w10,w168],[w0,w1,w136,w3,w137,w10,w168],[w0,w1,w139,w136,w3,w10,w168],[w0,w1,w136,w3,w10,w383,w168],[w0,w1,w384,w136,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 343 [5723641787508413409,1578439193147609317,18307290680465024798,17429280283960534805,8494070984144395794,16216906897919389534,6980357381152661110,1963391393540341267,1215986184869053438,1468418970498164590,16769118787275785214,18341857310856244403,17058482956607032064,17575102705134419458,14663310418968514082,16653972184527660894,9659654848844074498,4277980665510125791,12745201230903969022,10812572474845044456,210737139703873163,2166489391239127358,2200956729060620959,7418753202227409633,13465884156218106443,13038131473607951588,4539877042998550027,1019467379315252776,1007505453046264033,12834715657680445878,6778449262710695796,6980300138164468539,5637132413992941548,4268249242755866849,8782333987235172583,16134943970582126366,3346674950833509552,1362122326414138994,17302806122549077870,8219433456420462215,8205905369376911918,6489712266158]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w1,w136,w3,w10,w168,w385],[w0,w1,w386,w136,w3,w10,w168],[w144,w0,w27,w1,w136,w3,w10,w168],[w155,w144,w0,w1,w136,w3,w10,w168],[w0,w1,w138,w3,w137,w10,w168],[w0,w1,w138,w139,w3,w10,w168],[w0,w1,w138,w3,w10,w383,w168],[w0,w1,w138,w384,w3,w10,w168],[w0,w1,w138,w3,w10,w168,w385],[w0,w1,w138,w386,w3,w10,w168],[w144,w0,w27,w1,w138,w3,w10,w168],[w155,w144,w0,w1,w138,w3,w10,w168],[w0,w27,w1,w138,w2,w3,w10,w168],[w155,w0,w1,w138,w2,w3,w10,w168],[w0,w48,w1,w138,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 321 [16650368703239811815,8192013838719377699,359751332831101182,359745079744760850,12876620259229832679,7947575649178619380,16667342002937800679,13699493628079967779,14047257769058116071,1014121428259074785,12834715657682542967,6778449262710695796,16251274431432178491,936206567712296577,16171886306180300444,2513138266378191103,1440712213173166048,2383725678927671778,16250962172579357415,4472706055941783153,117066218452741167,16223056840084095566,2441002081868185903,16767150445488812482,8926431339225605299,2875317570956561182,16347511878795010062,16163026597176294915,426067218323435041,16162913155180388766,3328971585186824737,18338673165474870752,14722089733664596748,5701960220295770345,5664425456272599085]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w0,w1,w138,w3,w31,w10,w168],[w32,w0,w1,w138,w3,w10,w168],[w97,w0,w1,w138,w3,w10,w168],[w0,w27,w1,w138,w3,w10,w168],[w0,w1,w138,w3,w10,w130,w168],[w80,w0,w1,w138,w3,w10,w168],[w33,w0,w1,w138,w3,w10,w168],[w0,w290,w1,w138,w3,w10,w168],[w0,w1,w138,w3,w10,w168,w293],[w155,w0,w1,w138,w3,w10,w168],[w304,w0,w1,w138,w3,w10,w168],[w0,w1,w138,w36,w3,w10,w168],[w0,w1,w138,w3,w10,w100,w168],[w133,w0,w1,w138,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 353 [16216897263285370849,1044958125723084024,1440617995132586465,8065404444686212882,17791972704313400859,16725154132641484742,18008150956345925807,11241017805053296245,63785538912603036,2306074246189347024,1009055862954806030,12745290965272305698,279808108506698468,11248009354153026110,3318958358686183246,10276244612072735375,12736144728962154464,8498899487956020192,18437938569924767970,16144574731684552704,16257431841785704735,16190694707680128513,3319153821407641983,1002879814926000770,16167574060215173602,9358231639345339922,10307910518812118400,2450238310558249171,2170737219636112719,16641048013473448931,16161431147205586705,16242499105785490984,16719893012323171840,13183137550985601327,9216632034079813276,1290783286753421760,16145413364671427039,2513284513121173008,9371144234591096801,13907081214548893454,569457533316367849]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w4,w0,w1,w138,w3,w10,w168],[w0,w1,w138,w387,w3,w10,w168],[w0,w1,w138,w3,w10,w168,w169],[w388,w0,w1,w138,w3,w10,w168],[w253,w0,w1,w138,w3,w10,w168],[w0,w1,w138,w3,w254,w10,w168],[w0,w1,w138,w3,w10,w168,w289],[w255,w0,w1,w138,w3,w10,w168],[w389,w0,w1,w138,w3,w10,w168],[w0,w1,w390,w3,w10,w168],[w0,w41,w1,w384,w2,w3,w10,w168],[w96,w0,w1,w384,w2,w3,w10,w168],[w0,w1,w384,w2,w3,w130,w168],[w0,w41,w1,w2,w3,w10,w168,w385],[w96,w0,w1,w2,w3,w10,w168,w385],[w304,w0,w1,w2,w3,w10,w385]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 291 [11392358562658705783,2205656671950339608,13985644985605713889,58513254087597561,59075750204006862,11177354963218993360,1858545188773896929,1165887766508199710,16251258533832339935,13911874382857693642,1359530631586779625,1220441131187298062,2166354432771874846,1058872588401455072,1841709494346735486,13952117277546635022,18303242420624426473,17647850752758946824,2661680021522627613,1080303028791156960,16161436506992087371,4470240362701151,1040612857342593790,5324976894900199398,12889916258527210142,5664312434174162153,16767429378782970848,13106299587649398210,18341786884340843753,1578446676574136079,2585152080662395966,14474655182799956750,12961445609244332773,14979549597576707808,40464]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w0,w1,w391,w3,w10,w168],[w144,w160,w1,w2,w3,w10,w168],[w144,w96,w145,w1,w3,w10,w168],[w144,w145,w27,w1,w2,w3,w10,w168],[w155,w144,w145,w1,w2,w3,w10,w168],[w144,w0,w1,w44,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w10,w168,w367],[w144,w0,w1,w2,w3,w10,w168,w242],[w155,w144,w0,w48,w1,w2,w3,w10,w168],[w144,w0,w48,w1,w2,w10,w168,w169],[w144,w0,w1,w2,w3,w52,w10,w168],[w144,w0,w1,w2,w3,w243,w10,w168],[w32,w144,w0,w1,w2,w36,w10,w168],[w144,w0,w1,w2,w3,w10,w168,w244],[w144,w0,w1,w2,w3,w10,w244],[w144,w0,w1,w245,w2,w3,w10],[w0,w27,w1,w392,w2,w3,w10,w168],[w144,w184,w0,w27,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w10,w168,w246],[w247,w144,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w110,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 558 [11413779650204532321,9217235597538519524,7726788531020303856,16291409645853130615,2170989274260025583,3365883261040847595,1155347207212632062,2162327887249727550,5435434795190197282,16149941390419053414,2442954403041213969,2168703959920708622,16192426450907958802,126594341678099973,11395761482415098638,3524282078258548299,63347279645958222,9803796392447697486,5697515383540473617,16230468455802613276,18433055290561533265,3320101034001744380,5472239499716124472,1007751743434272993,12745498764669555140,16263639508335007157,12832091319010782645,1004833016880500973,5828191116875325255,7137631674212543925,16257443860230274779,4674688094578094143,16483998951560114461,17356606971809230257,5756122914442927647,9808297792534100864,4268273412817870609,16090818007372381039,1985827611927977536,14335268224477815374,3336074567930433761,1013559704143402257,7947989195155353826,16287535107679616523,796657807841408337,2341840701554934239,17861678593316947198,10266203543646070541,13394231341539737099,4488714442752525540,16478917457262833154,5408853939269148166,8134347411129689870,13220005277532670704,9155381204305264130,9194084240801234809,4468117291957439609,5442618858135383628,17325603263093008190,4969516528177138468,10317249178873527819,16191815058495955889,542815950188719]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w111,w144,w0,w1,w2,w10,w168],[w144,w0,w1,w2,w3,w10,w248],[w249,w144,w0,w1,w2,w3,w10],[w144,w0,w1,w2,w3,w10,w168,w250],[w144,w0,w1,w2,w3,w251,w10,w168],[w155,w144,w237,w0,w1,w2,w3,w10,w168],[w155,w237,w0,w1,w2,w3,w10,w168],[w155,w144,w0,w1,w186,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w252,w10,w168],[w155,w144,w0,w1,w2,w3,w10,w169],[w155,w253,w144,w0,w1,w2,w3,w10],[w155,w144,w0,w1,w2,w3,w254,w10],[w155,w255,w144,w0,w1,w2,w3,w10],[w144,w0,w1,w2,w256,w10,w168],[w144,w0,w257,w1,w2,w10,w168],[w0,w1,w2,w393,w3,w10,w168],[w394,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w395,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 444 [9731699893470953179,16325013087158480523,1005396653935419572,143685149994967447,16647272420245288162,10317230460622479615,17188935807060872738,16717888749341703899,14548612522775605792,9082368608000934628,17645302245308363234,16154181718126802701,8266208564962528771,7947479132637553166,16216908581043119079,3594222156974435889,2175841014969131102,13765463970935800064,10306222051819523699,16662758637920191219,8547566512989450928,5404609047036094111,16483702535676422014,16083776973283844387,12760194050396590928,4472726298876568773,14177585743300269247,2161974246166522868,137093784698691228,17373885568908128528,8148226545575715318,17370384729643953671,16214631111565731085,17370983088156262006,7947778029306175944,2159194677106974498,16653750621945925360,1004722779636333044,8898682822985966039,18311776690810606305,2193498476455649540,5629604980191563566,18330460836326322145,18319252019168074517,18308519754885683978,4255350660446676481,212198073322561806,12241098500955050496,137555576889533982,10380771525535859906,4506729164030128609,946913]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w396,w0,w1,w2,w3,w10,w168],[w144,w0,w372,w1,w2,w3,w10,w168],[w0,w1,w2,w397,w3,w10,w168],[w374,w144,w0,w1,w2,w3,w10,w168],[w398,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w399,w10,w168],[w258,w144,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w10,w168,w162],[w144,w0,w1,w2,w3,w10,w162],[w259,w144,w0,w1,w2,w3,w10],[w0,w1,w400,w2,w3,w10,w168],[w144,w0,w69,w1,w2,w3,w10,w168],[w144,w0,w260,w1,w2,w3,w10,w168],[w261,w144,w0,w1,w2,w3,w10,w168],[w0,w1,w401,w2,w3,w10,w168],[w144,w0,w262,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 416 [17128008192272263399,2194921735191965306,2027233398040362635,13179377996696446492,6910296929244968429,8119956243690757649,2173240936692582398,3325881034874457228,2163009937241695207,2307182081332899041,12979165158268002273,13915800890342723555,3376312129256559812,13707565850513263633,9803838330498981595,6862143615979699003,4300168240636814257,1014634492187647758,1697594623948427520,3336074664049595662,2158562526007006481,1144191252912202220,3441276870581097406,7934470966712603212,4274180907090853435,4305119442867097390,17574092202887236622,4314712531495948256,5515768171870261086,15814088541383278412,1215989483286936975,1563275934662975246,1752146017605183374,67529942037627902,10074127823648645422,18243819504949854462,11671895569570140626,13107619075512474143,16465405922146939876,16658317471659570096,5621325660052752891,11461943138598325767,16658279223920802299,2238849866461714935,1497293790064292075,3328511835714618366,1851506189741731601,12824878990241938734,1490696673061630177,126]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w144,w0,w1,w2,w3,w156,w10,w168],[w144,w0,w1,w2,w3,w156,w168],[w263,w144,w0,w1,w2,w3,w168],[w402,w0,w1,w2,w3,w10,w168],[w144,w0,w264,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w403,w168],[w265,w144,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w10,w170,w168],[w266,w144,w0,w1,w2,w10,w168],[w0,w1,w404,w2,w3,w10,w168],[w144,w0,w267,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w268,w10,w168],[w269,w144,w0,w1,w2,w10,w168],[w144,w0,w270,w1,w2,w3,w10,w168],[w145,w0,w27,w1,w158,w2,w3,w10,w168],[w155,w145,w0,w1,w158,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 411 [17374623414929588449,12817685535210449693,3336060439058259444,1084827724583550683,5416351666180693530,16658335420173601655,3738337824734569665,16216321935501484302,16243672351409103186,11597861211491983680,5412787712346167823,16243342430971621983,8350193726087131167,1621541117359033598,6980303436897181486,3338559236364176881,6806593870649892833,13254395931626732257,13723279345767750527,17791221932379477327,1365970642873167634,13695693781546819886,17374658607891613927,8147345421029731101,3321546420687790190,3320417457814772111,16228173646229618197,4603181252518768735,17357169835513056880,8133795724776282125,16232677250151940606,76807685514722942,9002051241222037211,3314903995224329054,13308628979910837239,17358881712297112813,2162263690707897122,16102354398316780407,13969935402884004480,17897550118827647922,16408274838910371341,16216900201048076367,12952879394299842032,10812572474849237224,1237927084492586635,1913767917581533407,10042598229209245486,9151432119408582942,49733114257372936,3332397646215146347,920350]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w145,w0,w1,w405,w2,w3,w10,w168],[w176,w145,w0,w1,w2,w3,w10,w168],[w0,w48,w1,w158,w2,w3,w10,w168],[w32,w0,w1,w158,w2,w3,w10,w168],[w0,w27,w1,w158,w2,w3,w10,w168],[w80,w0,w1,w158,w2,w3,w10,w168],[w0,w290,w1,w158,w2,w3,w10,w168],[w155,w0,w1,w158,w2,w3,w10,w168],[w0,w1,w175,w158,w2,w3,w10,w168],[w406,w0,w1,w158,w2,w3,w10,w168],[w0,w1,w405,w158,w2,w3,w10,w168],[w407,w0,w1,w158,w2,w3,w10,w168],[w0,w1,w408,w158,w2,w3,w10,w168],[w176,w0,w1,w158,w2,w3,w10,w168],[w0,w1,w158,w2,w36,w3,w10,w168],[w0,w1,w158,w2,w3,w10,w100,w168],[w133,w0,w1,w158,w2,w3,w10,w168],[w4,w0,w1,w158,w2,w3,w10,w168],[w0,w1,w158,w2,w387,w3,w10,w168],[w0,w1,w158,w2,w3,w10,w168,w169],[w388,w0,w1,w158,w2,w3,w10,w168],[w253,w0,w1,w158,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 653 [1038939561036751072,16340947192290652384,973022718778540581,16478917526518893374,16401570945793998340,16217017102215930564,9286156426709164738,9117380082540416542,4594603039347606243,17276338306770543150,2288813760172110357,16217056539411933230,16224659342945422892,16302475263254541809,16160603827570479488,4612848969186411042,13970842183662437440,3314897948460844271,2173918244746845948,16239425969871258337,18163441580865750896,2485436181929509983,4760686672209912447,13815905108376159232,16725860916558289916,16299648957543477187,16140052334701309891,279538212223829729,2427970570920271040,3305836610328597244,66640403564191774,2643861472370221535,7929506339498353179,3326999310866711584,4757739430769483516,1216567842769340129,1733360153849984846,16194592403357171649,16286142436237598247,9353709227037686771,9871360385975747310,2160827057012900703,18184634532916677647,3022178991915417646,2232681295581790927,2163382728220728848,1297667844552913375,16167063028316961902,18304009991626818081,2167329918250056705,18166977879298866210,18171496515598868988,1144035328668066078,14757205421737824032,3450124589593459724,1301885489553422320,4612862603627192094,2157643072123171297,14114568072125997503,14920444931243573199,9286719854132870682,3321596121541107982,2199130041258742248,808578865571040,16238590670932025886,6773942833704328708,18889334055391]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w0,w1,w158,w2,w3,w254,w10,w168],[w0,w1,w158,w2,w3,w10,w168,w289],[w255,w0,w1,w158,w2,w3,w10,w168],[w389,w0,w1,w158,w2,w3,w10,w168],[w145,w0,w271,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w10,w168,w272],[w160,w145,w0,w27,w1,w2,w3,w10,w168],[w33,w160,w145,w0,w1,w2,w3,w10,w168],[w160,w145,w0,w1,w2,w3,w10,w168,w293],[w155,w160,w145,w0,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w409,w10,w168],[w160,w0,w181,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w286,w168],[w160,w0,w271,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w168,w272],[w160,w0,w292,w1,w2,w3,w10,w168],[w96,w160,w0,w1,w3,w10,w168],[w160,w0,w48,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w31,w10,w168],[w32,w160,w0,w1,w2,w3,w10,w168],[w97,w160,w0,w1,w2,w3,w10,w168],[w160,w0,w27,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 786 [206903911424994528,206919467841351955,1441380089634938628,18303158630945115998,17276336073747914499,721384120128577029,206918176066372158,17933611618524065739,153650451395387461,1809899217964046414,17449161847238680721,5621300604889587932,6775631962488833761,16622903890636967531,8583305510880863408,16162939048512647391,7723115585085310640,2191949187490309808,16072803802673103072,1206968967169439728,3147292554223774,9189577476193059403,2163294484967585656,2453054559977761643,2450151719927090699,76568575436923499,4544325546665840930,16734930974149783102,17357240414407344561,13913339723555866893,16623878043094357484,16623604460643300274,12963630611453753745,9683338330024833251,15853002691986775102,16072928925242487772,16626659885154337298,4497722583336413363,2958284925452945072,27093263320528096,17502874808400748034,18234497538967219981,16622802078608857931,17491768734312264769,1612852077909703949,17659422283938207873,17777698804850516269,3313748589814972717,9155241789820690337,1250608774598013152,1005113325060621403,16203788860153454350,16099173696109195488,16623032682215767314,7002517914279575936,5635095225561376432,256950430383650272,1009155986485027342,806972154668131039,13272986065707141118,7764537743277682694,1009900332763832496,14730770075166129868,12776391453962962990,16764683448872932789,9921675836144018353,17133531497409409848,2885412303624351220,15866794955170057948,3738355124165337052,16307025973838145614,2143961972669042194,16746193279776907070,16072935926534639091,3310146694113519792,1359909202290421858,17357240414336301362,2441810922174384909,4470752916371607260,2512870250956833768,12961951414600191433,1564351191684383715,12839184279922036257,10827897182192791778,1047070307155668489,17359477904308810169,2199999021660274989,10439099743726215903,17430497220494406117,2486295293786575405,12731692789035838960,2097664]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w160,w0,w1,w2,w3,w10,w130,w168],[w80,w160,w0,w1,w2,w3,w10,w168],[w33,w160,w0,w1,w2,w3,w10,w168],[w160,w0,w290,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w168,w293],[w155,w160,w0,w1,w2,w3,w10,w168],[w304,w160,w0,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w36,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w100,w168],[w133,w160,w0,w1,w2,w3,w10,w168],[w4,w160,w0,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w387,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w168,w169],[w388,w160,w0,w1,w2,w3,w10,w168],[w253,w160,w0,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w254,w10,w168],[w160,w0,w1,w2,w3,w10,w168,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 774 [16095544071021966562,16153889460096712754,3314897875550084643,3310688615132028124,17356929236279942179,7740313397343830829,16107107162348413151,13033504030020790960,14488888618435610344,4128726148505677,16191820693212498699,3665693148301041187,13348118500395349797,5631597678350864817,7729412679265477131,15072970573077733700,1013838369039189056,18320362612559950047,1432195353531038477,796578455289205248,1459236666719951678,2512760252243698222,3310465159511802402,7308052755374940771,4572048563818679830,17884602394158882990,14830110442819520236,16149605841724714493,12760299656530816240,16072869963089838149,2228422061409521698,3311028492232077323,3313016409279226034,3310377920575496115,3665671583370260451,7932774154105720351,1360665511692469475,14757238819463032001,14708341578485809887,1459241923823556044,7127079511096801409,3312433707727358600,17907511546079272740,15870270058273468973,15914705331771596558,1432991227098443249,4469453654323422062,16234923889531568863,11830375704221519344,13603650641316418048,3310747023340936705,353653772276525236,10439070659828304942,13970498109100985865,13988991244040016109,15879189677731237405,4475048467434365774,4469507405400628275,10294221375603002572,16167390021338141920,16379034259949805344,329661271196790293,3941048815137710400,1026331291659984702,3311051593927749857,3743667742870287170,5971734469408738834,2679062340243218192,9502892635422884065,3954492744080351522,10439077944143830110,3315186016551714333,16171136663692727007,16092819357198114595,352246240396580434,10439077931207937118,1288226503324081694,3986494353355914753,1016652891181044447,27550433027264735,16110833751354773018,14064161142773582418,2040938901463408864,7965616504669810161,350332089816432864,1032132722114456350,724499509204177631,144121982446253280,17432802363015355422,20952393261]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w255,w160,w0,w1,w2,w3,w10,w168],[w389,w160,w0,w1,w2,w3,w10,w168],[w0,w1,w410,w2,w3,w10,w168],[w411,w0,w1,w2,w3,w10,w168],[w145,w0,w412,w1,w2,w3,w10,w168],[w413,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w414,w10,w168],[w415,w145,w0,w1,w2,w10,w168],[w0,w1,w416,w2,w3,w10,w168],[w417,w0,w1,w2,w3,w10,w168],[w0,w418,w1,w2,w3,w10,w168],[w419,w0,w1,w2,w3,w10,w168],[w0,w1,w420,w2,w3,w10,w168],[w0,w421,w1,w2,w3,w10,w168],[w145,w0,w1,w422,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 308 [16160625062356367024,16145830038236966388,1805382569200397942,8421802432907108497,117338781641215479,4855688943300173582,7124450716599890400,10233554315228769812,16671817713715114209,7936438336067206753,18332435126080032283,1948649502376073985,7727624888128890014,483767552870244366,65124103319840432,12745308352172388471,281109803207362276,3344782699799661486,16149357606561934923,930752976870880948,18319251551764473758,16911104460741339140,3344767609613451503,1005605497221423072,18305129316776534346,13321719783969659648,10367424996887628513,18303158772930961730,18304284329776242954,2395886461671563795,16347579459397895326,16016462399354084937,11405900961238463462,16623597724367238370,3594191696388173330,385166]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w423,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w424,w10,w168],[w425,w145,w0,w1,w2,w10,w168],[w96,w145,w0,w27,w1,w3,w10,w168],[w155,w96,w145,w0,w1,w3,w10,w168],[w0,w1,w301,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w10,w168,w242],[w145,w0,w48,w1,w2,w31,w10,w168],[w145,w0,w48,w1,w2,w3,w10,w168,w293],[w155,w145,w0,w48,w1,w2,w3,w10,w168],[w145,w0,w48,w1,w2,w10,w168,w169],[w426,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w52,w10,w168],[w427,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w243,w10,w168],[w32,w97,w145,w0,w1,w2,w10,w168],[w32,w145,w0,w1,w2,w36,w10,w168],[w0,w302,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w10,w168,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 544 [5636221252586090720,3319688044050037216,16361038276964783584,16176387693566408376,16242810358977211934,1152377383256207407,1161893718853184363,1000214792660639534,1067002234013484542,764272780580612272,135428910096252960,2441019416954199902,66405065136451586,16366644960857951884,12352953655733774337,1024396151881593630,7714248409593069288,3310485410276092846,13970536673520705810,4674470436271821536,13695661094430051834,3596888328632819244,3310858338817968174,7124428617617105542,919333704620464918,16251464434194461217,2879401558396666675,8133262392885977823,1045646098635492354,10441668501263874176,5635429592791388601,14127224961681463313,3679863308465091297,7124431735721911007,16231008108777221658,1006731397397472000,15862539003580375434,13052239908596219410,16339588774019076272,2167325564875960871,16361892573065450675,7714381311198634159,1152072891834032398,1595082540384648723,1014403663426964350,1008033218358881836,16261173474644845012,9377586825006121023,16264237620285612606,1360700829345177778,16739381798477307521,3310486514075316464,17357205243673239922,2486284477716755469,9116378312018570923,16765227932932062779,16775534290171469839,2209911186201307200,16911069275016584993,12733966287748402705,1518045178987145904,12101777689295064094,5755895135041216798,451264]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w145,w0,w1,w2,w3,w10,w244],[w145,w0,w1,w245,w2,w3,w10],[w155,w97,w145,w0,w1,w2,w3,w10,w168],[w0,w27,w1,w194,w2,w3,w10,w168],[w0,w1,w194,w2,w3,w10,w168],[w428,w0,w27,w1,w2,w3,w10,w168],[w183,w145,w27,w1,w2,w3,w10,w168],[w184,w145,w0,w27,w1,w3,w10,w168],[w33,w145,w0,w27,w1,w2,w3,w168],[w145,w0,w1,w2,w3,w10,w168,w246],[w247,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w27,w1,w2,w3,w130,w168],[w429,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w110,w10,w168],[w111,w145,w0,w1,w2,w10,w168],[w145,w0,w1,w2,w3,w10,w248],[w249,w145,w0,w1,w2,w3,w10],[w430,w0,w1,w2,w3,w10,w168],[w80,w33,w145,w0,w1,w2,w3,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 458 [13540233005822256104,16586185741890913002,18319269615943004648,1291047335789520896,4468101620393582785,16142306352610349282,71514325518347798,9857478057978102504,17438149058343416593,9122936077310669357,12686467385245896236,7750888364159814633,3527179748200087598,1009583397632232267,292288803240496747,13539704917178870558,2336043698867061476,4468948221540866962,1016818517907283500,10271516877850428647,1041714357880200091,17014038515662953355,16070044000758530284,337896275419467042,5641671148949228363,14043546216225353952,2471106527323103970,13898357137009602784,873138332809478368,16357601023892701230,6773624958714064384,135326450691358220,16478917526969050958,1013066782428044804,17297910516590599755,4470738481172308101,148060108874604203,7754673485141603039,8782246509589619278,13482971447222062,3312413061094071979,8578778843644160019,16752830859370707758,63681518482665519,1005113082709684959,1216545836069101191,16081825269997056735,18303441437579143536,12339304645577990706,12892240986892263598,16150717542941002728,12326068561590609584,5621181587564519518,16145029790936727586,235613730]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w33,w0,w431,w1,w2,w3,w10,w168],[w0,w431,w1,w2,w3,w10,w168],[w33,w432,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w10,w168,w250],[w433,w145,w0,w1,w2,w3,w10,w168],[w0,w1,w434,w2,w3,w10,w168],[w145,w0,w290,w1,w2,w3,w10,w293],[w435,w0,w1,w2,w3,w10,w168,w293],[w436,w145,w0,w1,w2,w3,w10,w168,w293],[w436,w0,w1,w2,w3,w10,w168,w293],[w436,w0,w1,w2,w3,w10,w168],[w155,w145,w0,w1,w2,w3,w10,w293],[w145,w0,w1,w2,w3,w251,w10,w168],[w155,w145,w200,w0,w1,w2,w3,w10,w168],[w155,w200,w0,w1,w2,w3,w10,w168],[w200,w0,w1,w2,w3,w10,w168],[w155,w437,w0,w1,w2,w3,w10,w168],[w155,w145,w185,w1,w2,w3,w10,w168],[w155,w145,w0,w1,w186,w3,w10,w168],[w145,w0,w1,w2,w3,w252,w10,w168],[w155,w304,w145,w0,w1,w2,w3,w10],[w155,w145,w0,w1,w2,w3,w10,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 639 [2513791348568501771,3323731765502020446,13037288560987123943,3529008373805485542,13839116481617357598,2526278257345999330,13323530073513525323,16171021283641967332,7947496593245398199,12732204178633269728,16149358555371351536,134864357002764489,16196598054549062120,5448794671134925507,2163668127923167310,2191861028267012834,1008249830536775393,1018341479252278497,3310708822102647008,3319962934193611319,16196598698110297568,14852883804446293520,810121130997980684,16339588054992686174,1650201889346217651,3182934433677798158,11592017092439575552,2385993765549946092,14186407205351325740,1012221941555007500,6785831775614221856,12745235513282180066,16361308114796802224,17449164603591969540,795745650005161741,2213253078176506592,1216089813537829088,135629217194902529,6785849367632809488,16339588038600434257,3182932420505054711,5650660738871946859,1038957141809634841,13915208672951263424,280080847552381644,1249517934208928846,16243077309435114207,16162879348687495883,5620739462665212101,3179004169106276833,2370069981076328830,13931373010843386130,4467817946093989392,3179034330918678796,16376214708437442622,4519748767260161,3665649305106178828,16171101367070297609,8092454144347999809,12889401033210354167,9740708614809267716,1154125667142938096,1015969493356371998,3324184488465969632,5623965889508160273,9155281747799051281,3318127210311900948,1005236060777831980,1301040439170818357,3217590979452264478,44]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w155,w253,w145,w0,w1,w2,w3,w10],[w155,w145,w0,w1,w2,w3,w254,w10],[w155,w255,w145,w0,w1,w2,w3,w10],[w0,w438,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w256,w10,w168],[w145,w0,w257,w1,w2,w10,w168],[w0,w1,w2,w3,w439,w10,w168],[w145,w0,w1,w2,w3,w294,w10,w168],[w258,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w10,w168,w162],[w145,w0,w1,w2,w3,w10,w162],[w259,w145,w0,w1,w2,w3,w10],[w440,w0,w1,w2,w3,w10,w168],[w145,w0,w69,w1,w2,w3,w10,w168],[w441,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w442,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 487 [1246947784120081932,13771445677487685859,2162256746548223755,80062999805423841,17357205205665328158,16221412673570337227,2314311795116150256,14042274333567426066,16149358656350848480,13065189716615289841,16069106261781065221,16134723956122717953,1794315986279468704,1512649699060670590,2224987257127768290,16357353199561137966,16216897149766426114,1197922334459039269,16144558117184659246,16911612996042522687,12323535784839490561,1021207170952849486,802817145486320608,2209977862472460299,9359522260662801480,5657612607347089934,3310400816069864114,16747598211240605895,13889134971916379061,17910782592713615360,9554754414407791661,9524905339292003652,188885122747000891,9502645843598328543,207378752018243784,16235746101679909644,3346982667416574089,9719258386134860300,4505362003019353934,868781220266778283,17502028191029393422,3310963775623601744,868077821600905414,18064059789834552031,4391308566924568621,786638861532786912,10079370667132903710,16221973239503511598,18018325831905837087,18303441437580042463,17993768037272734484,6775922625574050636,6781629196920750305,157068438754165987,12889505409472258667,16479199570427774692,16747515021816249888,16911616798263827972,98590337]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w145,w0,w260,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w443,w10,w168],[w261,w145,w0,w1,w2,w3,w10,w168],[w444,w0,w1,w2,w3,w10,w168],[w145,w0,w262,w1,w2,w3,w10,w168],[w445,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w156,w10,w168],[w145,w0,w1,w2,w3,w156,w168],[w263,w145,w0,w1,w2,w3,w168],[w446,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w297,w2,w3,w10,w168],[w145,w0,w264,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w447,w168],[w145,w0,w1,w2,w3,w10,w298,w168],[w265,w145,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 476 [9345446279199650784,8782105633401832911,6790036565825908750,823596779283809512,2801356754181808430,7710383429916025134,10233559881506364940,5668640001800210127,16362063411570152160,14848950074459688962,16086325581289111061,3328247952598495408,4048156828019458092,4175236287301804395,16378426177233366513,16276851481323441686,6787735300644490805,12682720314340305682,3319962934210101796,16298021838980133087,1787680639983804594,12708649006340788959,3188173801021900468,1576524847839580238,12851072055366692958,16266444269261467652,16230412214675357698,10655821480394333428,4675132434744955617,16252983008048323043,3311467217327878968,8277367714474024824,3311237670145068570,1011848725301289256,16081825280733369055,16150172025176057472,2166583129162639024,311556653010989024,1576345728962454046,16230446258870493774,484562330785570305,12937262125505310,351673493975392017,1981504606261272990,3449808104131453790,1945011771645369873,10749512524545146848,12827063513388223243,5621021466387688966,16151562127107207906,7762004495322066418,16113321891897663595,18037724649473569282,1014963710778717485,3161397067567]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w145,w0,w1,w2,w10,w170,w168],[w266,w145,w0,w1,w2,w10,w168],[w448,w0,w1,w2,w3,w10,w168],[w145,w0,w267,w1,w2,w3,w10,w168],[w449,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w268,w10,w168],[w269,w145,w0,w1,w2,w10,w168],[w145,w0,w1,w450,w2,w3,w10,w168],[w145,w0,w270,w1,w2,w3,w10,w168],[w155,w0,w1,w451,w2,w3,w10,w168],[w205,w0,w1,w2,w3,w10,w168,w293],[w155,w205,w0,w1,w2,w3,w10,w168],[w205,w0,w1,w2,w10,w168,w169],[w206,w0,w1,w2,w3,w10,w168,w293],[w155,w206,w0,w1,w2,w3,w10,w168],[w206,w0,w1,w2,w10,w168,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 414 [16196402147493737440,16221552501325950523,16264519113339961359,16270644398135312447,17501531327379615216,7713819588753790989,8782246509589692523,13482971280498478,4469236248210333355,13655722340195795679,1008915026582626054,285820308787580587,2163393241420827406,2787761300362682507,3317831337808355358,16149357606578708139,16147144026568535542,12109600950160386739,647958591860259630,13847989273584599528,16279953968533991649,503853269823000050,5626880509899309282,13033485539151320544,1459694505157330410,1864576095196487119,14415455612711079950,1014119250673939937,12819150968341062519,16552389738750687200,16361142168227876386,16370042462779400976,16988120399641436340,12275508782041392565,16361177352616986595,3833458677273518865,9430309912376445742,3548327334805179966,2175776371369961822,16083454897629856479,6601719468767723394,9094374793838780718,3320249919809380369,3316256476211582432,135489594753081634,16257432671375716624,661455063001529909,1266319721700195856,94]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w452,w1,w2,w3,w10,w168],[w453,w0,w1,w2,w3,w10,w168],[w0,w1,w454,w2,w3,w10,w168],[w0,w455,w1,w2,w3,w10,w168],[w456,w0,w1,w2,w3,w10,w168],[w457,w0,w1,w2,w3,w10,w168],[w155,w208,w0,w1,w2,w10,w169],[w458,w0,w1,w2,w3,w10,w168],[w208,w0,w1,w2,w156,w168],[w0,w316,w1,w2,w36,w10,w168],[w0,w1,w317,w2,w36,w10,w168],[w0,w1,w2,w3,w459,w10,w168],[w460,w0,w1,w2,w3,w10,w168],[w0,w461,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 263 [16262022032994127841,3349462204903685701,16248460582816989921,17271374811230019743,16865134534165003836,16383738835894135738,1228931851506478014,13551047840641327075,5673530799756010270,7956736832944131811,5651153530535350243,1034948851309805147,3310962450704051820,1431622473431804937,9162905426749062961,17298292668279718624,16221493003630505553,17503678086998257695,3141569900207274029,17416283141589390825,16077377555759315245,18339477085423358610,9240967393118684428,9288039271625530238,4255618007777750517,9087048004878262286,16071128624458008032,2802390148501603986,1045222036128596990,16767094822293696139,11542695464817648049,14857623720601787134,2653958114]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w462,w0,w1,w2,w3,w10,w168],[w463,w0,w1,w2,w10,w162],[w0,w464,w1,w2,w3,w10,w168],[w465,w0,w1,w2,w3,w10,w168],[w0,w1,w466,w2,w3,w10,w168],[w0,w467,w1,w2,w3,w10,w168],[w0,w1,w468,w2,w3,w10,w168],[w0,w469,w1,w2,w3,w10,w168],[w0,w470,w471,w1,w2,w3,w10,w168],[w472,w0,w471,w1,w2,w3,w10,w168],[w0,w41,w471,w1,w2,w3,w10,w168],[w96,w0,w471,w1,w2,w3,w10,w168],[w0,w473,w1,w2,w3,w10,w168],[w474,w0,w1,w2,w3,w10,w168],[w475,w476,w0,w1,w2,w3,w10,w168],[w476,w0,w477,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 255 [16180923356099273443,4548225098320121472,16829443734028464135,16081821389223551408,13321332080897013394,8871688740274799539,12560223861042307454,16329613062157780449,12673655059710959129,14851467486153400496,13393949501201510368,16253754809826281441,16864571034456423937,1263998910353774732,5691157959642054152,7928006262009013216,16163061781616061676,16186746708192829455,5621881777824899119,1054370486324953578,16983320892078474720,766703059052068356,16329503522680869374,13475050056410071151,18304295447317962974,16365705976272579083,2175496034638224900,4205804477676959968,57390]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w476,w0,w41,w1,w2,w3,w10,w168],[w96,w476,w0,w1,w2,w3,w10,w168],[w0,w1,w478,w2,w3,w10,w168],[w0,w479,w1,w2,w3,w10,w168],[w0,w48,w1,w480,w2,w3,w10,w168],[w0,w48,w481,w1,w2,w3,w10,w168],[w97,w0,w481,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w482,w168],[w483,w0,w1,w2,w3,w10,w168],[w0,w484,w1,w2,w3,w10,w168],[w485,w0,w1,w2,w3,w10,w168],[w0,w486,w1,w2,w3,w10,w168],[w487,w0,w1,w2,w3,w10,w168],[w0,w1,w488,w2,w3,w10,w168],[w489,w0,w27,w1,w2,w3,w10,w168],[w155,w489,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 279 [5634546313587500256,16933550077439288544,16149414446902733547,9092996217532451499,12583285920094064608,1080303037952428259,16695970010124655075,16488491432486515238,3747080907672759857,11040912167485193006,12889669584725271323,16408833556123485411,16190690584730245430,18310237499850375487,7965475823112218373,16263035574974656027,1945174491475418695,17149830397513565923,1872942067076735462,4273488525296526250,12808202285773488638,13898053475018978535,13092773221465350113,569070799063555589,2306091558985931518,2729285238922895230,135686352953991198,2441037017123783138,6805750214392156430,15465674056416]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w96,w0,w41,w27,w1,w3,w10,w168],[w155,w96,w0,w41,w1,w3,w10,w168],[w0,w41,w1,w2,w490,w10,w168],[w491,w0,w41,w1,w2,w10,w168],[w80,w40,w0,w1,w2,w3,w168],[w0,w290,w1,w2,w3,w10,w366],[w0,w41,w1,w2,w492,w10,w168],[w0,w493,w41,w1,w2,w10,w168],[w0,w41,w1,w2,w3,w10,w168,w242],[w155,w0,w41,w48,w1,w2,w3,w10,w168],[w0,w41,w48,w1,w2,w10,w168,w169],[w0,w41,w1,w2,w3,w52,w10,w168],[w0,w41,w1,w2,w3,w243,w10,w168],[w32,w0,w41,w1,w2,w36,w10,w168],[w0,w41,w1,w2,w3,w10,w168,w244],[w0,w41,w1,w2,w3,w10,w244],[w0,w41,w1,w245,w2,w3,w10],[w183,w0,w41,w27,w1,w2,w3,w10,w168],[w184,w0,w41,w27,w1,w3,w10,w168],[w0,w41,w1,w2,w3,w10,w168,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 353 [15686108834927435520,16163026538561134776,2165074584872869667,65514263149736162,18437752477567738382,359767767223316000,15997597453409894368,16347509069029855202,16288673287882276943,16194434429723213364,17285587260886884623,16153884509712678400,16700728528962125357,11821369446855614084,1005964954668118798,1067626010199133735,9863878439323042786,6116763063086604558,1045081466446488373,10583233787855762304,14860069932782039608,8948365547900219618,2269305194116211278,3670346711390958067,11177647512737603358,3668215581660668923,2515284457370611726,2886512751921028859,143616640606728114,16298100572038344930,18373286793348394513,16775621837541337088,16185650161218257440,16320482305310068975,16839522102787571727,16176397895476635827,354007577186722249,1067617958656606782,134946828812012000,14117957303407739107,1511]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w247,w0,w41,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w110,w10,w168],[w111,w0,w41,w1,w2,w10,w168],[w0,w41,w1,w2,w3,w10,w248],[w249,w0,w41,w1,w2,w3,w10],[w0,w41,w1,w2,w3,w10,w168,w250],[w0,w41,w1,w2,w3,w251,w10,w168],[w155,w185,w0,w41,w1,w2,w3,w10,w168],[w155,w0,w41,w1,w186,w3,w10,w168],[w0,w41,w1,w2,w3,w252,w10,w168],[w155,w0,w41,w1,w2,w3,w10,w169],[w155,w253,w0,w41,w1,w2,w3,w10],[w155,w0,w41,w1,w2,w3,w254,w10],[w155,w255,w0,w41,w1,w2,w3,w10],[w0,w41,w1,w2,w256,w10,w168],[w0,w41,w257,w1,w2,w10,w168],[w0,w1,w2,w3,w494,w10,w168],[w258,w0,w41,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 359 [9652304985525051516,11204214823161225246,2377865481256231054,16142306407336573742,16347506867624095935,932160331939971151,12889923349027742318,1084853900927708399,16699593838396162541,10232827082108300834,16433074161815056610,11172884090963365408,2449991255246233710,14258419247942144032,4502506922763485416,2463042446660518624,16840887413201052128,11492759767501688837,14333183966829215973,16367180299476338663,7961289716294345494,9884823999493304883,16103882767173099747,15055620213716798354,1022917367411433502,17037362641647113696,5621591572219698688,1037250638985195057,16153915514930737696,3349590012059707330,5827795760530132770,18302891676950988213,1080349203805430287,16775348833004666848,16290362635915165230,16730586324015231359,4486417456856334880,139529022504891368,5302118002739674236,13380449640868664392,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w0,w41,w1,w2,w3,w10,w168,w162],[w0,w41,w1,w2,w3,w10,w162],[w259,w0,w41,w1,w2,w3,w10],[w68,w0,w1,w2,w3,w10,w168],[w0,w41,w69,w1,w2,w3,w10,w168],[w0,w41,w260,w1,w2,w3,w10,w168],[w261,w0,w41,w1,w2,w3,w10,w168],[w495,w0,w1,w2,w3,w10,w168],[w0,w41,w262,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w3,w156,w10,w168],[w0,w41,w1,w2,w3,w156,w168],[w263,w0,w41,w1,w2,w3,w168],[w0,w496,w1,w2,w3,w10,w168],[w0,w41,w264,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w497,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 346 [9502646688714596064,209349076855220168,8970101217263940220,2178862781117836784,1103647028051590112,9795247310794075781,5834669700902976526,17433355719334357038,16032993754188937517,16149622158793928443,16393348101209330287,18086735519057718914,10367298428797444270,17573202543143743408,12748898201011166930,16730374738708137193,16162998931093945860,11506135094650211829,16162998961668228075,3328419194068068380,2586004078088348416,16361856864190926338,5466196645745279151,12684868713034478819,73462980052721209,8943588774846803758,67289349200214830,43666704314250139,3331502979025453211,18317230533116853248,16081849792031764753,3670169187324408738,5345202875181641203,4292738715747721951,16365526771493179246,18316456335407041011,16294865896348901122,10367296230008061499,16969420480414881104,208026191056096817,16141462028293378814,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w265,w0,w41,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w10,w170,w168],[w266,w0,w41,w1,w2,w10,w168],[w498,w0,w1,w2,w3,w10,w168],[w0,w41,w267,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w268,w10,w168],[w269,w0,w41,w1,w2,w10,w168],[w0,w41,w270,w1,w2,w3,w10,w168],[w152,w1,w2,w3,w499,w10,w168],[w152,w1,w500,w2,w3,w10,w168],[w152,w1,w2,w3,w10,w501,w168],[w152,w1,w44,w2,w3,w10,w168],[w152,w1,w2,w3,w10,w168,w367],[w152,w1,w502,w2,w3,w10,w168],[w96,w152,w27,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 285 [2230112909956150496,17506864277943616739,16122389549581066254,14496513131653818496,16145967514453557219,2364354820116967471,18311899833175834878,209614125203972106,16149349664067353358,3314895887435952048,16116146595013074683,3361952497289562752,16406052588652200680,3366456046705971711,352175854730690528,17717246910403764094,18338673294323927053,9431534936767127314,936240750723719966,2161218612103098856,3524542655998583688,1011214122979275294,1368541108329545699,16150814996005826783,580399212316770338,16541966738355839790,16093910071588818432,4084204308700300688,2179407886300471326,16359887415057327072,17573304140342100047,2585099427830020877,2163384832372002787,6853962622058564399,2513095023693064631,8222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w155,w96,w152,w1,w2,w3,w10,w168],[w153,w1,w2,w3,w499,w10,w168],[w153,w1,w500,w2,w3,w10,w168],[w153,w1,w2,w3,w10,w501,w168],[w153,w1,w44,w2,w3,w10,w168],[w153,w1,w2,w3,w10,w168,w367],[w153,w1,w502,w2,w3,w10,w168],[w96,w153,w27,w1,w2,w3,w10,w168],[w155,w96,w153,w1,w2,w3,w10,w168],[w153,w0,w27,w1,w2,w3,w10,w168],[w155,w153,w0,w1,w2,w3,w10,w168],[w153,w48,w1,w2,w3,w10,w168],[w153,w1,w2,w3,w31,w10,w168],[w32,w153,w1,w2,w3,w10,w168],[w97,w153,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 320 [16194446940915016415,16411945947269959201,16213208308341976578,1297207262495801695,3521964846212451582,13899039194770578430,13848537512393192170,2804265991924495594,16915766354154402544,1009064903979171871,4084204308700300002,16150999108998389790,18302716722177541107,16223057114895942172,17014042906362511439,354021718376525451,2164792289195581998,2945387360204554466,16144966921294504450,8567167967837228656,12817312756704272462,16223056909596231396,2164790227374259712,496278173057637899,1022545710783996526,1057354350343145960,9956880531427877427,16918232554101599874,1215939180632210964,503857861074542478,13415643910334451944,3081248355815342049,9935149555436617441,16874422254802218126,792213495976369836,174465298393794]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w153,w27,w1,w2,w3,w10,w168],[w153,w1,w2,w3,w10,w130,w168],[w80,w153,w1,w2,w3,w10,w168],[w33,w153,w1,w2,w3,w10,w168],[w153,w290,w1,w2,w3,w10,w168],[w153,w1,w2,w3,w10,w168,w293],[w155,w153,w1,w2,w3,w10,w168],[w304,w153,w1,w2,w3,w10,w168],[w153,w1,w2,w36,w3,w10,w168],[w153,w1,w2,w3,w10,w100,w168],[w133,w153,w1,w2,w3,w10,w168],[w4,w153,w1,w2,w3,w10,w168],[w153,w1,w2,w387,w3,w10,w168],[w153,w1,w2,w3,w10,w168,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 372 [16479199068610297975,1493729169239924230,16077006305630011723,16285048255143858354,2368908989105644720,3335916848179958274,2585134498637159709,16916279822524352766,5417250559801110004,16191278352348082912,175266603020643016,9287009445186571262,1019699036731158306,16482297226165357431,18309453631583277522,16132213686190858241,720048277844332144,2094506051622731805,4548668754345778974,15413639191776465192,3310664799187231105,2128845765477408027,3310394619587542539,3594435590064575114,1607519053907550270,16069049276460379633,2140018079517510834,2373361879896743726,18069025539251757502,16919076979837041453,12396156328829852930,2210172500770479918,72196871525510641,271024316278104334,14979111637984612910,18305699049286723616,8208584651415923727,11392641137147044254,2210160271846145560,13985644985622491105,58513254352956922,15123538545806926286,3310451730156736513,14618966483378823532,1784233695538781722,15503806369838]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w388,w153,w1,w2,w3,w10,w168],[w253,w153,w1,w2,w3,w10,w168],[w153,w1,w2,w3,w254,w10,w168],[w153,w1,w2,w3,w10,w168,w289],[w255,w153,w1,w2,w3,w10,w168],[w389,w153,w1,w2,w3,w10,w168],[w503,w1,w2,w3,w10,w168],[w0,w1,w44,w2,w3,w130,w168],[w304,w0,w1,w2,w3,w10,w367],[w504,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w168,w242],[w155,w96,w0,w48,w1,w2,w3,w10,w168],[w96,w0,w48,w1,w2,w10,w168,w169],[w96,w0,w1,w2,w3,w52,w10,w168],[w96,w0,w1,w2,w3,w243,w10,w168],[w32,w96,w0,w1,w2,w36,w10,w168],[w96,w0,w1,w2,w3,w10,w168,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 360 [7974940460434622177,16221592097092841441,3310393313271382095,6773942769049919916,18303157780758573791,17861483027639886098,14712680610588048173,1872947559722250465,2513268274165210796,12464888398588448736,215621698095079246,2168639360054964959,5621816907514572768,16072804005797737183,16915713577027768786,1947242106054508053,13826255247588320350,18303446612546027009,12713633839378850320,17359298803934314983,16724251554102628348,6133484746312115652,6645695529412851176,16985960273855510499,9956893287292003099,4674470549682861505,1768123409674538491,6582870887061579790,17357858327020582195,3662234896885072909,5635079414810915634,16071952799381762271,4520300239153838754,16329550784458888690,3746728807904570939,6642452651084325599,1006522967433067294,13527038581834571732,8354427096470388283,10250438922474742558,3583058703119166968,1234817588807130974,8428292424959450936,2198003723242769163,5995106674871810901,18314424506823066082,16694018]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w96,w0,w1,w2,w3,w10,w244],[w96,w0,w1,w245,w2,w3,w10],[w0,w27,w1,w2,w505,w3,w10,w168],[w183,w96,w0,w27,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w168,w246],[w247,w96,w0,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w110,w10,w168],[w111,w96,w0,w1,w2,w10,w168],[w96,w0,w1,w2,w3,w10,w248],[w249,w96,w0,w1,w2,w3,w10],[w96,w0,w1,w2,w3,w10,w168,w250],[w96,w0,w1,w2,w3,w251,w10,w168],[w155,w96,w318,w0,w1,w2,w3,w10,w168],[w155,w318,w0,w1,w2,w3,w10,w168],[w155,w96,w185,w0,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w252,w10,w168],[w155,w96,w0,w1,w2,w3,w10,w169],[w155,w253,w96,w0,w1,w2,w3,w10],[w155,w96,w0,w1,w2,w3,w254,w10],[w155,w255,w96,w0,w1,w2,w3,w10],[w96,w0,w1,w2,w256,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 480 [13736787202287137512,6633287592521401056,18311811905232959502,800530170566851338,143609278503247662,16766954055009382368,13380728590331219469,13836269621300488377,1011533167844917374,9007395925598402943,3098597885294473440,17717208397807731168,17861377290137448477,6646962249986420765,2163110696996499566,9007677400569672783,3317006154502016667,804787479590912223,12722636060724160558,16191497150109151211,2409390814028049906,3317829173348663550,8061617274348679903,6633223632586341921,2162537842085932555,16141180479496826555,17343563104502156788,66444587413760813,6774873247712173214,16072824665675987426,827305468332402624,16164251594803550990,13538486795465450945,16073745290632234729,2586697728457250706,1251539099444429793,1567781681951642335,7124552438155771920,12889021113666830453,194411273372671752,352902218531267614,3317378177675140958,13973560434383416987,5827417184646931429,12913318641791202098,1005236061585401285,16158407549615529781,1106861232418571712,3612414798469140716,310993861968257038,16090803891925102064,16556042573623196784,23940720295349761,1005675518123291359,9020133025409720165,3316108402407375587,11465603814709673564,16176099398969752055,2161448405027894608,16081804015543967984,556160049066589618,11385293243357725998]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w96,w0,w257,w1,w2,w10,w168],[w0,w1,w2,w3,w506,w10,w168],[w258,w96,w0,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w168,w162],[w96,w0,w1,w2,w3,w10,w162],[w259,w96,w0,w1,w2,w3,w10],[w0,w1,w507,w2,w3,w10,w168],[w96,w0,w69,w1,w2,w3,w10,w168],[w96,w0,w260,w1,w2,w3,w10,w168],[w261,w96,w0,w1,w2,w3,w10,w168],[w0,w1,w508,w2,w3,w10,w168],[w96,w0,w262,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w156,w10,w168],[w96,w0,w1,w2,w3,w156,w168],[w263,w96,w0,w1,w2,w3,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 445 [16946468053729538784,287809400105478120,4823654165500661730,138400906680894511,3367309329217641564,16725871203589669096,2237867199018691514,16734126838842409460,17595315850775644564,1013275766338526018,16984572726352817648,6637748399126617732,5835504639154700334,11325972917381203215,16984498410161710530,3354635533663063557,5657945347301950175,3312413314474830773,16984498410008602797,14687046726612495857,1103659985510725061,16986965227868777397,16081800462819393025,16071937547316495042,16141744094502056832,6826118735949705407,11671675593665036259,642240001865867008,3399662369493561294,11495986568776897277,5657052953285881864,1005112431853182944,2166317680695500616,16069012767860722408,11509503964995454402,1072684643083361851,4603624400722211297,12824878543187075136,13640895164707954483,2175781980644193469,4481049691380449435,559254497541099342,16112505116712840753,16983889757727211218,1148694845813286339,698899265981462975,6629349499076348336,4183630971374844766,16381248891326226222,16375337895158932370,1148682611922756418,16347955726398971711,7867210083949489649,15937662813120503779,3315037311833342947,1004742397269754591,3290859364200]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w509,w0,w1,w2,w3,w10,w168],[w96,w0,w264,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w510,w168],[w265,w96,w0,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w10,w170,w168],[w266,w96,w0,w1,w2,w10,w168],[w0,w1,w511,w2,w3,w10,w168],[w96,w0,w267,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w268,w10,w168],[w269,w96,w0,w1,w2,w10,w168],[w96,w0,w270,w1,w2,w3,w10,w168],[w214,w0,w1,w2,w3,w10,w168,w293],[w155,w214,w0,w1,w2,w3,w10,w168],[w214,w0,w1,w2,w10,w168,w169],[w46,w0,w1,w2,w3,w10,w168,w293],[w155,w46,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 363 [1440598704787028195,23913618063884771,2296921786094895839,2169468073623428656,16149414788969091040,16279951489213854452,17294155802610806321,18388071955217562669,3310955198837874930,5971852149364162764,612735324764807136,26990249569018654,17501065177650423950,9286168435878845485,17504280089248402937,931043220806909443,3396541915980302590,1009343638082023426,13483218663987236539,13483214605043097694,3310955542434996254,16764664982441754876,12109610404474715658,3954194009276047035,15194914285586156798,16120650197324795904,47844831971380096,4602764795308004063,1007822112930786224,1522795086125064392,1202836115052619630,16653768128804162430,1289639744945646529,7932267423710963678,8120186811261515239,6261989285455401230,16119524307384563169,4480507576890301248,1505010502101696023,2729320720342573166,16361114699179577390,1433752080562010919,3315249525382309297,175885911700456738,16383583016926110498,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w46,w0,w1,w2,w10,w168,w169],[w190,w0,w1,w2,w10,w168],[w155,w0,w48,w1,w2,w10,w169],[w0,w512,w1,w2,w3,w10,w168],[w0,w48,w1,w513,w2,w3,w10,w168],[w0,w48,w514,w1,w2,w3,w10,w168],[w445,w0,w48,w1,w2,w10,w168],[w0,w48,w1,w2,w156,w168],[w326,w0,w1,w2,w36,w10,w168],[w0,w1,w327,w2,w36,w10,w168],[w32,w0,w1,w2,w10,w244],[w32,w0,w1,w2,w294,w10,w168],[w32,w0,w1,w2,w10,w162],[w155,w515,w0,w1,w2,w3,w10,w168],[w155,w0,w516,w1,w2,w3,w10,w168],[w517,w0,w1,w2,w3,w10,w244],[w445,w0,w1,w2,w3,w10,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 462 [16071656228700313824,6786350559227935808,3954968836679335472,10245109369127755614,11160728166353203689,830401698176558366,5902281917572485298,16489294910320666910,3417174584337022991,16139790509433163256,1005112919468144994,3310962392227007996,16203820814785473630,2874654265298521586,18339472265661357645,5643555827901954829,5643572050901728225,6575259751434686433,16256054489535144254,353671640153973970,1218257213882294592,16288976580559051673,5669202837735878227,3020456157728079371,3310683517593212350,17964678564944148814,17418040268800632365,3356560050358509460,3311657085272777439,17416496040650305433,16077377600051207725,8069938114448808930,8927182701667630677,16013643648797302734,16554734557151343847,17284954255985168816,17585976965065870832,9086977644691407071,16093646622594860512,16077300494499729906,2443116937343974242,13107640855279298846,16190970302497170401,17095433970456105135,3322413325020503640,12669174102644355807,17775644154969176310,10583211163486957482,12819862674161511162,4470686358743978471,16190976870183907809,2386463729276907029,16302471971634355730,14042872359159877169,6803828668224112102,2297879500132400699,13322685979921694272,12818373730344257463,1057516824384383968,9089760276675647204,50217701]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w0,w1,w518,w2,w3,w10,w244],[w519,w0,w1,w2,w3,w10,w168],[w97,w0,w514,w1,w2,w3,w10,w168],[w0,w27,w1,w520,w2,w3,w10,w168],[w183,w184,w0,w1,w2,w3,w10,w168],[w183,w0,w27,w1,w2,w3,w130,w168],[w521,w0,w27,w1,w2,w3,w10,w168],[w184,w0,w27,w1,w2,w3,w130,w168],[w193,w0,w27,w1,w2,w3,w168],[w193,w0,w1,w2,w3,w168],[w33,w193,w0,w1,w2,w3,w168],[w522,w0,w523,w1,w2,w3,w10,w168],[w197,w0,w1,w2,w3,w10,w293],[w197,w0,w1,w2,w3,w10],[w524,w0,w1,w525,w2,w3,w10,w168],[w219,w0,w1,w2,w3,w10,w168,w293],[w220,w0,w1,w2,w3,w10,w168,w293],[w526,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 484 [5167801305969778664,10271561207375259790,17302803579719811556,5904412494899793489,4612785797166260510,2430133377821650555,12817313309405602158,10025540873716892136,16839487453526919936,4612223343541296641,12745217854384320004,1967663936900564449,32333398713426046,15793713973108312878,16263598525746833230,4500187531185414000,5417269768301211872,208485959396089966,16297969272109288270,3310196422804234674,12733069087922511935,3311522374995619312,13034576859480662639,3310674265915973440,16470759082151774999,5251676496197258784,16437736098900337198,11093174070698520053,16843231649514839838,803661575389045425,2202790311961202866,3161730222201052715,2614023692675324766,16288110326044551454,2172388952720293445,16190970960107647200,1958539034634161667,4819048277202821214,18305811057476756030,14928858702061363733,17500740065840532235,12818003090836681262,2184441580514832864,16509680693209603627,16153886164718576305,16230422674246147617,1792483447774515746,1216022870425527074,9080863999237428195,16989515331862027964,16172248312282361361,63751955775089601,13551047703203340574,5673530662317056286,1505]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w185,w0,w1,w186,w2,w3,w10,w168],[w155,w527,w0,w1,w2,w3,w10,w168],[w155,w304,w185,w0,w1,w2,w3,w10],[w155,w528,w0,w1,w2,w3,w10,w168],[w155,w304,w0,w1,w186,w2,w3,w10],[w155,w197,w0,w1,w2,w3,w10],[w155,w0,w1,w2,w256,w10],[w0,w1,w529,w2,w3,w10,w168],[w155,w219,w0,w1,w2,w3,w10,w168],[w155,w0,w1,w2,w530,w3,w10,w168],[w155,w220,w0,w1,w2,w3,w10,w168],[w155,w0,w1,w98,w2,w10,w169],[w155,w445,w0,w1,w2,w3,w10],[w155,w0,w1,w2,w3,w156],[w155,w0,w1,w297,w2,w3,w10],[w155,w0,w1,w2,w3,w10,w298],[w155,w0,w1,w2,w10,w170],[w219,w0,w1,w2,w10,w168,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 503 [1008138771259850977,16396634348226404826,3311238550984416772,5634285575688348023,16248428771542250976,16222614861469732401,810733781791116804,796645724030763999,8566218280389213054,2167322267076332318,2382659091482677728,207584763193028146,10241186720888643332,2163103508421676667,4464208571277632051,4465232040509654016,801708847097871120,279010149522464523,810159635146076708,4748213617293451038,16437665730151965214,16077300495061084085,2441709545280551282,6785550600608277790,14186670882600042465,2297238695138169318,16410575947362002624,16676321588024122884,6934964060301246006,819210989745537249,13107380240686112830,7330700957729039077,423620037822506694,13844678872507767616,5646122049851035878,6557258719965830912,6799131441067450126,6853974016977732575,18006903544255240165,2586225427401900093,12987856745516098606,16453871131503398880,3312308929206113277,16093524745071865767,16120966858086961810,16093282175772653520,6342158243080330210,11410765018744480798,16336062051980803595,9098082954263223843,16545703742389750613,8511235121993850439,2160446750339234959,5900971282821930870,7052467820463054622,5900874748836785654,18318357412320764286,71512649626935303,103461532144608]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w220,w0,w1,w2,w10,w168,w169],[w0,w531,w1,w2,w3,w10,w168],[w532,w0,w1,w2,w3,w10,w168],[w0,w1,w98,w2,w156,w168],[w336,w0,w1,w2,w36,w10,w168],[w0,w337,w1,w2,w36,w10,w168],[w0,w1,w2,w3,w533,w10,w168],[w534,w0,w1,w2,w3,w10,w168],[w99,w0,w1,w2,w10,w162],[w0,w535,w1,w2,w3,w10,w168],[w536,w0,w1,w2,w3,w10,w168],[w0,w1,w537,w2,w3,w10,w168],[w0,w538,w1,w2,w3,w10,w168],[w539,w0,w372,w1,w2,w3,w10,w168],[w540,w0,w372,w1,w2,w3,w10,w168],[w541,w374,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 296 [5755915419241022945,4603083705502736017,18304847288820907664,16149414445624209674,13709770004452221359,1157583298585743331,1165897460840720640,17226156441133290464,5889586671963206065,16801691190440484638,17187397808918826837,17151362957251087079,16408830952344682981,12890181391640035503,16509663512957420515,16158340534629032881,13478427066938472421,784111083448164462,2184456790183972606,10763044416552502239,13177597396755080526,17431096497554911719,18317279869549239888,6787118015562309633,16290643578376301024,17861752485128502793,5325432761943752274,6795335564706317054,215688892708402150,1036645258574586087,7271257205675617931,16672003725373589326,8497648082922927718,16658273950489698334,528171369832036]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w374,w542,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w543,w168],[w544,w0,w1,w2,w3,w10,w168],[w0,w1,w545,w2,w3,w10,w168],[w0,w546,w1,w2,w3,w10,w168],[w547,w258,w0,w1,w2,w3,w10,w168],[w258,w548,w0,w1,w2,w3,w10,w168],[w549,w258,w0,w1,w2,w3,w10,w168],[w258,w0,w1,w550,w2,w3,w10,w168],[w0,w1,w551,w2,w3,w10,w168],[w0,w552,w1,w2,w3,w10,w168],[w0,w157,w1,w2,w3,w10,w168],[w171,w0,w1,w2,w3,w10,w168],[w553,w0,w1,w2,w3,w10,w162],[w0,w157,w1,w2,w3,w10,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 412 [7559043583263510752,16658270654076555550,12767669821246606949,16142587831498181345,18305691819551154320,12168920462587206414,3521544420693370958,16646709965794385126,2237882067173375651,2238819114137227502,1045371531391263230,4272110526695738939,17058196891795172676,4255481517137738769,1291890856678399774,4255411200779701324,4752347452637747566,9359520046438616635,15296557038264072990,2232464360078261898,16407713085588490176,6630965171347988096,12983737968267001948,8205352382390764009,2188766882591301870,12974342781968297531,3598763019196190691,6790053856697843934,12962314061772612383,17442193983317871843,8007666283972910880,8277370922971635953,16437711071598289150,1431897230990720504,3313483701221751554,16697608952732393433,16996272863319002689,16470277894911549620,18321742458345533486,17357914286744025861,7946011901706322237,4259912871966928399,16018709819988605806,4463646814879683551,2375841359472835425,2243057059310401727,5167794715220713727,4463611624390123406,16442214867148863617,18383686179721657846,8871700999351492593,16848212020895933563,4903992297039312817,776606687]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w171,w0,w1,w2,w3,w10,w162],[w0,w1,w554,w2,w3,w10,w162],[w0,w1,w2,w3,w156,w162],[w0,w1,w555,w2,w3,w10,w168],[w556,w0,w1,w2,w3,w10,w168],[w557,w0,w69,w1,w2,w3,w10,w168],[w558,w0,w69,w1,w2,w3,w10,w168],[w0,w559,w69,w1,w2,w3,w10,w168],[w560,w0,w69,w1,w2,w3,w10,w168],[w0,w1,w2,w561,w3,w10,w168],[w562,w0,w1,w2,w3,w10,w168],[w0,w1,w563,w2,w3,w10,w168],[w564,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w565,w3,w10,w168],[w566,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 295 [1431896359173821407,16676703061662385084,12469894418358418929,8013861491599401998,17469208065213438962,8897739217412714358,16102329573994001892,16463888234465590482,2210438328976752114,16073908373185395579,16505444695042658067,13334746061596208768,16442235304522171879,15050987055748171517,14775742826988187131,17430124744029229279,15195089127731158985,16474517031121264285,16190475725551902353,49154766309044751,2235754279201546742,11186379491054061026,11669074087479730590,2162538428759964385,4463380796940542353,17411472648100307218,63400363188412833,17090929726709752190,16163027443049844273,1162559754986299890,1068194103035662366,17622778859515547,2083300824928305126,5626093938980292606,16365911802646553375,16726648342715428373,18306536236059196941,1440695514182851344,215701078232072162,16408274658042847206,16631810916037873871,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w0,w1,w567,w2,w3,w10,w168],[w0,w568,w1,w2,w3,w10,w168],[w0,w1,w569,w2,w3,w10,w168],[w0,w570,w1,w2,w3,w10,w168],[w0,w1,w571,w2,w3,w10,w168],[w572,w0,w1,w2,w3,w10,w168],[w573,w0,w262,w1,w2,w3,w10,w168],[w574,w0,w262,w1,w2,w3,w10,w168],[w0,w575,w262,w1,w2,w3,w10,w168],[w576,w0,w262,w1,w2,w3,w10,w168],[w0,w1,w2,w577,w3,w10,w168],[w578,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w172,w168],[w166,w0,w1,w2,w3,w10,w168],[w324,w0,w1,w2,w3,w156,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 305 [16876674514323308043,16578592513915232758,18310766779279745343,14992450028976924204,2233235307692799462,4245235277811371491,18351010983796335459,18320114933942051590,5466197736131977482,16263044578816422625,1446187154735068346,1379191178821250830,12824878921522461998,7932166555668951537,16378426177253939171,4156833128572183283,3725034478955802398,13640897710188143583,11177425124743591101,18330182522251746048,16221407709893747219,4963316889613656223,1612622786080934113,12731642490944634654,13550203334106902496,2182522274128468926,1595364016402015199,16077429489956417764,14837101159263242275,15568888215455455935,9291668060388057532,12962624634048346127,10537843552308577761,7934103263400292577,5684001200581513699,3333193474881282350,3346917657690337]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w0,w1,w2,w3,w156,w172,w168],[w166,w0,w1,w2,w3,w156,w168],[w325,w0,w1,w2,w3,w156,w168],[w0,w1,w579,w2,w3,w10,w168],[w580,w0,w1,w2,w3,w10,w168],[w581,w0,w264,w1,w2,w3,w10,w168],[w582,w0,w264,w1,w2,w3,w10,w168],[w0,w1,w2,w583,w3,w10,w168],[w584,w0,w1,w2,w3,w10,w168],[w0,w1,w585,w2,w3,w10,w168],[w0,w586,w1,w2,w3,w10,w168],[w587,w265,w0,w1,w2,w3,w10,w168],[w265,w588,w0,w1,w2,w3,w10,w168],[w589,w265,w0,w1,w2,w3,w10,w168],[w265,w0,w1,w590,w2,w3,w10,w168],[w0,w1,w591,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 339 [9430471590493288879,10583208177861379063,4594781792694034867,2183190030175059452,2174668452759118559,15149535071446425371,4463546900947086875,17973652961651202992,16471626943350169494,13750607879611724215,4894637975555792708,3737740081846542126,2198024019564880914,16263027608603866079,3334046012700507638,15601278131128556111,16263785641283518716,17874647238544662085,17645594696629300781,12988919188622660157,3481252129824325105,3905710553975480206,17370352006163708222,6781293137219227632,16190546095908340195,16388214214409204239,16218304492172869128,6583029513755631104,3346703794034529521,143557612470669792,2162822625311612507,5977931539208552422,12568858334966712830,14874736553364606945,11520774086794579467,640477219984006704,1009053783923221486,16694300527567992289,8638201034803580425,1366252521892425614,16361891914634392033,1144000281725349380,135968850354114064,16379045589346627534,6921999732086889985,31491998686568734]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w0,w592,w1,w2,w3,w10,w168],[w0,w1,w593,w2,w3,w10,w168],[w594,w0,w1,w2,w3,w10,w168],[w595,w0,w267,w1,w2,w3,w10,w168],[w596,w0,w267,w1,w2,w3,w10,w168],[w0,w597,w267,w1,w2,w3,w10,w168],[w598,w0,w267,w1,w2,w3,w10,w168],[w0,w1,w2,w599,w3,w10,w168],[w600,w0,w1,w2,w3,w10,w168],[w0,w1,w601,w2,w3,w10,w168],[w602,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w603,w3,w10,w168],[w604,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 207 [1938475152360656865,17285009501855837566,1800891083796733441,16914972515290319594,1040524892109402223,3399783328657224672,17057076490703630562,5124534418648292981,8304066760066219895,8227833488067189643,15807201405936644655,5691157959769907230,427754966246224864,17356907028043284254,16767045714743275298,287632579971908609,12817248881177705230,10804416852524949995,10055251952434229198,16635983797154430570,7880791332198803637,2377350153496333086,16006346036070976995,2395886478849822691,16576903728571813886,16239489117692244470,111]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((((((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26) ++ stop_d_8_27) ++ stop_d_8_28) ++ stop_d_8_29) ++ stop_d_8_30) ++ stop_d_8_31) ++ stop_d_8_32) ++ stop_d_8_33) ++ stop_d_8_34) ++ stop_d_8_35) ++ stop_d_8_36) ++ stop_d_8_37) ++ stop_d_8_38) ++ stop_d_8_39) ++ stop_d_8_40) ++ stop_d_8_41) ++ stop_d_8_42) ++ stop_d_8_43)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26) stop_l_8_27) stop_l_8_28) stop_l_8_29) stop_l_8_30) stop_l_8_31) stop_l_8_32) stop_l_8_33) stop_l_8_34) stop_l_8_35) stop_l_8_36) stop_l_8_37) stop_l_8_38) stop_l_8_39) stop_l_8_40) stop_l_8_41) stop_l_8_42) stop_l_8_43)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 743 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w144,w134,w1,w2,w3,w10,w168],[w358,w0,w1,w2,w3,w10,w168],[w359,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w605,w10,w168],[w606,w134,w0,w1,w2,w3,w10,w168],[w607,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w10,w608,w168],[w362,w134,w0,w1,w2,w3,w10,w168],[w362,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w10,w168,w363],[w0,w1,w2,w3,w10,w168,w363],[w609,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 389 [71683893742530225,2310101502310476523,1689898700540682535,7295377500411127614,7209810066521614606,16870134507525530894,9435049119951904783,1155329847608709616,2237844947101409342,12278688791990789100,11988839934726679142,6050605386474849790,9936642495304698624,2155621181036945664,16216911466371881246,1144108849716191414,819339634370667440,9791211293237772798,1363660406271830542,9082360762511264638,1985704870562267105,16455619805314213006,14663338721863311009,7929570606108240446,9216810494532300778,13091769275960310960,3359720372063599084,795730851976515083,8136348709627754474,3452693059172690462,7970648402570240176,13132753860583023764,12154939410901519329,12818400362270666938,8074920382221403617,18309631353573075550,7958317805273484046,16695038519982947933,5849715419467689537,4604853851922514401,16697353526714211904,6791964458029309509,10373610]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w610,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w41,w1,w2,w3,w10,w168],[w96,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w48,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w31,w10,w168],[w32,w134,w0,w1,w2,w3,w10,w168],[w97,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w27,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w10,w130,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 511 [2159441945020809441,16190001824713072953,12748034795027033616,9214784898403800800,17014456884857364128,66014739081858659,65943145091365390,11956723730847428304,1036868112741695998,16602221949748645515,213905664402956560,4472083906332783106,16927674627938214112,16767154555940056679,1229038835118665568,3524681068909579787,12253743790894516238,6983992023244737291,16213110282120833774,5841990117354049027,13541397939520188661,13108587980484096227,4256007079445860259,4256161945689705406,798527678810098478,13037004268090682939,14631651201670583520,18309068411185793806,1080327214473480969,1650041420927343215,1418944019767097614,1025380041024785342,1219544081988933857,936210096583074075,18365973725306810635,13694258929326612934,14680310434197376571,1144956507919151390,12948043202471062704,17055325714741059763,13973737463553843378,5686954288550248702,10039641437377622775,10427882402811351545,8206617038375582073,1098575540985457707,12747349601933323968,5461682592990268260,4356966608330757297,10085795134629465519,1011922268584610699,17633629096278798567,13203494671771311889,16767148246413066980,7929570630687255734,16191539338986192523,14639228476113021107,3350308115302936398,488335]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w80,w134,w0,w1,w2,w3,w10,w168],[w33,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w290,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w10,w168,w293],[w155,w134,w0,w1,w2,w3,w10,w168],[w304,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w98,w2,w3,w10,w168],[w99,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w6,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 527 [16433424928029602023,10289474505276893046,8628557611728242663,18341825324372620143,9072698154736864007,16770244723675630430,809255998733727264,8133710311217425419,16191019052954804407,2218938575211274128,12875240609185205771,2244112993534124000,4336486108162615473,1099125899195377468,16710597513924449513,16230569510873665362,6779578809820557407,16190694707680031463,17703897190537859571,12876038398586592784,13127762064095072480,1504396966376450272,1360287348393720862,1360284658962626364,13194996314711122881,17202243257492356784,2167986301904291318,4256167597528867983,14235662979911601980,15127906620160401587,1222078260302480369,1473434828292862238,17200743074045889301,18081592135717192177,4326570220740874676,8341476978994514807,1254517347381423639,15125208469991264607,3320755873707188405,9142604158527741871,823719270242192334,1707390998904098785,7485509021246482958,16217005342006664726,9136552476688180145,1217816969771761633,1238103857512886751,4256248247667124971,7629394890552185182,7385359891076538734,18307448045399228385,12963082292407712514,6983410164957051064,4363578505438489214,18351805980496486414,9302236028384372230,1217694231804518027,10044869449728559886,62056891134]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w132,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w611,w2,w3,w10,w168],[w612,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w36,w3,w10,w168],[w134,w0,w1,w2,w3,w10,w100,w168],[w133,w134,w0,w1,w2,w3,w10,w168],[w4,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w387,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 348 [6982737892448559335,12747226190418471438,16685497138225811040,18349467977340644967,8079432107314563847,11592770245287470766,6779726030830036494,2157517851520396011,16239551315740975579,6981119411231809743,1217729669266336270,16608731061835142753,16241807730805870102,4255618058691002559,10308241772751415326,17056635434548913081,2199151970952995767,18319415889466736187,17576617792450005765,18319257640740244422,14640109412806478601,8610542812462444830,6809127136941641329,15706270341193460922,16657674721046699423,5757710059110797490,16693224010861833392,12554747262076694712,1007935427003157479,6805150021656305473,4524781838719319611,12762282942004120385,1025098655614246076,16248648054652843745,792093746674077175,12713627795462360779,1015964209713648620,17861560890489364859,797979454723809549,16648961301190787019,32284]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w134,w0,w1,w2,w3,w10,w168,w169],[w388,w134,w0,w1,w2,w3,w10,w168],[w253,w134,w0,w1,w2,w3,w10,w168],[w134,w0,w1,w2,w3,w254,w10,w168],[w134,w0,w1,w2,w3,w10,w168,w289],[w255,w134,w0,w1,w2,w3,w10,w168],[w389,w134,w0,w1,w2,w3,w10,w168],[w382,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w136,w3,w10,w168],[w144,w0,w1,w138,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 497 [16236287644761207521,1445121727956839602,6892179876167422990,8591775304640560666,3320770381751640380,2169814597904621835,13769525082460199823,12267465984004800022,17058194183129501243,1233647021536591382,1006573068796554421,16221626181944753025,10308200090935996495,16216211125834157596,1216163746484592112,864161850676013038,2168456480499824103,2157471950409959143,17298298959602704892,1219172582001696693,17863382747960311322,13766968319670097784,14658806729616637465,9047581494157567918,17055413163964496375,10019152875287948917,17648686371118450430,12747240729224113437,9173672436484542066,4255463910719032078,9151841181375558113,18336705916621975566,12613160780539408128,5425449189935988336,12722641588774827239,832632272463335660,16171986525438210273,18307606490684845584,17753443769788000011,16639972025172977345,16591514537250842192,17442864049876428352,621041778161746455,4587692452632542736,17359731629340036782,16876660070361918007,1005404727949326576,1241590514419031815,11430777909236861426,16889037494130145083,12447684025882943936,1055498035828473614,4514825499601986015,9160624764755832301,8338953671549200165,15154711]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w0,w1,w138,w2,w3,w10,w168],[w0,w1,w138,w3,w10,w168],[w144,w0,w1,w2,w3,w137,w10,w168],[w144,w0,w1,w139,w2,w3,w10,w168],[w613,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w10,w383,w168],[w144,w0,w1,w384,w2,w3,w10,w168],[w0,w1,w384,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w10,w168,w385],[w0,w1,w2,w3,w10,w168,w385],[w614,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 444 [9664339860112089062,13699371731984839185,7684947077140506146,7684947077140736678,7684947077140736678,5759770634985932966,16275841866598774432,17568310091957870079,7666762054802464588,17554869695296465514,12464221648153862012,3310430357897999967,1054092102247571232,10511804689185415807,7060484347197763809,2441265712082064927,16221467826233440075,16249022507023315893,16918883512922335824,1134364968245403154,5637132413992941547,16248666252446118113,10660559551481098255,1054971370294854378,6781021354660761115,11592316541913178596,15784744780613717774,17586484475841604158,9135313171460909632,18364280695370445358,6858605162253641473,16154146494023151267,10264242442251983632,1040875497835888364,11738389329852281570,9072706951142684494,206959510596545646,16266103819815680677,3336008121887379008,17501528210240986651,6807438699835613688,16279363929935582186,16226165159289057567,206897297387057551,17790377944069042456,16437609443632652333,1145042397766542438,17503833888411029152,16888012514093871149,11405905221846020207]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w144,w0,w1,w386,w2,w3,w10,w168],[w144,w145,w1,w2,w3,w10,w168],[w144,w0,w41,w1,w2,w3,w10,w168],[w144,w96,w0,w1,w2,w3,w10,w168],[w144,w0,w48,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w31,w10,w168],[w32,w144,w0,w1,w2,w3,w10,w168],[w144,w97,w0,w1,w2,w3,w10,w168],[w144,w0,w27,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 517 [16232647481196872417,16260913277846822386,1298441971237342881,16646709476979106283,4513111098316619285,206890699075938918,16078153850632208044,13396560307441577474,1004916935466293107,1022565872969310727,16307584768348840584,17108787960087588336,7269565083311860238,7072448181805649430,4472083290465395238,12746944715353399776,9287282403915343584,16072832288741658152,9128429096128096514,1047946884767683298,16289851839782923762,359845757771100432,4255342962822647778,13118719886899945278,4264587301088981731,12753037136597048078,15834158280321776399,12961941290606583646,13755033611213608685,9082439777121071341,16236287121074275825,15784582247523344786,18036376521749410062,1215939180662808263,1147880304276594574,16073608461278739995,1666065852852475410,1274816505667026734,17375045560569307070,16244815903624901122,12889653225136722941,3450284178912782048,1019415378580428062,12599855880636077045,17374565829029925599,2346344296886673709,13839414241932750555,17023882649934034110,13987085371747856910,17951614059005968161,5124774506197097986,1112085829345657522,16708052115178909376,13670326122005554352,8578844632933930173,5539759546078256972,1040580016205405729,16766953247357019938,16666780082704269938,2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w144,w0,w1,w2,w3,w10,w130,w168],[w80,w144,w0,w1,w2,w3,w10,w168],[w144,w33,w0,w1,w2,w3,w10,w168],[w144,w0,w290,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w10,w168,w293],[w155,w144,w0,w1,w2,w3,w10,w168],[w144,w304,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w98,w2,w3,w10,w168],[w99,w144,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 502 [2494763499045921511,17586130825437436686,4587170543406915219,15783144324281018857,157050863977946958,3310962741337370331,10271563403185284898,10199939633209904859,8857930555586457227,15781737393279995838,16850191473833833070,18241514399742889507,10524352612822479586,16483423418367709666,2431427725955509024,3615810933263317774,18305775846301331682,8414064291512219400,17501512679454469006,10446397346261033292,1578232385364828129,796698290948335454,16311789304377569902,16297135231617335792,5828314455716520512,12457153254348533341,8412899897407331933,2183138809232895511,17504127387124900575,13335036408488743469,2512760198210131438,5492986308885957735,2512810742068941535,17374583355998348488,13769968670078398772,16149726945259429374,5856697199802538769,17577188842905083468,1310879483458153289,5489344658459292866,2512742611001991543,8625006752199209241,1014125956161086175,16223075737654944500,8791835156867538162,17423910262697817390,8134031088984117805,936204257553867454,1054090743073805286,16275687164338049766,17129128585874701931,17127259620618505745,1013365849801002516,7942957902182916326,2191530144929057553,1950305539475250193,828898723916769,2499319769005586]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w144,w0,w1,w6,w2,w3,w10,w168],[w132,w144,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w611,w2,w3,w10,w168],[w612,w144,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w36,w3,w10,w168],[w144,w0,w1,w2,w3,w10,w100,w168],[w133,w144,w0,w1,w2,w3,w10,w168],[w4,w144,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 399 [1382034132848484001,16581315044242493067,16485682315123691171,2443397204816076800,16666731636546672686,13309935599791181409,7198773176433161832,16865524200393013006,4495492788030410359,16581314975640293083,17127294827533036979,4497661173634375285,3341928269698227985,6926509349324332049,16680793378061946110,1217675034679025175,16608889385728226015,7485279957445316128,1216128115506155806,21425153907277332,16406868659048218130,4675781839090824176,15825899466551922235,13899159504617683790,13280980009171095780,17129497119739154403,1496533383188131315,17956660056615943739,1275413633104061229,1009898193610571483,16229269781496066273,14064162292127915640,15707110869225307105,3349889631972090270,12704627605862153746,2947511668077981933,13725533220401778235,17502029042301759712,4687666806982065020,4277980390631936223,4701436133708857598,2143063478781423323,17357170080627809182,5972264716219802125,1215779544915623643,2223389596539354645,50663127019489]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := [[w144,w0,w1,w2,w387,w3,w10,w168],[w144,w0,w1,w2,w3,w10,w168,w169],[w388,w144,w0,w1,w2,w3,w10,w168],[w253,w144,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w254,w10,w168],[w144,w0,w1,w2,w3,w10,w168,w289],[w255,w144,w0,w1,w2,w3,w10,w168],[w389,w144,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 441 [16245062134097904353,1015474723840167154,17730917740365999546,3665889556212834573,14851999714149658047,1859755874810990819,4687925115737740590,4675194777805865697,17573331816337719521,16955518255841828773,14372325484051428065,1454083344972062228,2142272446334575329,3320070876153700126,5840846826420494103,13696028719371140827,1004550169362001627,13752677016328659346,16408883794453330913,4252803301100294303,16236653069173383518,3310393291817673040,16072802677317951844,13251716655298255392,16278822288002199063,8854492632582090879,6849430639388778878,1014592015484005918,12570687964966240991,16264182015800454676,3312370605847159087,1015916716627990450,8578809629165372127,12755002485676310367,8569710787066441960,13808029808500944375,12819706023499542504,12839336214333912557,15840336327941844968,8412299407869009742,17791365768037214990,8205946541851533613,17829997964599311118,16654361931342393146,5973825789161767664,16190192654742123495,5653342104906109194,15783144659187671775,16224465778917458190,16171986525451726320,206934810522750480,1274266838198881811,33508708145629182]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := [[w145,w0,w1,w158,w2,w3,w10,w168],[w0,w1,w158,w2,w3,w10,w168],[w160,w145,w0,w1,w2,w3,w10,w168],[w160,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w615,w10,w168],[w616,w145,w0,w1,w2,w3,w10,w168],[w617,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w10,w618,w168],[w619,w145,w0,w1,w2,w3,w10,w168],[w619,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 550 [7727723064639327847,7380110502009726571,5650722769015827307,16091376814145823978,17442864557230826752,2455919689239495981,17358757395954558442,7710416205888824621,16213112481501077262,3341899505977986563,2689457274595795170,5971534867801199327,1031339648394387240,5971582453685380778,5971652487422120539,5971564603801289373,13125220109308547663,2751120354344054262,17681940579521618655,16106611657876137517,16625991162073577826,9288338497722125808,17775954081769594392,16626554109480912429,6982464974051762176,7738991117230554926,7380110502009726571,3671535743767309163,16105180192474917406,517334472340803170,4472083837567988447,6981475928246186208,7714110968239959854,10624800034419846649,8277500362637571179,16088745074073365317,13847992574526052210,1005199037736972511,3424756567150407175,13199481454177234419,18334963148261192415,16075649380910102317,3671703491445650050,9430370691338919838,12118616512815181303,18267409089426064095,16215542508759803949,16235023549181900467,10245942799793971601,18311109280877376225,1490696665484879884,10269876281542186238,7750158305676331025,12963099890454040939,16136975751640396522,1291040952780988192,17358589498885541374,16586274611875162413,11405900548988317807,16911833194430903264,16081978100029611621,12322077184466219056,5273137828569735022,12346950408310153184,13366131647772286798,2168621787878787302,209047975600594912,2161980839457337584,16074206831981756902,18304899926984663344,10583193338342596369,6983409877055901255,5755935533868769718,6781046949424441856,60998]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := [[w145,w0,w1,w2,w3,w10,w168,w620],[w0,w1,w2,w3,w10,w168,w620],[w621,w0,w1,w2,w3,w10,w168],[w622,w145,w0,w1,w2,w3,w10,w168],[w96,w145,w0,w1,w3,w10,w168],[w145,w0,w48,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w31,w10,w168],[w32,w145,w0,w1,w2,w3,w10,w168],[w97,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w27,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 532 [9084577042060981216,3319681042607924704,3517277374673727711,16654027824901447726,8863383185336241654,3310960022623020062,3521584312313111465,16617790455697548002,16629873611728563697,16694966853877229491,16231220027492556353,16278592840711876088,16215823929497431546,16226024157008870912,17501320624849968647,16358479104894251789,6804576644310433282,9740705795034834667,14553438867519503846,579603353847204608,16072935021675036208,16072934815603524514,12375479952522249298,6823222878187612206,16725912662419171496,13739190008228548156,9359521473283531487,16082893798440054264,12366466639836608162,16302490699480358670,1517175130213768976,12325817417477264654,2217445442385457422,9503538792081952737,3310479845224493304,3310393523735421354,1650040814435361210,4473782308456032417,3313490209331547819,16914361002386055509,1290034101128207120,3527402824061354238,2207572980979968939,12747713820616469454,12366463341374628074,2209889926281092974,16105120956840357361,9633454890093022322,12820128757056439566,12361715631911866339,12695621114603184414,17777031816123892202,7723092843276749613,373226125448885430,16133633230342869727,12818106079551163762,3182641967946533562,14590305952092827678,2025563119504192494,10028941195698286316,13452616114336609820,12889069041320522938,2169609312604648138,18066949732977392799,3172310171316374317,3182969938685722668,736]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := [[w145,w0,w1,w2,w3,w10,w130,w168],[w80,w145,w0,w1,w2,w3,w10,w168],[w33,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w290,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w10,w168,w293],[w155,w145,w0,w1,w2,w3,w10,w168],[w304,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w36,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 604 [12961613912059290592,12889021133879249898,18341805532666895885,4515926449578487816,16946476652602319101,16071916329285668523,12334798365893984450,6983588649051746318,16776401236121239798,8443678520544813062,786638863730602208,4477979758552990,864139945686560427,14042060138097194596,11340182806279402021,1302868656703856734,17491982903952518059,2306626698460560429,16138136831609286402,12330346675806711938,16339816187492516011,11323150976805579521,12840028941757382078,13979239411370452212,198935621168779266,436296946472060302,16072810864340505870,1049602664163053954,13609912009223299232,16248434269671058910,6908711141734624816,16193008029189299728,63246669940469233,12694244397166759003,3310151231741428738,14042016931103057596,16563890746242758332,8138092375151893793,198739710160341806,18171444781822898208,14042505305559988195,3310676519139021184,12736189379263867917,17425235538519797246,12736395056662654253,16100064516740345926,3311527549715002834,3206776108960091245,15194912106459411167,17297917554067370695,3814712908937617361,1062480317441471199,12694244397166759003,17433070227268371458,10137298800138447689,16073762882824888110,3310356844161188786,3192493461713318908,15194883034549641472,16198653943735312154,16163666303195865169,2221083505030848608,1021156091797626670,17501531361730113009,17789269312073178659,7124464265227963693,1046029756604026496,6379606939818582751,2199164966939426475,12136784220244618811,17878778087710391867,16913525883676405293,7511498338146724865,16086345440356745192,12760354566930347234,72478623722]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_13 : List (List Nat) := [[w145,w0,w1,w2,w3,w10,w100,w168],[w133,w145,w0,w1,w2,w3,w10,w168],[w4,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w387,w3,w10,w168],[w145,w0,w1,w2,w3,w10,w168,w169],[w388,w145,w0,w1,w2,w3,w10,w168],[w253,w145,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w254,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_13 : LevelN true stop_T 9 stop_d_9_13 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 415 [7506921003426903009,3310153331269045217,1289191536258048110,568261891712026878,10280319362055462702,4515732742120427488,3310401492191078502,1009477979858462894,8782211323875787487,3350695593396842270,12975308140314656736,12370119421215380458,3313489933174024977,16912109000708907318,16081819784260047121,1056994625494050336,282231921228819217,685355344609861518,18350867623904676158,1290035961188179970,3312606630472321278,16181058583478397134,9430271629753048597,1056989206051110426,16240228002380833088,16419611804067488064,3678031398651768337,16225343746994643679,3323343022747102705,12370842857242616543,16221734896176853473,1218984428897693954,16251258559204158133,1015107477245979322,13047243316299268831,2202838504556083178,16221590998118051809,3310392385558446159,3312645332127506495,13694286890859028815,4471092424596742879,1288120617525970401,16357353199505563438,16214926830835031554,9430271573918449153,8011324158197710349,3319205565579682016,4386964184272858719,232202421339873118,67096039426023262,17500722181596761622,148946458]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_14 : List (List Nat) := [[w145,w0,w1,w2,w3,w10,w168,w289],[w255,w145,w0,w1,w2,w3,w10,w168],[w389,w145,w0,w1,w2,w3,w10,w168],[w0,w1,w451,w2,w3,w10,w168],[w205,w0,w1,w2,w3,w10,w168],[w206,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w623],[w208,w0,w41,w1,w2,w3,w10,w168],[w96,w208,w0,w1,w2,w3,w10,w168],[w208,w0,w1,w2,w3,w10,w168,w293]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_14 : LevelN true stop_T 9 stop_d_9_14 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 433 [16730293038134195168,498411429962626016,17248538572303052272,17501092240503597234,10367531730648223533,16090987562397919920,3102422407575158770,13487707902602920160,135539961803698400,1117700908938092478,2193305660065451070,5404569897059673007,16198653964479843089,1613391150359163103,1226068775066132366,17357073272434327806,16257443708010498349,3328177584185937394,14982489702057132000,278980728440622736,4779408365965697570,7059930206842737219,4461205889175578974,11746793424768218165,4629123189962172730,279045682592912355,16802550236796309141,1035950966830665324,8087891002314320298,9240812392014080256,16803232631228855529,16697381350008364629,7014044289250377202,4465440668842042084,9453311142880405680,18318655053153189432,16892495257527691798,3814477292092731010,16577341226659931790,13523896174083845792,13523808867280610094,17164884741592179582,16190693227406511803,16988156529209111984,13573387201703591408,6759971166167661326,13560641523880475806,16246540156976358750,14836368709305873202,15185387]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_15 : List (List Nat) := [[w155,w208,w0,w1,w2,w3,w10,w168],[w612,w208,w0,w1,w2,w3,w10,w168],[w208,w0,w1,w2,w10,w168,w169],[w0,w1,w624,w2,w3,w10,w168],[w0,w316,w1,w2,w3,w10,w168],[w0,w1,w317,w2,w3,w10,w168],[w0,w1,w2,w3,w625,w10,w168],[w463,w0,w41,w1,w2,w3,w10,w168],[w463,w96,w0,w1,w2,w3,w10,w168],[w463,w0,w1,w2,w36,w10,w168],[w90,w0,w1,w626,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_15 : LevelN true stop_T 9 stop_d_9_15 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 441 [12746803244183535227,3331157079501672679,16551827858323091937,12971456604508536304,7813813458361172197,16630085542568950734,5973380483496619572,4463882442815466558,1158514814339114480,9505668422548121102,16235003844684681486,18309354734327239478,16509918049208704786,17503609653750763092,18349342278581583933,278975039073751812,16092462622274301535,1031552881005580563,5936604067294761442,1953258587424449054,2893736844768719071,11997841251290381797,1954036622427514910,17416235084134343963,16548661953823907617,16865978868884913650,5886206576547212897,16622322945471080142,5746121519386221218,16086325192804061160,16518670518987109395,11596740102168645189,7353992161466906734,3955880377506627811,9989423653848145934,9433473529167121326,2201947556782157614,11594641751633996771,4244699308780217870,9793899404328439299,12255699975342558126,2201946904222495208,12831845152424106211,9580772806300136161,16523311774292247806,16537567431689068177,16265007618905382567,12540239850279140872,4024487451]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_16 : List (List Nat) := [[w0,w1,w626,w2,w3,w10,w168],[w627,w90,w0,w1,w2,w3,w10,w168],[w627,w0,w1,w2,w3,w10,w168],[w628,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w629],[w630,w0,w1,w2,w3,w10,w168],[w90,w0,w41,w1,w2,w3,w10,w168],[w96,w90,w0,w1,w2,w3,w10,w168],[w0,w1,w631,w2,w3,w10,w168],[w0,w471,w1,w2,w3,w10,w168],[w0,w1,w632,w2,w3,w10,w168],[w633,w0,w41,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_16 : LevelN true stop_T 9 stop_d_9_16 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 440 [1004832742725118271,306319542594941539,3521642345240062560,4940482412112110006,16095304325965931600,18350267829728765488,11592281155614677761,567929709775428526,16888514291686116350,4764564253539108353,17654643047660397044,12804330821062557248,11530411606781731313,7196827169466998944,11991579901596969598,16865495078421571178,4612953861266497663,2169378918396474432,1225207726717403873,3335218849393010608,11737619641598088159,16077463709869538939,1985713687063603987,6808138731875116158,16199797437485821924,4470561505911639712,2233223440425543196,3363872881008369834,16069096435408703872,16933585867502390803,215619731542902762,16144906206872993962,11317262224236126623,16336782488920198398,10800403666459076129,17359420527711497054,16816480449800368445,2584971706459611837,7918091107708927634,13108195306626486270,16337345713935389922,11592320682459832335,1314471511676970510,8061653319285850848,3361621214021683873,47211474864]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_17 : List (List Nat) := [[w633,w96,w0,w1,w2,w3,w10,w168],[w0,w1,w634,w2,w3,w10,w168],[w476,w0,w1,w2,w3,w10,w168],[w635,w0,w1,w2,w3,w10,w168],[w636,w0,w41,w1,w2,w3,w10,w168],[w96,w636,w0,w1,w2,w3,w10,w168],[w637,w0,w1,w480,w2,w3,w10,w168],[w0,w1,w480,w2,w3,w10,w168],[w637,w0,w481,w1,w2,w3,w10,w168],[w0,w481,w1,w2,w3,w10,w168],[w0,w1,w638,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_17 : LevelN true stop_T 9 stop_d_9_17 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 392 [11592338274639585504,4463082671903401486,16927762201181741090,13448117788727782919,16504846409975858667,2208496521872481824,18314765698216617314,11984709663235959554,13682698614770753310,2584972118776106990,3450515863741603416,3120522758512610912,6785550638153459422,658615191326317286,16072786379391691278,16180927574597044003,16370210677022433695,730672759517085186,4029291202651153934,2584838452719640750,2178230734219771448,16397872188943843296,2296869018278755854,936294561374821936,298129433403728100,10619521619655016512,5783906770750545531,16357149576248157743,12583303848223796739,640477212467814011,13828600700768216046,16697383698749722176,4508371821518932273,4463977780420976720,5621586478954972370,16865978821558284292,4629705369447968353,12278688791990788100,11666027968939338342,279504954180902506,14]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_18 : List (List Nat) := [[w0,w1,w2,w3,w639,w10,w168],[w637,w0,w41,w1,w2,w3,w10,w168],[w637,w96,w0,w1,w2,w3,w10,w168],[w637,w0,w48,w1,w2,w3,w10,w168],[w637,w97,w0,w1,w2,w3,w10,w168],[w637,w0,w1,w98,w2,w3,w10,w168],[w489,w0,w1,w2,w3,w10,w168],[w96,w0,w41,w1,w3,w10,w168],[w0,w41,w1,w2,w3,w14,w10,w168],[w39,w0,w41,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_18 : LevelN true stop_T 9 stop_d_9_18 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 379 [17645579059218869087,4891400831088976445,18310420325848718110,16141813592283997187,4470561505911639712,4224868896092710428,1296476917493129390,6983409570519384298,16141180592241961486,12257107183585373884,1043496162041922019,10441508761665527643,16072849756861293497,1959325117026909219,4259933435414440719,16408272937562324414,16522508278649531986,3692377469794050997,810150511532248667,17302798694870891278,16397065222114673421,12991493506118312882,16408026307353269991,13272353855828702550,3963627182448208,16159827989182406673,16230517584400092832,4242512009491971592,16905950119440736286,11988840513808821970,11991579934816118378,9659834584499398250,4463632389687341585,7124762849085121123,13920597990223802070,2316877566767046241,16158405324644278048,10512050671137980033,2297502329433366760,18313052248095108738,18103944110361475840,1144598420354491950,40497]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_19 : List (List Nat) := [[w0,w640,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w3,w10,w641,w168],[w40,w0,w41,w1,w2,w3,w10,w168],[w40,w0,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w3,w10,w168,w366],[w0,w1,w2,w3,w10,w168,w366],[w642,w0,w1,w2,w3,w10,w168],[w643,w0,w41,w1,w2,w3,w10,w168],[w0,w41,w48,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w3,w31,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_19 : LevelN true stop_T 9 stop_d_9_19 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 291 [5251676443280932451,5324976894900299310,16599981452082274462,17271884986102062597,13417313245188013556,16357634773650115055,2306441155922624000,16302469788985255438,1029636453802311951,3048706376197599193,1949534035744861698,13762189303976550238,16176422858191145444,18316737691365949029,7928273922338185221,3333199946129485386,17654927541633037279,7702285654230892144,16599782137992240462,11405900823799509103,4410113858180630752,2409390677444255534,2765738376451056430,16577494035881726206,18110355493614849666,1093870095986387134,13777601696411190502,7997030110292017391,17361304992719560483,3324061022049473597,3612786442920785891,10245935315067200094,209113605882847]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_20 : List (List Nat) := [[w32,w0,w41,w1,w2,w3,w10,w168],[w97,w0,w41,w1,w2,w3,w10,w168],[w0,w41,w27,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w3,w10,w130,w168],[w80,w0,w41,w1,w2,w3,w10,w168],[w33,w0,w41,w1,w2,w3,w10,w168],[w0,w41,w290,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w3,w10,w168,w293],[w155,w0,w41,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_20 : LevelN true stop_T 9 stop_d_9_20 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 551 [16654116788836104419,4890681526420988726,4120289387757370931,16654151106759162638,17164057288466644530,16340740501490910175,13133586491252600762,2368867253079716335,13702344944131177262,517643407458447099,47779004303667436,1009386304630703071,10235044821930544668,3737809690612678172,2468133256079933895,137292375971238041,2059339051584118827,3440666119604518838,4465259948422201358,11201364815874391220,8944186303497544434,16175940501228100608,16212115191300497855,5691152441729392166,18146196920785978335,17599489966549627054,15114084807747361504,15078017188325492456,3737707035998685400,16151860653585165835,4543615394749751487,1018308468054146607,16287319729668903903,11741054700875866289,4675329110800475872,18312777526954594530,560630987783012353,6835691141021375742,373249236050774755,7928837145558374592,1008298539775897309,16297976325523763424,2318837200304615602,12745821236175723342,2467741853213330978,2513853549746462958,13930723394412817960,17429115011940228647,3316449268839621949,4070243351371140748,561617205684145950,2234392089303415822,5747420383509801741,4336700960874349307,10125004496460701726,3099608706117072304,5918860492407046832,3477869092033259717,280100724648475683,3698930773764635726,4463075287532721119,133]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_21 : List (List Nat) := [[w304,w0,w41,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w36,w3,w10,w168],[w0,w41,w1,w2,w3,w10,w100,w168],[w133,w0,w41,w1,w2,w3,w10,w168],[w4,w0,w41,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w387,w3,w10,w168],[w0,w41,w1,w2,w3,w10,w168,w169],[w388,w0,w41,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_21 : LevelN true stop_T 9 stop_d_9_21 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 343 [4130890735818963168,2409390677379243822,18302681536530998062,3351592040021354504,17273009412396486276,65232824415508616,6043825348003378165,13848282174726598588,18340491544551622599,16518637544933358339,9149964196332642043,856547595098391296,16142658015473940062,16081794494143532534,9149916955789885795,4538250740341198816,16728125970810200166,785925356784188938,12718130363086581694,4773528945532207599,16428000104154345211,3598292415125906313,3342249227492195155,8062321822165564211,665971014634827696,16141744370064849678,16139530936347921910,4386520323058545507,3329618322901771006,16375338284747853563,3374870978796512064,8935278129820458803,3847163918270984675,16427915587096556078,208140016237821425,13051695310374845939,13466757063636313071,2232446764365788911,16798672274569803144,9245858282217877122,188510]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_22 : List (List Nat) := [[w253,w0,w41,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w3,w254,w10,w168],[w0,w41,w1,w2,w3,w10,w168,w289],[w255,w0,w41,w1,w2,w3,w10,w168],[w389,w0,w41,w1,w2,w3,w10,w168],[w96,w152,w1,w2,w3,w10,w168],[w96,w153,w1,w2,w3,w10,w168],[w153,w0,w1,w2,w3,w10,w168],[w153,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w499,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_22 : LevelN true stop_T 9 stop_d_9_22 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 473 [5827823110595827936,11978995442175205600,18149715616351521763,6043652591448924685,3538419741310254598,436298737473422526,170629835279696910,9081319392973448159,4423625335770246751,17446910589151731470,7557232568560476149,17248522019469815547,16142939502688533250,1674763946748272674,18307061783453454075,6980650753963459588,16395600875255774704,17501052970250731009,12695149265967648418,600068701634016057,7367602292972525054,1144819469456187616,1007646049119174144,1000647931711401682,17106393438940521998,6286445526707466470,8592288536458031334,10898131546208596198,17452437219732135910,7113222246080096061,12589357424104704158,4463320974136436238,4463321111575193303,4463320153797486327,3714378710499976728,4052661330143362546,3360213354693566050,11991579934841023078,11991579934816118378,7397838220360853098,16621210256817153706,12685233085696446850,16213110279659601392,7667992309364887043,16072997384223353450,4465464026356119171,9502516315110498200,17887733137335139836,18008803203221591007,16089459260125030717,4465200143313794451,10655421327027199881,16081946985640836603,16580156457457976435,3580377900325084809,2198569646727043582,16721019007231795683,209117134741041]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_23 : List (List Nat) := [[w96,w0,w1,w500,w2,w3,w10,w168],[w644,w0,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w501,w168],[w96,w0,w1,w44,w2,w3,w10,w168],[w0,w1,w44,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w168,w367],[w0,w1,w2,w3,w10,w168,w367],[w645,w0,w1,w2,w3,w10,w168],[w96,w0,w1,w502,w2,w3,w10,w168],[w96,w0,w48,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_23 : LevelN true stop_T 9 stop_d_9_23 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 378 [15509819749969031907,16581838102271114035,9359474078646463409,16370227433882128190,16379234516322479037,7415526374907780710,18330464732344905535,712868784311769862,1041421327622463278,425096188485228752,7979126801982948382,16983320348564921346,16081799513640927263,4557089828709076851,136829836491161831,2162326917772743422,10007036718076140572,1359814885692539363,5035503661491699712,16086324872595119182,1958534010374307731,17501162200709129406,10088072227470739261,368736507446092684,161568713459110398,12538109199143308350,136002995897699407,2196365239445768814,792224877040760548,16639499007055494779,8880643539656654322,16437710959916999774,681133357490544229,16375334604468641582,16144839935523184139,136196356317954080,6787118015138640446,7511426834738898944,13523889556141764840,1080447258034497582,12872377757922656483,2477250339850629355,13756284248533462715,86566311424235]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_24 : List (List Nat) := [[w96,w0,w1,w2,w3,w31,w10,w168],[w32,w96,w0,w1,w2,w3,w10,w168],[w96,w97,w0,w1,w2,w3,w10,w168],[w96,w0,w27,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w130,w168],[w80,w96,w0,w1,w2,w3,w10,w168],[w96,w33,w0,w1,w2,w3,w10,w168],[w96,w0,w290,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w168,w293]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_24 : LevelN true stop_T 9 stop_d_9_24 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 483 [13223658319749051107,17946326843556508384,16364709867637874373,14264850707644293535,16357323823335990238,16985857121153409278,3329883807588540208,3525117717301986271,3330165023700935451,11808418649644416898,1019236438085983799,10970191314204700297,12745959607187811851,2463086352715288101,13376781103058971574,16287829398770352619,1725053187005803445,16072996243947077104,15688997246911509123,3737739323726511608,4664527578541392327,3099010642951020219,14114486609964436123,16173535235833383409,12942001432650047947,14817932785209977787,14354061630011751925,2368908965723091681,14044960192660357634,4463877266916378053,17297177943049374648,18305425215374555453,17239619816579785241,16091005202097040313,3315128571263692979,128317526038983647,17501059585330297742,16983884043328211005,175283652145577482,4675458664557776382,15581877332776440290,16326127490313629195,64669847704709521,1019539950867974955,12961093790749691427,40005386453913123,1116336104571256034,16252380610778050057,143614642921455152,16366890416309394144,16192083128402968799,13903142212066622962,16303279325630018062,16649615280432882753,359760815050449081,2892123501410143782,2721497845707060014,42737694]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_25 : List (List Nat) := [[w155,w96,w0,w1,w2,w3,w10,w168],[w96,w304,w0,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w36,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w100,w168],[w133,w96,w0,w1,w2,w3,w10,w168],[w4,w96,w0,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w387,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w168,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_25 : LevelN true stop_T 9 stop_d_9_25 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 469 [6691748074013176799,16772214973163052554,4464695336625210819,6668491798964362474,16999882695090958562,16093681384507248304,12721687349489614995,12694244397200359669,13970365063857767426,7926866539488882168,3691330958080357343,16158407359786386882,17526237195486102980,12961079056793840445,1009947621986344460,1818876871470689797,46126153628593675,3891160810149426478,4518200240879427374,9263870203167498254,17907037655146188574,12961094213474402099,13743676015764704911,4545256296146125032,12737270165937861619,14249440603744891883,4463889323970268677,14114054645588680476,4481328126129582899,16361581379876425119,5493811032976940555,12979619600876543968,14844478704007902955,5755774852430695926,16169680485453196208,13694013168566724648,17295111055768555743,3094377429771398954,2214368031338640047,3367359083098355936,4079763989756848099,3860674695138434990,17383863494999663379,12912360774116008461,17861345095148515819,72173308826640653,18355371223532046654,2368737333234098178,9132029275081412103,16403795273110835171,3329671064920342002,16375901059337096761,16375338112951313234,6905690860345376240,6629399936291299133,4162415893361324515,135983536005853742,16085384382159502051,1025910178487090115]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_26 : List (List Nat) := [[w388,w96,w0,w1,w2,w3,w10,w168],[w253,w96,w0,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w254,w10,w168],[w96,w0,w1,w2,w3,w10,w168,w289],[w255,w96,w0,w1,w2,w3,w10,w168],[w389,w96,w0,w1,w2,w3,w10,w168],[w214,w0,w1,w2,w3,w10,w168],[w46,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w242],[w0,w48,w1,w2,w31,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_26 : LevelN true stop_T 9 stop_d_9_26 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 428 [9683842788561236195,4483029667007705998,1767825440510578911,1004654439270405608,2214419848025399186,17356967386032394211,2945460672846158909,11506147171527160035,856545987452153358,1004478502715554686,4464721026036588450,13111913785402056875,341764500635906784,292177683289464590,18329388791127475374,17861290681824502757,2107107590040238909,11519657967204823267,6914696735413448207,7979086479030431247,18401446385142718208,16162642751058263029,18080740588145926178,13526231486905933117,16159161938528747019,16150155560417157216,16081792073925256072,4552580324461120659,18304086858151821543,11212612439070977801,16983320351389644000,1023036223463863296,1942986584126641119,16194435189785359072,16986769515185303919,3364457107994705461,16884252567548106986,12027724266533269746,11330485826398578974,16838182708199727841,16573526539896852068,1036092415130265152,57770522026378473,16851693507077605097,18432988281299784948,11515603152242952749,18389287319319536734,16801309504898573325,16458093188165672533,6498115784716315042,4509481046380687883,6046414715094908405,35557008523520350]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_27 : List (List Nat) := [[w0,w48,w1,w2,w3,w10,w168,w293],[w155,w0,w48,w1,w2,w3,w10,w168],[w612,w0,w48,w1,w2,w3,w10,w168],[w0,w48,w1,w2,w10,w168,w169],[w646,w0,w1,w2,w3,w10,w168],[w0,w1,w50,w2,w3,w10,w168],[w0,w1,w2,w3,w52,w10,w168],[w326,w0,w1,w2,w3,w10,w168],[w0,w1,w327,w2,w3,w10,w168],[w0,w1,w2,w3,w243,w10,w168],[w32,w97,w0,w1,w2,w10,w168],[w32,w0,w1,w2,w36,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_27 : LevelN true stop_T 9 stop_d_9_27 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 528 [13094448872838336091,13885173151801925813,6354116433414084075,13636332052592614158,16532358257250254524,2442392166766601649,13591395196539692472,13092225460681464798,16316786702712700499,12962970403774760368,17388217135339009470,16130501828002437901,1004989773612185506,1004555282008665307,13611792134132469287,2814169516472160999,16628386287492165855,7951983017303664050,9432144993998205669,12747454404589681502,1045367135687774439,16551543505042990047,16510089035365613187,5973214764596735573,17431620323701680222,3313313281224584509,4674606868327358273,16509803986921197051,6437243235283709592,18176774129207821279,6905107975005358653,4510325471327805246,1056391706159496693,5120253090089766566,16870017917226841573,6820109116847627865,2189009311936440805,16510198097509411935,6776762127601045100,5849611526644103653,18352414403543871711,11845841129018705677,1005552720498522084,16802397077939412807,16550242965585079879,16541337590625640735,3361344790256619170,17503836251787228703,1954089354566967137,6790853600003562359,1036926459823680485,5886206576543528735,16626819237229422286,6261093365817766386,17731480969455300542,16140634968234655501,5352051089326603584,4674512378889804094,16478273717174275581,10656753260454369680,10657184943670034009,9096696952535292389,12829587854361407973,2184783609878355600,1987589247752622569,18189858444966879022,16133035119972705293,1008596171902287522,1005503242376178148,16112043548588695540,10873200856066332899,33917124085]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_28 : List (List Nat) := [[w515,w0,w1,w2,w3,w10,w168],[w0,w516,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w244],[w0,w1,w2,w3,w10,w244],[w0,w1,w245,w2,w3,w10],[w97,w0,w1,w2,w3,w10,w168,w293],[w155,w97,w0,w1,w2,w3,w10,w168],[w612,w97,w0,w1,w2,w3,w10,w168],[w183,w0,w27,w1,w2,w3,w10,w168],[w183,w0,w1,w2,w3,w10,w168],[w184,w0,w27,w1,w2,w3,w10,w168],[w184,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_28 : LevelN true stop_T 9 stop_d_9_28 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 523 [16910621783238530026,16838574045586844224,13466852549473164964,1037252874551795360,4562399588937498266,10573957084803064554,16101759067387715742,9184230191159113746,11840495645555782906,18050330503371776740,16453107688929856061,5063486639140286033,16101771297163221550,9184231290670741778,5711916992926676218,11808341442309668343,17606029548172811929,9170716691119332925,1359836458888699546,16080997411410677242,6814439776927479408,1006115671794119141,6817857605392916327,5973948952513527307,16514343681961689598,14115689701139086881,1011918326687184363,6561217878012803931,17358490018632296136,14465814570198609469,3349497714323615974,12829413032012591333,5973376065506502336,2192195644384470725,10368376533347733477,17874268950545464078,4493235982885719869,8894136447885260008,16510008268966389038,17204283488982294097,14462943926139406704,16264945715234151537,17505142447249600076,12746445767874214701,16482641575939256552,13592953890768436722,12818421133963293409,11740533389889783265,11740533392289962894,16928164784460850190,8375306877640306379,1363946279563182407,13901493515101201438,16269537198036213518,17572835250727281076,16069055873503786050,6775069368024828082,2030643914731536868,4463878334791107551,16017018753920146271,10956724829497182438,7278067748270358758,4612956195347237118,16983885367675335744,14949938]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_29 : List (List Nat) := [[w33,w0,w27,w1,w2,w3,w168],[w33,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w246],[w247,w0,w1,w2,w3,w10,w168],[w0,w27,w1,w2,w3,w130,w168],[w647,w0,w1,w2,w3,w10,w168],[w0,w1,w108,w2,w3,w10,w168],[w0,w1,w2,w110,w10,w168],[w111,w0,w1,w2,w10,w168],[w0,w1,w2,w3,w10,w248],[w249,w0,w1,w2,w3,w10],[w648,w0,w1,w2,w3,w10,w168],[w0,w27,w1,w2,w3,w10,w168],[w0,w1,w649,w2,w3,w10,w168],[w80,w33,w0,w1,w2,w3,w168],[w33,w522,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_29 : LevelN true stop_T 9 stop_d_9_29 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 446 [7273841979360711908,11405715983972741643,16437605506717168098,13698647132541741528,7933968292134900452,9212950748055027243,9199497213448891897,7944886001547091449,17510522722700373578,16335092125133647901,7414084401499934277,17302798990596350692,9651464875941301828,17604558800144786446,17604495274461356333,4890661005835915141,6781271215817328123,4557063037745651323,16792551630407937547,3356857236952769205,16293539614626870239,16336219539140521617,10278919319589920863,13540668850477120233,11430666600171087330,2189012473032370665,16038693443905580863,16080381619716316715,3310920744127296192,13897957876879646699,1007755042187075218,13108283334489857911,17307309033427735010,13897829371474927574,9731702379534560755,16128584291800301791,16334753621097707632,1309972175862296623,17636341384186478815,17430441925791422221,16111361556932977725,17397373156420653491,13897864555880570680,12037547587756895733,1008599468197920991,6911102648371437479,13468452990890217120,10946633261248325090,16336219541144267342,1049532153301933729,10511897292957244956,18439599764472521854,13108163827409873104,16337345713935389922,16336794314816221231,16802412970578143555,2356441293582442048,12819810945172891915,16442252317352169954,17415675618308319697,17789418522160111421,16262745309779291181,16263308261611757132,5035502553887620677,222]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_30 : List (List Nat) := [[w522,w0,w1,w2,w3,w10,w168],[w33,w0,w523,w1,w2,w3,w10,w168],[w0,w523,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w250],[w433,w0,w1,w2,w3,w10,w168],[w650,w0,w1,w2,w3,w10,w168],[w155,w0,w1,w2,w3,w10,w168],[w651,w0,w1,w2,w3,w10,w168],[w0,w290,w1,w2,w3,w10,w293],[w524,w0,w1,w2,w3,w10,w168,w293],[w524,w0,w1,w2,w3,w10,w168],[w155,w0,w1,w2,w3,w10,w293]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_30 : LevelN true stop_T 9 stop_d_9_30 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 450 [1985707067613028580,16433251215437631758,16865447885245371664,8361796079295064531,1363664804586471751,16329838883695223838,16487145102121362080,16297976394347110178,16264998741543596210,16473634372656979532,4497423022285545487,1036654544749202971,298143997918249188,15268907096011456576,17356906168004797167,13897882148083392486,9231806119422995958,3335599703360717023,9231807498099703286,7938559997509874655,18337429409631575675,3117793744772916225,16191757992916721892,5035500137121328625,16695374564442628638,11738930459212505779,17946614364462310798,3107010859739638416,13899620191015922270,215868622342960616,17168818466181160588,3134034671707770411,3107024000200468190,14041975199756904030,16190971389053444282,17572956951776923201,3107014125556145707,11388264439260242462,8867036952176345823,802732226157405262,4891259170209719470,4604843956427284334,13324569007025204800,1054984331969761511,11593392434429939940,1459526317972208430,5003010871702972974,12829625237756754382,4748959917887580080,280453410660767022]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_31 : List (List Nat) := [[w0,w1,w98,w2,w3,w10,w168,w293],[w0,w1,w525,w2,w3,w10,w168,w293],[w0,w1,w525,w2,w3,w10,w168],[w0,w1,w2,w3,w251,w10,w168],[w155,w185,w0,w1,w2,w3,w10,w168],[w185,w0,w1,w2,w3,w10,w168],[w155,w0,w1,w186,w2,w3,w10,w168],[w0,w1,w186,w2,w3,w10,w168],[w0,w1,w2,w3,w252,w10,w168],[w0,w1,w2,w3,w10,w168,w293],[w155,w304,w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_31 : LevelN true stop_T 9 stop_d_9_31 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 531 [17572765051460256289,3340282575445887757,6624581702353902336,2187375398394913371,12748500760676516837,16527083899146581223,16991489164198179058,3326967013550962005,4465006898901606923,2586198675034399951,16487239525904317246,1152472783670639400,4062500916008380175,8876137486967899171,4676496622088524302,280067904285118222,17591868818366361358,16103761695551224845,5352051087128787824,8133420722565668734,4935429856110001659,12557806310294556203,2180004706104114715,17848012774603566827,17200681721733513293,16075811677287931667,431991402541027588,16695669233310183147,8880519101263355458,2167392839898766971,17199504667578973924,16902267310255607458,12820075691982776896,17199786750893797054,4703856132852760226,4486677556181478932,3354060495490334944,10330774755210740196,12703860632817164036,15195018608767196942,5659994352277121222,7944885968958608351,13683165450740171999,7125956278685156327,9856339879624708094,12890991275519526963,1036969658578206951,16612807187565691108,1009900331781515457,16098671171673388431,5628208662991992786,11482477366026848838,16446630503673183733,13466999445068702384,16288110680110809057,1098405400399257169,351097032284200423,351011439105007445,12818722617899093586,5108595240275888098,16504321237613223435,5900474059419935409,6171422]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_32 : List (List Nat) := [[w155,w0,w1,w98,w2,w3,w10,w168],[w155,w0,w1,w2,w3,w10,w169],[w155,w253,w0,w1,w2,w3,w10],[w155,w0,w1,w2,w3,w254,w10],[w155,w255,w0,w1,w2,w3,w10],[w652,w0,w1,w2,w3,w10,w168],[w0,w653,w1,w2,w3,w10,w168],[w0,w1,w2,w256,w10,w168],[w0,w257,w1,w2,w10,w168],[w219,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w530,w3,w10,w168],[w220,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w654],[w0,w1,w98,w2,w10,w168,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_32 : LevelN true stop_T 9 stop_d_9_32 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 518 [16094526392113422353,16774097611897812740,1157677708017558966,12718251044830403328,10398237275457613333,13972635228217597787,8916683327174718950,16093304060438308142,5469539689866091268,10533341532648962462,17460701621489127647,6846561403170403597,17532758906558080030,6905108230051935501,351092480876733470,351074124436872795,16337343889691848269,6864582518388051447,4975908190995942897,18190284382629712607,7295252927359567117,6535813530270855391,4487804807379036958,2512820635572366917,6128831551029710331,2181401748000100575,17748931756586128351,4676408005689195325,5770482579778430238,12709127726723640222,16103175236994183858,16103179925262564386,4463599525272616705,12961342264218607493,10244315291521771452,3339676825665335530,9091569875338386987,11410408821091095018,13323231982951399398,6785550619053915618,6565667920233751103,17924572610741977311,16129375952489671981,17965948934054369472,16562900213314869005,12818699607004799665,11244924972211122146,18434042086123512543,3142402026464320525,18334399983827937630,11542693678663329549,6983621323996685886,16604373691750836902,4036597315940867733,5661329156178501694,16818307320653094411,16078324095038463509,1867030112322595076,1289896045766251541,4706752636615863914,2167895181060297025,16136184097311811359,16095466938161830404,6261250538706211348,2185909385038062752,5616806441619754619,18343178794457529153,10454225888672284945,17951715286775118304,6558612278674530005,16843134907161569630,405154357077]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_33 : List (List Nat) := [[w336,w0,w1,w2,w3,w10,w168],[w0,w1,w655,w2,w3,w10,w168],[w0,w337,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w656,w10,w168],[w99,w0,w1,w2,w36,w10,w168],[w657,w0,w1,w2,w3,w10,w168],[w0,w1,w6,w2,w658,w3,w10,w168],[w0,w1,w2,w658,w3,w10,w168],[w659,w0,w1,w6,w2,w3,w10,w168],[w659,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w660],[w661,w0,w1,w2,w3,w10,w168],[w662,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_33 : LevelN true stop_T 9 stop_d_9_33 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 524 [5645234277463269605,7127595493330673898,2184780380943739534,5617499489626161179,16618958424691696993,11814319938919407187,17430383421371442494,2203933338230939299,11797712893514474818,5973527255201758054,13718233731028097822,5886681776987511637,17518750961301327710,5617499880749865777,16263307748458620273,5628125367880687716,4475330418676602079,17379361296653481445,11048861840424919373,7928279534195289627,13705564058454909759,7199705879667495913,12278688791996033702,16865524189776751206,324567510515621473,1288509843613958208,16612524585654476846,13319590400882106809,14851471886510869473,7641234598494482404,4821303629937273382,1957200097148276324,17448146925655893058,2169492543782387443,17601526751940263826,4821489682376634194,17580004254010987252,1152470587501416075,16590777112041261963,16429692789354717617,16776725174122096821,2247843640709689843,2181667276634641475,13153658163939732845,17431412045142461281,5240136366823250737,3328716378035472084,16171925642834505028,2196365692836701350,13929056286567954148,18320678364099112799,5616242521961522689,12713633469493929697,1053947740123805153,16887983818997672550,6814762274241732194,681186827819]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_34 : List (List Nat) := [[w0,w1,w663,w2,w3,w10,w168],[w0,w372,w1,w2,w3,w10,w168],[w664,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w665,w3,w10,w168],[w374,w0,w1,w2,w3,w10,w168],[w666,w0,w1,w2,w3,w10,w168],[w612,w0,w1,w513,w2,w3,w10,w168],[w0,w1,w513,w2,w3,w10,w168],[w612,w0,w514,w1,w2,w3,w10,w168],[w0,w514,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w667,w10,w168],[w668,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_34 : LevelN true stop_T 9 stop_d_9_34 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 449 [13108076816070487563,18239063363544929506,11428429231340513630,7394951130061411551,13108059194028679359,2044119515870119138,16337337346111826238,3120528240027242156,16509742023404874462,7052841412318323377,3107015806843226910,1116377373049556830,16071937682444398567,3344523391442264356,15789055018786963084,6785550604964146678,6478647840433585804,7397864334432660126,16477095068741297834,11989121374127525472,4612953859464291870,4891190966121018432,9100052861887964734,16496148753629134822,7644414094774828572,16298071721592938814,4985243036975095648,1290203326201142849,16302838529112863817,16230484742128091151,16696504141666853877,1937829944950677061,7644414012953191550,2167381707813426710,5265244221462139622,17137625869217556180,7872560288035126771,1467853718507754605,1958503991998669165,16263041823319656014,16263664694994292212,8061918665318014531,17359778208360873536,1027078750651179597,16825070317389146705,6819260468333993636,2537]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_35 : List (List Nat) := [[w0,w1,w2,w3,w294,w10,w168],[w258,w0,w1,w2,w3,w10,w168],[w669,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w162],[w0,w1,w2,w3,w10,w162],[w259,w0,w1,w2,w3,w10],[w670,w0,w1,w2,w3,w10,w168],[w0,w69,w1,w2,w3,w10,w168],[w441,w0,w1,w2,w3,w10,w168],[w0,w1,w671,w2,w3,w10,w168],[w672,w0,w1,w2,w3,w10,w168],[w0,w1,w442,w2,w3,w10,w168],[w0,w260,w1,w2,w3,w10,w168],[w0,w1,w121,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_35 : LevelN true stop_T 9 stop_d_9_35 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 517 [16792551583968599563,4548237650403958961,10249615410011878477,11700948395430770921,9120427872466084450,16488801111492846559,2280832277523406321,2656858018348397028,16039185578581045097,17955731806969067823,17590922902924889117,6815106508542389805,4826825118983670063,4941286520506938415,16808265354464631087,2656858158514802281,7278067748405067372,4901580178796251390,1088738514566703360,1098365928331226622,5632689348946120958,18254179330498515428,13065480301486346064,3336363440307324130,16451134133416895711,6909293589497668689,3314103057946820176,5836118995572232099,16081958530501746191,5836194388135661348,11402535815343895823,10463233317494715113,4770683296538746654,10607348843624878324,5827442542122099998,6786353239751339512,10975517723747438815,9286202589430669150,16072960453927255539,16829570504029283380,12099341107849027162,16070811782537931102,12048500789902026292,3665826685672094239,18243978701536469501,3416038451057125793,17718813047256904173,10791715229393688125,6969919038226294174,7107421703979535202,13322455967848095209,11426162349533891360,16073345284182291941,2368645374817561140,16851955020871590116,12408788127225733817,3160994288065896206,3125100025015364142,1991401091408456222,13108020433749145134,13124020077242229986,16811421746578825441,9942289230291919541,16370013584159013023,5192079310133786783,16072814142680897695,3099037412164166784,9286220181399658286,6814476999301283316,16379012264243691051,5632699748284845558,16337345507762503195,47]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_36 : List (List Nat) := [[w673,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w443,w10,w168],[w261,w0,w1,w2,w3,w10,w168],[w674,w0,w1,w2,w3,w10,w168],[w675,w0,w1,w2,w3,w10,w168],[w0,w262,w1,w2,w3,w10,w168],[w445,w0,w1,w2,w3,w10,w168],[w0,w1,w676,w2,w3,w10,w168],[w0,w1,w2,w3,w156,w10,w168],[w0,w1,w2,w3,w156,w168],[w263,w0,w1,w2,w3,w168],[w677,w0,w1,w2,w3,w10,w168],[w0,w1,w297,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_36 : LevelN true stop_T 9 stop_d_9_36 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 527 [17359692446453861931,12584717271809266765,13106986271324918505,846164296872259554,3126315877585031346,16696576535952482910,18223728411881122722,11461233404356005529,17563860829209080043,18222372894798962585,16077382181558394777,16824390458875179875,17719041630967397975,10657263077577598029,9103438438046492078,16880703013290311211,10442209645435309552,6334909523993903338,8593401621233950494,11980946779851611732,18095365742050540319,12822103142631325617,16551289586366472927,7513375605882993985,4926470237352750639,3410981894102458045,15840354344628118270,11735910852875248971,3037151165028902411,16088076007045486122,6765496317876758576,2359854177675062873,9443476882453554443,4491183801709502036,13856998695061479204,16635826995404620773,16623997846245208319,16519207961534322161,17104599178004729452,17456760988149726805,11601008349041319840,2203074562422321641,16136677906473415396,13566213366663256771,6071390156916805105,16457458028554830862,3120527123528556178,13970050476442182670,17500883643644485883,1242419144046911729,6489656611623092709,4467306882991906590,4962757767501575612,6702727466785787391,5620227635676270069,17574486292498943765,17779933146257896269,16075051262690661901,1006133262399959794,17762442698007373078,16863164054135334925,16876480875756604912,10280009994844450392,3143131983016959653,16096069741301337054,16325033108467492082,12879737341998743121,14856071519979316770,18314765642382574815,2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_37 : List (List Nat) := [[w0,w264,w1,w2,w3,w10,w168],[w0,w1,w678,w2,w3,w10,w168],[w679,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w298,w168],[w265,w0,w1,w2,w3,w10,w168],[w680,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w10,w170,w168],[w266,w0,w1,w2,w10,w168],[w681,w0,w1,w2,w3,w10,w168],[w0,w267,w1,w2,w3,w10,w168],[w449,w0,w1,w2,w3,w10,w168],[w0,w1,w682,w2,w3,w10,w168],[w0,w1,w2,w268,w10,w168],[w269,w0,w1,w2,w10,w168],[w683,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_37 : LevelN true stop_T 9 stop_d_9_37 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 457 [18033905998868314715,3311640976534359892,13255588348446461796,13255883219378525519,18294384633184575262,6828547441315259965,6949022003743304510,7445821714553835006,16008993036272002366,6115622902569284581,12890866366342434472,13540835320881130978,11431792482830951650,12829487798803282405,13413454767408750160,18150265045867685216,2441709545818157133,18314735601089653286,11911441446122872577,17358187244801626874,7878166972196111693,3310479410681001445,17505825518563438468,18186625315795521839,16335089168486969330,5618493435673255513,3338265690060678885,6800406783721922091,17302797568557591326,6980460872525209483,9803759561249598963,7196574435350110431,2107113433068998141,16335964657705885227,11236533749643206225,17609320439257260255,16111643010166402861,9286394110453920864,6909281401398889977,7268544405649165984,2232085444486074017,16336219541231287274,2520369057814388385,17451205539132207663,17451382782699719965,6814560880159608621,17429000258345455147,8349495776679188045,13252208306933400560,13413946743249081314,11719036993882776160,3310674272891824482,16293508187027540959,7918091108245798545,7450325314449641470,10728337276308250398,17298293973275519966,6980531241353273259,12109608068026674680,8349425405787660511,6718801650521738737,16824932943077225961,17785241607416767154,16111080102659331597,1007540639431000050,13262523057158630294,431830362465468639,10830577568962179306,16491648528883292394,13480417724800677]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_38 : List (List Nat) := [[w0,w1,w450,w2,w3,w10,w168],[w0,w270,w1,w2,w3,w10,w168],[w0,w1,w684,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_38 : LevelN true stop_T 9 stop_d_9_38 := levelStep_fast (nl := 743) (nx := stop_x_8) (decHints stop_P 88 [2450026324837412363,16464757688876001547,5324889256141841508,2736675275978180094,1170367043089595039,16527817693543135903,16039078507445161540,1007822112817018340,17169944436249190344,16098790727164519657,11377445427025439588,1041534]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((((((((((((((((((((((((((((((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10) ++ stop_d_9_11) ++ stop_d_9_12) ++ stop_d_9_13) ++ stop_d_9_14) ++ stop_d_9_15) ++ stop_d_9_16) ++ stop_d_9_17) ++ stop_d_9_18) ++ stop_d_9_19) ++ stop_d_9_20) ++ stop_d_9_21) ++ stop_d_9_22) ++ stop_d_9_23) ++ stop_d_9_24) ++ stop_d_9_25) ++ stop_d_9_26) ++ stop_d_9_27) ++ stop_d_9_28) ++ stop_d_9_29) ++ stop_d_9_30) ++ stop_d_9_31) ++ stop_d_9_32) ++ stop_d_9_33) ++ stop_d_9_34) ++ stop_d_9_35) ++ stop_d_9_36) ++ stop_d_9_37) ++ stop_d_9_38)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10) stop_l_9_11) stop_l_9_12) stop_l_9_13) stop_l_9_14) stop_l_9_15) stop_l_9_16) stop_l_9_17) stop_l_9_18) stop_l_9_19) stop_l_9_20) stop_l_9_21) stop_l_9_22) stop_l_9_23) stop_l_9_24) stop_l_9_25) stop_l_9_26) stop_l_9_27) stop_l_9_28) stop_l_9_29) stop_l_9_30) stop_l_9_31) stop_l_9_32) stop_l_9_33) stop_l_9_34) stop_l_9_35) stop_l_9_36) stop_l_9_37) stop_l_9_38)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 404 = stop_d_9.length := rfl
def stop_d_10_0 : List (List Nat) := [[w134,w0,w1,w2,w3,w10,w168],[w144,w0,w1,w2,w3,w10,w168],[w145,w0,w1,w2,w3,w10,w168],[w208,w0,w1,w2,w3,w10,w168],[w463,w0,w1,w2,w3,w10,w168],[w90,w0,w1,w2,w3,w10,w168],[w633,w0,w1,w2,w3,w10,w168],[w636,w0,w1,w2,w3,w10,w168],[w637,w0,w1,w2,w3,w10,w168],[w0,w41,w1,w2,w3,w10,w168],[w96,w0,w1,w2,w3,w10,w168],[w0,w48,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w31,w10,w168],[w32,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10_0 : LevelN true stop_T 10 stop_d_10_0 := levelStep_fast (nl := 404) (nx := stop_x_9) (decHints stop_P 899 [2281107991435415357,17700697919212986604,12968582780184144273,17541424544730161519,2251303937999361350,17551055147968947164,8049339356671528858,12033142205948347640,18067027771624192879,5754186459102116554,16641803287501154559,12001909339360460655,15532811071934156815,17704177389574857426,12817062397212596986,11140412202192599704,18280637943521341631,4418244400538905373,16131398105552900111,3169002776172339905,10330119272486322655,13970105531230854651,13810498984533040638,12303733928307298217,9166216670005875167,5043907569745082354,17879116530634453151,16275969408074825659,6221408285684919141,10853322536529682911,2085394598936313791,13771512192566257654,16346628292114375633,17568310091957870066,7851409639524654924,3282275244701447071,12937264736358302,17510803630472626911,18216986778238140461,11025620091409891373,17359437087715286798,5830402496340275245,12311981442156043837,1359886930692408031,6816779875149801808,3543753350272127711,1031817880518127845,1359894575192543967,17862351330408750678,1954096126410518829,17502581970132343705,16127946681242456365,16112505054399691282,4740698292523760658,10756033637061098012,16091100743766961849,16086362667355553826,10498375762828763426,5267990192432302484,16335755319630279833,16072945898112324564,5921653969050833954,4404127788901252073,16821558112734601022,4395792698537271989,10533339972011684069,10257549442703016165,3310397527135444523,6785550644634692274,3311112885641589221,17450878526627700690,11656473236973040351,16089526514040779487,15286112086458581026,11759706966707937251,3311646777983315450,3665741278151357539,13061921422558143831,17792429236836122194,13970146149795267373,16135796026956242642,2512987779432896274,15218472302827929302,16111114827118797534,3312005218775226930,18316948472444673987,1454082424716063533,4480328750980148726,17672933371677323999,16106048707385844781,3313315479160748354,4818821012483399620,17389206324570088159,16088315766941623597,3312207170382984530,5971673247791636357,7193335278333943659,3314177497099007723,17970164275676589557,16098422729658926637,5056972186882798178,7124525483100037855,2158796720578944871,6985610127216604729,9308367447548678870,3311960117706108406,15650817285372638914,3313350663566389986,7124666220722446278,2823178017101524479,15380601174230266591,3312242354788628962,8277518456030683015,16658249266535804411,10485188108696384223,17991767434217515790,1130670274152927152,5993722722384457974,17946388152936454927,5830270554944911405,11974497530159579871,17763005444677709305,9430362751707215917,17647803937994662136,9163976964921130916,6522020600599266812,3310679107789646638,16094566406577479508,16508957202870850946,13371664219275537910,17174774444449586769,16543231622889137695,10657179377324683760,2262766230860330254,17734960885395103222,16508957200808812401,7124538441720933873,1988650743336218204,10583228577884517861,48721]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_1 : List (List Nat) := [[w97,w0,w1,w2,w3,w10,w168],[w0,w27,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w130,w168],[w80,w0,w1,w2,w3,w10,w168],[w33,w0,w1,w2,w3,w10,w168],[w0,w290,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w293],[w155,w0,w1,w2,w3,w10,w168],[w304,w0,w1,w2,w3,w10,w168],[w0,w1,w98,w2,w3,w10,w168],[w99,w0,w1,w2,w3,w10,w168],[w0,w1,w6,w2,w3,w10,w168],[w132,w0,w1,w2,w3,w10,w168],[w0,w1,w611,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10_1 : LevelN true stop_T 10 stop_d_10_1 := levelStep_fast (nl := 404) (nx := stop_x_9) (decHints stop_P 880 [11036402909554405609,10633807483673448085,5902346840557412302,4556500705060754143,6814297684547947761,4818592074446083061,17503756919712490487,3312277538820655405,17983682157333091721,3314313756179818915,17056537852891029417,17013733385568175295,3117664437072409017,10583210758226441246,5302220121146207740,3311365055219405535,13963484171629884426,3312839193421819377,12989153813310007594,12989142845739441042,10662394361884716690,18392582094411003327,13741301849149335955,16137522538332680674,16086456147240722274,5345199813852635026,6498124263809204969,3310914187742278889,17501754111583726458,11736268041426112064,16841824304219623066,1132923654849618619,13108079627892382964,8277490279614640610,16797911611885973136,17431703190693077685,3311287700524358189,805580983362321702,18343969739363392409,3311301510210824749,11365992518573315115,5267834536839468751,18281287307833291929,16089420948976099325,4912192041918570130,4912100721025988907,16095502103560251691,1111255576248406962,12818811334322764281,1071027865491732450,3311802384750685685,3107011446267829700,3107011926613483310,10330664851289269694,5329402195055801820,6720589088329946461,17608332970441552607,1112667571617619352,3311648221091540471,5002142342534313081,8139511625837073999,12889144852993979060,3311395832448364027,12890757150090399622,12889053922636092823,12889101209375295821,12889054654145783028,13997996061650267646,6431636006099612136,17586041203018267422,12030173294363946029,16987329299424075755,13036617656677952396,14469576179746947762,3311649320604216824,17682526683991815305,13009867277962923053,17358327979960517298,14042038657646685229,3395199118869705400,4336391786392932582,16554156860834574565,16563164050822540786,18166947156675912368,6210221951433897519,4549760711254747934,3312083829662363122,14335010264613989196,17018533357189233654,7436251561213421209,11028521614201190806,3313157148173213229,1049852046570808668,6814477115259235669,1035459463254037215,1032682070034600671,16793450095194788575,13790179694354816848,15124610998069440104,15484813238182236642,7759629967391938530,15194985397210212799,5302022874639821672,11325985933333251115,7841575904818680543,10498375676919440095,1988653881636899220,15194939812739650885,3284780909014998861,1053479348142795070,1049588160828265183,3326962287667962591,16336219608972225711,15485941965309207249,7264833287260902370,2190247928149226838,16081015261626544613,3107010827571606754,6476974383853546878,206]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_2 : List (List Nat) := [[w612,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w36,w3,w10,w168],[w0,w1,w2,w3,w10,w100,w168],[w133,w0,w1,w2,w3,w10,w168],[w4,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w387,w3,w10,w168],[w0,w1,w2,w3,w10,w168,w169],[w388,w0,w1,w2,w3,w10,w168],[w253,w0,w1,w2,w3,w10,w168],[w0,w1,w2,w3,w254,w10,w168],[w0,w1,w2,w3,w10,w168,w289],[w255,w0,w1,w2,w3,w10,w168],[w389,w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10_2 : LevelN true stop_T 10 stop_d_10_2 := levelStep_fast (nl := 404) (nx := stop_x_9) (decHints stop_P 730 [6786351704015529974,9092194676997631478,11398039885241003510,15194944460910314838,13962476257146710862,1237912545138186481,16345362146222556758,3119185704841129456,3327411231937287211,9583008057917778772,4577057790999581151,11232786293281359091,16092563434940587838,16818461856199077970,17575823309836004848,2021717403417254189,16824654308551044601,18315564541656384594,6133671748304958175,11526103330765060073,1008137456939116029,3356011713791893314,17591305426567292395,17500828273731387917,17503625145697119891,13252191899397742381,3312694673477226466,3310402458558196079,11470097665227811215,17586801911848417001,17586802173861224215,16077335404970303274,16827469053037310546,12819898946836095669,11048905853742503906,5644674261832800597,5840591813757238639,17735420871804191455,17430371559480578317,16096443368940188973,16802457322363197810,17502464348950271312,17730917095682662378,16100946968299114541,16838728083175282192,16100946960816479831,13775931721519068960,17950308354283744761,16559220701528710957,3313065169912805623,1359904980147527456,17234698415612632658,15419585518634971877,10673066585542587103,17500800600100693321,5968077990974664287,16505760747751052318,17430508241868968386,17695457881252765757,10761796996510859325,3339864810662237529,18343021704406587113,16105169079830020365,2203757656002132256,1006872135541322213,5902342376607899538,6815605530612001070,16523775155548845541,16532782336926825968,16537285954426244592,11472355588792771251,11502771785502305790,1006364161051663966,12818888506849943458,16335089298379240930,13110083098452578335,6896687797079768975,10393730415933634046,18329621863126236715,4464650793569871661,5960728371438245296,6549003532965190734,16564307534325759477,11476860285012730555,6818344239766682879,18352980741519781419,11489491847019992365,17501744701310380894,2395337632359452989,16803279832558087723,2512901027187998196,3155317870602281648,17090581017392242446,3107018710319894059,14919001281492520798,3140514218733669116,3311182818890145630,13385506638049663240,1016389166700254610,16816790588494003705,1067931390000053744,1942897909884337657,16076434511069115519,5971524985248480544,1742326948498116091,26715307194078697]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10 : List (List Nat) := ((stop_d_10_0 ++ stop_d_10_1) ++ stop_d_10_2)
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := (LevelN_append (LevelN_append stop_l_10_0 stop_l_10_1) stop_l_10_2)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 41 = stop_d_10.length := rfl
def stop_d_11 : List (List Nat) := [[w0,w1,w2,w3,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 41) (nx := stop_x_10) (decHints stop_P 60 [15264721403215335439,15128674301466833874,15091348719441100605,8013866018213288691,18036805403557226484,5747992183093296998,3289583614465742077,17496641979108481903,5754177071022387130,16641803287501154559,3951]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12948835197931867597
def wit : Circuit := ⟨[⟨.and, [0,2]⟩, ⟨.or, [0,2]⟩, ⟨.not, [7]⟩, ⟨.or, [1,8]⟩, ⟨.and, [3,4]⟩, ⟨.or, [10,5]⟩, ⟨.and, [1,11]⟩, ⟨.not, [12]⟩, ⟨.or, [6,13]⟩, ⟨.or, [13,3]⟩, ⟨.and, [15,9]⟩, ⟨.and, [4,11]⟩, ⟨.or, [16,17]⟩, ⟨.and, [18,14]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127875__k14

theorem PEqualNP.Outside.V_meta_127875__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948835197931867597 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948835197931867597 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127875__k14.upper, PEqualNP.Outside.V_meta_127875__k14.lower⟩
