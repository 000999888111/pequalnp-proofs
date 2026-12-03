import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133797__k13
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 18446462603027742720
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 18446744069414584320
def w5 : Nat := 12297829382473034410
def w6 : Nat := 18374686483949813760
def w7 : Nat := 17361641477096079360
def w8 : Nat := 14757395255531667456
def w9 : Nat := 3472328296227680304
def w10 : Nat := 11574427654092267680
def w11 : Nat := 3689348813882916864
def w12 : Nat := 868082077290777804
def w13 : Nat := 13889313184910721216
def w14 : Nat := 3472328295419215872
def w15 : Nat := 13889313181676863488
def w16 : Nat := 18229723554386857164
def w17 : Nat := 4557430887737720832
def w18 : Nat := 13889313185719185648
def w19 : Nat := 71776119077928960
def w20 : Nat := 5787213827046133840
def w21 : Nat := 14974415773995368448
def w22 : Nat := 225179981368524
def w23 : Nat := 3472328299461538032
def w24 : Nat := 57646071807790284
def w25 : Nat := 18432332555757604044
def w26 : Nat := 14757170082422194176
def w27 : Nat := 12731870419232006304
def w28 : Nat := 3689573990428311552
def w29 : Nat := 18229723555195321596
def w30 : Nat := 18446462598732840960
def w31 : Nat := 9838263505978427528
def w32 : Nat := 72057589742960640
def w33 : Nat := 14974187290325090304
def w34 : Nat := 4340410372709993676
def w35 : Nat := 13527612320434006698
def w36 : Nat := 3689292520605548544
def w37 : Nat := 18442521884633399280
def w38 : Nat := 1080880403494997760
def w39 : Nat := 12948890937695707296
def w40 : Nat := 4340410370284600380
def w41 : Nat := 18374911660508630220
def w42 : Nat := 9838263506551089834
def w43 : Nat := 14699973487531969536
def w44 : Nat := 868082074056920076
def w45 : Nat := 12442509729227140332
def w46 : Nat := 18388250265548488704
def w47 : Nat := 67818908009165040
def w48 : Nat := 17307386354731069488
def w49 : Nat := 1085086039514480640
def w50 : Nat := 17361658034195005440
def w51 : Nat := 13889326430589865164
def w52 : Nat := 18229723550950883328
def w53 : Nat := 14757170083281174528
def w54 : Nat := 4340410373518458108
def w55 : Nat := 14757170078986272768
def w56 : Nat := 14916149569036287744
def w57 : Nat := 3674993371882992384
def w58 : Nat := 12297904442466823918
def w59 : Nat := 17361429547038289968
def w60 : Nat := 18388250265551646768
def w61 : Nat := 17294086455919964160
def w62 : Nat := 3472540226285469696
def w63 : Nat := 14757451549668016128
def w64 : Nat := 4919131752989213764
def w65 : Nat := 11574511544673561836
def w66 : Nat := 4557417642058579968
def w67 : Nat := 13889326427356004352
def w68 : Nat := 12587190074903293678
def w69 : Nat := 868068831611636940
def w70 : Nat := 18085043209519168250
def w71 : Nat := 3472328298855189708
def w72 : Nat := 13455272147612773034
def w73 : Nat := 4557417642311221248
def w74 : Nat := 723401728380766730
def w75 : Nat := 12317044739742297838
def w76 : Nat := 3472540227093983472
def w77 : Nat := 11719107997612515874
def w78 : Nat := 12731941062854090912
def w79 : Nat := 18229710308707663872
def w80 : Nat := 18428941610357145792
def w81 : Nat := 12297679262485455394
def w82 : Nat := 18446515585744306176
def w83 : Nat := 14974187289516638208
def w84 : Nat := 17578661999602102512
def w85 : Nat := 8102099357325611088
def w86 : Nat := 54255126407332032
def w87 : Nat := 57646071794368512
def w88 : Nat := 9259542123812790432
def w89 : Nat := 3435973836
def w90 : Nat := 18389097997620215808
def w91 : Nat := 1085086035472220160
def w92 : Nat := 57421771435671756
def w93 : Nat := 8319119875789312080
def w94 : Nat := 4557361348983324672
def w95 : Nat := 4629771061906395216
def w96 : Nat := 18446515582257868848
def w97 : Nat := 13889101254852931824
def w98 : Nat := 18442505391943188480
def w99 : Nat := 17361376563513262080
def w100 : Nat := 18229723554993205488
def w101 : Nat := 12948974826996932768
def w102 : Nat := 11574498298792304864
def w103 : Nat := 18388477864455503616
def w104 : Nat := 13889326427356056780
def w105 : Nat := 13816973011718941354
def w106 : Nat := 18389098001898405888
def w107 : Nat := 211934100111552
def w108 : Nat := 3689292524041469952
def w109 : Nat := 13563781601833008
def w110 : Nat := 3526372316402430192
def w111 : Nat := 3746770585305219072
def w112 : Nat := 18432332555744182272
def w113 : Nat := 18432332551465992192
def w114 : Nat := 67555025218437360
def w115 : Nat := 5714786453756510208
def w116 : Nat := 18229723554925833452
def w117 : Nat := 9982943852193557162
def w118 : Nat := 9259542123981220522
def w119 : Nat := 17294086451893370880
def w120 : Nat := 1080880407521591040
def w121 : Nat := 18442240478376099840
def w122 : Nat := 14757170958595522764
def w123 : Nat := 6148820867675914240
def w124 : Nat := 11592512696228045024
def w125 : Nat := 14771750698387243008
def w126 : Nat := 13892690932936998912
def w127 : Nat := 14411517948592128
def w128 : Nat := 17510262536618963712
def w129 : Nat := 18422818335611355050
def w130 : Nat := 18389041707765399552
def w131 : Nat := 280375465148160
def w132 : Nat := 18446727516610621680
def w133 : Nat := 868294008157031628
def w134 : Nat := 18229726865806642380
def w135 : Nat := 17578661995559780352
def w136 : Nat := 17348077699536568512
def w137 : Nat := 67818907993374720
def w138 : Nat := 18446687778714209484
def w139 : Nat := 17651002172490708212
def w140 : Nat := 17940362863843014904
def w141 : Nat := 6124988953138320640
def w142 : Nat := 5692636792008761088
def w143 : Nat := 3472331606839001088
def w144 : Nat := 18229670571670293708
def w145 : Nat := 13527687379282471594
def w146 : Nat := 9838113388854160042
def w147 : Nat := 14106333704182886640
def w148 : Nat := 13889366164393426944
def w149 : Nat := 3689292519746568192
def w150 : Nat := 14699973484109365248
def w151 : Nat := 3674993375305596672
def w152 : Nat := 17361376567555522560
def w153 : Nat := 17365863666171248640
def w154 : Nat := 17216961135462248174
def w155 : Nat := 18378344610675883788
def w156 : Nat := 18446727512315658240
def w157 : Nat := 17361641477904543792
def w158 : Nat := 18374686483963235532
def w159 : Nat := 13889382721492353024
def w160 : Nat := 3472556783384395776
def w161 : Nat := 3530593615615033344
def w162 : Nat := 922126097452944588
def w163 : Nat := 13902824189954408688
def w164 : Nat := 13889366167627297008
def w165 : Nat := 217020518463700992
def w166 : Nat := 14916149568230969088
def w167 : Nat := 18374966855136706560
def w168 : Nat := 868082073854803968
def w169 : Nat := 13892690936171643084
def w170 : Nat := 18432388630850633676
def w171 : Nat := 18389322083230547712
def w172 : Nat := 18446463479201071308
def w173 : Nat := 18446742978492890880
def w174 : Nat := 9857404096456984780
def w175 : Nat := 17307386354743701744
def w176 : Nat := 5769128784910356496
def w177 : Nat := 3472540226285531376
def w178 : Nat := 18446744070223048752
def w179 : Nat := 1084254860260199628
def w180 : Nat := 18229445395124846592
def w181 : Nat := 71209853406465228
def w182 : Nat := 17365032422509169868
def w183 : Nat := 17578658684998975488
def w184 : Nat := 3472540230327791856
def w185 : Nat := 18446674532832952512
def w186 : Nat := 3530594504656551936
def w187 : Nat := 18216212549346315468
def w188 : Nat := 3472275316744974576
def w189 : Nat := 4340410373316342000
def w190 : Nat := 4554053136729247488
def w191 : Nat := 14973571336431996672
def w192 : Nat := 3473172733234249728
def w193 : Nat := 4554053136477585408
def w194 : Nat := 13835269164735971328
def w195 : Nat := 4539697694678990592
def w196 : Nat := 13889101254044418048
def w197 : Nat := 14699973488387620608
def w198 : Nat := 18378908608601456640
def w199 : Nat := 225176545447116
def w200 : Nat := 18446687779573189836
def w201 : Nat := 14757382009852526592
def w202 : Nat := 14974187286889168896
def w203 : Nat := 18446744072648442048
def w204 : Nat := 4340410369274019840
def w205 : Nat := 5497853135693827148
def w206 : Nat := 18424507211240767392
def w207 : Nat := 18446656872988516512
def w208 : Nat := 12315914424608811754
def w209 : Nat := 18446744072850558156
def w210 : Nat := 4340410369476135948
def w211 : Nat := 8102240644569780304
def w212 : Nat := 5787355116446208208
def w213 : Nat := 14974412466870537420
def w214 : Nat := 13907046375792574464
def w215 : Nat := 3526372319623704816
def w216 : Nat := 6148914689804861440
def w217 : Nat := 13902824186717405184
def w218 : Nat := 17577817558600397568
def w219 : Nat := 3526372315581382656
def w220 : Nat := 18226345803113352192
def w221 : Nat := 13892690932950368460
def w222 : Nat := 3458817291183992832
def w223 : Nat := 3472275313511104512
def w224 : Nat := 14973571339666640844
def w225 : Nat := 14974412466062085324
def w226 : Nat := 1085102592318504960
def w227 : Nat := 12320347724212513530
def w228 : Nat := 16927600444109941482
def w229 : Nat := 18226345803934399728
def w230 : Nat := 17307597460963651632
def w231 : Nat := 17293822573129236480
def w232 : Nat := 1080863910820577280
def w233 : Nat := 18442505391958978800
def w234 : Nat := 2459565876494606882
def w235 : Nat := 18377781652132396810
def w236 : Nat := 18014673391583296000
def w237 : Nat := 18432107379212156928
def w238 : Nat := 57420895262343168
def w239 : Nat := 18432387754677305088
def w240 : Nat := 14757394382794312704
def w241 : Nat := 17721934948970067440
def w242 : Nat := 18446650250148948650
def w243 : Nat := 12297922840961417130
def w244 : Nat := 18424490993444233376
def w245 : Nat := 18419982978595482860
def w246 : Nat := 18388462196414742528
def w247 : Nat := 11597033956756725920
def w248 : Nat := 3472553475400584396
def w249 : Nat := 13889313182485327920
def w250 : Nat := 14757382014147490032
def w251 : Nat := 5497769246712594432
def w252 : Nat := 8319274408712622160
def w253 : Nat := 5787368362327465180
def w254 : Nat := 12321848579054021290
def w255 : Nat := 18446744073692774400
def w256 : Nat := 12297677054838579232
def w257 : Nat := 6148838527419289616
def w258 : Nat := 18446518897164091392
def w259 : Nat := 14916149565613683456
def w260 : Nat := 18445896337356278988
def w261 : Nat := 14770959040566316236
def w262 : Nat := 13816968596576774826
def w263 : Nat := 9259550954265553578
def w264 : Nat := 3233860812
def w265 : Nat := 13816968596492561066
def w266 : Nat := 9259550954433981098
def w267 : Nat := 12587185659676913390
def w268 : Nat := 11719116828065276450
def w269 : Nat := 5826774856718146780
def w270 : Nat := 4611474907899887616
def w271 : Nat := 4557642818603974656
def w272 : Nat := 3233857728
def w273 : Nat := 4557361352217133056
def w274 : Nat := 18428941610344513536
def w275 : Nat := 54255126394699776
def w276 : Nat := 4557361347922231296
def w277 : Nat := 18392488947298074624
def w278 : Nat := 17802463348260864
def w279 : Nat := 14106333700140564480
def w280 : Nat := 18428941606066323456
def w281 : Nat := 18392488943019884544
def w282 : Nat := 14987926779035910144
def w283 : Nat := 14974468756711931904
def w284 : Nat := 14915921970129272832
def w285 : Nat := 14974187286030188544
def w286 : Nat := 18433180292094099456
def w287 : Nat := 58493808144285696
def w288 : Nat := 18229723551759347760
def w289 : Nat := 6129416755183882256
def w290 : Nat := 18388250261270298624
def w291 : Nat := 18433180287815909376
def w292 : Nat := 13902824186733134064
def w293 : Nat := 13889366164393488624
def w294 : Nat := 14974187286282829824
def w295 : Nat := 18388250265564279024
def w296 : Nat := 13563781614465264
def w297 : Nat := 18158790777910643712
def w298 : Nat := 17348077699523936256
def w299 : Nat := 3526372315597111536
def w300 : Nat := 4557361348174872576
def w301 : Nat := 18428941610360303856
def w302 : Nat := 54255126410490096
def w303 : Nat := 17307386354727911424
def w304 : Nat := 17348077699539726576
def w305 : Nat := 14973571340471959500
def w306 : Nat := 868068831611584512
def w307 : Nat := 17578393771416158208
def w308 : Nat := 18378077429362904268
def w309 : Nat := 3390945413090508
def w310 : Nat := 17348077695497404416
def w311 : Nat := 17307386350701379584
def w312 : Nat := 14754004313554550784
def w313 : Nat := 14703140132572941516
def w314 : Nat := 1098666373917179904
def w315 : Nat := 13563785640997104
def w316 : Nat := 1139357718713204736
def w317 : Nat := 54255130437021936
def w318 : Nat := 13889313185112837324
def w319 : Nat := 14974412462828224512
def w320 : Nat := 3674993371027341312
def w321 : Nat := 14973571336180334592
def w322 : Nat := 14974412462575583232
def w323 : Nat := 17361588497613373632
def w324 : Nat := 17506321826814554866
def w325 : Nat := 14770906264011328764
def w326 : Nat := 12731870419501494448
def w327 : Nat := 11719107999768421026
def w328 : Nat := 18088983919323577096
def w329 : Nat := 289360691352306692
def w330 : Nat := 578721382704613384
def w331 : Nat := 1148699311504162800
def w332 : Nat := 17908837185407744136
def w333 : Nat := 9869789184413698296
def w334 : Nat := 1148435428713435120
def w335 : Nat := 17316604797659443280
def w336 : Nat := 11577242446809702570
def w337 : Nat := 47851476196393130
def w338 : Nat := 16204198715729174752
def w339 : Nat := 15914838024376868060
def w340 : Nat := 9838394347862163336
def w341 : Nat := 9838113972397015176
def w342 : Nat := 3746713415867891712
def w343 : Nat := 14771525306237779968
def w344 : Nat := 71776995251257548
def w345 : Nat := 18374967735588290508
def w346 : Nat := 14757451334060670924
def w347 : Nat := 14699974363705298124
def w348 : Nat := 579847299791587340
def w349 : Nat := 9857478863247690956
def w350 : Nat := 14178669461036646592
def w351 : Nat := 72056494543077120
def w352 : Nat := 13889102078678139072
def w353 : Nat := 13892690884632035520
def w354 : Nat := 18422537230001766400
def w355 : Nat := 23925373025976320
def w356 : Nat := 6124895494649937920
def w357 : Nat := 12321567108377804800
def w358 : Nat := 18374873400926579200
def w359 : Nat := 71776849222369450
def w360 : Nat := 17723336826295808240
def w361 : Nat := 18398892232440938240
def w362 : Nat := 12250071364765024000
def w363 : Nat := 18422724877122972330
def w364 : Nat := 6148914326164296960
def w365 : Nat := 12321754755499010730
def w366 : Nat := 17365863605790044400
def w367 : Nat := 17294087486712115440
def w368 : Nat := 3472331610274974924
def w369 : Nat := 72041032644034560
def w370 : Nat := 12731870420309958880
def w371 : Nat := 12317029286449963232
def w372 : Nat := 12677598731700265184
def w373 : Nat := 18446518892869189632
def w374 : Nat := 12442509725252190208
def w375 : Nat := 18374686483962446016
def w376 : Nat := 13599952493221554344
def w377 : Nat := 12297829383550986986
def w378 : Nat := 13744632838897707690
def w379 : Nat := 6148914690141721620
def w380 : Nat := 4340410369947740200
def w381 : Nat := 14106333702330155650
def w382 : Nat := 12297829383618359022
def w383 : Nat := 8970181431382531164
def w384 : Nat := 13599952493288926380
def w385 : Nat := 6148914690074349584
def w386 : Nat := 18446727516610601120
def w387 : Nat := 13455272148758097646
def w388 : Nat := 9982943849902907938
def w389 : Nat := 18388477864468873164
def w390 : Nat := 18446515585744358604
def w391 : Nat := 225176545394688
def w392 : Nat := 3689560744749232368
def w393 : Nat := 9404222469455257760
def w394 : Nat := 4702111234727628880
def w395 : Nat := 9476562642276491424
def w396 : Nat := 4846791580370096208
def w397 : Nat := 18374686483962449100
def w398 : Nat := 4340400438450638028
def w399 : Nat := 18388253576968273920
def w400 : Nat := 13744632840043032302
def w401 : Nat := 9404222467333038626
def w402 : Nat := 18374898414828699840
def w403 : Nat := 4042322160
def w404 : Nat := 12948693356315148288
def w405 : Nat := 12948869965370400928
def w406 : Nat := 8319081242558484560
def w407 : Nat := 6655295903258959068
def w408 : Nat := 4629771061636907072
def w409 : Nat := 13744632839234567870
def w410 : Nat := 1446803456761533460
def w411 : Nat := 18446744070425164860
def w412 : Nat := 1010580540
def w413 : Nat := 18446744072277895850
def w414 : Nat := 4340410370082484272
def w415 : Nat := 12297900027173071594
def w416 : Nat := 12297688093072960042
def w417 : Nat := 13455272147882261178
def w418 : Nat := 808464432
def w419 : Nat := 18388197282831925248
def w420 : Nat := 3530540632898469888
def w421 : Nat := 58265320195817472
def w422 : Nat := 13563781598674944
def w423 : Nat := 13455342791234857642
def w424 : Nat := 9982802564949387946
def w425 : Nat := 9259400836568621216
def w426 : Nat := 4629700418284310608
def w427 : Nat := 13310591801970305706
def w428 : Nat := 264913582878960
def w429 : Nat := 12731882561104554666
def w430 : Nat := 10344636989737773738
def w431 : Nat := 18446744072648445132
def w432 : Nat := 17581771471150055424
def w433 : Nat := 3688501078388637696
def w434 : Nat := 11574286364692193312
def w435 : Nat := 5787143182346096656
def w436 : Nat := 13835269161514696704
def w437 : Nat := 4539697697900265216
def w438 : Nat := 13889101250810609664
def w439 : Nat := 4539697693622009856
def w440 : Nat := 13835269165792952064
def w441 : Nat := 13889101255105511424
def w442 : Nat := 17578661998793638080
def w443 : Nat := 14916149564758032384
def w444 : Nat := 3458817294656929536
def w445 : Nat := 3472275316997554176
def w446 : Nat := 4557430888546185264
def w447 : Nat := 52983525027888
def w448 : Nat := 3458817294405267456
def w449 : Nat := 14916149565009694464
def w450 : Nat := 3472275316744912896
def w451 : Nat := 13835269165541289984
def w452 : Nat := 4539697693873671936
def w453 : Nat := 13889101254852870144
def w454 : Nat := 13902824190759727344
def w455 : Nat := 13889366168435749104
def w456 : Nat := 864704326017272832
def w457 : Nat := 17510262533397689088
def w458 : Nat := 14974415777431342284
def w459 : Nat := 264917625139440

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w0,w324]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w154,w2],[w74,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 13744632839234567870
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,128]
def s1_QM : List Nat := [1,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,1,3]]
def s1_d_1 : List (List Nat) := [[w64,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w0,w70],[w64,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3458254332640505854
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[2]],[1,2,3,4,5,6,7,8,9,10,11,13],[0,12,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,8192]
def s2_QM : List Nat := [1,4096,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 15 12 4 16 18764998447377 281474976710655 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4,7]]
def s2_d_3 : List (List Nat) := [[w5,w0,w61,w37],[w227,w0,w2,w3],[w5,w325,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 3 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w5,w0,w61,w2,w3],[w5,w0,w2,w3,w37],[w114,w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 6 [1311522]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 3 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 3) (nx := s2_x_4) (decHints s2_P 11 [1481204860584192]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 7668058320836127338
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64]
def s3_QM : List Nat := [1,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,1,2,5]]
def s3_d_1 : List (List Nat) := [[w5,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w5,w13,w0],[w5,w13],[w44,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 5 [274960]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 1880844493789993498
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16]
def s4_QM : List Nat := [1,4,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w5,w326],[w228,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w5,w154,w2],[w64,w5,w2],[w5,w13,w2],[w9,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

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
def s5_d_1 : List (List Nat) := [[w327,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w10,w5,w0],[w74,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 862452488622050296
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false),(14757395258967641292,3,[0,2,3],false),(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(3,0,1)]),(3,[(2,0,1)]),(2,[(0,1,2)]),(3,[(2,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,64,128,256,512,2048]
def s8_QM : List Nat := [1,2,4,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,1,0,8,9,10,11,3,4,5,6,7,12,13,14]]
def s8_d_1 : List (List Nat) := [[w139,w155],[w128,w140],[w2,w328]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 3 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w64,w2,w155],[w31,w2,w128],[w329,w2,w155],[w330,w2,w128]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 3) (nx := s8_x_1) (decHints s8_P 6 [5526339]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w5,w0,w2,w155],[w5,w0,w2,w128],[w44,w5,w2,w155],[w44,w5,w2,w128]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [25923]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 4 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w5,w2,w29,w3],[w44,w5,w0,w2,w3],[w44,w5,w2,w3],[w5,w43,w0,w2,w3],[w92,w5,w0,w2,w3],[w5,w0,w2,w3,w37],[w38,w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 4) (nx := s8_x_3) (decHints s8_P 23 [1837917538354336034,195176017]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 7 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 7) (nx := s8_x_4) (decHints s8_P 22 [1532088424570319584,4063762651926]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 648518312132607992
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,5,6,9,15,18,23,27],[1,2,25,26,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32,64,512,32768,262144,8388608,134217728]
def s9_QM : List Nat := [2,4,33554432,67108864,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 8 5 32 35468117025 1099511627775 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_6 : List (List Nat) := [[w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [131040]) s9_cfg (LevelN_nil true s9_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 10085965265112697848
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,3,[2,1,0],true),(1085102592571150095,3,[0,3,1],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(1,[]),(2,[]),(0,[(3,0,1)]),(0,[(0,1,2)]),(3,[]),(0,[(3,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,64,128,256,512,2048,32768]
def s10_QM : List Nat := [1,2,4,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,6,3,8,9,2,0,4,5,7,10,11,12]]
def s10_d_2 : List (List Nat) := [[w31,w2,w128],[w31,w229,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w5,w0,w2,w128],[w5,w0,w229,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 2 [67]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w5,w0,w2,w29,w3],[w44,w5,w0,w2,w3],[w5,w43,w0,w2,w3],[w57,w5,w0,w2,w3],[w38,w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 13 [440153758967046]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 5 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 5) (nx := s10_x_4) (decHints s10_P 17 [802380993127273184,110881]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 4389950722111454444
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(0,[]),(1,[(0,0,2)]),(2,[]),(1,[(2,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s11_QM : List Nat := [1,2,16,256,512,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s11_d_2 : List (List Nat) := [[w0,w230,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [4]) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w5,w0,w230,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 1) (nx := s11_x_2) (decHints s11_P 1 [3]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w5,w43,w0,w2,w3],[w5,w0,w2,w3,w170],[w92,w5,w0,w2,w3],[w57,w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 12 [2624495559938]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 4 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 4) (nx := s11_x_4) (decHints s11_P 20 [2166231558243877376,65116275]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 3386195639074172670
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s12_QM : List Nat := [1,256,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,0,3,1]]
def s12_d_3 : List (List Nat) := [[w0,w154,w2,w3],[w5,w0,w61,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [12816]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 4539134736135503614
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s13_QM : List Nat := [1,256,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 15 12 4 16 18764998447377 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1943895850660535034
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s14_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12460524401540771052
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,256,512,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 862720769459290104
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (6148820867675914240,4,[2,1,3],false) := mkSlice (w := 16) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (6148914691236517205,5,[2,1,3,4],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s16_B s7_B s7_L (by decide +kernel)
def s16_Z : List SliceD := [(1229782938247303441,4,[2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(14757395258967641292,5,[0,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(6148820867675914240,4,[2,1,3],false),(6148914691236517205,5,[2,1,3,4],false),(12297641735351828480,4,[1,2,3],false),(4919131752989213764,3,[2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(1085086035472220160,3,[0,3,1],false),(2459565876494606882,4,[2,3,4],false),(14757170082422194176,3,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(1,[]),(2,[(1,0,1)]),(3,[]),(4,[]),(5,[]),(2,[]),(6,[]),(2,[(0,2,3)]),(7,[]),(8,[]),(9,[]),(10,[(0,1,2)]),(10,[]),(11,[]),(1,[(2,1,2)]),(1,[(1,1,2)]),(1,[(3,2,3)]),(1,[(1,2,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,6,8,9,10,12,14,15,19,20,22,23,24,25,27],[1,2,16,18,26,28,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,64,256,512,1024,4096,16384,32768,524288,1048576,4194304,8388608,16777216,33554432,134217728]
def s16_QM : List Nat := [2,4,65536,262144,67108864,268435456,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 20 20 127 16 7 128 (ofL [72624976668147841,35461414388744]) (ofL [1152921504606846975,4503599627370495]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,7,5,11,6,4,2,8,1,12,9,19,14,18,22,10],[21,23,24,20,48,54,28,15,3,25,27,29,30,32,35,36],[37,38,40,41,42,43,45,46,49,31,33,34,39,44,47,16],[50,51,17,53,55,56,57,26,52,58,13,59,60,61]]
def s16_d_3 : List (List Nat) := [[w38,w0,w140,w6],[w0,w139,w6,w37],[w38,w70,w29,w6],[w74,w29,w6,w37],[w331,w5,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 5 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w0,w61,w140,w3,w1],[w38,w0,w140,w3,w1],[w0,w2,w140,w6,w3],[w0,w2,w332,w3,w1],[w31,w0,w2,w6,w37],[w31,w0,w2,w3,w121],[w333,w0,w2,w3,w1],[w31,w0,w2,w3,w198],[w38,w31,w0,w2,w6],[w0,w139,w3,w37,w1],[w114,w0,w139,w3,w1],[w0,w2,w139,w6,w3],[w64,w0,w2,w6,w37],[w64,w0,w2,w3,w121],[w64,w0,w2,w3,w198],[w38,w64,w0,w2,w6],[w38,w70,w29,w3,w1],[w2,w70,w29,w6,w3],[w0,w2,w70,w6,w37],[w0,w2,w70,w3,w121],[w38,w0,w2,w70,w6],[w74,w29,w3,w37,w1],[w74,w2,w29,w6,w3],[w74,w0,w2,w6,w37],[w74,w0,w2,w3,w121],[w74,w38,w0,w2,w6],[w5,w2,w29,w6,w37],[w5,w2,w29,w3,w121],[w38,w5,w2,w29,w6],[w44,w5,w2,w6,w37],[w44,w5,w2,w3,w121],[w44,w38,w5,w2,w6],[w334,w5,w0,w3,w1],[w5,w0,w61,w6,w37],[w38,w5,w0,w6,w37],[w5,w0,w231,w6,w37],[w232,w5,w0,w6,w37],[w38,w5,w0,w6,w233],[w47,w38,w5,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 5) (nx := s16_x_3) (decHints s16_P 20 [6593369947487374080,13149168538869447515,7]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 39 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w2,w140,w3,w1],[w31,w0,w61,w2,w3,w1],[w31,w0,w2,w3,w37,w1],[w114,w31,w0,w2,w3,w1],[w38,w31,w0,w2,w3,w1],[w31,w0,w2,w6,w3],[w0,w2,w139,w3,w1],[w64,w0,w61,w2,w3,w1],[w64,w0,w2,w3,w37,w1],[w114,w64,w0,w2,w3,w1],[w38,w64,w0,w2,w3,w1],[w64,w0,w2,w6,w3],[w2,w70,w29,w3,w1],[w0,w2,w70,w3,w37,w1],[w38,w0,w2,w70,w3,w1],[w0,w2,w70,w6,w3],[w74,w2,w29,w3,w1],[w74,w0,w2,w3,w37,w1],[w74,w38,w0,w2,w3,w1],[w74,w0,w2,w6,w3],[w5,w2,w29,w3,w37,w1],[w38,w5,w2,w29,w3,w1],[w5,w2,w29,w6,w3],[w44,w5,w2,w3,w37,w1],[w44,w38,w5,w2,w3,w1],[w44,w5,w2,w6,w3],[w5,w0,w61,w3,w37,w1],[w5,w0,w61,w2,w6,w3],[w38,w5,w0,w3,w37,w1],[w5,w0,w2,w6,w3,w37],[w5,w0,w2,w6,w37],[w5,w0,w2,w3,w121,w37],[w5,w0,w2,w3,w121],[w5,w0,w2,w3,w198],[w114,w38,w5,w0,w3,w1],[w114,w5,w0,w2,w6,w3],[w38,w5,w0,w2,w6,w3],[w38,w5,w0,w2,w6],[w5,w0,w231,w2,w6,w3],[w5,w0,w2,w6,w3,w233],[w47,w5,w0,w2,w6,w3],[w232,w5,w0,w2,w6,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 39) (nx := s16_x_4) (decHints s16_P 279 [2367486431581965744,10035904786690968388,12826617682505437185,9953557396061532431,1319563127662760,5412214411482907828,14033234856063499975,4323767959950805807,2576842563518983202,14545234510628462082,18256603655880229781,5404794689984143992,14468267125102920160,14455466779167433434,13027985582918347722,12293644478814209481,15602841399463234507,2850177790238298071,8906634462583663498,3147345286254062636,15191169097007864235,15953507109639185875,7353159567725529639,17130969073236851899,11706557190409783847,46605885624]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 42 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w31,w0,w2,w3,w1],[w64,w0,w2,w3,w1],[w0,w2,w70,w3,w1],[w74,w0,w2,w3,w1],[w5,w2,w29,w3,w1],[w44,w5,w2,w3,w1],[w5,w0,w61,w2,w3,w1],[w5,w0,w2,w3,w37,w1],[w114,w5,w0,w2,w3,w1],[w38,w5,w0,w2,w3,w1],[w5,w0,w2,w6,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 42) (nx := s16_x_5) (decHints s16_P 361 [1225508574842864964,8893267151705615888,6689345473069626082,13813350409579913614,8584683836144730315,136520977680089520,14070443360435417115,2466976324215311679,5476515982841406583,16293229770917558496,12699607467247278849,8948935150065949441,13386905781229271235,9079557281872862396,15652597864611766299,3841488795440094148,3531667842807448389,10651924354400725806,12428901792949779259,836310101546700816,7857386469136806667,6148329068341681419,807041547958944835,5634221631060993587,12686926389633192875,15116247170702061753,13464271515131889344,3370706736963042258,9738795768325415879,15747551374692092362,6763347952096182526,27493510557]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 11 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 11) (nx := s16_x_6) (decHints s16_P 39 [6247683816565266612,138212670387410004,16576831018596458753,1991106]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 3457128415553531898
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,13],[0,2,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,8192]
def s17_QM : List Nat := [1,4,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 6 6 31 11 5 32 1162219258676257 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,8,6,11,7,9,15,2,3,4,5,13,14,16,10],[12,19]]
def s17_d_2 : List (List Nat) := [[w234,w2,w235]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w5,w0,w2,w235],[w5,w0,w335,w3],[w5,w0,w61,w37],[w227,w0,w2,w3],[w336,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 1) (nx := s17_x_2) (decHints s17_P 1 [3]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 5 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w10,w5,w0,w2,w3],[w5,w0,w2,w70,w3],[w337,w5,w0,w2,w3],[w20,w5,w0,w2,w3],[w5,w0,w61,w2,w3],[w5,w0,w2,w3,w37],[w114,w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 5) (nx := s17_x_3) (decHints s17_P 24 [49568543998515216,392302625]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 7 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 7) (nx := s17_x_4) (decHints s17_P 22 [4261163594654159328,483490769544418016]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 3182967604875373612
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32]
def s18_QM : List Nat := [1,2,16,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 3 5 32 1057 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3]]
def s18_d_1 : List (List Nat) := [[w0,w338],[w339,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 2 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w0,w154,w2],[w234,w0,w2],[w10,w0,w2],[w20,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 2) (nx := s18_x_1) (decHints s18_P 2 [16]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 4 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 4) (nx := s18_x_2) (decHints s18_P 4 [12816]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 1941081057943100144
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s19_B s4_B s4_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(0,[]),(1,[(1,0,1)]),(2,[]),(1,[(2,0,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,64,128,512,2048,4096]
def s19_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s19_d_2 : List (List Nat) := [[w154,w2,w236]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [4]) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 1 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w5,w0,w2,w236]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 1) (nx := s19_x_2) (decHints s19_P 1 [3]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w10,w5,w0,w2,w3],[w5,w0,w2,w70,w3],[w74,w5,w0,w2,w3],[w20,w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 12 [35597245875458]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 4 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 4) (nx := s19_x_4) (decHints s19_P 20 [3315741795555475968,504507906]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 13758143844278255342
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,15],[0,4,8,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,32768]
def s20_QM : List Nat := [1,16,256,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 12 4 16 18764998447377 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [2272]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 12608582498477846266
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[1,3,4,5,6,7,9,10,11,13,15],[0,2,8,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,32768]
def s21_QM : List Nat := [1,4,256,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2016]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 10374200039378030584
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[3,4,5,6,7,8,9,10,11,15],[0,1,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,32768]
def s22_QM : List Nat := [1,2,4,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [736]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 10086092327425212296
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (6148820867675914240,4,[2,1,3],false) := mkSlice (w := 16) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s23_B s6_B s6_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,6,[2,1,3,4],false),(12297829382473034410,5,[1,3,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(11574427654092267680,4,[1,3,4],false),(12297641735351828480,4,[1,2,3],false),(6148820867675914240,4,[2,1,3],false),(13889313184910721216,4,[0,3,4],false),(1229782938247303441,4,[3,2,4],false),(1085102592571150095,4,[0,3,1,4],false),(17361641481138401520,5,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(1085086035472220160,3,[0,3,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,7,9,10,12,13,20,21,22,24,25,27,31],[1,2,4,5,6,16,17,18,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,128,512,1024,4096,8192,1048576,2097152,4194304,16777216,33554432,134217728,2147483648]
def s23_QM : List Nat := [2,4,16,32,64,65536,131072,262144,67108864,268435456,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 12 12 4095 13 12 4096 (ofL [281543712968705,281543712968705,16781313]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,9,10,1,3,8,7,4,6,5,11,12,13,14]]
def s23_d_6 : List (List Nat) := [[w64,w0,w2,w3,w1],[w5,w0,w61,w2,w3,w1],[w114,w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 66 [2186548582660587520,2744688062630562472,4900587518127453730,6416278590696395120,639772306]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 3 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 3) (nx := s23_x_6) (decHints s23_P 21 [1663818479981146848,138754205594083]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 3093457196460944110
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s24_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 10014469530089851642
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s25_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 629377532675489672
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,27,31),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (18446462603027742720,4,[3,2,1,0],true) := mkSlice (w := 16) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (67555025218437360,3,[0,4,1],false) := mkSlice (w := 4) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s26_B s6_B s6_L (by decide +kernel)
def s26_Z : List SliceD := [(361700864190383365,4,[3,1,4],false),(5787213827046133840,4,[3,1,4],false),(12297829382473034410,6,[1,2,3,4],false),(13889313184910721216,3,[0,3,4],false),(14757395258967641292,4,[0,3,2,4],false),(17361641481138401520,6,[0,1,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(1085086035472220160,3,[3,1,0],true),(18446462603027742720,4,[3,2,1,0],true),(67555025218437360,3,[0,4,1],false),(4222189076152335,3,[0,4,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1),(3,3,2)]),(1,[(3,0,1),(3,3,2)]),(2,[(2,0,2),(3,4,3)]),(0,[(0,1,2),(1,3,0)]),(2,[(2,0,2)]),(0,[]),(1,[]),(0,[(1,0,1)]),(3,[]),(4,[]),(0,[(3,0,1)]),(1,[(3,0,1)]),(2,[]),(0,[(0,1,2)]),(1,[(0,1,2)]),(2,[(0,0,3)]),(2,[(1,0,3)]),(0,[(3,1,2)]),(5,[]),(6,[]),(5,[(2,1,2),(1,4,3)]),(7,[]),(2,[(2,0,2),(1,4,3)]),(8,[]),(5,[(2,1,2),(3,4,3)]),(6,[(2,1,2),(3,4,3)]),(9,[]),(6,[(0,1,3),(1,4,2)]),(10,[]),(2,[(2,2,3),(3,4,0)]),(2,[(3,2,3),(3,4,0)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(5,[(1,1,2)]),(6,[(1,1,2)]),(5,[(2,1,2)]),(6,[(2,1,2)]),(6,[(0,1,3)]),(5,[(0,1,3)]),(2,[(2,0,3)]),(5,[(2,1,3)]),(2,[(3,0,3)]),(6,[(3,1,3)]),(2,[(0,2,3)]),(2,[(3,2,3)]),(2,[(1,2,3)]),(5,[(1,2,3)]),(2,[(2,2,3)]),(5,[(3,2,3)]),(6,[(3,2,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,8,9,10,12,14,15,16,17,20,23,27],[1,2,4,5,6,18,22,24,25,26,28,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,256,512,1024,4096,16384,32768,65536,131072,1048576,8388608,134217728]
def s26_QM : List Nat := [2,4,16,32,64,262144,4194304,16777216,33554432,67108864,268435456,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 50 50 4095 13 12 4096 (ofL [281543712968705,281543712968705,16781313]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[9,23,5,19,12,28,18,8,26,2,21,6,0,4,10,13],[15,50,53,60,61,24,1,51,52,54,55,56,57,58,59,65],[20,25,35,44,7,11,14,62,63,67,36,37,38,48,49,17],[66,64,29,68,32,34,71,72,75,39,40,41,42,79,80,45],[46,3,16,22,27,30,31,33,69,70,73,74,76,77,78,43],[81,82,83,84,85,47,86]]
def s26_d_3 : List (List Nat) := [[w31,w2,w6,w171]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w31,w2,w3,w237,w1],[w31,w0,w2,w3,w172],[w31,w0,w2,w3,w130],[w238,w31,w2,w3,w1],[w92,w31,w2,w3,w172],[w92,w31,w2,w3,w130],[w31,w2,w3,w130,w1],[w31,w2,w3,w130],[w31,w2,w3,w239,w1],[w31,w2,w3,w171,w1],[w36,w31,w2,w6,w3],[w131,w36,w31,w2,w3],[w24,w31,w2,w3,w1],[w31,w240,w2,w3,w1],[w340,w0,w2,w3,w1],[w31,w122,w2,w3,w1],[w5,w0,w2,w6,w171],[w36,w5,w122,w2,w3],[w341,w122,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 20 [1998220665594428187,13373076322203188014,27542]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 19 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w31,w43,w0,w2,w3,w1],[w31,w2,w3,w170,w1],[w92,w31,w0,w2,w3,w1],[w92,w31,w2,w3,w1],[w31,w26,w0,w2,w3,w1],[w31,w26,w2,w3,w1],[w199,w31,w0,w2,w3,w1],[w36,w31,w2,w3,w1],[w31,w0,w2,w6,w3,w1],[w31,w0,w2,w3,w1,w173],[w131,w31,w0,w2,w3,w1],[w19,w31,w0,w2,w3,w1],[w342,w5,w0,w2,w3,w1],[w5,w26,w2,w3,w170,w1],[w5,w0,w2,w3,w237,w1],[w238,w5,w0,w2,w3,w1],[w92,w5,w0,w2,w3,w172],[w5,w0,w2,w3,w172],[w92,w5,w0,w2,w3,w130],[w5,w0,w2,w3,w130,w1],[w5,w0,w2,w3,w130],[w92,w5,w26,w2,w3,w1],[w92,w36,w5,w2,w3,w1],[w5,w0,w343,w2,w3,w1],[w5,w0,w2,w3,w239,w1],[w5,w0,w2,w6,w3,w200],[w344,w5,w0,w2,w3,w1],[w5,w0,w2,w3,w345,w1],[w5,w0,w2,w3,w171,w1],[w36,w5,w0,w2,w6,w3],[w131,w36,w5,w0,w2,w3],[w24,w5,w0,w2,w3,w1],[w5,w240,w0,w2,w3,w1],[w5,w346,w2,w3,w1],[w5,w122,w0,w2,w3,w1],[w5,w122,w2,w3,w1],[w5,w347,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 19) (nx := s26_x_4) (decHints s26_P 218 [34270250472092203,15837788456660154268,13236083405533260859,14103799466259697598,14043547728177990442,13530145633969091275,6557307030043893941,14702485555945723725,13845983567550657163,5419555143947067572,16976983431150188215,1570086509746309980,14609590796497804449,13972731048412759600,4258182820066151094,7138546685620438584,11235508404503798588,32933001177123126,14434427670500610421,1249164060970703070,408079]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 37 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w31,w0,w2,w3,w1],[w5,w43,w0,w2,w3,w1],[w5,w0,w2,w3,w170,w1],[w92,w5,w0,w2,w3,w1],[w57,w5,w0,w2,w3,w1],[w5,w26,w0,w2,w3,w1],[w5,w0,w2,w3,w1,w200],[w199,w5,w0,w2,w3,w1],[w36,w5,w0,w2,w3,w1],[w5,w0,w2,w6,w3,w1],[w5,w0,w2,w3,w1,w173],[w131,w5,w0,w2,w3,w1],[w19,w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 37) (nx := s26_x_5) (decHints s26_P 485 [14629576199890674756,2431957060543347675,13309195456700615470,5959816676994458665,9641099937645483571,14991551450202834256,1112389383950041721,7134681272149738764,2310466467280019555,234123849119388228,1139684286217442496,8975605761862120126,14397951778270238664,6931042164130457551,5768846144738373734,13093129768060399111,2117589924300832702,2093329765797679974,2093361343486803420,1152992157926324736,15422073554586804704,12764399816238171421,365388687064064309,11601307665257386176,216210183829983741,17703738310606915174,14771814478383267840,17442284192964481024,6364751929009974320,7161659233611567600,14200228703501636965,5835049119537316083,7139068873801795103,4693051579976474979,9363272930023317828,12760126222116141343,16236937845439570424,15254237316110360913,10131785319062529634,1525943113257663758,21]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 13 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 13) (nx := s26_x_6) (decHints s26_P 26 [13597319327563794100,3328936108443482045,3599494847802934]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 790393795055717112
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,16,32,64,128,512,2048]
def s27_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w5,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [1504]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 3093691375257845738
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s28_B s7_B s7_L (by decide +kernel)
def s28_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(361700864190383365,4,[1,3,4],false),(6148914691236517205,5,[1,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(4919131752989213764,4,[2,3,4],false),(17361376567555522560,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[]),(5,[]),(3,[(2,0,1)]),(6,[(1,0,1)]),(7,[]),(1,[(2,2,3),(1,4,0)]),(6,[]),(1,[(0,2,3)]),(1,[(3,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,5,6,8,10,12,14,15,17,18,22,23,27,29],[0,2,4,16,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,32,64,256,1024,4096,16384,32768,131072,262144,4194304,8388608,134217728,536870912]
def s28_QM : List Nat := [1,4,16,65536,67108864,268435456,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 16 16 255 14 8 256 (ofL [72340172838076673,17661175009296]) (ofL [1152921504606846975,4503599627370495]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,4,1,6,5,11,3,16,12,9,0,21,13,17,15,18],[19,22,10,38,14,20,23,25,7,24,27,28,29,35,36,39],[44,8,26,30,31,32,33,34,37,40,41,42,43,45,46,47]]
def s28_d_4 : List (List Nat) := [[w123,w0,w2,w6,w129],[w174,w5,w241,w3,w1],[w348,w174,w5,w3,w1],[w349,w5,w2,w3,w1],[w123,w5,w350,w3,w1],[w123,w5,w122,w2,w3],[w351,w5,w0,w2,w3],[w5,w352,w122,w3,w1],[w19,w5,w353,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [10]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 9 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w141,w0,w2,w3,w129,w1],[w123,w0,w2,w3,w129,w1],[w5,w0,w2,w6,w129,w1],[w19,w5,w0,w2,w129,w1],[w5,w0,w2,w3,w354,w1],[w355,w5,w0,w2,w3,w1],[w141,w174,w5,w2,w3,w1],[w174,w5,w2,w3,w1],[w141,w5,w0,w241,w3,w1],[w356,w5,w0,w2,w3,w1],[w5,w357,w0,w2,w3,w1],[w141,w5,w0,w2,w6,w1],[w19,w141,w5,w0,w2,w1],[w5,w0,w2,w6,w3,w242],[w5,w0,w2,w358,w3,w1],[w359,w5,w0,w2,w3,w1],[w123,w5,w0,w360,w3,w1],[w5,w0,w2,w3,w361,w1],[w362,w5,w0,w2,w3,w1],[w123,w5,w0,w2,w6,w3],[w131,w123,w5,w0,w2,w3],[w5,w0,w2,w3,w363,w1],[w19,w5,w0,w2,w6,w3],[w5,w0,w2,w6,w3,w173],[w364,w5,w0,w2,w3,w1],[w5,w243,w0,w2,w3,w1],[w243,w0,w2,w3,w1],[w5,w122,w2,w3,w1],[w131,w19,w5,w0,w2,w3],[w5,w365,w0,w2,w3,w1],[w19,w5,w0,w366,w3,w1],[w19,w5,w0,w367,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 9) (nx := s28_x_4) (decHints s28_P 56 [13672280522214504194,1388818725153715908,12873927325047069363,12732203974360806214,338131774363]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 32 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w5,w0,w2,w3,w129,w1],[w141,w5,w0,w2,w3,w1],[w5,w0,w2,w3,w1,w242],[w123,w5,w0,w2,w3,w1],[w5,w0,w2,w6,w3,w1],[w5,w0,w2,w3,w1,w173],[w131,w5,w0,w2,w3,w1],[w19,w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 32) (nx := s28_x_5) (decHints s28_P 240 [7084776096506409233,12685151088112055350,16950341094277992816,8177411895564919876,1157725063515071761,127284097655647824,14074352536431362188,2071862316444828746,14035012925207417521,9422040270602624019,12685131844635755144,11235372868600906168,21466053810907577,1224994474644472240,307374098646966784,1025575740386607155,1950255249465805056,14440179403266850,6631745828036130955,0]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 8 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 8) (nx := s28_x_6) (decHints s28_P 28 [1491020329740669410,13453435385681797723,767664]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 273874637007159176
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[3,7,9,11,12,18,24,25],[1,2,4,5,6,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,128,512,2048,4096,262144,16777216,33554432]
def s29_QM : List Nat := [2,4,16,32,64,67108864,134217728,268435456,536870912]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [143328]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 3457356014460534522
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s30_B s17_B s17_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false)]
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
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[1,3,4,10,12,15,20,23,24,27,29],[0,2,8,28,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16,1024,4096,32768,1048576,8388608,16777216,134217728,536870912]
def s30_QM : List Nat := [1,4,256,268435456,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 5 5 31 11 5 32 1162219258676257 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,3,4,1,2]]
def s30_d_7 : List (List Nat) := [[w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 16 [2166761651996736992,4067810]) s30_cfg (LevelN_nil true s30_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T : Nat := 9261840136936139400
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,27,31),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[3,9,13,31],[1,2,8,25,27,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [8,512,8192,2147483648]
def s31_QM : List Nat := [2,4,256,33554432,134217728,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 127 4 7 128 2113665 268435455 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_4 : List (List Nat) := [[w5,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 9164891474388380908
def s32_R : List Nat := [0,1,2,3,4,5]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,8,24),(5,4,36)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (17294086455919964160,6,[4,0,1,5],false) := mkSlice (w := 12) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (17361376567555522560,6,[3,0,1,5],false) := mkSlice (w := 20) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (365072220245,4,[1,2,5],false) := mkSlice (w := 0) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (47851476185251840,4,[2,4,1],false) := mkSlice (w := 33) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (23925738092625920,4,[2,4,1],false) := mkSlice (w := 32) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (186916976765440,4,[1,2,5],false) := mkSlice (w := 9) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (730144440490,4,[1,2,5],false) := mkSlice (w := 1) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (12297829379609722880,6,[3,4,2,1],false) := mkSlice (w := 33) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (5764695485306654720,4,[4,1,5],false) := mkSlice (w := 12) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (1030792151280,4,[0,1,5],false) := mkSlice (w := 4) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (17361641481138401520,7,[3,4,0,1,5],false) := mkSlice (w := 4) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (5787125522518507520,4,[3,1,5],false) := mkSlice (w := 20) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (93458488382720,4,[1,2,5],false) := mkSlice (w := 8) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (6148914689804861440,6,[3,4,2,1],false) := mkSlice (w := 32) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_14 : SliceProp true s32_R s32_T (1095216660735,6,[0,1,2,5],false) := mkSlice (w := 0) s32_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_15 : SliceProp true s32_R s32_T (12297829382473034410,8,[3,4,2,1,5],false) := mkSlice (w := 1) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_16 : SliceProp true s32_R s32_T (18374966855136706560,6,[4,0,1,2],false) := mkSlice (w := 40) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_17 : SliceProp true s32_R s32_T (23925738098196565,6,[2,4,1,5],false) := mkSlice (w := 0) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_18 : SliceProp true s32_R s32_T (12249977903424471040,4,[4,1,2],false) := mkSlice (w := 41) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_19 : SliceProp true s32_R s32_T (6148914691236517205,8,[3,4,2,1,5],false) := mkSlice (w := 0) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_20 : SliceProp true s32_R s32_T (23925373025976320,4,[2,1,5],false) := mkSlice (w := 16) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_21 : SliceProp true s32_R s32_T (263882790727680,4,[0,1,5],false) := mkSlice (w := 12) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_22 : SliceProp true s32_R s32_T (6124988951712235520,4,[4,1,2],false) := mkSlice (w := 40) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_23 : SliceProp true s32_R s32_T (67553994426286080,4,[0,1,5],false) := mkSlice (w := 20) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_24 : SliceProp true s32_R s32_T (18446744069414584320,8,[3,4,0,2,1],false) := mkSlice (w := 32) s32_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_25 : SliceProp true s32_R s32_T (18446462603027742720,8,[3,2,0,1,5],false) := mkSlice (w := 16) s32_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_26 : SliceProp true s32_R s32_T (71777214294589695,7,[0,2,4,1,5],false) := mkSlice (w := 0) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_27 : SliceProp true s32_R s32_T (18374966859414961920,8,[4,0,1,2,5],false) := mkSlice (w := 8) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_28 : SliceProp true s32_R s32_T (14757395258967641292,5,[5,2,0,4,3],true) := mkSlice (w := 2) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_29 : SliceProp true s32_R s32_T (280375465148160,6,[0,1,2,5],false) := mkSlice (w := 8) s32_B s11_B s11_L (by decide +kernel)
def s32_Z : List SliceD := [(17294086455919964160,6,[4,0,1,5],false),(17361376567555522560,6,[3,0,1,5],false),(365072220245,4,[1,2,5],false),(47851476185251840,4,[2,4,1],false),(23925738092625920,4,[2,4,1],false),(186916976765440,4,[1,2,5],false),(730144440490,4,[1,2,5],false),(12297829379609722880,6,[3,4,2,1],false),(5764695485306654720,4,[4,1,5],false),(1030792151280,4,[0,1,5],false),(17361641481138401520,7,[3,4,0,1,5],false),(5787125522518507520,4,[3,1,5],false),(93458488382720,4,[1,2,5],false),(6148914689804861440,6,[3,4,2,1],false),(1095216660735,6,[0,1,2,5],false),(12297829382473034410,8,[3,4,2,1,5],false),(18374966855136706560,6,[4,0,1,2],false),(23925738098196565,6,[2,4,1,5],false),(12249977903424471040,4,[4,1,2],false),(6148914691236517205,8,[3,4,2,1,5],false),(23925373025976320,4,[2,1,5],false),(263882790727680,4,[0,1,5],false),(6124988951712235520,4,[4,1,2],false),(67553994426286080,4,[0,1,5],false),(18446744069414584320,8,[3,4,0,2,1],false),(18446462603027742720,8,[3,2,0,1,5],false),(71777214294589695,7,[0,2,4,1,5],false),(18374966859414961920,8,[4,0,1,2,5],false),(14757395258967641292,5,[5,2,0,4,3],true),(280375465148160,6,[0,1,2,5],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_29
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,2,3),(1,2,3)]),(1,[(3,2,3),(1,4,0)]),(2,[(0,1,2)]),(3,[(0,1,2)]),(1,[(3,2,3),(1,4,1)]),(4,[(3,0,1),(3,3,2)]),(5,[]),(6,[]),(7,[]),(8,[]),(4,[(0,1,2)]),(2,[]),(9,[]),(4,[(0,1,2),(1,3,0)]),(4,[(3,1,2)]),(1,[(0,2,3)]),(7,[(3,2,3)]),(7,[(1,2,3)]),(1,[]),(10,[]),(10,[(0,3,4),(1,3,4)]),(0,[(1,2,3)]),(1,[(2,2,3)]),(11,[]),(0,[(2,2,3)]),(3,[]),(4,[]),(1,[(3,2,3)]),(12,[(0,1,2)]),(1,[(2,2,3),(1,4,1)]),(13,[(3,1,3)]),(7,[(0,2,3)]),(14,[]),(15,[]),(7,[(0,1,3)]),(16,[(0,2,3),(1,2,3)]),(16,[]),(17,[]),(6,[(0,1,2)]),(10,[(3,3,4),(1,5,2)]),(6,[(2,0,2)]),(0,[(2,2,3),(1,4,0)]),(16,[(2,0,3),(3,4,2)]),(18,[]),(3,[(3,1,2)]),(15,[(0,2,3)]),(13,[]),(10,[(2,3,4)]),(19,[]),(13,[(3,2,3),(2,2,3)]),(13,[(0,2,3)]),(10,[(3,3,4)]),(15,[(2,2,3),(3,5,4)]),(20,[]),(12,[]),(13,[(1,2,3)]),(13,[(2,2,3)]),(10,[(0,3,4)]),(15,[(3,2,3),(2,2,3)]),(13,[(0,1,3),(3,4,2)]),(21,[]),(13,[(0,1,3)]),(1,[(1,2,3)]),(13,[(0,1,3),(1,4,2)]),(13,[(2,1,3)]),(13,[(3,2,3)]),(15,[(0,3,4),(1,2,3)]),(15,[(3,2,3),(0,3,4)]),(22,[]),(10,[(2,3,4),(1,5,2)]),(0,[(2,2,3),(1,4,1)]),(0,[(0,2,3)]),(23,[]),(13,[(2,2,3),(3,4,1)]),(13,[(2,1,2),(1,4,3)]),(13,[(2,1,2),(3,4,3)]),(4,[(3,0,1)]),(7,[(2,2,3)]),(24,[(0,3,4)]),(24,[(1,3,4),(0,3,4)]),(25,[]),(26,[]),(24,[]),(14,[(2,1,3),(3,4,2)]),(27,[]),(24,[(2,3,4),(0,3,4)]),(25,[(3,3,4)]),(15,[(0,2,3),(0,3,4)]),(23,[(1,0,1)]),(24,[(3,3,4),(2,3,4)]),(28,[]),(16,[(1,2,3)]),(0,[(3,2,3),(1,4,0)]),(24,[(1,3,4),(2,3,4)]),(24,[(0,1,4),(0,0,1)]),(24,[(1,3,4)]),(24,[(2,1,3),(0,0,1)]),(25,[(3,3,4),(1,5,2)]),(14,[(0,1,3)]),(6,[(0,0,2)]),(24,[(0,0,1),(3,1,4)]),(25,[(0,3,4)]),(24,[(2,3,4),(3,1,4)]),(16,[(3,2,3)]),(24,[(2,1,3),(1,5,4)]),(24,[(0,0,1),(2,3,4)]),(24,[(2,3,4)]),(0,[(3,2,3),(1,4,1)]),(15,[(3,2,3)]),(15,[(1,0,2),(0,3,4)]),(15,[(2,0,2),(0,3,4)]),(15,[(1,1,2),(0,3,4)]),(15,[(2,1,2),(0,3,4)]),(15,[(3,1,2),(0,3,4)]),(15,[(0,3,4),(0,0,1)]),(15,[(3,0,1),(0,3,4)]),(14,[(3,1,3)]),(14,[(1,1,3)]),(14,[(2,1,3)]),(24,[(2,3,4),(3,5,1)]),(29,[]),(24,[(0,0,1),(0,3,4)]),(24,[(3,1,4),(0,3,4)]),(9,[(1,0,1)]),(25,[(2,3,4),(1,5,2)]),(25,[(2,3,4),(1,5,0)]),(15,[(2,2,3)]),(19,[(2,2,3),(0,2,3)]),(0,[(3,2,3)]),(13,[(1,1,3)]),(15,[(1,2,3)]),(13,[(0,1,2)]),(13,[(2,1,2)]),(7,[(2,1,3)]),(7,[(3,1,3)]),(7,[(1,1,3)]),(15,[(2,2,3),(0,2,3)]),(24,[(0,1,3),(0,5,4)]),(24,[(0,3,4),(3,5,1)]),(24,[(3,3,4),(0,3,4)]),(24,[(3,3,4)]),(16,[(0,2,3)]),(15,[(1,2,3),(0,2,3)]),(15,[(0,0,1),(0,2,3)]),(15,[(3,0,1),(0,2,3)]),(24,[(0,3,4),(1,1,4)]),(24,[(2,1,4)]),(17,[(0,0,2)]),(24,[(1,3,4),(3,3,4)]),(15,[(1,2,3),(0,5,4)]),(24,[(2,3,4),(0,5,1)]),(24,[(2,3,4),(3,5,0)]),(15,[(0,0,1),(2,2,3)]),(15,[(3,0,1),(2,2,3)]),(7,[(2,2,3),(1,4,1)]),(24,[(0,1,4)]),(24,[(3,1,4),(3,5,3)]),(24,[(3,1,3),(2,5,4)]),(24,[(0,1,3)]),(24,[(2,1,3)]),(17,[(2,0,2)]),(24,[(2,3,4),(1,5,1)]),(24,[(1,1,4),(2,3,4)]),(24,[(0,1,4),(3,5,3)]),(25,[(3,3,4),(3,5,2)]),(25,[(0,3,4),(3,3,4)]),(24,[(3,1,4)]),(24,[(0,1,4),(1,5,3)]),(24,[(1,1,4)]),(15,[(0,3,4),(0,5,2)]),(24,[(0,0,1),(3,3,4)]),(16,[(2,2,3)]),(15,[(0,3,4),(1,5,2)]),(15,[(0,3,4),(2,5,2)]),(15,[(0,3,4),(3,5,2)]),(24,[(0,0,1)]),(24,[(2,1,3),(0,5,4)]),(24,[(2,1,3),(3,5,4)]),(0,[(0,2,3),(1,2,3)]),(24,[(3,1,3)]),(29,[(0,1,3)]),(25,[(0,3,4),(1,5,0)]),(25,[(0,3,4),(1,0,3)]),(25,[(3,0,3),(0,5,4)]),(25,[(3,0,3),(0,3,4)]),(25,[(3,0,4),(0,3,4)]),(15,[(0,3,4)]),(24,[(0,0,1),(1,3,4)]),(29,[(3,1,3)]),(25,[(3,3,4),(1,5,0)]),(25,[(1,0,3),(3,5,4)]),(25,[(3,3,4),(1,0,3)]),(25,[(3,0,3),(3,3,4)]),(24,[(2,1,3),(2,5,4)]),(24,[(3,3,4),(3,5,1)]),(25,[(1,0,3),(3,0,3)]),(25,[(3,0,4),(1,0,3)]),(25,[(1,0,3),(0,5,4)]),(25,[(3,0,3),(1,5,2)]),(25,[(3,0,3),(3,5,1)]),(25,[(3,0,3),(3,5,4)]),(25,[(2,3,4)]),(25,[(2,3,4),(3,5,2)]),(19,[(0,2,3)]),(19,[(2,2,3)]),(19,[(3,0,1)]),(15,[(0,0,1)]),(15,[(2,2,3),(0,3,4)]),(24,[(2,1,4),(3,5,3)]),(15,[(3,0,1)]),(25,[(1,0,3)]),(25,[(3,0,3)]),(25,[(3,0,4)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,5,6,10,11,13,14,15,18,19,21,22,23,24,25,26,28,29,31,34,35,36,42,43,44,45,52,53,56,57,59,60,61,62],[1,4,9,12,16,17,20,33,38,39,40,41,46,47,48,49,50,51,54,55,63])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,32,64,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,2147483648,17179869184,34359738368,68719476736,4398046511104,8796093022208,17592186044416,35184372088832,4503599627370496,9007199254740992,72057594037927936,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904]
def s32_QM : List Nat := [2,16,512,4096,65536,131072,1048576,8589934592,274877906944,549755813888,1099511627776,2199023255552,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,18014398509481984,36028797018963968,9223372036854775808]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 214 214 2097151 34 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257,35184388866056,281475110928448,2251800887427584,8589938688]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[19,0,20,13,33,27,38,82,47,37,8,91,81,83,85,12],[9,10,49,34,79,58,24,16,107,26,28,51,52,57,96,141],[69,102,99,87,54,32,117,22,48,44,18,78,5,121,23,56],[73,17,66,25,72,129,156,46,147,86,127,61,90,95,63,7],[50,1,80,100,160,2,3,30,98,43,176,97,204,106,21,205],[214,178,216,221,31,159,219,220,40,92,167,217,104,215,222,226],[227,235,109,122,218,232,234,238,242,271,101,244,251,94,105,142],[11,223,231,233,245,248,258,140,225,228,230,236,237,240,241,265],[272,273,62,65,371,120,128,224,229,45,328,352,374,388,420,166],[181,15,239,243,246,247,249,254,257,260,262,264,276,278,279,281],[284,287,291,292,295,310,318,347,348,349,351,360,381,389,426,429],[473,490,131,144,153,169,250,253,255,256,259,261,275,60,280,288],[289,290,293,294,302,315,316,323,325,330,332,341,344,345,346,350],[357,361,372,373,379,387,390,391,418,419,430,431,432,436,439,461],[466,491,532,206,266,267,270,274,282,285,300,303,313,317,319,326],[334,358,362,365,367,380,382,383,413,414,423,425,428,434,435,438],[440,462,467,472,482,484,492,493,494,119,568]]
def s32_d_3 : List (List Nat) := [[w101,w0,w244,w4],[w65,w15,w7,w6],[w14,w65,w7,w6],[w65,w0,w7,w41],[w65,w0,w7,w245],[w9,w58,w7,w41],[w9,w102,w41,w4],[w27,w201,w0,w6],[w102,w0,w7,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 9 = s32_d_3.length := rfl
def s32_d_4_0 : List (List Nat) := [[w17,w45,w7,w3,w1],[w45,w21,w7,w3,w1],[w78,w101,w0,w6,w4],[w101,w8,w0,w2,w6],[w28,w10,w0,w246,w4],[w10,w8,w0,w79,w6],[w34,w10,w8,w3,w1],[w45,w8,w7,w6,w1],[w19,w45,w8,w7,w1],[w22,w10,w15,w7,w6],[w65,w15,w7,w3,w1],[w45,w0,w7,w6,w30],[w34,w27,w3,w1,w4],[w34,w10,w103,w1,w4],[w34,w10,w33,w3,w4],[w34,w10,w21,w3,w1],[w12,w27,w21,w3,w1],[w10,w0,w7,w46,w30],[w22,w14,w10,w7,w6],[w14,w65,w7,w3,w1],[w22,w65,w0,w7,w6],[w65,w0,w7,w6],[w22,w10,w0,w7,w41],[w65,w0,w2,w41,w4],[w65,w0,w2,w245,w4],[w17,w115,w116,w3,w4],[w247,w0,w80,w1,w4],[w58,w13,w2,w41,w4],[w5,w13,w59,w41,w4],[w247,w0,w21,w6,w1],[w22,w9,w58,w7,w6],[w22,w9,w81,w7,w6],[w22,w9,w5,w7,w41],[w9,w58,w2,w41,w4],[w22,w9,w102,w6,w4],[w28,w78,w8,w0,w6],[w28,w78,w0,w244,w4],[w22,w23,w5,w7,w6],[w248,w5,w8,w2,w6],[w368,w5,w2,w50,w6],[w5,w249,w202,w16,w3],[w5,w0,w175,w6,w156],[w369,w5,w8,w2,w25],[w32,w5,w201,w2,w25],[w115,w18,w116,w3,w4],[w142,w8,w2,w116,w1],[w115,w8,w2,w116,w3],[w27,w201,w0,w3,w1],[w27,w250,w0,w6,w4],[w27,w8,w0,w6,w132],[w11,w27,w0,w6,w156],[w66,w5,w0,w157,w6],[w5,w67,w2,w50,w158],[w143,w5,w2,w50,w158],[w34,w370,w3,w1,w4],[w22,w5,w18,w7,w6],[w5,w104,w7,w2,w158],[w58,w0,w7,w2,w41],[w22,w102,w0,w7,w6],[w5,w0,w59,w7,w41],[w371,w0,w48,w6,w4],[w75,w0,w48,w6,w156],[w372,w0,w48,w6,w4],[w176,w0,w48,w6,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 9) (nx := s32_x_3) (decHints s32_P 33 [11597384083841414431,17955764784984094495,3387533956301860784,13977800786476773881,17424682179513024735,12752821073565769601,815]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w102,w0,w2,w41,w4],[w5,w8,w2,w41,w373]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 9) (nx := s32_x_3) (decHints s32_P 2 [3341343]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4 : List (List Nat) := (s32_d_4_0 ++ s32_d_4_1)
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append s32_l_4_0 s32_l_4_1)
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_4 : 66 = s32_d_4.length := by decide +kernel
def s32_d_5_0 : List (List Nat) := [[w17,w10,w0,w21,w3,w1],[w45,w15,w2,w3,w1,w4],[w17,w10,w7,w16,w3,w1],[w12,w17,w10,w7,w3,w1],[w10,w13,w8,w16,w3,w1],[w45,w13,w7,w3,w1,w4],[w39,w0,w21,w2,w3,w1],[w10,w21,w7,w16,w3,w1],[w12,w10,w21,w7,w3,w1],[w9,w45,w7,w3,w1,w4],[w12,w54,w10,w3,w1,w4],[w12,w9,w45,w3,w1,w4],[w62,w78,w0,w3,w1,w4],[w62,w10,w8,w0,w3,w1],[w76,w39,w0,w3,w1,w4],[w62,w101,w0,w3,w1,w4],[w28,w101,w0,w2,w6,w4],[w78,w101,w0,w3,w1,w4],[w101,w8,w0,w2,w3,w1],[w101,w0,w2,w6,w4],[w62,w28,w10,w0,w6,w4],[w28,w10,w8,w0,w2,w6],[w10,w8,w0,w79,w3,w1],[w10,w26,w8,w0,w7,w6],[w39,w26,w0,w2,w6,w4],[w10,w0,w7,w79,w6,w4],[w10,w0,w79,w6,w4],[w39,w0,w63,w2,w3,w1],[w10,w15,w8,w16,w3,w1],[w10,w55,w8,w0,w7,w6],[w39,w8,w0,w2,w6,w1],[w19,w39,w8,w0,w2,w1],[w71,w10,w2,w16,w3,w1],[w45,w8,w7,w2,w3,w1],[w12,w10,w8,w52,w3,w1],[w10,w8,w0,w33,w7,w3],[w12,w14,w10,w8,w3,w1],[w12,w10,w8,w16,w3,w1],[w71,w10,w7,w16,w3,w1],[w10,w8,w7,w16,w6,w1],[w19,w10,w8,w7,w16,w1],[w45,w8,w0,w7,w3,w1],[w12,w45,w8,w7,w3,w1],[w45,w8,w7,w3,w1],[w12,w10,w8,w7,w6,w1],[w19,w12,w10,w8,w7,w1],[w10,w8,w7,w144,w3,w1],[w133,w10,w8,w7,w3,w1],[w49,w10,w8,w0,w7,w6],[w39,w0,w33,w2,w3,w4],[w177,w39,w0,w3,w1,w4],[w39,w53,w0,w2,w6,w4],[w115,w39,w0,w2,w3,w4],[w251,w39,w0,w2,w6,w4],[w34,w10,w2,w3,w1,w4],[w14,w45,w2,w3,w1,w4],[w45,w15,w7,w3,w1,w4],[w34,w10,w0,w3,w1,w4],[w34,w10,w7,w3,w1,w4],[w10,w15,w0,w7,w6,w30],[w22,w10,w15,w7,w3,w1],[w10,w0,w7,w16,w6,w30],[w12,w14,w45,w3,w1,w4],[w374,w45,w0,w7,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 66) (nx := s32_x_4) (decHints s32_P 73 [11821705970442171679,17705655239982823965,13021383179491548930,3401223746390807540,12752682443764642288,1373935702720360947,6987013901026458655,15131024889314736159,5720683185081283025,1074001198915372]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w14,w45,w7,w3,w1,w4],[w45,w0,w7,w6,w1,w4],[w19,w45,w0,w7,w1,w4],[w45,w0,w7,w3,w30,w1],[w12,w34,w10,w3,w1,w4],[w14,w34,w10,w3,w1,w4],[w12,w14,w27,w3,w1,w4],[w12,w14,w10,w103,w1,w4],[w12,w14,w10,w56,w1,w4],[w12,w14,w10,w3,w82,w4],[w12,w14,w10,w33,w3,w4],[w12,w14,w10,w21,w3,w1],[w12,w14,w10,w6,w1,w4],[w19,w12,w14,w10,w1,w4],[w12,w10,w0,w7,w6,w30],[w27,w0,w7,w3,w82,w4],[w27,w0,w33,w7,w3,w4],[w27,w0,w21,w7,w3,w1],[w10,w0,w7,w103,w82,w4],[w10,w0,w56,w21,w7,w1],[w10,w0,w33,w21,w7,w3],[w10,w0,w7,w46,w1,w4],[w14,w10,w0,w7,w6,w30],[w22,w14,w10,w7,w3,w1],[w10,w104,w0,w7,w6,w4],[w22,w10,w0,w7,w6],[w22,w65,w0,w7,w3,w1],[w65,w0,w7,w3,w1],[w22,w65,w0,w2,w6,w4],[w65,w0,w2,w6,w4],[w22,w10,w0,w2,w41,w4],[w28,w252,w0,w2,w6,w4],[w28,w20,w8,w0,w2,w6],[w71,w20,w2,w16,w3,w1],[w93,w0,w33,w2,w3,w4],[w93,w53,w0,w2,w6,w4],[w34,w20,w2,w3,w1,w4],[w22,w253,w0,w2,w6,w4],[w22,w20,w0,w2,w41,w4],[w5,w13,w60,w25,w1,w4],[w22,w9,w5,w13,w6,w4],[w17,w5,w159,w0,w2,w6],[w5,w159,w0,w2,w6,w203],[w94,w5,w0,w2,w375,w4],[w17,w27,w15,w0,w3,w1],[w54,w17,w5,w0,w3,w1],[w204,w54,w5,w0,w3,w1],[w32,w5,w15,w2,w25,w1],[w40,w105,w0,w3,w1,w4],[w17,w27,w0,w7,w3,w1],[w17,w27,w116,w3,w1,w4],[w17,w205,w27,w3,w1,w4],[w17,w27,w0,w206,w1,w4],[w17,w142,w27,w0,w1,w4],[w17,w27,w0,w3,w207,w4],[w17,w115,w27,w0,w3,w4],[w17,w27,w8,w0,w3,w1],[w17,w27,w0,w6,w1,w4],[w19,w17,w27,w0,w1,w4],[w17,w376,w0,w3,w1,w4],[w40,w377,w0,w3,w1,w4],[w40,w378,w0,w3,w1,w4],[w40,w379,w0,w3,w1,w4],[w380,w5,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 66) (nx := s32_x_4) (decHints s32_P 97 [18248360278402134575,4558484292421103426,15275998645095191295,16966179167659413947,9511525649867030459,1131236940041659123,10217598489816163067,11742642601305780303,10519300082465038131,2288104656054647599,13905725595909604601,5742365568400419599,1135176195188651185,6899783686122595836,356153535820161782,32626550726570]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_2 : List (List Nat) := [[w5,w381,w0,w3,w1,w4],[w40,w382,w0,w3,w1,w4],[w208,w0,w2,w80,w1,w4],[w75,w0,w2,w80,w1,w4],[w254,w0,w2,w80,w1,w4],[w22,w58,w13,w2,w6,w4],[w22,w81,w13,w2,w6,w4],[w22,w5,w13,w59,w6,w4],[w22,w5,w13,w2,w41,w4],[w22,w5,w15,w2,w6,w4],[w22,w17,w5,w2,w6,w4],[w54,w5,w8,w3,w1,w209],[w383,w18,w0,w3,w1,w4],[w210,w88,w0,w3,w1,w4],[w88,w18,w0,w52,w3,w1],[w384,w18,w0,w3,w1,w4],[w95,w18,w0,w52,w3,w1],[w40,w385,w0,w3,w1,w4],[w5,w0,w83,w2,w46,w4],[w160,w5,w0,w21,w2,w6],[w160,w5,w0,w2,w6,w178],[w72,w0,w21,w2,w6,w1],[w5,w0,w21,w2,w46,w1],[w19,w72,w0,w21,w2,w1],[w5,w0,w2,w46,w1,w178],[w72,w0,w2,w46,w1,w4],[w161,w72,w0,w2,w1,w4],[w117,w0,w2,w46,w1,w4],[w5,w18,w0,w46,w1,w4],[w5,w0,w33,w2,w46,w4],[w161,w5,w0,w33,w2,w4],[w5,w26,w0,w2,w46,w4],[w5,w8,w0,w2,w46,w1],[w89,w5,w0,w2,w46,w1],[w5,w0,w2,w46,w30,w4],[w28,w5,w0,w21,w2,w6],[w35,w0,w21,w2,w6,w1],[w19,w35,w0,w21,w2,w1],[w22,w5,w21,w2,w6,w4],[w32,w5,w21,w2,w25,w1],[w254,w0,w21,w2,w6,w1],[w12,w9,w5,w26,w6,w4],[w54,w68,w2,w3,w1,w4],[w54,w5,w157,w3,w1,w4],[w9,w5,w7,w16,w6,w30],[w54,w68,w0,w3,w1,w4],[w54,w77,w0,w3,w1,w4],[w54,w68,w7,w3,w1,w4],[w12,w49,w9,w5,w6,w4],[w12,w9,w5,w7,w6,w30],[w179,w9,w5,w3,w1,w4],[w5,w0,w7,w60,w1,w255],[w179,w9,w5,w6,w1,w4],[w32,w9,w5,w7,w25,w1],[w9,w5,w0,w7,w6,w96],[w22,w9,w5,w0,w7,w6],[w22,w9,w5,w7,w6],[w22,w9,w58,w7,w3,w1],[w22,w9,w81,w7,w3,w1],[w124,w0,w3,w60,w1,w4],[w24,w9,w124,w3,w1,w4],[w124,w0,w6,w60,w1,w4],[w24,w9,w124,w6,w1,w4],[w256,w0,w2,w6,w96,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_2 : LevelN true s32_T 5 s32_d_5_2 := levelStep_fast (nl := 66) (nx := s32_x_4) (decHints s32_P 25 [15201534747356738127,4094854389847749455,4134178892744245038,2481995571]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_3 : List (List Nat) := [[w257,w0,w2,w6,w96,w4],[w5,w0,w7,w6,w96,w4],[w22,w9,w58,w2,w6,w4],[w22,w9,w81,w2,w6,w4],[w22,w9,w5,w2,w41,w4],[w22,w14,w5,w2,w6,w4],[w22,w9,w5,w7,w6,w4],[w22,w9,w102,w3,w1,w4],[w78,w97,w0,w3,w1,w4],[w28,w78,w0,w2,w6,w4],[w28,w78,w0,w3,w386,w4],[w28,w78,w0,w3,w200,w4],[w28,w78,w8,w0,w3,w1],[w28,w78,w0,w6,w4],[w28,w145,w8,w0,w2,w6],[w211,w97,w0,w3,w1,w4],[w28,w211,w0,w2,w6,w4],[w28,w146,w8,w0,w2,w6],[w28,w5,w0,w2,w246,w4],[w5,w8,w0,w2,w79,w6],[w5,w26,w8,w2,w16,w6],[w89,w5,w0,w2,w79,w6],[w34,w5,w8,w2,w3,w1],[w23,w5,w55,w0,w7,w6],[w22,w23,w5,w2,w6,w4],[w12,w23,w5,w52,w3,w1],[w32,w23,w5,w2,w25,w1],[w248,w5,w8,w2,w3,w1],[w5,w55,w8,w2,w16,w6],[w27,w8,w0,w84,w3,w1],[w27,w18,w8,w0,w3,w1],[w35,w8,w0,w2,w6,w258],[w85,w18,w8,w0,w3,w1],[w73,w5,w8,w0,w2,w6],[w5,w8,w2,w106,w25,w1],[w66,w5,w8,w0,w2,w6],[w69,w5,w8,w2,w6,w4],[w69,w5,w67,w2,w6,w4],[w66,w5,w67,w0,w2,w6],[w5,w8,w2,w50,w134,w6],[w69,w5,w8,w2,w50,w6],[w49,w5,w8,w2,w16,w6],[w5,w8,w259,w2,w16,w1],[w5,w8,w202,w2,w16,w3],[w71,w387,w2,w16,w3,w1],[w71,w388,w2,w16,w3,w1],[w71,w5,w249,w16,w3,w1],[w71,w5,w2,w16,w389,w1],[w71,w5,w259,w2,w16,w1],[w71,w5,w2,w16,w3,w390],[w71,w5,w202,w2,w16,w3],[w71,w5,w2,w16,w6,w1],[w19,w71,w5,w2,w16,w1],[w5,w8,w2,w180,w16,w6],[w181,w5,w8,w2,w3,w1],[w5,w8,w2,w6,w260,w1],[w181,w5,w8,w2,w6,w1],[w5,w8,w2,w182,w3,w1],[w5,w8,w2,w182,w6,w1],[w24,w5,w8,w2,w98,w1],[w5,w8,w261,w2,w6,w1],[w5,w8,w2,w90,w25,w1],[w5,w0,w175,w6,w132,w4],[w199,w32,w5,w8,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_3 : LevelN true s32_T 5 s32_d_5_3 := levelStep_fast (nl := 66) (nx := s32_x_4) (decHints s32_P 48 [18041301292338641503,1006759720938782613,62800932110032690,1007504128273751716,17955688668576407360,4545253662780158385,18194488678585261889,6656111402112991757,317427]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_4 : List (List Nat) := [[w391,w32,w5,w8,w2,w25],[w32,w5,w8,w2,w25,w132],[w35,w0,w2,w46,w1,w4],[w161,w35,w0,w2,w1,w4],[w142,w27,w0,w84,w1,w4],[w115,w27,w0,w84,w3,w4],[w27,w18,w116,w3,w1,w4],[w205,w27,w18,w3,w1,w4],[w27,w18,w0,w206,w1,w4],[w142,w27,w18,w0,w1,w4],[w27,w18,w0,w3,w207,w4],[w115,w27,w18,w0,w3,w4],[w27,w18,w0,w6,w1,w4],[w19,w27,w18,w0,w1,w4],[w11,w142,w2,w116,w1,w4],[w11,w115,w2,w116,w3,w4],[w27,w250,w0,w3,w1,w4],[w11,w27,w0,w6,w132,w4],[w11,w27,w0,w3,w1,w156],[w392,w27,w0,w3,w1,w4],[w73,w35,w0,w2,w6,w4],[w42,w0,w2,w46,w1,w4],[w85,w18,w0,w6,w1,w4],[w19,w85,w18,w0,w1,w4],[w73,w42,w0,w2,w6,w4],[w393,w147,w0,w3,w1,w4],[w394,w147,w0,w3,w1,w4],[w5,w53,w0,w2,w46,w4],[w88,w147,w0,w3,w1,w4],[w95,w147,w0,w3,w1,w4],[w395,w18,w0,w3,w1,w4],[w396,w18,w0,w3,w1,w4],[w73,w262,w0,w2,w6,w4],[w73,w263,w0,w2,w6,w4],[w89,w73,w5,w0,w2,w6],[w89,w11,w5,w51,w2,w6],[w264,w66,w5,w0,w2,w6],[w89,w66,w5,w51,w2,w6],[w66,w265,w0,w2,w6,w4],[w66,w266,w0,w2,w6,w4],[w89,w66,w5,w0,w2,w6],[w5,w51,w0,w157,w6,w4],[w5,w51,w0,w2,w397,w4],[w5,w51,w0,w2,w158,w4],[w5,w51,w2,w158,w4],[w398,w5,w2,w3,w1,w4],[w5,w67,w2,w134,w6,w4],[w89,w5,w67,w2,w50,w6],[w69,w267,w0,w2,w6,w4],[w69,w268,w0,w2,w6,w4],[w69,w5,w0,w157,w6,w4],[w69,w11,w5,w2,w6,w4],[w5,w0,w2,w50,w399,w4],[w89,w143,w5,w2,w50,w6],[w34,w5,w2,w52,w3,w1],[w34,w400,w2,w3,w1,w4],[w34,w401,w2,w3,w1,w4],[w34,w5,w2,w6,w1,w4],[w19,w34,w5,w2,w1,w4],[w5,w15,w2,w16,w6,w30],[w22,w5,w15,w7,w2,w6],[w5,w104,w2,w16,w6,w4],[w34,w68,w2,w3,w1,w4],[w34,w77,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_4 : LevelN true s32_T 5 s32_d_5_4 := levelStep_fast (nl := 66) (nx := s32_x_4) (decHints s32_P 48 [2140330499522854804,17334326330048641014,17325189565658373621,1004424801300738573,4969364375312027538,16211305953542141007,1005992527260417551,9214636114967400354,7202961266990623484,319]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_5 : List (List Nat) := [[w34,w5,w157,w3,w1,w4],[w34,w72,w2,w3,w1,w4],[w34,w117,w2,w3,w1,w4],[w34,w5,w2,w103,w1,w4],[w34,w5,w56,w2,w1,w4],[w34,w5,w2,w3,w82,w4],[w34,w5,w33,w2,w3,w4],[w34,w5,w21,w2,w3,w1],[w12,w72,w21,w2,w3,w1],[w12,w5,w104,w2,w6,w4],[w49,w5,w0,w2,w46,w4],[w5,w0,w7,w2,w46,w30],[w22,w14,w5,w7,w2,w6],[w89,w5,w104,w7,w2,w6],[w22,w58,w0,w7,w2,w6],[w22,w81,w0,w7,w2,w6],[w22,w5,w0,w59,w7,w6],[w22,w5,w0,w7,w2,w41],[w22,w102,w0,w7,w3,w1],[w124,w0,w48,w3,w1,w4],[w124,w0,w48,w6,w1,w4],[w75,w0,w48,w6,w132,w4],[w176,w0,w48,w6,w132,w4],[w22,w58,w0,w2,w41,w4],[w58,w0,w2,w41,w4],[w22,w102,w0,w2,w6,w4],[w22,w81,w0,w2,w41,w4],[w22,w212,w0,w2,w6,w4],[w22,w5,w0,w2,w402,w4],[w107,w5,w0,w2,w41,w4],[w5,w0,w59,w2,w41,w4],[w22,w5,w8,w2,w41,w4],[w22,w11,w5,w2,w41,w4],[w403,w22,w5,w0,w2,w41],[w102,w0,w59,w3,w1,w4],[w212,w0,w59,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_5 : LevelN true s32_T 5 s32_d_5_5 := levelStep_fast (nl := 66) (nx := s32_x_4) (decHints s32_P 58 [18392653591653577775,12617449876934496115,17676596634670075387,1109277026114562819,2275989410493116219,8005426167625924297,11957988994669682161,8019755341839662671,15202527726151902194,1031294573896595023]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5 : List (List Nat) := ((s32_d_5_0 ++ (s32_d_5_1 ++ s32_d_5_2)) ++ (s32_d_5_3 ++ (s32_d_5_4 ++ s32_d_5_5)))
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append (LevelN_append s32_l_5_0 (LevelN_append s32_l_5_1 s32_l_5_2)) (LevelN_append s32_l_5_3 (LevelN_append s32_l_5_4 s32_l_5_5)))
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 356 = s32_d_5.length := by decide +kernel
def s32_d_6_0 : List (List Nat) := [[w14,w10,w13,w0,w3,w1,w4],[w10,w13,w0,w21,w3,w1,w4],[w9,w10,w15,w0,w3,w1,w4],[w9,w17,w10,w0,w3,w1,w4],[w23,w10,w13,w0,w3,w1,w4],[w17,w10,w15,w0,w2,w3,w1],[w12,w10,w15,w2,w3,w1,w4],[w23,w10,w15,w0,w3,w1,w4],[w17,w10,w13,w0,w7,w3,w1],[w14,w17,w10,w0,w3,w1,w4],[w17,w10,w8,w0,w2,w3,w1],[w17,w10,w0,w7,w3,w1],[w10,w13,w8,w0,w7,w3,w1],[w39,w13,w0,w2,w3,w1,w4],[w10,w13,w0,w16,w3,w1,w4],[w10,w13,w7,w16,w3,w1,w4],[w12,w10,w13,w7,w3,w1,w4],[w9,w10,w18,w0,w3,w1,w4],[w14,w10,w0,w21,w2,w3,w1],[w14,w27,w0,w2,w3,w1,w4],[w14,w10,w2,w16,w3,w1,w4],[w14,w10,w18,w0,w3,w1,w4],[w14,w10,w0,w56,w2,w1,w4],[w14,w10,w0,w33,w2,w3,w4],[w14,w10,w8,w0,w2,w3,w1],[w9,w10,w0,w21,w7,w3,w1],[w11,w10,w0,w21,w2,w3,w1],[w10,w15,w0,w21,w3,w1,w4],[w10,w0,w21,w7,w3,w1],[w9,w10,w8,w0,w7,w3,w1],[w9,w39,w0,w2,w3,w1,w4],[w9,w10,w7,w16,w3,w1,w4],[w12,w9,w10,w0,w3,w1,w4],[w12,w9,w10,w7,w3,w1,w4],[w12,w9,w10,w3,w1,w4],[w62,w10,w0,w3,w1,w4],[w76,w10,w8,w0,w3,w1,w4],[w76,w11,w10,w0,w3,w1,w4],[w28,w101,w0,w2,w3,w1,w4],[w101,w0,w2,w3,w1,w4],[w62,w28,w10,w0,w3,w1,w4],[w28,w10,w8,w0,w2,w3,w1],[w28,w10,w0,w2,w6,w4],[w10,w26,w8,w0,w7,w3,w1],[w10,w26,w8,w0,w2,w6,w4],[w39,w26,w0,w2,w3,w1,w4],[w11,w10,w26,w0,w2,w6,w4],[w10,w0,w7,w79,w3,w1,w4],[w10,w0,w79,w3,w1,w4],[w62,w10,w0,w7,w3,w1,w4],[w10,w26,w0,w7,w6,w4],[w11,w10,w0,w63,w2,w3,w1],[w10,w0,w63,w7,w3,w1],[w36,w10,w8,w0,w7,w3,w1],[w36,w39,w0,w2,w3,w1,w4],[w10,w0,w7,w183,w3,w1,w4],[w10,w148,w0,w7,w3,w1,w4],[w10,w15,w8,w0,w7,w3,w1],[w23,w10,w8,w0,w7,w3,w1],[w184,w10,w8,w0,w3,w1,w4],[w10,w55,w8,w0,w7,w3,w1],[w10,w55,w8,w0,w2,w6,w4],[w108,w10,w8,w0,w7,w3,w1],[w11,w39,w8,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 322 [8886150568718837965,1115574357480930220,13094998449774898213,2251250277201879237,14813168768762184439,5832920142336044828,13236958171349102639,13056181205991488199,11869730955997229559,9570812537726693451,3183009137826446367,3672720166139747163,13977006981227155746,3409495671246193138,3521622482252186867,5833240205142675707,2950113616517217550,4590013489769820175,13708766989590787375,13204540888041453499,5738417919905355960,11694523887515906279,8908959193022584051,5441461877033071919,11737701224452915275,4560821871627411019,5410216589923418933,18320592643515677872,6882339368375955394,16070236761925679783,2175888651024740416,18060371288374188123,17825018649251148627,5706997451170329380,17848696828664697841,9476966701425250180,9461925640651477544,2257144744448434994,7345518274376039097,9360981241803]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := [[w39,w8,w0,w2,w3,w1],[w10,w18,w8,w0,w2,w3,w1],[w11,w10,w8,w0,w2,w6,w1],[w19,w11,w10,w8,w0,w2,w1],[w10,w8,w0,w2,w16,w3,w1],[w10,w8,w7,w2,w16,w3,w1],[w10,w8,w2,w16,w3,w1],[w12,w10,w8,w7,w2,w3,w1],[w10,w8,w0,w7,w52,w3,w1],[w14,w10,w8,w0,w7,w3,w1],[w10,w8,w0,w7,w16,w3,w1],[w10,w8,w7,w16,w3,w1],[w12,w10,w8,w0,w7,w3,w1],[w12,w10,w8,w7,w3,w1],[w10,w8,w0,w99,w7,w3,w1],[w49,w10,w8,w0,w7,w3,w1],[w10,w8,w0,w7,w6,w1],[w19,w10,w8,w0,w7,w1],[w14,w39,w0,w2,w3,w1,w4],[w39,w18,w0,w2,w3,w1,w4],[w149,w39,w0,w2,w3,w1,w4],[w39,w53,w0,w2,w3,w1,w4],[w11,w39,w0,w2,w6,w1,w4],[w19,w11,w39,w0,w2,w1,w4],[w27,w39,w0,w2,w3,w1,w4],[w404,w39,w0,w2,w3,w1,w4],[w251,w39,w0,w2,w3,w1,w4],[w39,w0,w2,w6,w1,w4],[w19,w39,w0,w2,w1,w4],[w11,w10,w0,w33,w2,w3,w4],[w11,w405,w0,w2,w3,w1,w4],[w177,w11,w10,w0,w3,w1,w4],[w11,w10,w53,w0,w2,w6,w4],[w10,w15,w2,w16,w3,w1,w4],[w45,w0,w7,w2,w3,w1,w4],[w12,w14,w10,w2,w3,w1,w4],[w12,w45,w0,w2,w3,w1,w4],[w12,w10,w15,w7,w3,w1,w4],[w14,w10,w15,w0,w3,w1,w4],[w17,w10,w15,w0,w7,w3,w1],[w10,w15,w0,w16,w3,w1,w4],[w10,w15,w7,w16,w3,w1,w4],[w10,w15,w0,w7,w6,w1,w4],[w19,w10,w15,w0,w7,w1,w4],[w10,w15,w0,w7,w3,w30,w1],[w12,w10,w0,w16,w3,w1,w4],[w14,w10,w7,w16,w3,w1,w4],[w10,w0,w7,w52,w16,w3,w1],[w10,w0,w7,w16,w6,w1,w4],[w19,w10,w0,w7,w16,w1,w4],[w10,w0,w7,w16,w3,w30,w1],[w12,w45,w0,w7,w3,w1,w4],[w45,w0,w7,w3,w1,w4],[w12,w14,w10,w0,w3,w1,w4],[w12,w14,w10,w7,w3,w1,w4],[w12,w14,w10,w3,w1,w4],[w12,w10,w0,w7,w6,w1,w4],[w19,w12,w10,w0,w7,w1,w4],[w12,w10,w0,w7,w3,w30,w1],[w14,w27,w0,w7,w3,w1,w4],[w14,w10,w0,w7,w103,w1,w4],[w14,w10,w0,w56,w7,w1,w4],[w14,w10,w0,w7,w3,w82,w4],[w14,w10,w0,w33,w7,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 371 [6598882034689203080,3600961244850249791,15294469749216366536,5590641432316801508,5595142982965785375,14182545203166180011,18243849784209165141,3602087221609123091,17730412213265555244,15889418015238553440,9067425959777923391,16705777176821074045,17298185104748684273,1269557007399030757,12969380925601767253,14264585250640318293,3536827527715688677,16077100556887246323,5745375464717940481,4967987455546348019,15685788281440526399,17427429378502031542,15120084799397310378,6670951046310548817,5412618137105456910,2161640183487049839,2292365136347996096,134936525042312187,15276141970260499964,5832913596099537839,17676535985148461810,3529525782357679985,13924937574859452208,14409509232400932653,14203331885615035151,1007591912635383052,14200377287356972132,14798824904978316031,4103746815265734607,16010292582051536892,15777005763979884534,6264758934645182943,10333225747772798223,17829584842217445620,8049048054441163574,17867872441111099640,14612077369469600879,14226755742189813438,12654271593701136062,2159794738865200830,12924629570911965153,17510259994091546364,76522013]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_2 : List (List Nat) := [[w10,w0,w33,w7,w3,w4],[w14,w10,w0,w21,w7,w3,w1],[w14,w10,w0,w7,w6,w1,w4],[w19,w14,w10,w0,w7,w1,w4],[w14,w10,w0,w7,w3,w30,w1],[w10,w0,w7,w144,w3,w1,w4],[w133,w10,w0,w7,w3,w1,w4],[w10,w0,w213,w7,w3,w1,w4],[w10,w104,w0,w7,w3,w1,w4],[w49,w10,w0,w7,w6,w4],[w10,w0,w7,w6,w30],[w22,w10,w0,w7,w3,w1],[w22,w10,w0,w2,w6,w4],[w22,w65,w0,w2,w3,w1,w4],[w65,w0,w2,w3,w1,w4],[w9,w20,w15,w0,w3,w1,w4],[w9,w17,w20,w0,w3,w1,w4],[w23,w20,w13,w0,w3,w1,w4],[w17,w20,w15,w0,w2,w3,w1],[w12,w20,w15,w2,w3,w1,w4],[w23,w20,w15,w0,w3,w1,w4],[w17,w20,w8,w0,w2,w3,w1],[w9,w20,w18,w0,w3,w1,w4],[w14,w20,w0,w21,w2,w3,w1],[w14,w85,w0,w2,w3,w1,w4],[w14,w20,w2,w16,w3,w1,w4],[w14,w20,w18,w0,w3,w1,w4],[w14,w20,w0,w56,w2,w1,w4],[w14,w20,w0,w33,w2,w3,w4],[w14,w20,w8,w0,w2,w3,w1],[w9,w20,w0,w21,w7,w3,w1],[w11,w20,w0,w21,w2,w3,w1],[w9,w20,w8,w0,w7,w3,w1],[w9,w20,w7,w16,w3,w1,w4],[w12,w9,w20,w0,w3,w1,w4],[w12,w9,w20,w7,w3,w1,w4],[w28,w252,w0,w2,w3,w1,w4],[w28,w20,w8,w0,w2,w3,w1],[w28,w20,w0,w2,w6,w4],[w20,w26,w8,w0,w2,w6,w4],[w11,w20,w26,w0,w2,w6,w4],[w11,w20,w0,w63,w2,w3,w1],[w23,w20,w8,w0,w7,w3,w1],[w20,w55,w8,w0,w2,w6,w4],[w11,w93,w8,w0,w2,w3,w1],[w20,w18,w8,w0,w2,w3,w1],[w11,w20,w8,w0,w2,w6,w1],[w19,w11,w20,w8,w0,w2,w1],[w20,w8,w0,w2,w16,w3,w1],[w20,w8,w7,w2,w16,w3,w1],[w20,w8,w2,w16,w3,w1],[w12,w20,w8,w7,w2,w3,w1],[w14,w93,w0,w2,w3,w1,w4],[w93,w18,w0,w2,w3,w1,w4],[w149,w93,w0,w2,w3,w1,w4],[w93,w53,w0,w2,w3,w1,w4],[w11,w93,w0,w2,w6,w1,w4],[w19,w11,w93,w0,w2,w1,w4],[w11,w20,w0,w33,w2,w3,w4],[w11,w406,w0,w2,w3,w1,w4],[w11,w20,w53,w0,w2,w6,w4],[w20,w15,w2,w16,w3,w1,w4],[w12,w14,w20,w2,w3,w1,w4],[w12,w407,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_2 : LevelN true s32_T 6 s32_d_6_2 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 346 [12752803468925352719,3213027941257444191,2160805476367673375,410423483117703074,17011749114392149171,386330690948116587,16573157692065837827,6575500685574995072,10359420374956419889,1225278206864765177,6895287072338192912,13095116417472400895,6177625577054649179,8005419158252246459,16514909969974688504,2157599246528811011,10518472571668209411,4432405218945977395,2160794558349244547,3512582532052014034,16479570296586837491,5404335269255966993,13021700264065021114,8884277372534546228,3593674319776395487,13200296298250706416,10517225557732344052,2239166395550071071,13020805782768947705,2237580359612922756,8884400739645437875,5425601813320614687,1007721874721922826,13056462584623660155,11594153516522207157,18045829278992044288,3529339583668633613,16942079621003675578,16072588391174991558,13819260023364187953,899465945850560182,3593768872523710237,17339350372343045032,7893491807405712157]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_3 : List (List Nat) := [[w24,w269,w0,w2,w3,w1,w4],[w24,w20,w0,w2,w25,w1,w4],[w24,w269,w0,w2,w6,w1,w4],[w22,w20,w0,w2,w6,w4],[w22,w253,w0,w2,w3,w1,w4],[w17,w5,w0,w21,w2,w3,w1],[w9,w17,w5,w0,w7,w3,w1],[w12,w9,w5,w13,w3,w1,w4],[w9,w5,w13,w0,w83,w6,w4],[w9,w17,w5,w0,w21,w3,w1],[w9,w94,w5,w13,w0,w6,w4],[w9,w17,w5,w15,w0,w3,w1],[w12,w9,w5,w15,w3,w1,w4],[w9,w5,w15,w0,w6,w1,w4],[w19,w9,w5,w15,w0,w1,w4],[w9,w17,w105,w0,w3,w1,w4],[w9,w17,w118,w0,w3,w1,w4],[w9,w17,w5,w8,w0,w3,w1],[w9,w17,w5,w0,w6,w1,w4],[w19,w9,w17,w5,w0,w1,w4],[w9,w5,w13,w26,w0,w6,w4],[w5,w13,w0,w3,w60,w1,w4],[w24,w9,w5,w13,w3,w1,w4],[w5,w13,w0,w6,w60,w1,w4],[w109,w5,w13,w0,w6,w1,w4],[w9,w5,w13,w6,w25,w1,w4],[w24,w9,w5,w13,w6,w1,w4],[w9,w5,w13,w0,w6,w30,w4],[w22,w9,w5,w13,w3,w1,w4],[w110,w5,w15,w0,w3,w1,w4],[w110,w17,w5,w0,w3,w1,w4],[w270,w5,w15,w0,w2,w3,w1],[w17,w5,w214,w0,w2,w3,w1],[w76,w5,w15,w0,w3,w1,w4],[w76,w17,w5,w0,w3,w1,w4],[w271,w5,w15,w0,w2,w3,w1],[w17,w5,w159,w0,w2,w3,w1],[w5,w13,w159,w0,w2,w6,w4],[w94,w5,w15,w0,w2,w6,w4],[w94,w17,w5,w0,w2,w6,w4],[w94,w5,w0,w2,w6,w4,w203],[w272,w94,w5,w0,w2,w6,w4],[w12,w23,w5,w13,w3,w1,w4],[w12,w17,w5,w13,w2,w3,w1],[w12,w17,w5,w15,w2,w3,w1],[w12,w17,w5,w0,w2,w3,w1],[w12,w68,w13,w2,w3,w1,w4],[w12,w77,w13,w2,w3,w1,w4],[w23,w17,w5,w13,w0,w3,w1],[w23,w17,w5,w15,w0,w3,w1],[w23,w17,w5,w0,w2,w3,w1],[w23,w5,w13,w0,w6,w1,w4],[w19,w23,w5,w13,w0,w1,w4],[w17,w105,w15,w0,w2,w3,w1],[w17,w118,w15,w0,w2,w3,w1],[w17,w5,w15,w0,w29,w3,w1],[w17,w5,w15,w0,w2,w6,w1],[w19,w17,w5,w15,w0,w2,w1],[w54,w5,w13,w0,w3,w1,w4],[w40,w5,w15,w0,w3,w1,w4],[w12,w5,w15,w29,w3,w1,w4],[w12,w68,w15,w2,w3,w1,w4],[w12,w77,w15,w2,w3,w1,w4],[w12,w23,w5,w15,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_3 : LevelN true s32_T 6 s32_d_6_3 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 99 [12176250613648505739,12301847453396242027,4490059086724116490,8866929035854789283,1977354674894386463,13185254496549678064,17849942024367274795,4887460045030273083,12700223378366381851,12976029361527307180,2602509610388011193,13311671982102450043,7]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_4 : List (List Nat) := [[w12,w5,w15,w2,w6,w1,w4],[w19,w12,w5,w15,w2,w1,w4],[w23,w5,w15,w0,w6,w1,w4],[w19,w23,w5,w15,w0,w1,w4],[w162,w5,w15,w2,w3,w1,w4],[w215,w5,w15,w0,w3,w1,w4],[w133,w5,w15,w2,w3,w1,w4],[w184,w5,w15,w0,w3,w1,w4],[w273,w5,w15,w0,w2,w6,w4],[w54,w5,w15,w0,w3,w1,w4],[w54,w5,w0,w3,w1,w4],[w111,w5,w15,w0,w2,w3,w1],[w5,w15,w26,w0,w2,w6,w4],[w5,w0,w2,w3,w274,w1,w4],[w275,w5,w0,w2,w3,w1,w4],[w5,w15,w2,w3,w25,w1,w4],[w24,w5,w15,w2,w3,w1,w4],[w47,w5,w15,w0,w3,w1,w4],[w32,w5,w15,w0,w2,w3,w1],[w5,w0,w2,w6,w274,w1,w4],[w275,w5,w0,w2,w6,w1,w4],[w5,w15,w2,w6,w25,w1,w4],[w24,w5,w15,w2,w6,w1,w4],[w47,w5,w15,w0,w6,w1,w4],[w32,w5,w15,w0,w2,w6,w1],[w17,w27,w13,w0,w3,w1,w4],[w40,w17,w5,w0,w3,w1,w4],[w17,w27,w0,w2,w3,w1,w4],[w17,w27,w0,w3,w1,w4],[w17,w105,w0,w29,w3,w1,w4],[w17,w105,w8,w0,w2,w3,w1],[w17,w105,w0,w7,w2,w3,w1],[w17,w105,w0,w2,w6,w1,w4],[w19,w17,w105,w0,w2,w1,w4],[w17,w85,w0,w2,w3,w1,w4],[w17,w118,w0,w29,w3,w1,w4],[w17,w118,w8,w0,w2,w3,w1],[w17,w118,w0,w7,w2,w3,w1],[w17,w118,w0,w2,w6,w1,w4],[w19,w17,w118,w0,w2,w1,w4],[w17,w5,w0,w56,w2,w1,w4],[w17,w5,w0,w33,w2,w3,w4],[w276,w17,w5,w0,w2,w6,w4],[w17,w5,w8,w0,w29,w3,w1],[w17,w5,w0,w125,w2,w3,w1],[w17,w5,w26,w0,w2,w6,w4],[w17,w5,w0,w63,w2,w3,w1],[w17,w5,w8,w0,w100,w3,w1],[w23,w17,w5,w8,w0,w3,w1],[w17,w5,w8,w0,w2,w6,w1],[w19,w17,w5,w8,w0,w2,w1],[w17,w5,w7,w2,w16,w3,w1],[w12,w17,w5,w7,w2,w3,w1],[w5,w0,w2,w3,w277,w1,w4],[w278,w5,w0,w2,w3,w1,w4],[w17,w5,w2,w3,w25,w1,w4],[w24,w17,w5,w2,w3,w1,w4],[w47,w17,w5,w0,w3,w1,w4],[w5,w0,w2,w6,w277,w1,w4],[w278,w5,w0,w2,w6,w1,w4],[w17,w5,w2,w6,w25,w1,w4],[w24,w17,w5,w2,w6,w1,w4],[w47,w17,w5,w0,w6,w1,w4],[w40,w5,w0,w228,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_4 : LevelN true s32_T 6 s32_d_6_4 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 131 [2160759267869269563,2002766695475424068,11795410621780687755,17614832125176164790,8888816263476928472,14327557588237921371,18397112273952952794,18415135442259121181,16137556327672042525,13096375954771406929,8016934130135866872,8897805598238724575,12805064607831210508,1998045375515737087,17563690820685200268,7041299624336830321,5063764773021891430,70]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_5 : List (List Nat) := [[w40,w408,w5,w0,w3,w1,w4],[w40,w5,w0,w3,w1,w4,w203],[w272,w40,w5,w0,w3,w1,w4],[w40,w5,w409,w0,w3,w1,w4],[w410,w40,w5,w0,w3,w1,w4],[w204,w40,w5,w0,w3,w1,w4],[w40,w5,w0,w3,w1,w4,w411],[w412,w40,w5,w0,w3,w1,w4],[w40,w5,w279,w0,w3,w1,w4],[w40,w64,w5,w0,w3,w1,w4],[w40,w5,w0,w3,w1,w4,w413],[w40,w216,w5,w0,w3,w1,w4],[w40,w5,w8,w0,w3,w1,w4],[w89,w40,w5,w0,w3,w1,w4],[w28,w5,w13,w0,w2,w6,w4],[w414,w5,w8,w0,w3,w1,w4],[w5,w13,w8,w2,w16,w3,w1],[w11,w27,w13,w0,w3,w1,w4],[w210,w5,w2,w16,w3,w1,w4],[w5,w0,w2,w3,w280,w1,w4],[w5,w13,w0,w48,w3,w1,w4],[w86,w208,w0,w2,w3,w1,w4],[w86,w5,w0,w48,w3,w1,w4],[w5,w0,w2,w3,w281,w1,w4],[w24,w75,w13,w2,w3,w1,w4],[w24,w5,w13,w48,w3,w1,w4],[w86,w5,w0,w2,w80,w1,w4],[w24,w5,w13,w2,w80,w1,w4],[w47,w5,w13,w0,w80,w1,w4],[w24,w5,w0,w2,w80,w1,w4],[w32,w5,w0,w2,w80,w1,w4],[w5,w0,w2,w6,w280,w1,w4],[w5,w13,w0,w48,w6,w1,w4],[w86,w208,w0,w2,w6,w1,w4],[w86,w5,w0,w48,w6,w1,w4],[w5,w0,w2,w6,w281,w1,w4],[w24,w5,w13,w2,w25,w1,w4],[w109,w5,w13,w6,w25,w1,w4],[w32,w5,w13,w2,w25,w1,w4],[w24,w75,w13,w2,w6,w1,w4],[w24,w5,w13,w48,w6,w1,w4],[w5,w13,w0,w2,w6,w185,w4],[w5,w0,w2,w6,w185,w4],[w22,w5,w13,w0,w2,w6,w4],[w22,w5,w13,w2,w6,w4],[w5,w13,w0,w59,w3,w1,w4],[w107,w415,w0,w2,w3,w1,w4],[w107,w416,w0,w2,w3,w1,w4],[w107,w5,w0,w59,w3,w1,w4],[w22,w58,w13,w2,w3,w1,w4],[w22,w81,w13,w2,w3,w1,w4],[w22,w5,w13,w59,w3,w1,w4],[w54,w5,w8,w0,w3,w1,w4],[w12,w5,w8,w7,w29,w3,w1],[w88,w18,w0,w29,w3,w1,w4],[w95,w18,w0,w29,w3,w1,w4],[w210,w5,w18,w0,w3,w1,w4],[w5,w18,w0,w52,w3,w1],[w54,w5,w0,w7,w3,w1,w4],[w12,w14,w5,w29,w3,w1,w4],[w12,w68,w0,w29,w3,w1,w4],[w12,w77,w0,w29,w3,w1,w4],[w9,w5,w279,w0,w3,w1,w4],[w9,w5,w0,w21,w135,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_5 : LevelN true s32_T 6 s32_d_6_5 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 135 [2158072042456473515,16071645377726212917,222566793865770577,13281360962825800899,7474450418840434615,11471709072671355295,16076151225162249107,13795442326480070992,2167130016880365378,14338175957766091235,11522161761672318319,16358762074696789556,10041831975216986035,7766171750068094571,17861207273287122287,7052415043733937936,7052415043807173108,9634623659414612980]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_6 : List (List Nat) := [[w9,w5,w8,w0,w135,w3,w1],[w23,w5,w8,w0,w135,w3,w1],[w40,w5,w417,w0,w3,w1,w4],[w40,w5,w0,w3,w1,w4,w178],[w40,w5,w0,w21,w3,w1,w4],[w9,w204,w5,w0,w3,w1,w4],[w23,w54,w5,w0,w3,w1,w4],[w44,w11,w27,w0,w3,w1,w4],[w9,w5,w217,w0,w3,w1,w4],[w9,w5,w0,w282,w7,w3,w1],[w186,w5,w0,w21,w2,w3,w1],[w9,w186,w5,w0,w7,w3,w1],[w9,w5,w148,w0,w3,w1,w4],[w9,w5,w0,w283,w7,w3,w1],[w14,w5,w0,w83,w2,w6,w4],[w160,w5,w0,w21,w2,w3,w1],[w5,w0,w83,w21,w2,w6,w4],[w9,w160,w5,w0,w2,w6,w4],[w9,w5,w0,w83,w7,w6,w4],[w5,w0,w83,w2,w6,w4,w178],[w418,w5,w0,w83,w2,w6,w4],[w5,w21,w2,w16,w3,w1],[w5,w18,w0,w21,w2,w3,w1],[w9,w88,w18,w0,w3,w1,w4],[w9,w95,w18,w0,w3,w1,w4],[w9,w5,w18,w0,w6,w1,w4],[w19,w9,w5,w18,w0,w1,w4],[w14,w5,w0,w21,w2,w6,w1],[w19,w14,w5,w0,w21,w2,w1],[w9,w5,w0,w2,w46,w1,w4],[w72,w0,w2,w3,w82,w4],[w14,w72,w0,w2,w6,w1,w4],[w19,w14,w72,w0,w2,w1,w4],[w14,w117,w0,w2,w6,w1,w4],[w19,w14,w117,w0,w2,w1,w4],[w14,w5,w2,w16,w6,w1,w4],[w19,w14,w5,w2,w16,w1,w4],[w5,w18,w0,w56,w2,w1,w4],[w5,w18,w0,w33,w2,w3,w4],[w14,w88,w18,w0,w3,w1,w4],[w14,w95,w18,w0,w3,w1,w4],[w14,w5,w18,w0,w6,w1,w4],[w19,w14,w5,w18,w0,w1,w4],[w5,w0,w2,w103,w82,w4],[w14,w5,w0,w2,w419,w1,w4],[w14,w5,w0,w284,w2,w1,w4],[w14,w420,w5,w0,w2,w1,w4],[w14,w5,w0,w33,w2,w6,w4],[w19,w14,w5,w0,w33,w2,w4],[w14,w5,w0,w284,w33,w2,w4],[w421,w14,w5,w0,w33,w2,w4],[w14,w5,w26,w0,w2,w6,w4],[w14,w5,w8,w0,w2,w6,w1],[w19,w14,w5,w8,w0,w2,w1],[w5,w0,w2,w3,w46,w1,w4],[w24,w14,w5,w2,w3,w1,w4],[w14,w5,w0,w2,w46,w1,w4],[w5,w0,w2,w6,w46,w1,w4],[w5,w0,w2,w46,w1,w4],[w422,w5,w0,w2,w6,w1,w4],[w14,w5,w2,w6,w25,w1,w4],[w24,w14,w5,w2,w6,w1,w4],[w14,w161,w5,w0,w2,w1,w4],[w9,w5,w21,w7,w16,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_6 : LevelN true s32_T 6 s32_d_6_6 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 202 [1007331279235363548,1133678631551052612,17416662171493074931,4975904328153935977,18105893202560002995,6986788412018783007,18114004621755906829,13118858155643583328,7052608557748822259,13790534228233015772,11561267691716746665,13502198363256234454,6986126165361269835,899502374092410683,1126167854582807435,1111168717178319034,11261754510773194618,5282470899627092539,14505896082677581727,3529619933438310905,2216157361623222431,8510630176746487327,17809236174294719476,13641649313304629152,18018772341229679537,17562366880905289493,1118895965115309984,5144366670602630826,4573961541483880251,2]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_7 : List (List Nat) := [[w12,w9,w5,w21,w7,w3,w1],[w9,w5,w0,w21,w7,w6,w1],[w19,w9,w5,w0,w21,w7,w1],[w111,w5,w0,w21,w2,w3,w1],[w28,w5,w0,w21,w2,w3,w1],[w5,w26,w0,w21,w2,w6,w4],[w11,w5,w0,w21,w2,w6,w1],[w19,w11,w5,w0,w21,w2,w1],[w5,w0,w285,w21,w2,w6,w4],[w5,w21,w7,w2,w16,w3,w1],[w12,w5,w21,w7,w2,w3,w1],[w5,w21,w2,w3,w25,w1,w4],[w24,w5,w21,w2,w3,w1,w4],[w5,w0,w2,w3,w286,w1,w4],[w287,w5,w0,w2,w3,w1,w4],[w32,w5,w0,w21,w2,w3,w1],[w216,w5,w0,w21,w2,w6,w1],[w5,w21,w2,w6,w25,w1,w4],[w24,w5,w21,w2,w6,w1,w4],[w5,w0,w2,w6,w286,w1,w4],[w287,w5,w0,w2,w6,w1,w4],[w32,w5,w0,w21,w2,w6,w1],[w19,w216,w5,w0,w21,w2,w1],[w9,w111,w5,w0,w7,w3,w1],[w12,w9,w5,w43,w3,w1,w4],[w9,w5,w0,w125,w7,w3,w1],[w9,w5,w0,w218,w3,w1,w4],[w12,w9,w57,w5,w3,w1,w4],[w9,w28,w5,w0,w2,w6,w4],[w12,w9,w5,w26,w3,w1,w4],[w9,w5,w26,w0,w7,w6,w4],[w9,w5,w0,w63,w7,w3,w1],[w9,w5,w0,w183,w3,w1,w4],[w12,w9,w36,w5,w3,w1,w4],[w9,w5,w0,w7,w288,w3,w1],[w9,w5,w8,w7,w16,w3,w1],[w12,w9,w5,w8,w7,w3,w1],[w9,w5,w8,w0,w7,w6,w1],[w19,w9,w5,w8,w0,w7,w1],[w12,w54,w5,w2,w3,w1,w4],[w12,w9,w68,w2,w3,w1,w4],[w12,w9,w77,w2,w3,w1,w4],[w9,w5,w15,w16,w3,w1,w4],[w12,w9,w5,w16,w3,w1,w4],[w9,w5,w7,w52,w16,w3,w1],[w9,w5,w7,w16,w6,w1,w4],[w19,w9,w5,w7,w16,w1,w4],[w9,w5,w7,w16,w3,w30,w1],[w12,w54,w5,w0,w3,w1,w4],[w9,w54,w5,w0,w3,w1,w4],[w12,w9,w68,w0,w3,w1,w4],[w12,w9,w77,w0,w3,w1,w4],[w12,w9,w5,w0,w6,w1,w4],[w19,w12,w9,w5,w0,w1,w4],[w12,w54,w5,w7,w3,w1,w4],[w9,w54,w5,w7,w3,w1,w4],[w12,w9,w68,w7,w3,w1,w4],[w12,w9,w77,w7,w3,w1,w4],[w12,w9,w5,w119,w3,w1,w4],[w12,w120,w9,w5,w3,w1,w4],[w12,w9,w5,w99,w3,w1,w4],[w12,w49,w9,w5,w3,w1,w4],[w12,w9,w5,w7,w6,w1,w4],[w19,w12,w9,w5,w7,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_7 : LevelN true s32_T 6 s32_d_6_7 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 81 [330766047296073939,13375475007262126559,3389946040757758963,5075787367054553523,13770665612524863871,2157803666659180411,14108861954366685079,1737809471826899933,15875458131390495823,11468449384144953308,13600812763661149690,11519125865126373372,211794427]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_8 : List (List Nat) := [[w12,w9,w5,w7,w3,w30,w1],[w9,w5,w7,w187,w3,w1,w4],[w162,w9,w5,w7,w3,w1,w4],[w9,w5,w7,w144,w3,w1,w4],[w133,w9,w5,w7,w3,w1,w4],[w49,w9,w5,w0,w7,w6,w4],[w5,w0,w7,w3,w60,w1,w4],[w109,w5,w0,w7,w3,w1,w4],[w9,w5,w7,w3,w25,w1,w4],[w24,w9,w5,w7,w3,w1,w4],[w32,w9,w5,w0,w7,w3,w1],[w5,w0,w7,w6,w60,w1,w4],[w109,w5,w0,w7,w6,w1,w4],[w9,w5,w7,w6,w25,w1,w4],[w24,w9,w5,w7,w6,w1,w4],[w32,w9,w5,w0,w7,w6,w1],[w9,w5,w0,w7,w6,w30],[w9,w5,w0,w7,w3,w1,w96],[w22,w9,w5,w0,w7,w3,w1],[w22,w9,w5,w7,w3,w1],[w289,w0,w2,w3,w60,w1,w4],[w5,w0,w2,w3,w290,w1,w4],[w5,w0,w2,w3,w291,w1,w4],[w24,w9,w75,w2,w3,w1,w4],[w109,w5,w0,w2,w60,w1,w4],[w9,w5,w2,w60,w25,w1,w4],[w289,w0,w2,w6,w60,w1,w4],[w5,w0,w2,w60,w25,w1,w4],[w5,w0,w2,w60,w1,w4,w255],[w5,w0,w2,w6,w290,w1,w4],[w9,w5,w0,w136,w6,w1,w4],[w109,w5,w0,w136,w6,w1,w4],[w5,w0,w2,w6,w291,w1,w4],[w24,w9,w5,w2,w25,w1,w4],[w9,w5,w136,w6,w25,w1,w4],[w32,w9,w5,w2,w25,w1,w4],[w24,w9,w75,w2,w6,w1,w4],[w9,w5,w0,w2,w6,w96,w4],[w5,w0,w2,w6,w96,w4],[w22,w9,w5,w0,w2,w6,w4],[w22,w9,w5,w2,w6,w4],[w256,w0,w2,w3,w1,w96,w4],[w257,w0,w2,w3,w1,w96,w4],[w22,w9,w58,w2,w3,w1,w4],[w22,w9,w81,w2,w3,w1,w4],[w219,w5,w8,w0,w2,w3,w1],[w110,w5,w8,w0,w7,w3,w1],[w110,w5,w18,w0,w3,w1,w4],[w12,w110,w5,w0,w3,w1,w4],[w23,w111,w5,w0,w2,w3,w1],[w12,w111,w5,w0,w2,w3,w1],[w5,w8,w0,w2,w220,w3,w1],[w5,w43,w8,w2,w16,w3,w1],[w23,w5,w163,w0,w3,w1,w4],[w5,w18,w0,w125,w2,w3,w1],[w62,w423,w0,w2,w3,w1,w4],[w62,w424,w0,w2,w3,w1,w4],[w62,w5,w97,w0,w3,w1,w4],[w62,w5,w8,w0,w2,w3,w1],[w76,w5,w8,w0,w7,w3,w1],[w76,w5,w18,w0,w3,w1,w4],[w12,w76,w5,w0,w3,w1,w4],[w62,w145,w0,w2,w3,w1,w4],[w145,w97,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_8 : LevelN true s32_T 6 s32_d_6_8 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 195 [70010235189501916,16121640923481366315,13267035513006143873,10379596180217631027,2890733939568014137,9358266178702556319,17569408321519296030,656962053926541341,3689524779499379916,13437361529615712735,17522366210633494963,12910688274878970141,13406991382179077939,17401701434658601793,16083560562255181853,5085091028125564033,1953223271786688788,9880320603018213107,17524536521092862431,16083263289389085622,2159671613734124689,9358440402754960217,11033239171438812671,8910284690346259035,13144753057191273487,3389844593368049908,13200296161627044661,17003542377652801780]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_9 : List (List Nat) := [[w28,w78,w0,w2,w3,w1,w4],[w28,w78,w0,w3,w1,w4],[w28,w145,w8,w0,w2,w3,w1],[w28,w145,w0,w2,w6,w4],[w62,w146,w0,w2,w3,w1,w4],[w146,w97,w0,w2,w3,w1,w4],[w28,w211,w0,w2,w3,w1,w4],[w28,w146,w8,w0,w2,w3,w1],[w28,w146,w0,w2,w6,w4],[w62,w28,w5,w0,w2,w6,w4],[w28,w5,w97,w0,w2,w6,w4],[w425,w97,w0,w2,w3,w1,w4],[w426,w97,w0,w2,w3,w1,w4],[w5,w97,w8,w0,w2,w3,w1],[w28,w5,w8,w0,w2,w6],[w23,w5,w26,w0,w2,w6,w4],[w11,w5,w26,w8,w0,w2,w6],[w5,w8,w0,w2,w79,w3,w1],[w5,w26,w8,w2,w16,w3,w1],[w5,w26,w8,w0,w7,w2,w6],[w11,w35,w26,w0,w2,w6,w4],[w11,w42,w26,w0,w2,w6,w4],[w5,w18,w26,w0,w2,w6,w4],[w5,w0,w7,w2,w79,w6,w4],[w5,w0,w2,w79,w6,w4],[w5,w26,w0,w2,w16,w6,w4],[w12,w5,w26,w0,w2,w6,w4],[w188,w5,w148,w0,w3,w1,w4],[w23,w5,w164,w0,w3,w1,w4],[w5,w18,w0,w63,w2,w3,w1],[w188,w5,w0,w63,w7,w3,w1],[w12,w17,w5,w8,w2,w3,w1],[w12,w5,w15,w100,w3,w1,w4],[w17,w5,w15,w0,w100,w3,w1],[w189,w5,w8,w0,w3,w1,w4],[w189,w5,w15,w0,w3,w1,w4],[w189,w5,w0,w3,w1,w4],[w5,w15,w55,w0,w2,w6,w4],[w5,w15,w8,w2,w16,w3,w1],[w5,w18,w8,w0,w100,w3,w1],[w12,w5,w8,w7,w100,w3,w1],[w23,w189,w5,w0,w3,w1,w4],[w23,w5,w8,w2,w16,w3,w1],[w23,w5,w18,w8,w0,w3,w1],[w23,w5,w292,w0,w3,w1,w4],[w23,w5,w55,w0,w7,w3,w1],[w23,w5,w55,w0,w2,w6,w4],[w23,w5,w293,w0,w3,w1,w4],[w23,w108,w5,w0,w7,w3,w1],[w23,w5,w0,w7,w52,w3,w1],[w23,w5,w8,w7,w16,w3,w1],[w12,w23,w5,w8,w7,w3,w1],[w23,w5,w8,w0,w7,w6,w1],[w19,w23,w5,w8,w0,w7,w1],[w23,w186,w5,w0,w2,w3,w1],[w23,w5,w0,w294,w2,w6,w4],[w5,w0,w2,w3,w295,w1,w4],[w296,w5,w0,w2,w3,w1,w4],[w23,w5,w2,w3,w25,w1,w4],[w24,w23,w5,w2,w3,w1,w4],[w32,w23,w5,w0,w2,w3,w1],[w5,w0,w2,w6,w295,w1,w4],[w296,w5,w0,w2,w6,w1,w4],[w23,w5,w2,w6,w25,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_9 : LevelN true s32_T 6 s32_d_6_9 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 215 [16135255973495274315,2101195132949954449,6582906558498167643,2160050095146465962,16859967516604758554,3890440690449560042,12257986544208399179,2210880359384107851,17633399164388635487,13310025455584901928,17849373504506043894,16480560803833232123,6052766754317934066,1958840749975882657,12866601745194306355,1100281231680728055,17442343458119950578,2013944727778130976,17515892577754198095,9294954346455288588,5143105413175797242,17415898262677425937,1373935647334719244,15136346884672815099,14752867528849738744,13245596484163825430,9221668912661663223,13006126277741979572,12806658105223460785,7235416499]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_10 : List (List Nat) := [[w24,w23,w5,w2,w6,w1,w4],[w32,w23,w5,w0,w2,w6,w1],[w215,w5,w8,w0,w7,w3,w1],[w5,w150,w8,w2,w16,w3,w1],[w151,w5,w8,w2,w16,w3,w1],[w184,w5,w8,w0,w7,w3,w1],[w11,w5,w55,w8,w0,w2,w6],[w5,w55,w8,w2,w16,w3,w1],[w5,w55,w8,w0,w7,w2,w6],[w108,w5,w8,w2,w16,w3,w1],[w35,w8,w0,w2,w84,w3,w1],[w35,w18,w8,w0,w2,w3,w1],[w35,w8,w0,w2,w3,w1,w258],[w11,w27,w8,w0,w2,w3,w1],[w11,w35,w8,w0,w2,w6,w1],[w19,w11,w35,w8,w0,w2,w1],[w42,w18,w8,w0,w2,w3,w1],[w11,w85,w8,w0,w2,w3,w1],[w11,w42,w8,w0,w2,w6,w1],[w19,w11,w42,w8,w0,w2,w1],[w88,w18,w8,w0,w2,w3,w1],[w95,w18,w8,w0,w2,w3,w1],[w5,w18,w8,w0,w2,w6,w1],[w19,w5,w18,w8,w0,w2,w1],[w11,w5,w53,w8,w0,w2,w6],[w190,w5,w8,w0,w2,w3,w1],[w11,w5,w0,w191,w2,w3,w1],[w11,w5,w126,w0,w2,w3,w1],[w73,w5,w8,w0,w2,w3,w1],[w91,w11,w5,w8,w0,w2,w6],[w5,w8,w0,w2,w3,w106,w1],[w24,w11,w5,w8,w2,w3,w1],[w5,w8,w0,w2,w6,w106,w1],[w127,w5,w8,w0,w2,w6,w1],[w11,w5,w8,w2,w6,w25,w1],[w24,w11,w5,w8,w2,w6,w1],[w192,w5,w0,w191,w2,w3,w1],[w193,w5,w8,w0,w2,w3,w1],[w193,w5,w126,w0,w2,w3,w1],[w66,w5,w8,w0,w2,w3,w1],[w5,w67,w8,w0,w2,w6,w4],[w69,w5,w67,w2,w3,w1,w4],[w66,w5,w67,w0,w2,w3,w1],[w5,w67,w0,w2,w6,w4],[w5,w51,w8,w0,w2,w6,w4],[w5,w8,w2,w50,w134,w3,w1],[w69,w5,w8,w2,w50,w3,w1],[w5,w8,w0,w2,w50,w6],[w12,w5,w8,w2,w52,w3,w1],[w5,w8,w0,w56,w7,w2,w1],[w5,w8,w0,w33,w7,w2,w3],[w12,w14,w5,w8,w2,w3,w1],[w12,w5,w8,w2,w16,w3,w1],[w5,w8,w0,w2,w16,w6,w1],[w19,w5,w8,w0,w2,w16,w1],[w71,w5,w7,w2,w16,w3,w1],[w5,w8,w119,w2,w16,w3,w1],[w120,w5,w8,w2,w16,w3,w1],[w5,w8,w99,w2,w16,w3,w1],[w49,w5,w8,w2,w16,w3,w1],[w5,w8,w7,w2,w16,w6,w1],[w19,w5,w8,w7,w2,w16,w1],[w71,w5,w8,w2,w16,w3,w1],[w71,w5,w2,w16,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_10 : LevelN true s32_T 6 s32_d_6_10 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 175 [3406630135220252484,13776377063052877311,13275752773660654780,10290361974146135477,1106511093749239691,16955199056937704360,17071786043417259718,12892446647322888207,14982098826036198133,12879941672412872373,11177362210047309749,8926409003805384177,14685054339542397407,17854452216788398559,16212412735927601949,10203782305069038795,13600503499717473087,16103882836131381756,8992417956937727409,17344295305233871513,16126122997343892405,17730451771023946692,18424752956339445522,16126369897850998727,1084274587575841732,4331885331086056950,13969897605629342271,10096498351683673589,2159970661754075487,172]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_11 : List (List Nat) := [[w5,w8,w2,w297,w16,w3,w1],[w5,w8,w2,w180,w16,w3,w1],[w5,w8,w2,w16,w6,w3,w1],[w5,w8,w2,w16,w6,w1],[w19,w5,w8,w2,w16,w1],[w12,w68,w8,w7,w2,w3,w1],[w12,w77,w8,w7,w2,w3,w1],[w12,w5,w8,w7,w2,w6,w1],[w19,w12,w5,w8,w7,w2,w1],[w5,w8,w7,w2,w187,w3,w1],[w162,w5,w8,w7,w2,w3,w1],[w5,w8,w7,w2,w144,w3,w1],[w133,w5,w8,w7,w2,w3,w1],[w49,w5,w8,w0,w7,w2,w6],[w5,w0,w7,w2,w3,w112,w1],[w87,w5,w0,w7,w2,w3,w1],[w5,w8,w7,w2,w3,w25,w1],[w24,w5,w8,w7,w2,w3,w1],[w5,w8,w0,w2,w3,w98,w1],[w137,w5,w8,w0,w2,w3,w1],[w47,w5,w8,w0,w7,w3,w1],[w5,w0,w7,w2,w6,w112,w1],[w87,w5,w0,w7,w2,w6,w1],[w5,w8,w7,w2,w6,w25,w1],[w24,w5,w8,w7,w2,w6,w1],[w5,w8,w0,w2,w6,w98,w1],[w137,w5,w8,w0,w2,w6,w1],[w47,w5,w8,w0,w7,w6,w1],[w5,w0,w298,w2,w3,w1,w4],[w5,w8,w0,w2,w3,w90,w1],[w5,w0,w175,w2,w3,w1,w4],[w87,w5,w0,w2,w3,w90,w1],[w24,w5,w8,w2,w3,w90,w1],[w87,w5,w0,w2,w112,w1,w4],[w24,w5,w8,w2,w112,w1,w4],[w32,w5,w8,w0,w2,w112,w1],[w24,w5,w0,w2,w112,w1,w4],[w5,w0,w298,w2,w6,w1,w4],[w5,w8,w0,w2,w6,w90,w1],[w87,w5,w8,w2,w25,w1,w4],[w5,w0,w175,w2,w6,w1,w4],[w87,w5,w0,w2,w6,w90,w1],[w87,w5,w0,w2,w25,w1,w4],[w24,w5,w8,w2,w25,w1,w4],[w32,w5,w8,w0,w2,w25,w1],[w32,w5,w8,w2,w25,w1],[w127,w5,w8,w2,w6,w25,w1],[w24,w5,w8,w2,w6,w90,w1],[w14,w35,w0,w2,w6,w1,w4],[w19,w14,w35,w0,w2,w1,w4],[w11,w27,w0,w84,w3,w1,w4],[w27,w0,w84,w3,w1,w4],[w427,w0,w2,w3,w1,w4],[w11,w27,w18,w0,w3,w1,w4],[w27,w18,w0,w2,w3,w1,w4],[w27,w18,w0,w3,w1,w4],[w35,w18,w0,w2,w6,w1,w4],[w19,w35,w18,w0,w2,w1,w4],[w11,w35,w53,w0,w2,w6,w4],[w11,w27,w2,w116,w3,w1,w4],[w11,w205,w27,w2,w3,w1,w4],[w11,w27,w0,w2,w206,w1,w4],[w11,w142,w27,w0,w2,w1,w4],[w11,w27,w0,w2,w3,w207,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_11 : LevelN true s32_T 6 s32_d_6_11 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 235 [18311579038876680671,3240834570961424224,13555261823631025679,1364843639441847823,17858135778694709727,795834762017849184,1107622239908128245,13969897029386613215,5841543698310018399,15122864404186836789,12627729069394228049,8951884523331334997,14932548456353076510,15122825566036152215,5006955842201490356,6168092374130089852,5171629562806580582,8970182125423500788,7745335730703290847,6339504630972524751,14109685934913025722,2138398367865098751,17785787446191706591,10055162605261888977,13236835137970047755,2161114155356909800,16275743100349046765,12658681893679725777,11311463235864820418,15056857236907666703,17528255335102281743,16131082390056591276,15123023837009396800,2160269728695062014,2142338676600922109,30298661343]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_12 : List (List Nat) := [[w11,w115,w27,w0,w2,w3,w4],[w11,w27,w0,w3,w1,w132,w4],[w428,w11,w27,w0,w3,w1,w4],[w11,w27,w0,w2,w6,w1,w4],[w19,w11,w27,w0,w2,w1,w4],[w73,w35,w0,w2,w3,w1,w4],[w11,w429,w0,w2,w3,w1,w4],[w91,w11,w35,w0,w2,w6,w4],[w14,w42,w0,w2,w6,w1,w4],[w19,w14,w42,w0,w2,w1,w4],[w11,w85,w0,w84,w3,w1,w4],[w11,w85,w18,w0,w3,w1,w4],[w85,w18,w0,w2,w3,w1,w4],[w85,w18,w0,w3,w1,w4],[w42,w18,w0,w2,w6,w1,w4],[w19,w42,w18,w0,w2,w1,w4],[w11,w42,w53,w0,w2,w6,w4],[w11,w85,w0,w2,w6,w1,w4],[w19,w11,w85,w0,w2,w1,w4],[w73,w42,w0,w2,w3,w1,w4],[w11,w430,w0,w2,w3,w1,w4],[w91,w11,w42,w0,w2,w6,w4],[w5,w147,w0,w3,w1,w4],[w14,w5,w53,w0,w2,w6,w4],[w11,w5,w0,w2,w46,w1,w4],[w161,w11,w5,w0,w2,w1,w4],[w5,w18,w147,w0,w3,w1,w4],[w165,w88,w18,w0,w3,w1,w4],[w165,w95,w18,w0,w3,w1,w4],[w299,w5,w18,w0,w3,w1,w4],[w177,w5,w18,w0,w3,w1,w4],[w5,w18,w53,w0,w2,w6,w4],[w88,w18,w0,w2,w6,w1,w4],[w19,w88,w18,w0,w2,w1,w4],[w95,w18,w0,w2,w6,w1,w4],[w19,w95,w18,w0,w2,w1,w4],[w5,w18,w214,w0,w2,w3,w1],[w300,w5,w18,w0,w2,w6,w4],[w5,w0,w2,w3,w301,w1,w4],[w302,w5,w0,w2,w3,w1,w4],[w5,w18,w2,w3,w25,w1,w4],[w24,w5,w18,w2,w3,w1,w4],[w47,w5,w18,w0,w3,w1,w4],[w5,w0,w2,w6,w301,w1,w4],[w302,w5,w0,w2,w6,w1,w4],[w5,w18,w2,w6,w25,w1,w4],[w24,w5,w18,w2,w6,w1,w4],[w47,w5,w18,w0,w6,w1,w4],[w190,w5,w126,w0,w2,w3,w1],[w11,w73,w5,w0,w2,w6,w4],[w73,w262,w0,w2,w3,w1,w4],[w73,w263,w0,w2,w3,w1,w4],[w73,w5,w0,w2,w6,w4],[w11,w5,w51,w0,w2,w6,w4],[w5,w0,w303,w2,w3,w1,w4],[w5,w0,w304,w2,w3,w1,w4],[w127,w5,w0,w2,w106,w1,w4],[w11,w5,w2,w106,w25,w1,w4],[w5,w0,w2,w106,w25,w1,w4],[w5,w0,w303,w2,w6,w1,w4],[w11,w5,w0,w2,w6,w113,w1],[w5,w0,w304,w2,w6,w1,w4],[w127,w5,w0,w2,w6,w113,w1],[w24,w11,w5,w2,w25,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_12 : LevelN true s32_T 6 s32_d_6_12 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 226 [17429458036244920751,18239474955863398157,16104342236046519837,5940493226801494241,16084339962066825686,1005395490220918753,18022697101401230151,7706177998149812096,14176119787876563894,14181569675393824432,5457163157242887408,13616275495274205094,8902434448489532347,7772356143979478479,12664035230080703994,17775581234376601675,17433961514883211168,17428700888738135829,5052461477627108851,13237978432508654047,13533228582375306423,17771725089487692987,1984816008073461277,1962192464163257115,9156590674433689147,17428784576247880950,2159179013583403190,14698549324948377983,16132161801352444923,14755686549968451825,4290658426895146492,14102406216101381564,1277443114979270907,3158719467]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_13 : List (List Nat) := [[w11,w5,w2,w6,w113,w25,w1],[w192,w5,w126,w0,w2,w3,w1],[w5,w67,w51,w0,w2,w6,w4],[w66,w5,w51,w0,w2,w6,w4],[w66,w265,w0,w2,w3,w1,w4],[w66,w266,w0,w2,w3,w1,w4],[w66,w5,w0,w2,w6,w4],[w5,w51,w0,w2,w6,w4,w431],[w264,w5,w51,w0,w2,w6,w4],[w5,w51,w0,w2,w6,w4,w209],[w5,w51,w2,w6,w4,w209],[w89,w5,w51,w0,w2,w6,w4],[w89,w5,w51,w2,w6,w4],[w5,w67,w2,w134,w3,w1,w4],[w5,w67,w0,w2,w50,w6,w4],[w5,w0,w2,w50,w134,w6,w4],[w69,w143,w5,w2,w3,w1,w4],[w69,w5,w0,w2,w50,w6,w4],[w69,w267,w0,w2,w3,w1,w4],[w69,w268,w0,w2,w3,w1,w4],[w69,w5,w0,w2,w6,w4],[w143,w5,w0,w2,w50,w6,w4],[w5,w15,w0,w56,w2,w1,w4],[w5,w15,w0,w33,w2,w3,w4],[w23,w17,w5,w0,w7,w3,w1],[w23,w5,w15,w16,w3,w1,w4],[w17,w5,w15,w2,w16,w3,w1],[w34,w5,w0,w2,w3,w1,w4],[w34,w5,w7,w2,w3,w1,w4],[w34,w5,w15,w2,w3,w1,w4],[w34,w5,w2,w16,w3,w1,w4],[w34,w5,w2,w3,w1,w4],[w5,w15,w2,w52,w16,w3,w1],[w5,w15,w2,w16,w6,w1,w4],[w19,w5,w15,w2,w16,w1,w4],[w5,w15,w2,w16,w3,w30,w1],[w5,w15,w2,w187,w3,w1,w4],[w5,w15,w2,w144,w3,w1,w4],[w49,w5,w15,w0,w2,w6,w4],[w5,w15,w0,w7,w2,w6,w30],[w22,w5,w15,w7,w2,w3,w1],[w5,w221,w2,w16,w3,w1,w4],[w5,w104,w2,w16,w3,w1,w4],[w49,w5,w0,w2,w16,w6,w4],[w5,w0,w7,w2,w16,w6,w30],[w5,w0,w2,w180,w16,w6,w4],[w181,w5,w0,w2,w3,w1,w4],[w5,w0,w2,w6,w260,w1,w4],[w181,w5,w0,w2,w6,w1,w4],[w12,w14,w68,w2,w3,w1,w4],[w12,w14,w77,w2,w3,w1,w4],[w12,w5,w0,w56,w2,w1,w4],[w12,w5,w0,w33,w2,w3,w4],[w12,w34,w5,w2,w3,w1,w4],[w14,w34,w5,w2,w3,w1,w4],[w12,w14,w72,w2,w3,w1,w4],[w12,w14,w117,w2,w3,w1,w4],[w12,w14,w5,w18,w3,w1,w4],[w12,w14,w5,w2,w103,w1,w4],[w12,w14,w5,w56,w2,w1,w4],[w12,w14,w5,w2,w3,w82,w4],[w12,w14,w5,w33,w2,w3,w4],[w12,w14,w5,w21,w2,w3,w1],[w12,w14,w5,w2,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_13 : LevelN true s32_T 6 s32_d_6_13 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 268 [2073550059994665707,13542851497695162847,16077277518086922151,18149772438886216159,18143818853431099873,16132168407599332603,1085081349341118193,17428680679792188622,1151706672905858559,16212886158965525710,8133466778122641356,2157728994972203222,16212661649751072767,1231978657866183135,17077104295827529231,14763079747507454687,18307011599079017869,16055207194038231008,16082404841773398232,18136522641140331522,10221796713104887853,140011411297206769,8929263653050319345,17908204060157107035,16100419202482925613,11060891198349425585,10389235557280353553,207107771004276621,16354743685165861706,15000923023108010447,18028436799570707167,16122937175118442541,3310166475392548610,1359858534913669905,18207826737342000625,1359860528257660429,10308653643480509939,652109909110894065,1980329506879168317,13159829527628399071,1359894637219475891,8861482403121221877,3313997732732277471,1359965239110721393,15072980685871459834,18307941112410214879,3311569941434654550,18307659843592171409,17622516270076244269,206981956143927597,26879]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_14 : List (List Nat) := [[w19,w12,w14,w5,w2,w1,w4],[w12,w5,w305,w2,w3,w1,w4],[w12,w5,w221,w2,w3,w1,w4],[w12,w5,w213,w2,w3,w1,w4],[w12,w5,w104,w2,w3,w1,w4],[w12,w49,w5,w0,w2,w6,w4],[w12,w5,w0,w7,w2,w6,w30],[w12,w68,w0,w2,w6,w1,w4],[w19,w12,w68,w0,w2,w1,w4],[w12,w77,w0,w2,w6,w1,w4],[w19,w12,w77,w0,w2,w1,w4],[w12,w5,w0,w2,w432,w3,w4],[w306,w12,w5,w0,w2,w6,w4],[w19,w12,w5,w0,w2,w307,w4],[w5,w0,w2,w3,w308,w1,w4],[w309,w5,w0,w2,w3,w1,w4],[w47,w12,w5,w0,w3,w1,w4],[w32,w12,w5,w0,w2,w3,w1],[w5,w0,w2,w6,w308,w1,w4],[w309,w5,w0,w2,w6,w1,w4],[w47,w12,w5,w0,w6,w1,w4],[w32,w12,w5,w0,w2,w6,w1],[w72,w0,w7,w2,w3,w82,w4],[w72,w0,w33,w7,w2,w3,w4],[w72,w0,w21,w7,w2,w3,w1],[w117,w0,w33,w7,w2,w3,w4],[w117,w0,w21,w7,w2,w3,w1],[w5,w18,w0,w56,w7,w1,w4],[w5,w18,w0,w7,w3,w82,w4],[w5,w18,w0,w33,w7,w3,w4],[w5,w18,w0,w21,w7,w3,w1],[w5,w0,w7,w2,w103,w82,w4],[w5,w0,w56,w21,w7,w2,w1],[w5,w0,w33,w21,w7,w2,w3],[w162,w14,w5,w2,w3,w1,w4],[w133,w14,w5,w2,w3,w1,w4],[w49,w14,w5,w0,w2,w6,w4],[w5,w0,w7,w2,w46,w1,w4],[w14,w5,w0,w7,w2,w6,w30],[w22,w14,w5,w7,w2,w3,w1],[w5,w104,w0,w7,w2,w6,w4],[w5,w0,w310,w2,w3,w1,w4],[w179,w5,w0,w2,w3,w1,w4],[w5,w0,w7,w2,w3,w113,w1],[w5,w0,w2,w182,w3,w1,w4],[w5,w0,w311,w2,w3,w1,w4],[w5,w0,w48,w7,w3,w1,w4],[w5,w312,w0,w2,w3,w1,w4],[w5,w313,w0,w2,w3,w1,w4],[w5,w0,w310,w2,w6,w1,w4],[w179,w5,w0,w2,w6,w1,w4],[w32,w5,w0,w7,w2,w25,w1],[w5,w0,w7,w2,w6,w113,w1],[w5,w0,w2,w182,w6,w1,w4],[w5,w0,w311,w2,w6,w1,w4],[w5,w0,w48,w7,w6,w1,w4],[w24,w5,w0,w2,w98,w1,w4],[w137,w5,w0,w2,w98,w1,w4],[w47,w5,w0,w7,w98,w1,w4],[w32,w5,w0,w7,w2,w98,w1],[w5,w312,w0,w2,w6,w1,w4],[w433,w5,w0,w2,w6,w1,w4],[w5,w0,w261,w2,w6,w1,w4],[w5,w313,w0,w2,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_14 : LevelN true s32_T 6 s32_d_6_14 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 210 [1359941382695817951,18379998228863654735,11495148677869857721,13906753639326378204,6243321372386571690,17634563357920048941,1953230789637981453,7039891171450691807,13360521187483842454,17910667234479727027,3220347228813986710,813760769454078731,833761832574323500,13523382191591136759,16114155589629649631,17883719263608238114,12836068156871348781,2512958143180770815,17515308170223851762,3132175145383227693,4264840537583419871,17416712141573109787,10644290694159116317,11597080480668678421,3864368526606971931,5995227045774348767,12642760432095478195,457382725]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_15 : List (List Nat) := [[w22,w5,w0,w7,w2,w6],[w22,w58,w0,w7,w2,w3,w1],[w22,w81,w0,w7,w2,w3,w1],[w22,w5,w0,w59,w7,w3,w1],[w314,w5,w0,w2,w3,w1,w4],[w315,w5,w0,w2,w3,w1,w4],[w86,w75,w0,w2,w3,w1,w4],[w75,w0,w48,w2,w3,w1,w4],[w24,w124,w0,w2,w3,w1,w4],[w176,w0,w48,w2,w3,w1,w4],[w316,w5,w0,w2,w3,w1,w4],[w317,w5,w0,w2,w3,w1,w4],[w24,w75,w0,w2,w25,w1,w4],[w5,w0,w2,w90,w25,w1,w4],[w314,w5,w0,w2,w6,w1,w4],[w32,w5,w0,w2,w113,w25,w1],[w315,w5,w0,w2,w6,w1,w4],[w86,w75,w0,w2,w6,w1,w4],[w75,w0,w48,w2,w6,w1,w4],[w24,w124,w0,w2,w6,w1,w4],[w176,w0,w48,w2,w6,w1,w4],[w316,w5,w0,w2,w6,w1,w4],[w317,w5,w0,w2,w6,w1,w4],[w22,w58,w0,w2,w6,w4],[w22,w81,w0,w2,w6,w4],[w107,w22,w5,w0,w2,w6,w4],[w22,w5,w0,w59,w2,w6,w4],[w22,w5,w0,w2,w41,w4],[w107,w58,w0,w2,w3,w1,w4],[w58,w0,w59,w2,w3,w1,w4],[w22,w102,w0,w2,w3,w1,w4],[w107,w81,w0,w2,w3,w1,w4],[w81,w0,w59,w2,w3,w1,w4],[w22,w212,w0,w2,w3,w1,w4],[w434,w0,w59,w2,w3,w1,w4],[w435,w0,w59,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_15 : LevelN true s32_T 6 s32_d_6_15 := levelStep_fast (nl := 356) (nx := s32_x_5) (decHints s32_P 231 [10217598082648122079,3707075978449588499,17443249717096198387,9358266178703925805,16094718006791500542,13165185956046567458,2675946358862061446,13309864090871476239,13237409466733688503,16124872348394466808,10533347449813051682,12378090510074936203,17776863849732184854,13387551186275245097,3313647530640813556,17772490418975275682,12403722242031067693,1135173070673877782,1128963343719214588,18189949984291884540,17591869269074741533,3312035446845516516,3665731891372116739,7348064657601770673,1492017897083369055,1383413510970487994,16133850215517203955,18078062409509893666,4840792574312842029,3593845074954346308,3665834567826127092,8299561417462459893,8888910446823792491,18433163969972653963,3312435870794365504,3312599528556466162,7402003397723515795,17850354533752057336,252]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6 : List (List Nat) := ((((s32_d_6_0 ++ s32_d_6_1) ++ (s32_d_6_2 ++ s32_d_6_3)) ++ ((s32_d_6_4 ++ s32_d_6_5) ++ (s32_d_6_6 ++ s32_d_6_7))) ++ (((s32_d_6_8 ++ s32_d_6_9) ++ (s32_d_6_10 ++ s32_d_6_11)) ++ ((s32_d_6_12 ++ s32_d_6_13) ++ (s32_d_6_14 ++ s32_d_6_15))))
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s32_l_6_0 s32_l_6_1) (LevelN_append s32_l_6_2 s32_l_6_3)) (LevelN_append (LevelN_append s32_l_6_4 s32_l_6_5) (LevelN_append s32_l_6_6 s32_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s32_l_6_8 s32_l_6_9) (LevelN_append s32_l_6_10 s32_l_6_11)) (LevelN_append (LevelN_append s32_l_6_12 s32_l_6_13) (LevelN_append s32_l_6_14 s32_l_6_15))))
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 996 = s32_d_6.length := by decide +kernel
def s32_d_7_0 : List (List Nat) := [[w9,w10,w13,w0,w3,w1,w4],[w10,w15,w13,w0,w2,w3,w1,w4],[w10,w15,w0,w2,w3,w1,w4],[w17,w10,w13,w0,w2,w3,w1,w4],[w17,w10,w0,w2,w3,w1,w4],[w10,w13,w8,w0,w2,w3,w1,w4],[w11,w10,w13,w0,w2,w3,w1,w4],[w10,w13,w0,w7,w3,w1,w4],[w14,w9,w10,w0,w2,w3,w1,w4],[w14,w10,w0,w2,w3,w1,w4],[w9,w10,w0,w21,w2,w3,w1,w4],[w10,w0,w21,w2,w3,w1,w4],[w9,w10,w8,w0,w2,w3,w1,w4],[w9,w11,w10,w0,w2,w3,w1,w4],[w9,w10,w0,w7,w3,w1,w4],[w76,w10,w0,w3,w1,w4],[w28,w10,w0,w2,w3,w1,w4],[w10,w26,w8,w0,w2,w3,w1,w4],[w11,w10,w26,w0,w2,w3,w1,w4],[w10,w26,w0,w7,w3,w1,w4],[w10,w26,w0,w2,w6,w4],[w10,w0,w63,w2,w3,w1,w4],[w36,w10,w8,w0,w2,w3,w1,w4],[w36,w11,w10,w0,w2,w3,w1,w4],[w36,w10,w0,w7,w3,w1,w4],[w10,w15,w8,w0,w2,w3,w1,w4],[w23,w10,w8,w0,w2,w3,w1,w4],[w23,w10,w0,w2,w3,w1,w4],[w10,w55,w8,w0,w2,w3,w1,w4],[w108,w10,w8,w0,w2,w3,w1,w4],[w11,w10,w8,w0,w2,w3,w1],[w10,w8,w0,w7,w2,w3,w1],[w10,w8,w0,w7,w3,w1],[w10,w8,w0,w2,w6,w1,w4],[w19,w10,w8,w0,w2,w1,w4],[w11,w39,w0,w2,w3,w1,w4],[w39,w0,w2,w3,w1,w4],[w14,w11,w10,w0,w2,w3,w1,w4],[w11,w10,w18,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_0 : LevelN true s32_T 7 s32_d_7_0 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1011 [2518953799538888141,17344753824523353597,14416025667613237940,10050822641098396413,2251250792546470779,21217371117190604,868194149697527627,212322259840060363,1034610184547257119,2505759685898631948,5404402433198400012,17420451956431833887,924347063495053058,3192914155904170764,5907815292687546671,2079766654307818370,9836073526184951820,9277628400704603423,18253058491579904760,1229520134330458099,3472684317182777344,16769223012761388319,14280718374470660800,18107678898183581024,16341926198295982080,14713009645918798273,3427168615945712066,14035291385354822386,16342070760127707058,17460223393876050563,13119375775453285428,12379176208958795780,17644184916089188140,9404127925712844994,13094343401594417743,896771064563769989,8500694019961913825,3179505958251212588,6887685256022909632,1225577244921930746,844623635531149313,2178439512581884702,13495963976147356603,13525641965669993291,17478233739482759908,16103497886074134547,8897788277649882352,3612779014116018304,16481519096073773334,12931232352385154993,18064087837806425268,18104424273968363703,10258940405253913591,8427082630480234319,17527832766793647951,3688506443480133661,5752771280483878968,14355253611725575,5457038162126392251,13495963974955453371,1432227949305350987,4488704204286394625,6051500061083176575,499904720667014463,13022075548621648352,4969809084719975332,1030066797117059619,12957952011293132019,16088256484344508164,37019423894912001,238996147925949939,1128885047881402419,12610082826273894448,15132150836779582714,14047539743033115895,13310590688047104504,5431646868561470087,3218699533587073792,12881082986601721662,13654743623221054652,8055614828561757372,9777851520070524401,17575398187692180216,3077058449281150776,17449956157517737762,8048246984491077972,6893791958807866101,13599389511923292296,2161216616926067898,1567635671603655393,16353439946665872117,6228327611015689359,6534665660666305628,6309485677972380764,16529733934344685711,7302247123114679985,10325347442634305935,6021125083584484691,16527178571392806069,6657826312219379137,2068649651304785350,6655272366085815473,6655360331792281429,2292886509676166024,2440763830969703933,9588691037748056538,16740194231065805423,13370939410193840882,6655291891763892728,2197811452492712949,14250800981579265327,17924359441379983189,15128107215976785958,6634679615200501533,15590096214024910277,16079243965156251076,2160654023240370209,6594236447110335634]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_1 : List (List Nat) := [[w10,w18,w0,w2,w3,w1,w4],[w149,w11,w10,w0,w2,w3,w1,w4],[w11,w10,w53,w0,w2,w3,w1,w4],[w11,w10,w0,w2,w6,w1,w4],[w19,w11,w10,w0,w2,w1,w4],[w10,w15,w0,w7,w2,w3,w1,w4],[w10,w0,w7,w2,w16,w3,w1,w4],[w10,w0,w2,w16,w3,w1,w4],[w12,w10,w0,w7,w2,w3,w1,w4],[w12,w10,w0,w2,w3,w1,w4],[w14,w10,w0,w7,w2,w3,w1,w4],[w10,w15,w0,w7,w3,w1,w4],[w10,w0,w7,w16,w3,w1,w4],[w12,w10,w0,w7,w3,w1,w4],[w14,w10,w0,w7,w3,w1,w4],[w10,w0,w99,w7,w3,w1,w4],[w49,w10,w0,w7,w3,w1,w4],[w10,w0,w7,w6,w1,w4],[w19,w10,w0,w7,w1,w4],[w10,w0,w7,w3,w30,w1],[w10,w0,w2,w6,w30,w4],[w10,w0,w2,w3,w1,w138,w4],[w22,w10,w0,w2,w3,w1,w4],[w9,w20,w13,w0,w3,w1,w4],[w20,w15,w13,w0,w2,w3,w1,w4],[w20,w15,w0,w2,w3,w1,w4],[w17,w20,w13,w0,w2,w3,w1,w4],[w17,w20,w0,w2,w3,w1,w4],[w20,w13,w8,w0,w2,w3,w1,w4],[w11,w20,w13,w0,w2,w3,w1,w4],[w14,w9,w20,w0,w2,w3,w1,w4],[w14,w20,w0,w2,w3,w1,w4],[w9,w20,w0,w21,w2,w3,w1,w4],[w20,w0,w21,w2,w3,w1,w4],[w9,w20,w8,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_1 : LevelN true s32_T 7 s32_d_7_1 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1018 [10064572630003551355,3398108984414834188,2361205638929932998,12745401828912513218,17474212313062903743,2158560904355110724,5989208953864604594,7300671306397084271,13021689310789743958,16517220690440421391,16517232826488086193,1855858376511045554,6688441340429884572,2284827381069918687,2187701535734284209,14250898113599134956,13555679975855801029,17960308014274780666,18195329917386535197,2183527802605632508,15974183158995013183,14015911054875121396,5431647146848877772,3527027522016135936,9404123285365579724,14893305008431561759,3420474569580738493,3298900754273122263,2643618161289103314,18288489062330716808,15266570413887446165,3434892265452766648,9082735178377075707,238995537053342351,4322171223460200240,17350874914008660623,2159987024753263645,5642311975645809700,3189707406657190767,15336321668179313119,5605909456669439956,5585076580901933333,18213919470912270984,16037174873201069556,6114919678599530455,9835160294303741201,18198950384747599826,15460809271092950045,17708115099400369911,9786412010869486621,2159619786323087839,1320081703901809988,311275269389410065,8439172108259467008,4746715907073322796,8058098616737471988,11464461240676364998,6594879729444770498,1005570312884981674,1006676826376303432,2162658022220169288,16641789462278832179,9376498070964947443,9286193939640625280,6344999643643383285,3675834563709578755,11942233100088883968,6177622437333259707,17707955755113469371,9868827145663538457,280698856510719973,784009038995152720,14251277935918363617,6653705348083730101,17816766878349378923,6444470875753280541,16734814438385108421,368731459887689871,7052388756017140639,144209495981219889,5770735194838589472,13496086903331489264,5457038162121764939,13495963976140045131,2158883049017424715,1153004096859753254,5425480755231850752,11866985285668877489,5418757769576259147,2531911455880568606,582677714431017183,17632544578555379720,5425565945572312605,7255599660523729443,5406712675520494982,17632916167183164602,3681162701229858705,13165346288950004555,6481280088454705702,6482757802728163007,13891274674864684972,13119384526930143728,13087367179042861060,12396147801922649276,9811294900594412683,12683462636352971202,17779960691959728116,12392774897798788637,13214088159100371586,14771080557976409786,10055395382115721695,17922269128408588767,1273781748787838107,17294098870356614641,3183107654332131101,17354831788189473103,3183069362839482969,3078385224164838669,10084878999870335666,9894404858581855004,23012767]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_2 : List (List Nat) := [[w9,w11,w20,w0,w2,w3,w1,w4],[w9,w20,w0,w7,w3,w1,w4],[w28,w20,w0,w2,w3,w1,w4],[w20,w26,w8,w0,w2,w3,w1,w4],[w11,w20,w26,w0,w2,w3,w1,w4],[w20,w26,w0,w2,w6,w4],[w20,w0,w63,w2,w3,w1,w4],[w36,w20,w8,w0,w2,w3,w1,w4],[w36,w11,w20,w0,w2,w3,w1,w4],[w20,w15,w8,w0,w2,w3,w1,w4],[w23,w20,w8,w0,w2,w3,w1,w4],[w23,w20,w0,w2,w3,w1,w4],[w20,w55,w8,w0,w2,w3,w1,w4],[w108,w20,w8,w0,w2,w3,w1,w4],[w11,w20,w8,w0,w2,w3,w1],[w20,w8,w0,w7,w2,w3,w1],[w20,w8,w0,w2,w6,w1,w4],[w19,w20,w8,w0,w2,w1,w4],[w11,w93,w0,w2,w3,w1,w4],[w93,w0,w2,w3,w1,w4],[w14,w11,w20,w0,w2,w3,w1,w4],[w11,w20,w18,w0,w2,w3,w1,w4],[w20,w18,w0,w2,w3,w1,w4],[w149,w11,w20,w0,w2,w3,w1,w4],[w11,w20,w53,w0,w2,w3,w1,w4],[w11,w20,w0,w2,w6,w1,w4],[w19,w11,w20,w0,w2,w1,w4],[w20,w15,w0,w7,w2,w3,w1,w4],[w20,w0,w7,w2,w16,w3,w1,w4],[w20,w0,w2,w16,w3,w1,w4],[w12,w20,w0,w7,w2,w3,w1,w4],[w12,w20,w0,w2,w3,w1,w4],[w14,w20,w0,w7,w2,w3,w1,w4],[w20,w0,w2,w3,w25,w1,w4],[w24,w20,w0,w2,w3,w1,w4],[w20,w0,w2,w6,w25,w1,w4],[w24,w20,w0,w2,w6,w1,w4],[w20,w0,w2,w6,w30,w4],[w20,w0,w2,w3,w1,w138,w4],[w22,w20,w0,w2,w3,w1,w4],[w14,w5,w13,w0,w2,w3,w1,w4],[w5,w13,w0,w21,w2,w3,w1,w4],[w9,w5,w15,w0,w2,w3,w1,w4],[w9,w17,w5,w0,w2,w3,w1,w4],[w9,w5,w13,w0,w7,w3,w1,w4],[w9,w5,w13,w0,w166,w3,w1,w4],[w9,w5,w13,w0,w83,w3,w1,w4],[w9,w5,w13,w0,w21,w3,w1,w4],[w9,w5,w194,w13,w0,w3,w1,w4],[w9,w195,w5,w13,w0,w3,w1,w4],[w9,w5,w196,w13,w0,w3,w1,w4],[w9,w94,w5,w13,w0,w3,w1,w4],[w9,w5,w15,w13,w0,w3,w1,w4],[w9,w5,w15,w0,w3,w1,w4],[w9,w17,w5,w13,w0,w3,w1,w4],[w9,w17,w5,w0,w3,w1,w4],[w9,w5,w13,w43,w0,w3,w1,w4],[w9,w5,w13,w26,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_2 : LevelN true s32_T 7 s32_d_7_2 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1095 [16082308882801787420,15393172138238708833,2158806686833965184,15086943431692509047,12042054413474398752,2463618567211978347,12660432983643525475,13450773974800529823,1726198732527534308,12014395149400472251,5405639772837931963,85018339607034555,12270984161946979073,5412944886031448651,13543450938262286719,13310028859012593120,7497913389514273974,13295952185698434239,5421572312432586980,5407340787325764784,5703738197303752402,8902218013281337225,1255017479326436219,14036227046757106870,14685019085171203570,2158557626847727088,6568532997790019608,16765205207850911758,12339441753072281073,1189477116603068962,16107157038139306801,13598761322745756033,13065486456590068652,1737816524362395932,17199914702621837899,17055799561438304240,13951045462788062896,14251015099856633529,341342408790687438,9217720465150702768,17705260600654744754,13743721484431108125,16121685759273907894,9358348475795635585,13799556921267643826,16624951054432645605,16551269272055309749,16626083324547688113,13744651560886330801,984069472237723135,14664247692477194012,13284398381640310570,14389220405618981576,1593156193386766528,2025532051502943073,18094527260454052319,17906557700781502715,9358282095002247115,2160084180098396333,18110569404641799144,70733158172523281,6191083869683916272,6824402590646607595,1856023919978085371,1039196946686536604,5474989545691523820,2879425028590357248,16076739183932861675,11237485883482043281,18195248852581708255,2075258290583604045,14972359760210950591,14172833207357178511,9708849366583509548,5268638303959286524,10511273540760203743,12351676925265110709,339477962549243336,2157485659701912752,13094371211548155015,17996151749767535306,7749405830288132381,13102302164855776819,7210050119914143412,10282005815470853994,16624635463795977912,4680983990323874720,7687284536962454246,13741807058470003510,4226270271850064494,15729849082570471011,16098733905565103285,26178387964487569,9880329047676116657,17514840257574189931,16938044589747894557,2158969878330665813,16999764084007790201,5407621092841531043,13433036247508169904,12270934645427381947,16954813576204929867,5421772101245791061,12271088849147703627,3943102378184847360,4071499838585431219,9799974082331714098,13310967504208525488,1230625516629046456,12720426536310507114,9286224123681518772,12218793186133806583,2247350575236037850,2161079876778140405,12758515187278671289,15821672823466434746,16076843449131411135,14492003878434946193,17504889133057556235,729004660982151453,11230598811892030363,11664060241404472107,10956688017265917649,17085562019129457487,2783751622835016159,2161410886594076146,15745122804223882]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_3 : List (List Nat) := [[w9,w5,w13,w8,w0,w3,w1,w4],[w9,w5,w13,w0,w6,w3,w1,w4],[w9,w5,w13,w0,w6,w1,w4],[w19,w9,w5,w13,w0,w1,w4],[w9,w5,w13,w0,w167,w3,w1,w4],[w9,w5,w13,w0,w3,w30,w1,w4],[w9,w5,w13,w0,w3,w1,w4],[w110,w5,w13,w0,w3,w1,w4],[w270,w5,w13,w0,w2,w3,w1,w4],[w5,w194,w15,w0,w2,w3,w1,w4],[w17,w5,w194,w0,w2,w3,w1,w4],[w5,w13,w214,w0,w2,w3,w1,w4],[w195,w5,w15,w0,w2,w3,w1,w4],[w195,w17,w5,w0,w2,w3,w1,w4],[w76,w5,w13,w0,w3,w1,w4],[w271,w5,w13,w0,w2,w3,w1,w4],[w5,w196,w15,w0,w2,w3,w1,w4],[w17,w5,w196,w0,w2,w3,w1,w4],[w5,w13,w159,w0,w2,w3,w1,w4],[w94,w5,w15,w0,w2,w3,w1,w4],[w94,w17,w5,w0,w2,w3,w1,w4],[w94,w5,w13,w0,w2,w6,w4],[w12,w5,w15,w13,w2,w3,w1,w4],[w12,w5,w13,w0,w2,w3,w1,w4],[w12,w5,w13,w2,w3,w1,w4],[w23,w5,w15,w13,w0,w3,w1,w4],[w23,w5,w13,w0,w2,w3,w1,w4],[w23,w5,w13,w0,w3,w1,w4],[w17,w5,w15,w13,w0,w2,w3,w1],[w17,w5,w15,w0,w2,w3,w1],[w5,w15,w13,w0,w29,w3,w1,w4],[w5,w15,w13,w0,w2,w6,w1,w4],[w19,w5,w15,w13,w0,w2,w1,w4],[w12,w5,w15,w0,w2,w3,w1,w4],[w12,w5,w15,w2,w3,w1,w4],[w23,w5,w15,w0,w2,w3,w1,w4],[w23,w5,w15,w0,w3,w1,w4],[w5,w436,w15,w0,w2,w3,w1,w4],[w437,w5,w15,w0,w2,w3,w1,w4],[w5,w438,w15,w0,w2,w3,w1,w4],[w273,w5,w15,w0,w2,w3,w1,w4],[w5,w15,w0,w29,w3,w1,w4],[w5,w15,w43,w0,w2,w3,w1,w4],[w57,w5,w15,w0,w2,w3,w1,w4],[w5,w15,w26,w0,w2,w3,w1,w4],[w36,w5,w15,w0,w2,w3,w1,w4],[w5,w15,w0,w2,w6,w3,w1,w4],[w5,w15,w0,w2,w6,w1,w4],[w19,w5,w15,w0,w2,w1,w4],[w17,w105,w13,w0,w2,w3,w1,w4],[w17,w118,w13,w0,w2,w3,w1,w4],[w17,w5,w13,w0,w29,w3,w1,w4],[w17,w5,w13,w8,w0,w2,w3,w1],[w17,w5,w13,w0,w7,w2,w3,w1],[w17,w5,w13,w0,w2,w6,w1,w4],[w19,w17,w5,w13,w0,w2,w1,w4],[w17,w105,w0,w2,w3,w1,w4],[w17,w118,w0,w2,w3,w1,w4],[w14,w17,w5,w0,w2,w3,w1,w4],[w439,w17,w5,w0,w2,w3,w1,w4],[w17,w5,w440,w0,w2,w3,w1,w4],[w276,w17,w5,w0,w2,w3,w1,w4],[w17,w5,w441,w0,w2,w3,w1,w4],[w17,w5,w0,w29,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_3 : LevelN true s32_T 7 s32_d_7_3 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 677 [2158279474286104363,1241604890456427450,2157243926568367231,1941244447140257546,76844532105282431,12948076759288462097,2860385761170878641,2410124158314605854,1381184308057149714,16103413881992080333,17992952789308233137,12797870016824433437,4263526862284608434,11173267606130587,17307338041106083874,12876273731689107258,5368536613141150473,698585275020980912,12875962158169439140,13483208501286669809,12804490534015927357,15789044199844421113,12374679973336783616,4842496194563148475,18424753751462818271,3473130861329701661,15704546539342789042,12838473691702361151,15869592123995036457,2649737120576306623,14829297091989467771,2160672032026516477,16135723639593778972,13241110590260113601,13214088604029197090,2860590243697663485,17144548111375576045,13970056221770039775,7790648745403325226,13601398348684829151,3178961343230753209,17924853716082737631,14970492295359618890,15657592938199588349,2160811512155610611,12402342561568010187,12739222927552279391,11482758213931170234,17850497355487345917,6709790185866674010,7862717872712053007,16073619471976616415,2161405353814505665,17928809758919298909,16122075204156341079,2157710030554125745,13027676900214038477,6555757536318835521,12614052569108570076,4286508413388509636,2159955200816953147,18065093974258126110,12462552943701905210,17717687882392222583,2159959677048942109,15123030149268151694,9195820439246271446,4966658884476122230,13616263942903936719,11370405765500942799,14104350648727777227,13599299040005702585,1967146696693325308,12925273738703664155,2158809579807176118,13970001246087392444,17361903693306130636,13806799656057888586,11212611712960962047,11220858230332494303,14977597969902198531,17352253578665755382,13175193576868412445,1128932040756610485,13555265456413753588,12407168423411297452,17428748167640375212,17794249534140709572,7748561403848195869,13495993643270178860,2157436207168965563,17428765759927082895,18226594412784120010,18074932176577355549,13339099085651308317,17350895701907418125,1994377438329399884,12330277172766772396,1966841596474275002,13990979658542088116,2084353112000885185,18157137231153791711]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_4 : List (List Nat) := [[w17,w5,w43,w0,w2,w3,w1,w4],[w57,w17,w5,w0,w2,w3,w1,w4],[w17,w5,w26,w0,w2,w3,w1,w4],[w36,w17,w5,w0,w2,w3,w1,w4],[w17,w5,w8,w0,w2,w3,w1],[w17,w5,w0,w7,w2,w3,w1],[w17,w5,w0,w2,w6,w3,w1,w4],[w17,w5,w0,w2,w6,w1,w4],[w19,w17,w5,w0,w2,w1,w4],[w40,w5,w13,w0,w3,w1,w4],[w40,w5,w0,w3,w1,w4],[w5,w13,w8,w0,w29,w3,w1,w4],[w111,w5,w13,w0,w2,w3,w1,w4],[w5,w13,w0,w125,w2,w3,w1,w4],[w28,w5,w13,w0,w2,w3,w1,w4],[w5,w13,w26,w0,w2,w6,w4],[w5,w13,w0,w63,w2,w3,w1,w4],[w5,w13,w8,w0,w100,w3,w1,w4],[w23,w5,w13,w8,w0,w3,w1,w4],[w11,w5,w13,w8,w0,w2,w3,w1],[w5,w13,w8,w0,w7,w2,w3,w1],[w5,w13,w8,w0,w2,w6,w1,w4],[w19,w5,w13,w8,w0,w2,w1,w4],[w11,w35,w13,w0,w2,w3,w1,w4],[w11,w42,w13,w0,w2,w3,w1,w4],[w5,w13,w0,w2,w442,w3,w1,w4],[w11,w5,w13,w0,w2,w6,w1,w4],[w19,w11,w5,w13,w0,w2,w1,w4],[w5,w13,w0,w2,w16,w3,w1,w4],[w5,w13,w7,w2,w16,w3,w1,w4],[w5,w13,w2,w16,w3,w1,w4],[w12,w5,w13,w7,w2,w3,w1,w4],[w5,w13,w0,w2,w3,w80,w1,w4],[w5,w0,w2,w3,w80,w1,w4],[w86,w5,w13,w0,w2,w3,w1,w4],[w86,w5,w0,w2,w3,w1,w4],[w5,w13,w0,w2,w3,w25,w1,w4],[w5,w13,w2,w3,w25,w1,w4],[w24,w5,w13,w0,w2,w3,w1,w4],[w24,w5,w13,w2,w3,w1,w4],[w47,w5,w13,w0,w3,w1,w4],[w32,w5,w13,w0,w2,w3,w1,w4],[w5,w13,w0,w2,w6,w80,w1,w4],[w5,w0,w2,w6,w80,w1,w4],[w86,w5,w13,w0,w2,w6,w1,w4],[w86,w5,w0,w2,w6,w1,w4],[w5,w13,w0,w2,w6,w25,w1,w4],[w5,w13,w2,w6,w25,w1,w4],[w24,w5,w13,w0,w2,w6,w1,w4],[w24,w5,w13,w2,w6,w1,w4],[w47,w5,w13,w0,w6,w1,w4],[w32,w5,w13,w0,w2,w6,w1,w4],[w5,w13,w0,w2,w6,w30,w4],[w5,w13,w0,w2,w3,w1,w185,w4],[w5,w0,w2,w3,w1,w185,w4],[w107,w5,w13,w0,w2,w3,w1,w4],[w107,w5,w0,w2,w3,w1,w4],[w5,w13,w0,w2,w3,w1,w138,w4],[w5,w13,w2,w3,w1,w138,w4],[w22,w5,w13,w0,w2,w3,w1,w4],[w22,w5,w13,w2,w3,w1,w4],[w5,w15,w8,w0,w29,w3,w1,w4],[w5,w8,w0,w7,w29,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_4 : LevelN true s32_T 7 s32_d_7_4 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1108 [1346983859983061610,3527087782541582235,12700998532475240588,17428855396044348162,8875358667087603124,11172193910340164395,206900169820470351,1165861390118825461,2159479180007178175,13236846429687897951,14065051366548158898,207054652658938304,2157727810171182585,3312233681444903881,13002934149789704112,3310653712834244081,2160226365498371568,17868895716685997775,4612494645121712429,13598284005953745332,3310729427374960879,3418282693417426737,3457547487516753848,8050986718536646584,1616213784239010271,17589682798713614745,3310373389378255901,16099029667766615936,135427264576140562,1359930054633709342,17947653115948768760,17428963620085801261,16127722301262115117,16280844665471024658,3312028239801294337,17343963456633692434,12330299293730288173,15041689615727734258,10511928716468401852,7767900314108342683,12980182579596282907,1157673254560381867,2376158165957050112,1373896954319073807,230667643972149041,12339913547137616307,2503672651177930226,5513828669046369261,17450798412670386930,16111564726618251821,1809514912408344322,7884584817247923705,828043796787253471,14466409794149806635,12812248137118322171,1140802855207316976,14757672568133775543,17802590985859936444,3155951276559966832,17370120963382048527,3461898358198870061,1096828513248542963,1955445366723127072,17524351621687128499,13340470491175664384,8555948497536152242,12924539346884898291,13011144577039609335,68033115963209655,12805373875641858875,3310905191481162545,803280109547283410,17600972735942714896,17519199556374322717,14798043130979627776,8273290833704395627,18312444229991740572,2512764737287571725,1113265363805733119,3312082925001721648,1372247070667650016,17307341276916900112,17779315291354791453,5316267387856483756,3879573099898266079,18010215065058357983,17556902942049514256,3977582078155895597,3665704903807808311,16085515575215117236,9796968635153618226,229104164991350715,1007304878339798483,3473083727808259657,7490528186864459067,15196092042262536089,15250083274961493045,8289705478995287829,1359923209823929143,16083253339909985074,15230395704027593266,7146633653282113525,17415196130617253633,10439294655619375917,16132788803607818612,8294209078718315058,13615581641353278175,18011926108575044319,8148809500774232887,18216849592760283871,18138387150381724538,4840789147766355303,13491714519701866951,3692981509869841338,4841443126028721988,12816963099678049012,162937939207069233,16078765477095014675,2605534388417675058,8300207639295570484,12804211691868108603,3759928749065351858,16768100840219333425,4818626731752828400,15183731173659572022,3110609839851680179,3694131140524958491,14786199561310474463,15218001987804210027,4818592313906483011,16078470940912266743,3661201319751907650,4283169222935458772,17694888278198771486,18190319068599264301,12836318638382954748,12983301320447212221,224075612728283]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_5 : List (List Nat) := [[w5,w8,w0,w2,w52,w3,w1],[w5,w18,w0,w29,w3,w1,w4],[w11,w5,w0,w2,w52,w3,w1],[w5,w15,w0,w7,w29,w3,w1,w4],[w12,w5,w0,w7,w29,w3,w1,w4],[w12,w5,w0,w29,w3,w1,w4],[w14,w5,w0,w7,w29,w3,w1,w4],[w14,w5,w0,w2,w52,w3,w1,w4],[w5,w0,w2,w52,w16,w3,w1],[w14,w5,w0,w2,w52,w3,w1],[w9,w5,w0,w135,w3,w1,w4],[w5,w15,w0,w2,w135,w3,w1,w4],[w5,w8,w0,w2,w135,w3,w1],[w9,w40,w5,w0,w3,w1,w4],[w44,w9,w5,w0,w21,w3,w1,w4],[w44,w9,w5,w8,w0,w3,w1,w4],[w44,w23,w5,w8,w0,w3,w1,w4],[w44,w23,w5,w0,w3,w1,w4],[w44,w11,w5,w8,w0,w2,w3,w1],[w44,w11,w35,w0,w2,w3,w1,w4],[w44,w11,w42,w0,w2,w3,w1,w4],[w9,w5,w163,w0,w3,w1,w4],[w9,w5,w0,w282,w2,w3,w1,w4],[w222,w5,w0,w21,w2,w3,w1,w4],[w222,w9,w5,w0,w7,w3,w1,w4],[w14,w5,w0,w166,w2,w3,w1,w4],[w5,w0,w166,w21,w2,w3,w1,w4],[w9,w186,w5,w0,w2,w3,w1,w4],[w9,w5,w0,w166,w7,w3,w1,w4],[w9,w5,w164,w0,w3,w1,w4],[w9,w5,w0,w283,w2,w3,w1,w4],[w223,w5,w0,w21,w2,w3,w1,w4],[w223,w9,w5,w0,w7,w3,w1,w4],[w14,w5,w0,w83,w2,w3,w1,w4],[w5,w0,w83,w21,w2,w3,w1,w4],[w9,w160,w5,w0,w2,w3,w1,w4],[w9,w5,w0,w83,w7,w3,w1,w4],[w9,w5,w0,w83,w2,w6,w4],[w9,w5,w2,w16,w3,w1,w4],[w9,w5,w18,w0,w2,w3,w1,w4],[w9,w5,w18,w0,w3,w1,w4],[w9,w5,w0,w56,w2,w1,w4],[w9,w5,w0,w33,w2,w3,w4],[w14,w5,w0,w21,w2,w3,w1],[w14,w9,w5,w0,w2,w6,w1,w4],[w19,w14,w9,w5,w0,w2,w1,w4],[w14,w72,w0,w2,w3,w1,w4],[w14,w117,w0,w2,w3,w1,w4],[w14,w5,w2,w16,w3,w1,w4],[w14,w5,w18,w0,w2,w3,w1,w4],[w14,w5,w18,w0,w3,w1,w4],[w14,w5,w0,w2,w103,w1,w4],[w14,w5,w0,w56,w2,w3,w1,w4],[w14,w5,w0,w56,w2,w1,w4],[w14,w5,w0,w2,w3,w82,w4],[w14,w5,w0,w33,w2,w3,w1,w4],[w14,w5,w0,w33,w2,w3,w4],[w14,w5,w43,w0,w2,w3,w1,w4],[w14,w5,w26,w0,w2,w3,w1,w4],[w14,w5,w8,w0,w2,w3,w1],[w14,w5,w0,w2,w6,w3,w1,w4],[w14,w5,w0,w2,w6,w1,w4],[w19,w14,w5,w0,w2,w1,w4],[w9,w5,w15,w0,w21,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_5 : LevelN true s32_T 7 s32_d_7_5 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1016 [6583044035494804587,1372203341113408572,3101588419423241009,15289153674145418027,14605382785983187723,12735971798667157681,7569987751844495280,802236718021020427,12860911303405002524,12808733220842582978,3310374148378898610,2501397516108372997,17370125574930922812,3831985295709746221,14826451078753203631,6417055046652662013,3146727497093995740,1220848092474716209,12899174335166282971,7713377314144514234,2164890274462682364,229985994946949692,1008736732637761328,2021565838721223529,12758991536222323423,13962056802251780912,1090711115835433137,17101625673375886833,1225578398603931919,13455699176890363905,3310755631954507194,12336222681345174389,12745948652585243359,7713405219261000892,13353981083948015906,16119840958155402736,4984907153823302738,3314317420033037023,3314326869312003173,2160693041832194677,12835557644073609998,5486581574809533628,5971566457681107884,1330733593840169165,3310727547247341937,17657447637406790629,16130515031186138413,8184911845249629778,445290886418494620,15015809658179881841,7124654278121043647,12715852520161809,1945610439255654915,17448684318074187819,15791359711028000301,3529619762062779103,1957663162487800877,821394508127330267,13823063343968137904,16083380076692845334,17415948330646321250,7124490298707886315,13771451732274327033,17826055680410451982,802216263327712813,14751028147961858939,12735267422322428876,3312874761956897008,848398527573617606,16191016235861917874,805690096856465106,17739099149189435932,13201021611376931551,10439155968239060016,5420241439767442232,3261462938412862378,12914721792868791341,3521547775501086256,8924739963647549621,13808865355006926603,10552742167530483896,3314476561507006847,17446740644833985335,14319917255068817197,2823177726402702844,17346366091093027851,3310656701229370944,3521547777375669063,17686443925160428533,868644470496388909,12733002572884258998,17492755785018552555,3312242353242891805,13236273605119970183,13813379409167774432,14587967983410262201,18427448605329649866,7129429985401489197,16192615154568950239,12735743101963730644,17345245091013799408,12469916974220774976,9430433100390182155,15769865036674150577,4281424783850123450,840660985239878359,8277346991064615782,16072014509482183499,17343557267634845840,1004509100867794989,13527600178725576633,16128812968058007776,5742293801069752706,18157118468774415115,3310356507053372602,5433643482908437816,12745385633610639883,16343761815289770431,2157593266318753968,9812771304570030887,3529619559012879466,16550932602329084973,809534175492223152,854440365160008603,3312233390232208095,811130872932010952,12296360661501182687,17514383699530445535,9430511428868765485,4048157253185383935,4924736705132475511,2967308928476607199,9430532775761646303,12835254187704656378,12482742630305350591,12278833447856610363,18215497946676801018,3310393939608668205,18428655674840794216,1121923169531181101]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_6 : List (List Nat) := [[w9,w5,w0,w21,w7,w2,w3,w1],[w9,w5,w0,w21,w7,w3,w1],[w9,w5,w0,w21,w2,w6,w1,w4],[w19,w9,w5,w0,w21,w2,w1,w4],[w5,w43,w0,w21,w2,w3,w1,w4],[w57,w5,w0,w21,w2,w3,w1,w4],[w5,w26,w0,w21,w2,w3,w1,w4],[w36,w5,w0,w21,w2,w3,w1,w4],[w11,w5,w0,w21,w2,w3,w1],[w5,w15,w0,w21,w2,w3,w1,w4],[w5,w0,w443,w21,w2,w3,w1,w4],[w444,w5,w0,w21,w2,w3,w1,w4],[w5,w0,w285,w21,w2,w3,w1,w4],[w445,w5,w0,w21,w2,w3,w1,w4],[w5,w0,w21,w7,w2,w3,w1],[w5,w0,w21,w2,w6,w3,w1,w4],[w5,w0,w21,w2,w6,w1,w4],[w19,w5,w0,w21,w2,w1,w4],[w9,w111,w5,w0,w2,w3,w1,w4],[w9,w5,w43,w0,w7,w3,w1,w4],[w9,w5,w0,w125,w2,w3,w1,w4],[w9,w57,w5,w0,w7,w3,w1,w4],[w9,w28,w5,w0,w2,w3,w1,w4],[w9,w5,w26,w0,w7,w3,w1,w4],[w9,w5,w26,w0,w2,w6,w4],[w9,w5,w0,w63,w2,w3,w1,w4],[w9,w36,w5,w0,w7,w3,w1,w4],[w9,w5,w0,w2,w288,w3,w1,w4],[w9,w5,w15,w8,w0,w3,w1,w4],[w168,w9,w5,w8,w0,w3,w1,w4],[w9,w5,w8,w0,w7,w2,w3,w1],[w9,w5,w8,w0,w7,w3,w1],[w9,w5,w8,w0,w2,w6,w1,w4],[w19,w9,w5,w8,w0,w2,w1,w4],[w9,w11,w5,w0,w2,w6,w1,w4],[w19,w9,w11,w5,w0,w2,w1,w4],[w9,w5,w7,w2,w16,w3,w1,w4],[w12,w9,w5,w0,w2,w3,w1,w4],[w12,w9,w5,w7,w2,w3,w1,w4],[w12,w9,w5,w2,w3,w1,w4],[w9,w5,w15,w0,w7,w3,w1,w4],[w9,w5,w0,w7,w16,w3,w1,w4],[w9,w5,w7,w16,w3,w1,w4],[w12,w9,w5,w0,w7,w3,w1,w4],[w12,w9,w5,w0,w3,w1,w4],[w12,w9,w5,w7,w3,w1,w4],[w9,w5,w0,w119,w7,w3,w1,w4],[w120,w9,w5,w0,w7,w3,w1,w4],[w9,w5,w0,w99,w7,w3,w1,w4],[w49,w9,w5,w0,w7,w3,w1,w4],[w9,w5,w0,w7,w6,w3,w1,w4],[w9,w5,w0,w7,w6,w1,w4],[w19,w9,w5,w0,w7,w1,w4],[w9,w5,w0,w7,w3,w30,w1],[w9,w446,w5,w0,w3,w1,w4],[w9,w5,w318,w0,w3,w1,w4],[w9,w5,w0,w2,w3,w60,w1,w4],[w5,w0,w2,w3,w60,w1,w4],[w109,w5,w0,w2,w3,w1,w4],[w9,w5,w2,w3,w25,w1,w4],[w24,w9,w5,w0,w2,w3,w1,w4],[w24,w9,w5,w2,w3,w1,w4],[w32,w9,w5,w0,w2,w3,w1,w4],[w9,w5,w0,w2,w6,w60,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_6 : LevelN true s32_T 7 s32_d_7_6 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 895 [12325078908587936555,16086536449371679778,16083217533761353106,7362818839621269394,16069721564206166751,1395855242026784658,10583418522677318367,18280158184674523433,5098142035540420909,12817443761001663259,3310392784190946738,15792728799930634182,1221407718145561311,445279939232653099,13213807234879043485,2011189238004329969,3229919528424103092,3314529337430715307,13672289311807168438,2139969300737472434,1886441706505483057,5345196213617730271,11736340064156466039,16078410032200968661,11736233491695769250,14496508993951313400,11736268676172288459,12807306828305325946,13389743475209199425,4308574833163051516,14674599829286173596,3393772150345248715,12805082917816053233,1206046331747098433,3312045517170512171,16874422254809354714,16081882439545853243,15845121375789359010,3098671273924862687,12889139395766909904,5417253876371012866,3693013210735815355,10583213873359760884,4031481288134303243,991267229938167808,12889058466601831276,18280782549165669845,12877778391387822893,10028938968438321328,3314577930275844786,12956229762261314898,9993683429541409456,3115553317435682296,12889076807249943339,14640634709326638585,2206652229320731709,17994182858019888899,14466003988722348341,3310633462545964955,18271912454507933942,1083968029218023693,8583290517996827319,18280792574703444239,17441276819246538645,2160143468603391760,16946476665521822871,14825587130663678687,14573609159394005245,1085646527877668301,10511138719937385425,16080986260500131324,2592299731848655042,2453386415486738703,2030544055236948543,14041981688723000524,17708962755468078579,5538058378306314019,1223486920104738207,17357400163302687455,2516907433509489709,18348473370662657244,1115535857405598509,16121811321114005745,3314300642518760642,17370344334729338876,5834011854065475344,3310659056534680847,15194882349869489965,7867217700875742708,10173059618366394639,17374093485490098911,15195041782495697165,1081429965241396729,3312744777782210041,15195124449559109581,13527459855059516863,2174674156519563025,11034373665566417631,3311204418006258399,16347853539480100780,153046718333267444,6786346428980253407,1157724200973050352,3889308059844392625,3311095193833935151,12889123110636412748,3110580551746130684,3311767364893663967,712377126495400813,31012757076902435,1071524860109382147,17077911389657543201,7741704508243120365,1006469858401989373,13466571625957391130,3635094297167666680,1959545006703391283,12898576720528612155,3110789072200774067,12913993560003748575,1953211710241184560,12732718153341820219,3311002468177801906,8286895102952158173,11736111537906151975,17527678655833092913,15230388695207195392,16347841251528083135,14944685255030345213,3039364062078334769,3311565415742889779,16094226765945230666,3879831485125488866,4558567390150587]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_7 : List (List Nat) := [[w5,w0,w2,w6,w60,w1,w4],[w109,w9,w5,w0,w2,w6,w1,w4],[w109,w5,w0,w2,w6,w1,w4],[w9,w5,w0,w2,w6,w25,w1,w4],[w9,w5,w2,w6,w25,w1,w4],[w24,w9,w5,w0,w2,w6,w1,w4],[w24,w9,w5,w2,w6,w1,w4],[w32,w9,w5,w0,w2,w6,w1,w4],[w9,w5,w0,w2,w6,w30,w4],[w9,w5,w0,w2,w3,w1,w96,w4],[w5,w0,w2,w3,w1,w96,w4],[w447,w5,w0,w2,w3,w1,w4],[w9,w5,w2,w3,w1,w138,w4],[w22,w9,w5,w0,w2,w3,w1,w4],[w22,w9,w5,w2,w3,w1,w4],[w219,w5,w0,w2,w3,w1,w4],[w110,w5,w8,w0,w2,w3,w1,w4],[w110,w11,w5,w0,w2,w3,w1,w4],[w110,w5,w0,w7,w3,w1,w4],[w111,w5,w8,w0,w2,w3,w1],[w111,w5,w0,w7,w2,w3,w1],[w23,w5,w43,w0,w2,w3,w1,w4],[w11,w5,w43,w8,w0,w2,w3,w1],[w5,w43,w8,w0,w7,w2,w3,w1],[w5,w18,w43,w0,w2,w3,w1,w4],[w5,w0,w7,w2,w220,w3,w1,w4],[w5,w0,w2,w220,w3,w1,w4],[w219,w5,w0,w7,w2,w3,w1,w4],[w5,w43,w0,w2,w16,w3,w1,w4],[w12,w5,w43,w0,w2,w3,w1,w4],[w5,w217,w0,w2,w3,w1,w4],[w5,w163,w8,w0,w2,w3,w1,w4],[w11,w5,w163,w0,w2,w3,w1,w4],[w11,w5,w0,w125,w2,w3,w1],[w5,w0,w125,w7,w2,w3,w1],[w23,w57,w5,w0,w2,w3,w1,w4],[w57,w5,w8,w0,w7,w2,w3,w1],[w57,w5,w18,w0,w2,w3,w1,w4],[w5,w0,w7,w2,w218,w3,w1,w4],[w5,w0,w2,w218,w3,w1,w4],[w5,w217,w0,w7,w2,w3,w1,w4],[w12,w57,w5,w0,w2,w3,w1,w4],[w62,w5,w0,w2,w3,w1,w4],[w76,w5,w8,w0,w2,w3,w1,w4],[w76,w11,w5,w0,w2,w3,w1,w4],[w76,w5,w0,w7,w3,w1,w4],[w28,w145,w0,w2,w3,w1,w4],[w28,w146,w0,w2,w3,w1,w4],[w62,w28,w5,w0,w2,w3,w1,w4],[w28,w5,w97,w0,w2,w3,w1,w4],[w5,w97,w0,w2,w3,w1,w4],[w28,w5,w8,w0,w2,w3,w1],[w28,w5,w0,w2,w6,w4],[w23,w5,w26,w0,w2,w3,w1,w4],[w11,w5,w26,w8,w0,w2,w3,w1],[w5,w26,w8,w0,w7,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_7 : LevelN true s32_T 7 s32_d_7_7 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1097 [11968894310736256819,17500764399750799270,3978705102072911665,17527696248035749363,4265157018176925485,15252053637995880251,3314542743164679029,17500763210133132270,1016508649941688117,17500875010409214899,16347841647775183670,8293222526769503794,16095082159555671196,3312169580843046130,17601014330115453950,10317169741656959277,17500763019136938769,3878546207565361975,3310619932384541055,11592176577763726207,12638891880020308241,17551336181870130993,15124017932878973485,10949845183383547381,3313421032015790523,52823541684559775,13775935404668727775,17983470639831264755,17429774990133100577,2445474316627992365,7728180469824938719,3728749559172510461,17921996341483069307,3617026307294691389,4391817907431071538,15110335080858860403,10055265949653343027,12877826786008445819,17523984105630511537,4766009281620470029,17519577815069880498,14930302202779220493,17527432366772843474,15204418569910554685,1006379553778749235,4171141903031677814,16771044042857439006,6141514659720297296,16264139238288898775,6138474456279106608,4391769415856763827,16075214663788281329,3122980446366369027,4629126488497386283,6581220380916535669,3110746180635292942,16275896814365851129,6166933626340523505,3653181406846265105,4036315011499340517,13355241598726546143,4296072321826517266,12335427519088890549,10927597733759157215,3110623213720116265,809393920780528466,2500108404461079355,12876426516098167735,12489379335278114082,13216401601331067605,14268494182367196083,13310316830460493300,6146352718658885815,17533430005775971255,278962118503818541,11050332562423789227,8936231324700096299,10572529890052654937,12732435628627962517,5919262777744219952,10780663645505530667,6462733612301887895,13852502569364687633,10050885760123106726,5493154642826333051,4268130601455375675,6003908717527636807,12804542528755029845,13692032545704656375,17311258283863029687,13813797008914255731,4278193761647079857,1954057153866186227,4250130496035353347,13520422838855613936,3117098427668839920,4250197051551986702,4945197655999583199,13021225950419890180,4463947799336833271,13449073484187376961,1432040110688679092,1432053489322769910,13450303613472738808,16121629630180074676,13165905440354515475,18164107043324578662,5437248911935494669,15328601548034137931,11618710979872066626,18380280545523285491,4540718225429582141,1314479002150216883,4085367255003270011,4284031819372505859,17594203940765517627,16404377012252127805,5554028018235686386,18145762368417397547,15681489866806198589,16700578080038538203,4465964978524012016,1088618633975085713,1374707559628851394,5450686282160153567,11867517920387772031,4806149163604376139,13898688177200303934,12818425480249024072,13771867975879442434,2584832253727227377,17510298677560819191,39256556093]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_8 : List (List Nat) := [[w5,w26,w8,w0,w2,w6,w4],[w11,w35,w26,w0,w2,w3,w1,w4],[w11,w42,w26,w0,w2,w3,w1,w4],[w5,w18,w26,w0,w2,w3,w1,w4],[w11,w5,w26,w0,w2,w6,w4],[w5,w0,w7,w2,w79,w3,w1,w4],[w5,w0,w2,w79,w3,w1,w4],[w62,w5,w0,w7,w2,w3,w1,w4],[w5,w26,w0,w2,w16,w3,w1,w4],[w12,w5,w26,w0,w2,w3,w1,w4],[w5,w26,w0,w7,w2,w6,w4],[w5,w148,w0,w2,w3,w1,w4],[w5,w164,w8,w0,w2,w3,w1,w4],[w11,w5,w164,w0,w2,w3,w1,w4],[w11,w5,w0,w63,w2,w3,w1],[w5,w148,w0,w63,w2,w3,w1,w4],[w188,w5,w0,w63,w2,w3,w1,w4],[w188,w5,w0,w2,w3,w1,w4],[w5,w0,w63,w7,w2,w3,w1],[w23,w36,w5,w0,w2,w3,w1,w4],[w36,w5,w8,w0,w7,w2,w3,w1],[w36,w5,w18,w0,w2,w3,w1,w4],[w5,w0,w7,w2,w183,w3,w1,w4],[w5,w0,w2,w183,w3,w1,w4],[w5,w148,w0,w7,w2,w3,w1,w4],[w12,w36,w5,w0,w2,w3,w1,w4],[w12,w5,w15,w8,w2,w3,w1,w4],[w23,w5,w15,w8,w0,w3,w1,w4],[w17,w5,w15,w8,w0,w2,w3,w1],[w5,w15,w8,w0,w100,w3,w1,w4],[w5,w15,w0,w100,w3,w1,w4],[w5,w15,w150,w0,w2,w3,w1,w4],[w151,w5,w15,w0,w2,w3,w1,w4],[w5,w15,w55,w0,w2,w3,w1,w4],[w108,w5,w15,w0,w2,w3,w1,w4],[w11,w5,w15,w8,w0,w2,w3,w1],[w5,w15,w8,w0,w7,w2,w3,w1],[w5,w15,w8,w0,w2,w6,w1,w4],[w19,w5,w15,w8,w0,w2,w1,w4],[w11,w5,w8,w0,w2,w100,w3,w1],[w5,w8,w0,w7,w100,w3,w1],[w168,w23,w5,w8,w0,w3,w1,w4],[w168,w23,w5,w0,w3,w1,w4],[w168,w11,w5,w8,w0,w2,w3,w1],[w14,w23,w5,w8,w0,w2,w3,w1],[w23,w5,w150,w0,w2,w3,w1,w4],[w23,w151,w5,w0,w2,w3,w1,w4],[w23,w5,w55,w0,w2,w3,w1,w4],[w23,w108,w5,w0,w2,w3,w1,w4],[w23,w11,w5,w8,w0,w2,w3,w1],[w23,w5,w8,w0,w7,w2,w3,w1],[w23,w5,w8,w0,w7,w3,w1],[w23,w5,w8,w0,w2,w6,w1,w4],[w19,w23,w5,w8,w0,w2,w1,w4],[w448,w23,w5,w0,w2,w3,w1,w4],[w23,w5,w0,w449,w2,w3,w1,w4],[w450,w23,w5,w0,w2,w3,w1,w4],[w23,w5,w0,w294,w2,w3,w1,w4],[w23,w5,w0,w2,w6,w3,w1,w4],[w23,w5,w0,w2,w6,w1,w4],[w19,w23,w5,w0,w2,w1,w4],[w215,w5,w8,w0,w2,w3,w1,w4],[w11,w5,w150,w8,w0,w2,w3,w1],[w5,w150,w8,w0,w7,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_8 : LevelN true s32_T 7 s32_d_7_8 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 777 [17874531813929237179,13958557074377327744,17854457816953960134,11309118248490098464,4464330003808771840,4463315786865085538,13509809463265320802,2281675604064960735,2526268748402408953,16121692862413004572,17634894528650062371,3310725310465424626,17635177276081373336,10127676363246428733,16121968078725184507,2500131726305588771,3744166606715215659,800245571720547195,2500108615083828191,12836175594428543927,12818337720127597362,134882939649258629,17312320906810048439,13534472584203792957,16085501016117599297,499991894993645619,5630590053218730464,2373928141578109763,3310202763052186063,17952437951026557080,13511087517470496,3714198156694716943,13200389016947202971,3311046508294730675,3737708676919845670,840660959090162594,3737718496255290126,13782409087931306707,3687264804796412604,16082692778062066655,12682901504629650483,1965604888890260978,8722895458674623515,3113002138141893859,2460191549360376619,4454958419238920756,1955647113518132525,3506890683820407476,13489193451517913867,13236979953927462394,13959389399377033144,12949857402152104372,16366840474493891699,12444423296202240980,1223205275857575355,13101498408331719647,1005994723849714354,6930465004736687018,6417051658965431263,12370241730127606751,16117137585935365087,12388746288646978099,18066069214867475371,2429344630095985949,18289645490331841644,5520090061534704445,3737895173016530479,8083389339391811356,1004808162579632075,11592080708805517258,13284355221459558189,1926892082262882442,5538087113476784945,18365354047773068203,3737973663265355053,14637280408036764346,12892132249492495307,4463141858666221042,13227700577149776148,4465144067262791162,5098667879952539444,12733439622906772147,801996837396024818,16072972171482582827,12879648162850570307,11357422351042854322,17889387766474818527,13957849290217854013,16126137894626523078,13271529364647621699,4464117555846141945,4890869189645409572,14646186248570270140,17599502486299558879,17317430465509669751,12279577116682163517,3836494911205085590,4463315431321785311,13969900834469397716,4464848299257363641,18210829225832663890,11257815040286514977,7685053691972000827,12977996767474716953,3444035584650948895,3112055485845716145,10925372416414437855,6043737448641116437,156491576]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_9 : List (List Nat) := [[w5,w292,w8,w0,w2,w3,w1,w4],[w151,w11,w5,w8,w0,w2,w3,w1],[w151,w5,w8,w0,w7,w2,w3,w1],[w184,w5,w8,w0,w2,w3,w1,w4],[w11,w5,w55,w8,w0,w2,w3,w1],[w5,w55,w8,w0,w7,w2,w3,w1],[w5,w55,w8,w0,w2,w6,w4],[w5,w293,w8,w0,w2,w3,w1,w4],[w108,w11,w5,w8,w0,w2,w3,w1],[w108,w5,w8,w0,w7,w2,w3,w1],[w11,w35,w8,w0,w2,w3,w1],[w11,w42,w8,w0,w2,w3,w1],[w11,w5,w8,w0,w2,w84,w3,w1],[w11,w5,w18,w8,w0,w2,w3,w1],[w5,w18,w8,w0,w2,w3,w1],[w11,w5,w197,w8,w0,w2,w3,w1],[w11,w5,w53,w8,w0,w2,w3,w1],[w11,w5,w8,w0,w61,w2,w3,w1],[w38,w11,w5,w8,w0,w2,w3,w1],[w11,w5,w8,w0,w152,w2,w3,w1],[w91,w11,w5,w8,w0,w2,w3,w1],[w11,w5,w8,w0,w2,w6,w3,w1],[w11,w5,w8,w0,w2,w6,w1],[w19,w11,w5,w8,w0,w2,w1],[w5,w8,w0,w191,w2,w3,w1,w4],[w5,w0,w191,w2,w3,w1,w4],[w5,w126,w8,w0,w2,w3,w1,w4],[w5,w126,w0,w2,w3,w1,w4],[w5,w8,w0,w224,w2,w3,w1,w4],[w5,w169,w8,w0,w2,w3,w1,w4],[w5,w8,w0,w2,w153,w3,w1],[w5,w8,w0,w319,w2,w3,w1,w4],[w5,w0,w319,w2,w3,w1,w4],[w5,w67,w8,w0,w2,w3,w1,w4],[w5,w67,w0,w2,w3,w1,w4],[w5,w8,w0,w225,w2,w3,w1,w4],[w5,w51,w8,w0,w2,w3,w1,w4],[w5,w8,w0,w2,w50,w3,w1],[w91,w5,w8,w0,w2,w6,w4],[w5,w8,w0,w7,w2,w52,w3,w1],[w14,w5,w8,w0,w7,w2,w3,w1],[w5,w8,w0,w7,w2,w16,w3,w1],[w5,w8,w0,w2,w16,w3,w1],[w5,w8,w7,w2,w16,w3,w1],[w5,w8,w2,w16,w3,w1],[w12,w5,w8,w0,w7,w2,w3,w1],[w12,w5,w8,w7,w2,w3,w1],[w5,w8,w0,w119,w7,w2,w3,w1],[w120,w5,w8,w0,w7,w2,w3,w1],[w5,w8,w0,w99,w7,w2,w3,w1],[w49,w5,w8,w0,w7,w2,w3,w1],[w5,w8,w0,w7,w2,w6,w3,w1],[w5,w8,w0,w7,w2,w6,w1],[w19,w5,w8,w0,w7,w2,w1],[w5,w8,w0,w2,w3,w112,w1,w4],[w5,w0,w2,w3,w112,w1,w4],[w87,w5,w8,w0,w2,w3,w1,w4],[w87,w5,w0,w2,w3,w1,w4],[w5,w8,w0,w2,w3,w25,w1,w4],[w5,w8,w2,w3,w25,w1,w4],[w24,w5,w8,w0,w2,w3,w1,w4],[w24,w5,w8,w2,w3,w1,w4],[w47,w5,w8,w0,w2,w3,w1,w4],[w32,w5,w8,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_9 : LevelN true s32_T 7 s32_d_7_9 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1085 [1723511130890156443,16086209275843442997,16086244201438818323,6043815257049201491,12322198202620037884,17567192212167152607,18035690270093202749,14323715661333913368,11294112178199052726,1090139544728172489,8954356585043541490,1115903957885908092,2377429873850183906,6070275198838078588,17538210963603277839,4463270127964058941,13749153973688797958,4465335571098497214,6214391770630347574,4463270123780028507,17898395121292802150,13302309626367153725,9275645447607041525,13131922249347227483,795762932044754779,798331191657733019,17864607908610957067,7196536613927515264,1674759016913678527,803679166893341675,13741454290113853531,10769196372499840499,16135050623232271327,16116181816493840483,5041625711211576419,4465761443190301663,17974956309718785989,10625081437442761277,8133479307205873561,16111974672731340484,11036058173067623298,8902344376324668914,16091971846619968907,4268143282631585907,4463316499152182087,13203979254890149287,16958506400847328223,4268143282631586277,16092987912380685127,13045568422788378995,6515137956354400946,6173065834649050091,6142914775502336546,12876411430532985013,2502517845476816816,12804219395101684267,13453407790835645309,17415665142278959794,10050881246715696957,13677277997842533243,1965604889068417465,7058863671207654427,3746076460673125277,17488087769586281436,12370025048090597181,2498128424356240219,16084674173179334834,4466649245036885123,18208558092526734168,2899751574448367421,4463101379129994348,17874729521592822616,14180447415314685824,17854459989521811399,13598562670983712257,2356134538426959820,3115479657525756895,4465771188191963964,795842976711428984,3737947057256235999,14533924396464619004,11518800200016908979,18280319454124815803,4463314290648769069,829293385580743584,16120702978761995791,2158596158078114947,14714350466038599601,18282437313374663155,18051517249952208957,18411805863344859197,13948738078434593085,14182842238198739907,18180464721170253023,14186269216421216735,4467505820734571743,10655239907500309699,16283138146474786228,6988834416763993631,2236893996360005135,17518969509811785203,7583484663657865056,1084093442251693835,16283208516024266934,12863893054932776463,9502556082081611954,12334791219075366394,16080995037784806367,7875867957820377731,9358336500731706733,16374518164973174265,16129991661886981087,11808430792421498515,16073728303628303856,16076229920862699395,17304150140243538595,1529603131222995064,4463930734938465247,11808291154538258313,16977061926378552824,2069857807254730219,11834880501490048785,4491179313134805983,16080452094961597619,18211011941160057235,16134776774593592109,12961353396683323683,12804824229492948144,14902075882781383868,1282287617627847861,4270502139202645489,12195171182429355507,12889244650463728607,6246738408800999836,13310316908502553899,17854287019402811575,3405811083361872653,12804773556950180831,12948895411829298675,5959024522432286193,6193491684357593941,6159652502791698357,13069194653628246735,4259027813280732083,4464569158060061663,6870738566612014426,12878413349826459589,4464722954943157856,1005565323293717765,6193952124344251515,12877334009457498053,13074709160912048306,4464569125711855090,6149092506475031383,6191137111855278891,8454935546063938015,14220014528052322116,4465692813991062775,12267226483997879194,816682840183858613,11091053501631577589,4933015153063551455,38233]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_10 : List (List Nat) := [[w5,w8,w0,w2,w6,w112,w1,w4],[w5,w0,w2,w6,w112,w1,w4],[w87,w5,w8,w0,w2,w6,w1,w4],[w87,w5,w0,w2,w6,w1,w4],[w5,w8,w0,w2,w6,w25,w1,w4],[w5,w8,w2,w6,w25,w1,w4],[w24,w5,w8,w0,w2,w6,w1,w4],[w24,w5,w8,w2,w6,w1,w4],[w47,w5,w8,w0,w2,w6,w1,w4],[w32,w5,w8,w0,w2,w6,w1],[w14,w35,w0,w2,w3,w1,w4],[w11,w35,w0,w2,w84,w3,w1,w4],[w35,w0,w2,w84,w3,w1,w4],[w165,w35,w0,w2,w3,w1,w4],[w11,w35,w18,w0,w2,w3,w1,w4],[w35,w18,w0,w2,w3,w1,w4],[w11,w35,w53,w0,w2,w3,w1,w4],[w11,w27,w0,w2,w3,w1,w4],[w11,w35,w0,w152,w2,w3,w1,w4],[w91,w11,w35,w0,w2,w3,w1,w4],[w11,w35,w0,w2,w6,w1,w4],[w19,w11,w35,w0,w2,w1,w4],[w14,w42,w0,w2,w3,w1,w4],[w11,w42,w0,w2,w84,w3,w1,w4],[w11,w42,w18,w0,w2,w3,w1,w4],[w42,w18,w0,w2,w3,w1,w4],[w11,w42,w53,w0,w2,w3,w1,w4],[w11,w85,w0,w2,w3,w1,w4],[w11,w42,w0,w152,w2,w3,w1,w4],[w91,w11,w42,w0,w2,w3,w1,w4],[w11,w42,w0,w2,w6,w1,w4],[w19,w11,w42,w0,w2,w1,w4],[w11,w5,w0,w56,w2,w1,w4],[w11,w5,w0,w33,w2,w3,w4],[w14,w5,w0,w84,w3,w1,w4],[w14,w5,w197,w0,w2,w3,w1,w4],[w14,w5,w53,w0,w2,w3,w1,w4],[w14,w11,w5,w0,w2,w6,w1,w4],[w19,w14,w11,w5,w0,w2,w1,w4],[w165,w5,w18,w0,w3,w1,w4],[w320,w5,w18,w0,w2,w3,w1,w4],[w5,w18,w197,w0,w2,w3,w1,w4],[w149,w5,w18,w0,w2,w3,w1,w4],[w5,w18,w53,w0,w2,w3,w1,w4],[w11,w88,w18,w0,w2,w3,w1,w4],[w11,w95,w18,w0,w2,w3,w1,w4],[w11,w5,w18,w0,w2,w6,w1,w4],[w19,w11,w5,w18,w0,w2,w1,w4],[w88,w18,w0,w2,w3,w1,w4],[w95,w18,w0,w2,w3,w1,w4],[w5,w451,w18,w0,w2,w3,w1,w4],[w452,w5,w18,w0,w2,w3,w1,w4],[w5,w453,w18,w0,w2,w3,w1,w4],[w300,w5,w18,w0,w2,w3,w1,w4],[w5,w18,w0,w2,w6,w3,w1,w4],[w5,w18,w0,w2,w6,w1,w4],[w19,w5,w18,w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_10 : LevelN true s32_T 7 s32_d_7_10 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1162 [16098976650820795893,16111286385561393331,12339288650178844531,13492211298196027769,16103864075196644849,14220051481556769699,1953272571029074871,7824289581235664187,1006490174852215775,7375395267907149707,12961336903865892693,13308382206930680919,16135084627549467057,10019938184516620483,16101872547907493756,17852765761924518083,10575542121949133581,17680768638794987884,6330721833697140586,9745213978051889093,17680467892387909109,14106363779269073981,6146355733617905143,14645135808073782763,8943091103003489247,10907359254857494751,11172858676530509719,17680768638342003093,14364428783842484156,17696681381558350919,6324565309633895181,17972797747760627486,16103750889354365757,17822807745287770547,4464605713600575293,14959246393592091915,8968244923425177085,16092139782346432324,12745093546961621955,13898309320597673930,840660962058898346,940031911656488207,16071951847878111455,12397014955541264067,17786325215843738591,10168994740960485329,10146804267853854859,15037720161935132463,18234980612195722966,13885109846845872848,4682174669697859071,18428934235113563151,15118778286909384973,13264857856432591041,10054488138014539253,15870118580124945324,11578956056756071596,14614459034539979791,12400166727977715850,1102251877019672334,9817580272496872365,6582990711608543631,11258432955434793023,4466660296147991839,11660341308404333276,15267126930440414175,17569632154767146481,16099592368950299965,16551682868522120994,17705260730204110320,800979630090591549,17703855457144832250,4465336266500328765,2097952014789400029,17082059841887716319,18353404193723465201,4463329712615143181,1107521871672053666,14622040017990401533,13742272867132501166,12665211893237693950,16135366389162638607,13070536751171105904,841115343236546254,13141698217520794638,13885922222065561780,15266933407542538946,16072338867012582910,16071952252282831075,12738345663303747171,17357093668392514999,13166421617797967421,13527604601316663472,7367309207118840004,13429239260869758476,13718491604525823163,17908758350178662069,4463320878135895581,13165778996453170974,9755886734179781478,17862366324561534856,17777040044003593789,13441806584949481021,16092951275405964475,7302109873866981075,7943770212906622795,9096696582339775307,7196569745655848789,14248894396222100824,14899413652280358229,4464957015594063269,14511687940683025246,6654459736231900613,8455320723507571557,13014448871057601291,813950996060222800,18104664792201476778,15191986443195036683,656948516194356034,14042430122088140299,2025682146664791537,340665843306920955,17720290023360218157,16121915105257442061,18428399681793817746,12118621327481108269,10151665303430357983,15267057867498381244,16193680779567300543,17357080650771807728,17572798622159003504,7783309844241432498,17572795577638943338,3692373973544258243,14162732005630196299,10528841931634458097,7196505080666972011,17787953948514973114,17921579880850384685,17387903375741271101,4464742748938565421,16139843316204090822,15437776231270913507,16072797914158394460,9829983649598927587,13144718009508749163,3310366181499321268,1012366801425850308,8866475507025638367,6615185586468937644,4682070049164832603,6583045091342590991,7196723814758277036,7634691599635638987,12739214042875163578,11870036878792980915,1949122197082857243,16103302112795642443,13203212118599269619,16077005411541311297,18044348054624718852,3310595562733735741,8215936881351195639,14647042160870932404,3480718887156972305,7196747541242971359,18428647232765657852,14105195074173139842,7490576276216464313,11033748420337465962,14646182854049410545,15437759473870699281,4215534655]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_11 : List (List Nat) := [[w11,w5,w454,w0,w2,w3,w1,w4],[w299,w11,w5,w0,w2,w3,w1,w4],[w11,w5,w455,w0,w2,w3,w1,w4],[w177,w11,w5,w0,w2,w3,w1,w4],[w11,w5,w53,w0,w2,w6,w4],[w11,w190,w5,w0,w2,w3,w1,w4],[w190,w5,w0,w2,w3,w1,w4],[w192,w5,w0,w2,w3,w1,w4],[w11,w5,w169,w0,w2,w3,w1,w4],[w11,w5,w0,w2,w153,w3,w1],[w11,w73,w5,w0,w2,w3,w1,w4],[w73,w5,w0,w2,w3,w1,w4],[w143,w5,w0,w2,w3,w1,w4],[w11,w5,w51,w0,w2,w3,w1,w4],[w91,w11,w5,w0,w2,w6,w4],[w11,w5,w0,w2,w3,w106,w1,w4],[w5,w0,w2,w3,w106,w1,w4],[w127,w5,w0,w2,w3,w1,w4],[w11,w5,w2,w3,w25,w1,w4],[w24,w11,w5,w0,w2,w3,w1,w4],[w24,w11,w5,w2,w3,w1,w4],[w47,w11,w5,w0,w2,w3,w1,w4],[w11,w5,w0,w2,w6,w106,w1,w4],[w5,w0,w2,w6,w106,w1,w4],[w127,w11,w5,w0,w2,w6,w1,w4],[w127,w5,w0,w2,w6,w1,w4],[w11,w5,w0,w2,w6,w25,w1,w4],[w11,w5,w2,w6,w25,w1,w4],[w24,w11,w5,w0,w2,w6,w1,w4],[w24,w11,w5,w2,w6,w1,w4],[w47,w11,w5,w0,w2,w6,w1,w4],[w5,w0,w321,w224,w2,w3,w1,w4],[w5,w0,w321,w2,w3,w1,w4],[w5,w126,w169,w0,w2,w3,w1,w4],[w193,w5,w169,w0,w2,w3,w1,w4],[w193,w5,w0,w2,w3,w1,w4],[w5,w126,w0,w2,w153,w3,w1],[w192,w5,w0,w2,w153,w3,w1],[w5,w0,w322,w225,w2,w3,w1,w4],[w5,w0,w322,w2,w3,w1,w4],[w5,w67,w51,w0,w2,w3,w1,w4],[w66,w5,w51,w0,w2,w3,w1,w4],[w66,w5,w0,w2,w3,w1,w4],[w5,w51,w0,w2,w6,w4],[w5,w67,w0,w2,w50,w3,w1,w4],[w5,w0,w2,w50,w134,w3,w1,w4],[w5,w0,w2,w134,w3,w1,w4],[w69,w5,w0,w2,w50,w3,w1,w4],[w69,w5,w0,w2,w3,w1,w4],[w143,w5,w0,w2,w50,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_11 : LevelN true s32_T 7 s32_d_7_11 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1125 [818391843175807850,17572824382458635193,6594127040589024163,16083684727149671179,11588851780764431603,13315108578762416042,16083443051905622257,8999949026694284787,18157260856287427183,18330740910038236313,9637531538613734944,5830119413796560683,4268017315518511995,6143386755303454619,4467207261451652651,13046519014052550134,826889590944389047,796603919348611899,7708848696855956292,7325859841301757429,16078454652745664918,6052916312698999155,15266966472001576939,6568286708844871163,16769158570409217528,2500256986567822832,13002934150311385867,2025682134305096113,16139683966896731103,12747633048514705924,8768985322709563312,12803932163993910027,16190935211665801393,7060736822203855856,8092405244086842911,5616533758008755423,17775742894704725168,7740489557974113597,14683136739778883615,14686167701562580811,13533229881914506747,3118529401718699358,1006756520701900117,17674163375303259611,17500774789802751392,12804773556957009165,12804777571310570995,13742652165345465265,16078426081437896936,1953246894623931652,809305476928572219,7376534159676402517,12877890351724224267,16957472344403880818,13054543386709348533,18280356535338751314,13104082890630977341,16129692601722561202,16957555895536418803,7680112857181109189,16162844424815005169,5617804989975694839,16115751846341794288,18352414482624892948,17370750955107477309,5617603827951804493,2011716998921962976,13210561242977778702,16095497920989152606,8592300533537005060,1814375976321855158,17561188947396452113,16085516172960463629,16139509064768246804,6177913736429262707,6096877288833736554,8349405488366294239,7376533978211126424,17315767929147658975,5458574813582432117,13889347452655844852,16121855033449176923,16957558212352929984,13569712865235602581,17720351266887024863,13157578632723779917,8592953797559412318,6445740978004037108,17679942173888216757,7681103707994528045,815920938369437169,2501009301896399739,12950060195203732011,13067956328720348275,16081064298427011772,13237502673839414387,4285652373917608743,6180977132225382203,6515142635658928107,8164457342620001771,1504014619835306357,7375395267890469559,15516893989610593365,5458363827608686874,17508621335694142292,8902344375790144307,12838496965652884363,3743405032343546666,13002934151385619211,14685019761084678577,1503929862780345387,17330941145876491176,1504056664573484897,17472695180761032890,11178509466216377185,9502385970267534263,16582209014050441904,18140866534771376576,16259888476189256699,1275329750707674691,1746824999018053915,17948216573747336415,17475056437647491405,16073995713844867405,4819205513844486692,17815663040635079454,17344247131242624543,14205724938276190269,17357076063103466700,13196305756087593997,3108059069621236659,1091765345841195787,16138435929615630521,17849776189514577444,13238653120072614477,16078655699792903671,4415563086173483440,15862437316448423451,4435230954733232092,4731994206419690719,16083469332491512640,2852]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_12 : List (List Nat) := [[w5,w0,w2,w50,w6,w4],[w12,w5,w15,w7,w2,w3,w1,w4],[w14,w5,w15,w0,w2,w3,w1,w4],[w23,w5,w15,w0,w7,w3,w1,w4],[w17,w5,w15,w0,w7,w2,w3,w1],[w5,w15,w0,w2,w16,w3,w1,w4],[w5,w15,w7,w2,w16,w3,w1,w4],[w5,w15,w2,w16,w3,w1,w4],[w5,w15,w0,w119,w2,w3,w1,w4],[w120,w5,w15,w0,w2,w3,w1,w4],[w5,w15,w0,w99,w2,w3,w1,w4],[w49,w5,w15,w0,w2,w3,w1,w4],[w5,w15,w0,w7,w2,w6,w1,w4],[w19,w5,w15,w0,w7,w2,w1,w4],[w5,w15,w0,w7,w2,w3,w30,w1],[w12,w5,w0,w2,w16,w3,w1,w4],[w14,w5,w7,w2,w16,w3,w1,w4],[w5,w0,w119,w2,w16,w3,w1,w4],[w120,w5,w0,w2,w16,w3,w1,w4],[w5,w0,w99,w2,w16,w3,w1,w4],[w49,w5,w0,w2,w16,w3,w1,w4],[w5,w0,w7,w2,w52,w16,w3,w1],[w5,w0,w7,w2,w16,w6,w1,w4],[w19,w5,w0,w7,w2,w16,w1,w4],[w5,w0,w7,w2,w16,w3,w30,w1],[w5,w0,w2,w297,w16,w3,w1,w4],[w5,w0,w2,w180,w16,w3,w1,w4],[w5,w0,w2,w16,w6,w3,w1,w4],[w5,w0,w2,w16,w6,w1,w4],[w19,w5,w0,w2,w16,w1,w4],[w12,w68,w0,w7,w2,w3,w1,w4],[w12,w77,w0,w7,w2,w3,w1,w4],[w12,w14,w5,w0,w2,w3,w1,w4],[w12,w14,w5,w7,w2,w3,w1,w4],[w12,w14,w5,w2,w3,w1,w4],[w12,w5,w0,w119,w2,w3,w1,w4],[w12,w120,w5,w0,w2,w3,w1,w4],[w12,w5,w0,w99,w2,w3,w1,w4],[w12,w49,w5,w0,w2,w3,w1,w4],[w12,w5,w0,w7,w2,w6,w1,w4],[w19,w12,w5,w0,w7,w2,w1,w4],[w12,w5,w0,w7,w2,w3,w30,w1],[w12,w68,w0,w2,w3,w1,w4],[w12,w77,w0,w2,w3,w1,w4],[w456,w12,w5,w0,w2,w3,w1,w4],[w12,w5,w0,w2,w457,w3,w1,w4],[w306,w12,w5,w0,w2,w3,w1,w4],[w12,w5,w0,w2,w307,w3,w1,w4],[w12,w5,w0,w2,w6,w3,w1,w4],[w12,w5,w0,w2,w6,w1,w4],[w19,w12,w5,w0,w2,w1,w4],[w14,w72,w0,w7,w2,w3,w1,w4],[w14,w117,w0,w7,w2,w3,w1,w4],[w14,w5,w18,w0,w7,w3,w1,w4],[w14,w5,w0,w7,w2,w103,w1,w4],[w14,w5,w0,w56,w7,w2,w1,w4],[w5,w0,w56,w7,w2,w1,w4],[w14,w5,w0,w7,w2,w3,w82,w4],[w14,w5,w0,w33,w7,w2,w3,w4],[w5,w0,w33,w7,w2,w3,w4],[w14,w5,w0,w21,w7,w2,w3,w1],[w14,w5,w0,w119,w2,w3,w1,w4],[w120,w14,w5,w0,w2,w3,w1,w4],[w14,w5,w0,w99,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_12 : LevelN true s32_T 7 s32_d_7_12 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 911 [5362563072829864555,4777740731177134878,17808604371117769695,17302581601470751309,12759173909650036797,16433938386535063057,17370120956125704883,18002874713007497261,1132933641099002445,5619969925486064305,16081221440406413298,2157282357689580034,17348673988590268204,809516237885260605,14121321263990174271,5616993549156217631,17596935055487418354,17802572029000373069,17813108102417145649,3809828740944331597,11767333080536674553,4733355203743109599,359106123958378304,153116907455395039,18209972900961583027,18092118576405136205,17857299752543039791,17957223012304102429,17645047492035470157,2030556698311867504,17802690692292407567,1100037192503208816,17531933569803894257,17372627032722207671,12971578522878150973,1463089354359304257,14034024628843576719,8308565989469728195,15173717019103687391,17946907261404131571,16105802416764429389,1788936064261290610,6642239030932338969,17457323453869895884,13228161958021916989,8688533521866899633,13002934149659811595,1127771485869427729,17455382002537279731,4466639405359952655,1808699986300428185,8522181948070153420,1953208678064800991,14707009319028732148,4295373226188529612,14585589969894493340,18195632828631203020,10492859237251932129,11393985135005866817,15399567303905180801,16135322104997313783,17859142548641397651,16139825708919639325,854324988986915987,5617072050092735853,9502337026008145828,16124008438616509945,14145238277874577570,17889669310439568607,4962918745607443757,16070336591141555710,5616926477641445716,15284638514364354373,5617489428195702031,4257886463817706085,9605605524149212839,11669688357995339740,10447148551908807391,15195045422085496640,4112648184507223539,6146840447686539536,6115674822249075423,3499803149349506555,6115744386782453649,12719782264894729718,7867208358513663010,9004867018181369820,15505743924716067756,1128786073588446646,15552853339604173052,10100995977009438198,16128883363059512031,886397655718485588,13152900612049153528,9830033881339487926,17708680939865734507,9077900024634881325,7870891705826074493,5617067140555530109,13072393726412475414,14579523623499566451,16087932851488269517,4414006750761165412,16088632444607227103,18285094371130307940,16098353696278865485,2159035481691172180,11077181562542476141,7268661797753081335,1842325954053125186,233610876590956093,16086218013256245053,7268732892655180388,11257763471795293691,5618991386930331021,1264839383675004422,16072814070173835487,3310683188008076132,14468392131563064764,7268746361887967946,5616183700537888253,5619284431443090388,16451069664378019830,8421524556596579500,5138030433185254897,15474033264398371628,18000904578244363257,17392532689517225245,8421509001931375181,7665501357703765494,5616195601892580954,6306129682986371988,3791076793171400535,18211356659632255461,16126042081635280717,18258964140581237841,17542892542858688077,5616182934278894336,5899498975252859701,13422098031336878902,4848775395391721264,2176414192358453987,526356440667077199,16113113441912197855,13209584885556885108,1673957430721334768,11658087106895104455,3261081444487382806,649847682052]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_13 : List (List Nat) := [[w49,w14,w5,w0,w2,w3,w1,w4],[w14,w5,w0,w7,w2,w6,w1,w4],[w19,w14,w5,w0,w7,w2,w1,w4],[w14,w5,w0,w7,w2,w3,w30,w1],[w5,w0,w7,w2,w187,w3,w1,w4],[w162,w5,w0,w7,w2,w3,w1,w4],[w5,w0,w305,w7,w2,w3,w1,w4],[w5,w221,w0,w7,w2,w3,w1,w4],[w5,w0,w7,w2,w144,w3,w1,w4],[w133,w5,w0,w7,w2,w3,w1,w4],[w5,w0,w213,w7,w2,w3,w1,w4],[w5,w104,w0,w7,w2,w3,w1,w4],[w49,w5,w0,w7,w2,w6,w4],[w5,w0,w7,w2,w3,w25,w1,w4],[w24,w5,w0,w7,w2,w3,w1,w4],[w5,w0,w7,w2,w3,w98,w1,w4],[w5,w0,w2,w3,w98,w1,w4],[w137,w5,w0,w7,w2,w3,w1,w4],[w137,w5,w0,w2,w3,w1,w4],[w47,w5,w0,w7,w3,w1,w4],[w32,w5,w0,w7,w2,w3,w1],[w5,w0,w7,w2,w6,w25,w1,w4],[w24,w5,w0,w7,w2,w6,w1,w4],[w5,w0,w7,w2,w6,w98,w1,w4],[w5,w0,w2,w6,w98,w1,w4],[w137,w5,w0,w7,w2,w6,w1,w4],[w137,w5,w0,w2,w6,w1,w4],[w47,w5,w0,w7,w6,w1,w4],[w32,w5,w0,w7,w2,w6,w1],[w5,w0,w7,w2,w6,w30],[w22,w5,w0,w7,w2,w3,w1],[w5,w0,w136,w2,w3,w25,w1,w4],[w5,w0,w136,w2,w3,w1,w4],[w5,w0,w2,w3,w113,w25,w1,w4],[w5,w0,w2,w3,w113,w1,w4],[w24,w75,w0,w2,w3,w1,w4],[w86,w24,w5,w0,w2,w3,w1,w4],[w24,w5,w0,w48,w2,w3,w1,w4],[w5,w0,w48,w2,w3,w1,w4],[w87,w24,w5,w0,w2,w3,w1,w4],[w24,w5,w0,w2,w3,w90,w1,w4],[w5,w0,w2,w3,w90,w1,w4],[w24,w5,w0,w2,w25,w1,w4],[w5,w0,w136,w2,w6,w25,w1,w4],[w5,w0,w136,w2,w6,w1,w4],[w109,w5,w0,w2,w6,w25,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_13 : LevelN true s32_T 7 s32_d_7_13 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 1117 [13435609055445629643,3484507240025340862,13066314259312517067,17011745561988517375,16080661790303701867,259441156231658098,5616496112152736515,17857580713554867655,3105553840950343997,5958704399817881691,17929638838737228255,13210428846791002685,6544498474489680825,16081135852091322779,12920260461903871796,12731705000063065867,13284258867419489473,17487716006997835953,15195030028981231574,16072193631874334202,3553533738609801556,2355858261098572715,11911440768056437723,65106429573199391,12374408603833065755,16123816784362933007,16071786724393349444,4612231510315891666,5994293234384241715,11808417529556492767,2343242944677891574,12791594101704086239,5616697781498960690,16070115464273256278,15577378136119227811,5316267888183595743,2499514297448664917,10050780355246104147,6218891322877477109,2500436270354125579,1097500874870207019,3108523544598106960,5985380136559915563,5830119413828636687,7515927994990295931,1953246894613273429,16515741840333036859,4072717880779472562,5841194066326180575,7268666990752115499,1166440349936795126,8456139374160056577,1248256555751928354,7268684583077537126,5141274132908007223,17479278754258043741,17835626552729222701,11279350966695973965,16069292405989498644,9574485663746857604,9574402689825394171,3313469935413227549,5620109564065275705,15562274228438419432,1160044111145000757,17701018273373377305,16092573072776751181,18031838770609650020,6882871679036920661,4268058817840002387,395119078321362801,16961459814717584689,16089476864852515498,6882871688192455058,16515741840114933051,3833496441299222194,8278424512705680211,14944695726411708793,17821222970902072828,6133361745650321741,8175663066018480976,6224345330390996337,3311190597134445342,16103066677612437342,10607477145645568404,13528456758535568313,6608393834485187854,5619706046365559739,17501207289721577252,7587986905845034541,1953172477562915075,3459046002185535920,5618122746095547664,10727330374843380617,12876703015298466041,3809819979863527922,16084855517429059070,3692176672749861346,806719872664423923,8246710541835008819,12804142431300792499,12199673815146749713,14538793131853968691,6392781295393770327,3419603256881148597,8338222866221470943,7372590618520307003,16124872369303938683,12891062412346522736,17757330172961667748,7918137257397774669,3057590880366388239,16125505653768901482,18272475037525030032,4009949427307518477,10050655640700789471,8246997738133097339,4283981173176282610,3114324840263915323,3695289201145995051,6151739756844065459,13104082890631364085,13072610467818192370,8492396884222588862,4057168474121877291,13570391568142716402,11880308573059789236,17603460386243340130,10511232633459903549,4920033002943360503,5858604513845625055,17601405308188803295,5314591651056012301,1385536820940320243,17500809158979434263,1238738068546205493,15340186454514435295,12911244657894285109,400293834227]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_14 : List (List Nat) := [[w32,w5,w0,w2,w25,w1,w4],[w5,w0,w2,w6,w113,w25,w1,w4],[w5,w0,w2,w6,w113,w1,w4],[w127,w5,w0,w2,w6,w25,w1,w4],[w24,w75,w0,w2,w6,w1,w4],[w86,w24,w5,w0,w2,w6,w1,w4],[w24,w5,w0,w48,w2,w6,w1,w4],[w5,w0,w48,w2,w6,w1,w4],[w87,w24,w5,w0,w2,w6,w1,w4],[w24,w5,w0,w2,w6,w90,w1,w4],[w5,w0,w2,w6,w90,w1,w4],[w22,w5,w0,w2,w6,w4],[w5,w0,w323,w2,w3,w1,w138,w4],[w5,w0,w323,w2,w3,w1,w4],[w22,w58,w0,w2,w3,w1,w4],[w22,w81,w0,w2,w3,w1,w4],[w107,w22,w5,w0,w2,w3,w1,w4],[w22,w5,w0,w59,w2,w3,w1,w4],[w5,w0,w59,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_14 : LevelN true s32_T 7 s32_d_7_14 := levelStep_fast (nl := 996) (nx := s32_x_6) (decHints s32_P 570 [10431426719440428901,7416133805914999129,17601324769225749215,4340895186221816845,4925113761989189461,5285354928554642932,4465144543058547998,1006494887901978380,6515141535708607852,5617514917461989269,16075217198024810273,6157957431222060736,13168770618637440380,17684040706439463345,14178422051677208909,17502769450455862779,16124872368699963981,16116777393545148580,13069081869983655872,15217094326594958958,5451152859241050847,13898086370904903162,3687871306993936039,14930717954144072860,1270260880024755519,16370007927581523919,7034868258958166467,17397813531311471210,8302174597935227693,11278384631770101201,3714359125232733689,16093236535859447007,8938587486852762291,6825152131756503263,4465812572688590047,6096849416839591419,10923291388802410219,5617619577258172348,13590753107629699528,13384943581530511191,13066626137395544289,5666899747267731364,814572301447388996,3394374013033963332,11867471830647049727,16115210039512578635,4818751246340868497,3314071941264190961,18068686960308905199,7588001525026205682,2356565560427279091,2603987371279495347,1965604888889723700,13021229442098988059,13906006428079142071,12268080541847499999,13094966707162036811,17834500107856776693,12755284259723955021,16102635812421045748,18061546527893878656,17632921527427717709,16097752789755321165,13897974742111401776,13526715105424423867,17889106184350944756,17632924878116692029,13022474472097652625,15225441409535987188,3869963356902538562,18421093786004636383,3909932783847291725,17961163681101459471,10037951482799561037,4087497009026272123,7218693183179473475,3099632247510874995,901432265093163]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7 : List (List Nat) := (((s32_d_7_0 ++ (s32_d_7_1 ++ s32_d_7_2)) ++ ((s32_d_7_3 ++ s32_d_7_4) ++ (s32_d_7_5 ++ s32_d_7_6))) ++ (((s32_d_7_7 ++ s32_d_7_8) ++ (s32_d_7_9 ++ s32_d_7_10)) ++ ((s32_d_7_11 ++ s32_d_7_12) ++ (s32_d_7_13 ++ s32_d_7_14))))
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := (LevelN_append (LevelN_append (LevelN_append s32_l_7_0 (LevelN_append s32_l_7_1 s32_l_7_2)) (LevelN_append (LevelN_append s32_l_7_3 s32_l_7_4) (LevelN_append s32_l_7_5 s32_l_7_6))) (LevelN_append (LevelN_append (LevelN_append s32_l_7_7 s32_l_7_8) (LevelN_append s32_l_7_9 s32_l_7_10)) (LevelN_append (LevelN_append s32_l_7_11 s32_l_7_12) (LevelN_append s32_l_7_13 s32_l_7_14))))
def s32_x_7 := toC16 s32_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_7 : 807 = s32_d_7.length := by decide +kernel
def s32_d_8_0 : List (List Nat) := [[w10,w13,w0,w2,w3,w1,w4],[w9,w10,w0,w2,w3,w1,w4],[w10,w26,w0,w2,w3,w1,w4],[w36,w10,w0,w2,w3,w1,w4],[w10,w8,w0,w2,w3,w1,w4],[w11,w10,w0,w2,w3,w1,w4],[w10,w0,w7,w2,w3,w1,w4],[w10,w0,w7,w3,w1,w4],[w226,w10,w0,w3,w1,w4],[w10,w0,w2,w6,w1,w4],[w19,w10,w0,w2,w1,w4],[w10,w0,w2,w3,w30,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_0 : LevelN true s32_T 8 s32_d_8_0 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 734 [1294704322254175083,17374723612222647179,3314965083453518353,2171051040092631327,2519166281876317471,2967593943845357343,914778144212590398,80545958796730124,17920983432152614369,1320102120831814465,3198667545129659926,17590897227747787464,1315598931251391297,4753184502745145134,135440200768954219,423992517529448222,2163382590938955554,5425566220450233275,5456960528720808891,13525632257306114891,337805303762697140,453478939187526991,17578877879958417483,17816041380592792032,16178045731112177524,16149427974925386930,4469747527909358513,5410143989748728322,17633927357933832966,13476089824310704994,13020716086679259979,12690663392277148859,1511045107368799748,5404852506222327520,6592856131150512608,12333871875258073064,5862584756474946802,13285351379230774006,4826375263531057028,359369565510419909,12379082308660229096,5974189800573938635,8894198318840007263,9779480728935380472,16078345571881009032,7283940574930402544,5465101633928346719,14708719573896004600,13416036122867462593,6652634703324315583,17671704716889797980,9780385546437483751,71638141282793611,17334326376289925951,16321593035727167477,16759011446140036082,2172389110568790049,4476615551013167649,9259733444211056168,499917050085935998,9508525269453567055,5842609666945462016,5918521687318200799,5728911389201800111,1170910331554373253,6809971506483945502,17302372444767912934,4498673083622744242,7350157969248551184,10011891063015349857,10013223903060432401,12611768225440566006,11813469717388483688,2170223945546947676,9838030821070373344,13596171884588296315,2199079194469275892,5728721525624808672,1492462878849707653,16719024476054815920,4]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_1 : List (List Nat) := [[w20,w13,w0,w2,w3,w1,w4],[w9,w20,w0,w2,w3,w1,w4],[w20,w43,w0,w2,w3,w1,w4],[w57,w20,w0,w2,w3,w1,w4],[w20,w26,w0,w2,w3,w1,w4],[w36,w20,w0,w2,w3,w1,w4],[w20,w8,w0,w2,w3,w1,w4],[w11,w20,w0,w2,w3,w1,w4],[w20,w0,w7,w2,w3,w1,w4],[w20,w0,w2,w6,w3,w1,w4],[w20,w0,w2,w6,w1,w4],[w19,w20,w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_1 : LevelN true s32_T 8 s32_d_8_1 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 872 [8893355603828378573,1293214153760795597,2791341975526186514,17717269654212275998,3961105584239890717,17428963618153440143,16213414052568542278,8893337591013514757,3320861664989055997,15568195123226304006,7740559527879028608,16149365388246477821,3324060212194099153,5255930384547185121,16167377381304628962,12014027704873945953,12014033319704716907,4494982077856441963,16279217876641670752,6191125307528733025,12818954169986705131,10044828953105550244,6935087551382708582,12014173781034953318,12014033319704716907,5452253179647484267,1361879368307791339,13513978277727507174,845194204873800299,13520334652987191371,5432660573189704634,13306530555446891697,340765805701036676,3606806199107254846,5417275712714180719,13167321021765690554,5404354891307787963,11867161372452918454,845194212724460426,13520334652987191371,16186020255546346426,16098132220411090674,11575581773550979105,16553174931093172704,9825547653832476803,17486116924060474872,13973665493830050333,17350975986588904222,13001711361757729309,8064800060042836666,6595668682137713847,13455839513398917519,16959249461668068028,1377537224962224607,10041720435359058011,6571629222357491547,8017284714929556254,13434047601550565829,8295057578380094574,17706609049580801978,13296567530579450776,14902046743760526069,13268132250559905470,17072279247013845237,6595621834314284011,11753830766423949291,10033557661034448987,6593976271510207323,2808714940159211630,4746578483359775631,2162257068262840048,7000887083162189659,1158032920051475169,9801435170685344542,7544064200855411547,3316445245623285355,16097661538884041323,7016940693966774593,2767157775315110406,7485376300717581846,7018555894374228270,16185961688487825694,16170943151358000033,76767539916180978,16174942375093717238,99571686759931377,16961085066083045638,16216302402470350518,11664350175169244065,1377523005925014123,135211455420034284]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_2 : List (List Nat) := [[w20,w0,w2,w167,w3,w1,w4],[w20,w0,w2,w3,w30,w1,w4],[w9,w5,w13,w0,w2,w3,w1,w4],[w9,w5,w13,w0,w3,w1,w4],[w9,w5,w0,w2,w3,w1,w4],[w5,w194,w13,w0,w2,w3,w1,w4],[w195,w5,w13,w0,w2,w3,w1,w4],[w5,w196,w13,w0,w2,w3,w1,w4],[w94,w5,w13,w0,w2,w3,w1,w4],[w5,w15,w13,w0,w2,w3,w1,w4],[w5,w15,w0,w2,w3,w1,w4],[w17,w5,w13,w0,w2,w3,w1,w4],[w17,w5,w0,w2,w3,w1,w4],[w5,w13,w0,w29,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_2 : LevelN true s32_T 8 s32_d_8_2 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 955 [7545318730925219419,7377425447852596030,12271014177009485548,2744423243993078603,281012667959611878,7522721008154224230,16553130163085794078,13296004581309135026,13810933995636727301,6603087001732374436,12817279724487203720,5410149487150336005,9634009775253492918,9825594004535281080,1306725373549675960,4746683626403520542,5904981072348698297,16222565569063345954,12978808692539334145,15202166632627704802,13038124884386582574,4746531271787131426,16072200328244625597,16119783298170158913,17978614950997064064,16069042454159888820,16119783298170157440,2157523640309131648,16083794560891870997,17749213819420931153,11805117340677405,8054389685934595851,8007067303242829853,831831088357764367,1662397748898130827,121626876871684411,13669182100756869296,2167324618634868413,6855639078293385696,15783950240977071648,423621069077144075,2169163145775246110,221545124527673659,2157525908053406512,16089612989408403717,2157524689335178081,2571861823706567429,11183282510968787473,16073682496942135795,5316996468609061201,2157524895493609151,7767982661952410389,3458794329663581107,11473398351992653808,300946503627567110,1007259164016378654,167159852473376680,2306435647780214448,16085084370420040224,17294667040131103841,16158972831642694941,16120650240022776817,3458820940547231329,14802150459778833392,5845094177960668172,1665751809063099291,1407928623300768223,18066957026607498033,15231700648762230045,10087144762779630041,16102371950946360987,8205353041155242097,904005794711150073,913118757533756539,12397326732662322975,2205545613474180108,15833514444000590239,9358264097195261119,2002725019087658864,13382290022951191007,6848284601407371961,18211637285424323026,14675997171117890505,17906838915955542955,13439268631872247837,16073010310792263145,12838526253073349761,3679785807999084985,12397473044385624832,17749212918269276207,12485699964999021597,18157306562494980013,13218592238491034079,5899464947089142249,17996245433389161974,18070606375269894429,16072374743370246429,11181201069264319377,3142346272102587179,12499056730411051931,10511250424193592635,5229205953623882567,13892127973176369051,14091670927084548298,13456984044805868224,4746543976229749481,18076000374459014651,15852600029989550365,14614685268712538011,17950778231857729457,18093807372259499675,1006191582277250555,17775908662848482296,17776235623995340813,11465653931882575885,9736203914324434734,16129675012380621471,16077289786181626257,1160769867745375649,122974]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_3 : List (List Nat) := [[w5,w13,w43,w0,w2,w3,w1,w4],[w57,w5,w13,w0,w2,w3,w1,w4],[w5,w13,w26,w0,w2,w3,w1,w4],[w36,w5,w13,w0,w2,w3,w1,w4],[w5,w13,w8,w0,w2,w3,w1,w4],[w11,w5,w13,w0,w2,w3,w1,w4],[w5,w13,w0,w7,w2,w3,w1,w4],[w5,w13,w0,w2,w6,w3,w1,w4],[w5,w13,w0,w2,w6,w1,w4],[w19,w5,w13,w0,w2,w1,w4],[w5,w13,w0,w2,w167,w3,w1,w4],[w5,w13,w0,w2,w3,w30,w1,w4],[w5,w8,w0,w2,w29,w3,w1,w4],[w11,w5,w0,w2,w29,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_3 : LevelN true s32_T 8 s32_d_8_3 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 1001 [8579660118846318246,17371072311441208242,14538876548920996121,2441418419217784649,3674991384099492642,1232281030159627163,2467434607346914097,12032478677351543089,14155855652596081062,1277084927078123977,13523097130944770225,1953193209781606074,15276947708882039216,13399338150451495634,3612482890440359357,16085084370420041712,17308177804172462241,2467417015160864780,13490519056665743664,4815144051061861306,15852070203044245936,13284352481857417216,13001806348734486197,12876550060414143993,4176185621609624249,11203949186189465051,17003831333116324763,17424183054114426523,5184487815365828473,11185246829369483163,1941244523845025550,7722812360954601323,5736349302128951583,5184487815365898799,2079251389594581147,10127676754988043084,2025506693481995196,12817010278721158923,14760192459111160709,3110613619204169504,17941705119878556571,16337293296883604914,17996263025576254960,2157630900638297932,17938438701205020571,16293462568452341663,1271886463995226545,8003232007858146667,13483200775684846364,8320186670754083295,33552369094179607,16112058804123930139,4517637351883739297,2026042640755044831,2158088515231093043,16085084429998756396,12695982911342580673,18138959942968180587,18135996867794680711,18138387940873845639,13970011070660678023,8943575747564150260,11236510764379529331,10966150872176910144,79408862509111343,2159689185876705553,14916973227728297884,3096276983247478272,1225278289319231504,17314919461129424912,1418934303472083052,13409764717482610846,12794972194724700006,16098994294976220662,16641329595835396496,12042044868698767361,2159832234167271903,12618539076884995865,423720024159503345,7767982654575982110,17984068993157820691,8588614840748316995,1268655186323818948,2391750323438045681,1373900325865591585,246516464073016760,16088041137511659248,17518191045691523009,11186995220267156314,9003811590706506539,15122865249244225011,221541697931194422,8644290267340342991,12360897460259225451,4674521302648456632,3071362024751743939,3536411663587287723,16912601954994827267,13024604614593002928,6455131871665965754,13078238550920293579,13167606890776146882,13165904833703540720,13461786072725987808,3108058972733419696,4326604657285868299,13284353054093409291,14106646986878202037,13889019445973860532,804944894756958392,1082248604459]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_4 : List (List Nat) := [[w5,w0,w7,w29,w3,w1,w4],[w5,w0,w2,w52,w3,w1,w4],[w5,w0,w2,w52,w3,w1],[w5,w13,w0,w2,w3,w1,w4],[w5,w0,w2,w135,w3,w1,w4],[w44,w9,w5,w0,w3,w1,w4],[w44,w5,w8,w0,w2,w3,w1,w4],[w44,w11,w5,w0,w2,w3,w1,w4],[w222,w9,w5,w0,w2,w3,w1,w4],[w9,w5,w0,w166,w2,w3,w1,w4],[w223,w9,w5,w0,w2,w3,w1,w4],[w9,w5,w0,w83,w2,w3,w1,w4],[w14,w9,w5,w0,w2,w3,w1,w4],[w14,w5,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_4 : LevelN true s32_T 8 s32_d_8_4 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 900 [18188909060792515691,14317471110157992578,17567028999831668403,12897497888138976541,16413596699060199725,3151994035666832417,12961498335061682978,18193253034526949318,2162257287467199371,16085850077376834411,3102483349694719632,17564566441673417183,2462109801680616535,4256941171701326514,1306606957883293809,7739732787877420560,13155260163246428383,17429526501302799862,135562034541616983,2166251075040567838,1294704322254175083,1432727382688492427,2386744052427120670,8159136802739871518,3102587618060251136,16214634188016135067,6777945898159382017,7727656714246730208,16252204057149271419,17501635125642468865,16483936364645006877,6781845727415767728,2153330997447499340,12689736405441657623,2467418308813660161,16286693979372052959,12734826107455282682,12758428492872360486,3521651130419256816,7760561936086867483,10240607072590442719,9358583448768417547,5486724138285292459,13382933044373105451,14324461234945702330,17639105378291862710,7886637164114173469,14178528854677367661,18066719728640637620,13026291592962577255,12618607505646156474,9924158746785008310,836293526719191836,5547181899435840779,1041171332152961835,13988678267015969999,7875787440277098801,14316692574189788269,4600061642728780004,3459630778410930539,12760573991708474803,5815445213869714960,2157524435715694069,16085483576780468511,5316996468609064257,18260758512006263263,15284638869808550763,12911823512114639329,3557595151921700669,30188013844693777,12899207717257605168,12685438022107389757,810702772190237696,792790893172592863,13451038228788146176,4815144072758631947,5738987741914203139,963161108717050,153177227015619075,932772053931733267,67305436883131888,18301797015615114032,2157418509178178315,12902863441280044031,50419402554413328,854288855874079488,15041828202176318221,16072215720655450298,18280305216474626801,1012097283466936365,17654919624611531548,13187347907886145581,8899163384456460472,11542149464682597243,207074807546315487,16127440790278615996,13763809681413209602,1359806909329224113,805259502088467521,17353145371419479307,3241232791908461654,17343855567879199501,12903621123610714413,15842268737075986352,18094613503449804043,7002522457032547100,427198831360080891]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_5 : List (List Nat) := [[w9,w5,w0,w21,w2,w3,w1,w4],[w5,w0,w21,w2,w3,w1,w4],[w9,w5,w43,w0,w2,w3,w1,w4],[w9,w57,w5,w0,w2,w3,w1,w4],[w9,w5,w26,w0,w2,w3,w1,w4],[w9,w36,w5,w0,w2,w3,w1,w4],[w9,w5,w8,w0,w2,w3,w1,w4],[w9,w11,w5,w0,w2,w3,w1,w4],[w9,w5,w0,w7,w2,w3,w1,w4],[w9,w5,w0,w7,w3,w1,w4],[w226,w9,w5,w0,w3,w1,w4],[w9,w5,w0,w2,w6,w3,w1,w4],[w9,w5,w0,w2,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_5 : LevelN true s32_T 8 s32_d_8_5 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 990 [15842444865872661804,17428811939504578347,13326678234544855504,207124951379868860,15474322955087953332,15803990900850279679,9087695322454371762,11522732406562556843,3459662900101307168,11614217985385761547,3224909364550687707,3209673982102809613,15189160772288318843,3174241747465215472,13056180712083631307,2157975376313037501,15698724628755884948,18211641080965836281,3310465543053181485,15842304334539496226,16085623373454058207,14635514911868810274,12971176009647972123,13599389534966692317,2512761044958313914,2512900615715302904,1269784294824734138,1359886743422350263,1399490748741450130,17571694447034442286,13992107065219199533,4268026734377898289,4257890325477614194,17983071896820216590,2458427408897532205,4445950046921093426,1230345886590903007,13522826521732850399,1946730611304166112,1360014232760741915,1369695583060612799,3026175816824455985,3665651921091245024,151744706537205249,15191768199138552754,13677629993538748482,2163614572001504752,229986423937184290,193523489914291,13259441741647249411,14606233263927166389,7812756177784879603,12875987836651375484,8017251584479509938,3665890355566214582,12837003721772624117,4175031137421431101,13672278359778910123,18283980961654975984,3292325641371751213,13267800400708971307,817849300532561333,796621510532664204,13825998864125190107,12835854921659494576,3679776258939432432,16191724146910081792,12911240610406511040,12732283469372863199,16785675233145303277,15789059410284747675,3314008391517350875,16425240257923738482,3310355248999173410,3665898408409948115,16081843610798271999,2458404513237546802,153926276898365729,2894703012171743505,16081187872908958498,2157525427013939522,15843414930908897119,14560946677668850446,13894379811802104018,17432784140066935058,4818609906038805549,7218695445307207155,16132507328776953819,13821506794283860018,17889105935925637613,16078460086363657261,15289141299881311042,1027629796984295899,17934165144315681755,940556046582285613,15842289107626764395,966881301890849579,16274720268572557793,2163382590950284801,3312242616913980070,3831986087156118293,4268026734361130867,1359876191178196851,7781493454108752277,3509167348473994163,7290750918951457503,16086314787804483891,5971559470211275586,7759756245305721111,17298632638965197183,17965667626629148886,1954007239700227373,3311288058015494171,17951903513933176656,13517549579148439853,13517549539926477183,17336602064716504579,3313614544391180758,16069957473277239253,2243348086294184242,1225278234807184882,2247596385056861680,2162118006038257458]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_6 : List (List Nat) := [[w19,w9,w5,w0,w2,w1,w4],[w9,w5,w0,w2,w167,w3,w1,w4],[w9,w5,w0,w2,w3,w30,w1,w4],[w110,w5,w0,w2,w3,w1,w4],[w111,w5,w0,w2,w3,w1,w4],[w5,w43,w8,w0,w2,w3,w1,w4],[w11,w5,w43,w0,w2,w3,w1,w4],[w5,w43,w0,w7,w2,w3,w1,w4],[w5,w163,w0,w2,w3,w1,w4],[w5,w0,w125,w2,w3,w1,w4],[w57,w5,w8,w0,w2,w3,w1,w4],[w57,w11,w5,w0,w2,w3,w1,w4],[w57,w5,w0,w7,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_6 : LevelN true s32_T 8 s32_d_8_6 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 931 [16212976118566818737,12290569306762077873,121597320652265067,3418564126784290843,11686273766086750097,16260543282941058923,1006196698150280707,3665681619431649705,17501484229025796858,7328964208612201517,835720059850891025,11284973086009947033,13823430847370542516,1374425488177798966,1238493278164357651,7998539953733832979,2751123517114340367,4847612570799320563,987047796120689412,12898326303123429040,3311102498623905584,4818810927979889526,6242959128342542,7545371503257398787,12963395001207992699,4907588461448870771,16587649486768451059,16219184030529218326,16092933967554289265,16264237625479428706,6231682141788384881,4294102763789781899,6368898373737222841,5148660265049739858,13179352700748569412,16083315371182268030,3312712293205637922,7124573544472766918,13267116212819009181,8752075953886616453,4292971350462245691,7807369710212396441,14280344119258224581,4294153854713487257,17739103460756256014,8277605317451796969,3356982356001330576,12949844739612611295,13303460535430923379,3311584272241220485,10570715493986309542,6595901647055877406,8462792914331395512,17687170048774843893,1522816012626380589,16337250752837411551,6281943548680862032,13992104742117339871,4257900080895316241,1809906763118900494,7473313909228900629,12763586593526572683,8591587930653408019,8587787538306020420,16707495766677738165,10893632833912249921,16650624957434172391,7473313909167234625,3141232283763271307,16083475718472438713,8277385844262599970,8607876776396513114,4734439088343725883,2205482747078921844,9634809555395756775,14237434428466615017,13089332515992861782,6661632063612491166,5316996836303125367,6473693501202192651,12877826716356671897,14238558712435020722,11224531961671507793,12589433624258994873,16658235650848744874,13014448853914368919,10779806309904463248,16093427526201096345,9430352176048111474,3460195056319147505,7668349095132408729,2895234784895783258,8277353425816908043,5316996836302985629,2588119665840609]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_7 : List (List Nat) := [[w76,w5,w0,w2,w3,w1,w4],[w28,w5,w0,w2,w3,w1,w4],[w5,w26,w8,w0,w2,w3,w1,w4],[w11,w5,w26,w0,w2,w3,w1,w4],[w5,w26,w0,w7,w2,w3,w1,w4],[w5,w26,w0,w2,w6,w4],[w5,w164,w0,w2,w3,w1,w4],[w5,w0,w63,w2,w3,w1,w4],[w36,w5,w8,w0,w2,w3,w1,w4],[w36,w11,w5,w0,w2,w3,w1,w4],[w36,w5,w0,w7,w2,w3,w1,w4],[w5,w15,w8,w0,w2,w3,w1,w4],[w5,w8,w0,w2,w100,w3,w1,w4],[w168,w5,w8,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_7 : LevelN true s32_T 8 s32_d_8_7 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 1004 [12716964181316369339,4271453415659405825,3459239618808333236,12372288346422215391,2180552374769879739,2161867505212830176,5336189976430117348,17933404463661621471,13020434418364344365,5443630085913632679,13533801523145376479,16111678183179467730,9430441060027478914,1964773693552543563,4560920167674954164,5450681441643547567,4489845695549414906,2215146691560227980,9430331202465420772,12374408927913758285,13023644929865742143,1975984208732074673,6089675574567791724,13898877953012909465,837596678519126999,13169724683620724208,7835691802950090977,3314511745304591374,14321889778310364425,4120224842856135606,13672350107580713915,15191847904676614879,10078918386469942338,14468034184728655963,817849013304934859,10127482569150414091,17927634860978134795,13500531335651678509,3755448206072196026,3761764827078516532,3612450092393992927,12912668203387727344,11037754925247048498,229103250081223391,15279547849648320512,2162857080162108114,14356019151909053,50371626824675812,16265396174933227770,16445812905788575808,1382024546950327795,16078116816373543908,2373600610579662226,12086457136058146368,16149419946030054283,121626885522959281,32716259274785794,12954936324810015152,16460408092043193138,16077021627524521473,5683615163982148048,12084488534190317598,13430566113012042635,12271088850382131108,1976002565164051421,17137854796774191999,14496507357908512242,8370553373264388899,1964049118611063732,4457951452999834340,12103362818284195812,3313165774361119359,3110823773534262745,15967213753862896605,11736100021498402831,13169005005735013700,796693464108188081,14325340885238930909,4734041545161694678,9634809404119001899,11051432022275526155,15037768404297306293,12734677863718530557,15306096792402179259,12988575808715244242,13898310905681477072,10222565086158971064,8803960316741835611,16112241139700507359,12911878480146336914,13523099818231935202,17346914690343666938,900697323973165,4815144107633910495,229684530955530672,913118411674353715,11592155017745227692,17637445941078575802,7812756177789110829,11212815155129933692,16117250766862721759,11316189047964564642,14684878486300188573,15122976820929213151,17632400744937369079,8876021688733227821,9995928128111508587,15712482705532106843,18027340580117232700,3536411663587287723,13411143308699185155,16072851032152746923,11181861501872162994,12352367498607541308,14029473438062558379,9847980797058661555,4371758956194536363,5524733034440120725,13454177017590571487,12370064694731207882,1421780662262882082,18065289073910612785,14608747962370384685,834740]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_8 : List (List Nat) := [[w23,w5,w8,w0,w2,w3,w1,w4],[w23,w5,w0,w2,w3,w1,w4],[w5,w150,w8,w0,w2,w3,w1,w4],[w151,w5,w8,w0,w2,w3,w1,w4],[w5,w55,w8,w0,w2,w3,w1,w4],[w108,w5,w8,w0,w2,w3,w1,w4],[w11,w5,w8,w0,w2,w3,w1],[w5,w8,w0,w61,w2,w3,w1,w4],[w38,w5,w8,w0,w2,w3,w1,w4],[w5,w8,w0,w152,w2,w3,w1,w4],[w91,w5,w8,w0,w2,w3,w1,w4],[w5,w8,w0,w7,w2,w3,w1],[w5,w8,w0,w2,w6,w3,w1,w4],[w5,w8,w0,w2,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_8 : LevelN true s32_T 8 s32_d_8_8 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 1096 [12953111451916416440,8960357429974790845,8862448217686305900,3174242632199822123,11592225455208550157,13542746060811517375,16121529846000181163,14042218338048401074,12881103196356656304,3310407108731542781,15802055760202096428,8875587910292922331,3160254994772232973,13542745380817318571,4295655167086485403,2002775560618033887,3102658307448314827,949148107786628059,12834679301210328876,949357011528322348,9199635272887639771,8277507941627461046,13016211939446500860,13455835094077526509,14042149068716489404,6835298949488491708,10781254285331760568,6828265565733884857,11080594482134346841,5902507369231856351,6458094654944035959,10777345767748008345,3141589750046373304,14225843530921630389,6479371901980060567,8501439244126052249,10579763982657396375,6430346363898109589,18035690233124325785,1976073637746159570,16117164244599775100,18147199550129525970,17524265774082803757,8943704944265137197,16994270297673883460,14396836834998824432,9634809753645166070,8947488541351046252,15548001895340551083,18035690267925986779,15987076080060194693,15191798426706883295,15695852973098040386,16113085554607179725,6597172943695764178,6583060948963807967,1021045041324174840,15194876712358227723,12745995743836057086,13284354337264059888,6594871016226839429,13094316546461501839,3312594198039752930,16112186416171245515,16088533934273327826,3310346589042112978,5039738551836318198,16086345468948438795,16095352645862421730,3312755938773825250,11436147458663949966,8435696276023499157,20049849979382231,11066924958464486900,11084885188853031647,13081085124893289259,18006199804845641957,3313491399647866413,11091853466277901774,10740570100866663829,6438435915868136159,320797599905000345,6044638972307758912,13305527120346921369,2270089226664762245,57140293299642874,12988685663007884412,13598558347813929393,14322822162596100044,3110758048964385110,7827815506108664351,12333260071927199852,12331404294563429042,18065049570696362674,6252902779575815981,16337106238553372057,7757088562441419440,17874664839923284666,4904783598264586128,16793795871613655835,1129011991480774128,13289115893951285721,9634809681054030725,9825611909784165211,13284358552715050843,17938645848475886261,17847658867986211415,17486115826429549357,1805149554910116909,13597331744093298457,17500806929904905724,16081787964476042746,18010704146889372383,3665837243693506426,15505323490904374519,3123859855055557343,16073415212157624078,11069056501937910275,17583143299133983659,7666819674586828861,6438341362620885850,8483706311580704665,279082705519394295,4294029925192818521,1964832189387618619,16094015887033178988,17712725487054183171,11067252785804599357,10763325893625963231,3356751841632021593,16814629098794323499,13108671107461723734,5778645998892638046,16094159697211681582,10961188316205650800,14712685775004938699,1431899756448440181,5175444578718793203,5098551651736860356,13596560292978753295,1431952533082025468,16099339610319044086,1124104471226794386,14236228052680846847,5782057938636894950,17364008356011773849,7825550770275868505,108]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_9 : List (List Nat) := [[w19,w5,w8,w0,w2,w1,w4],[w11,w35,w0,w2,w3,w1,w4],[w11,w42,w0,w2,w3,w1,w4],[w14,w11,w5,w0,w2,w3,w1,w4],[w11,w5,w0,w2,w84,w3,w1,w4],[w165,w11,w5,w0,w2,w3,w1,w4],[w11,w5,w18,w0,w2,w3,w1,w4],[w5,w18,w0,w2,w3,w1,w4],[w320,w11,w5,w0,w2,w3,w1,w4],[w11,w5,w197,w0,w2,w3,w1,w4],[w149,w11,w5,w0,w2,w3,w1,w4],[w11,w5,w53,w0,w2,w3,w1,w4],[w11,w5,w0,w61,w2,w3,w1,w4],[w38,w11,w5,w0,w2,w3,w1,w4],[w11,w5,w0,w152,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_9 : LevelN true s32_T 8 s32_d_8_9 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 1051 [10865472018196968169,6678493398808550430,14253552244164943084,16855949675567717886,16103515442635017714,16099293284460706433,7789938845503901122,18211626360921841556,10245112909901112109,9837525560626585196,1432058086116853883,4467029729095007740,14127770791108141041,15059209912001970430,3311757688513040139,17358483248876837821,12817063707118608957,17000223187675181233,16094470685357937375,13749154003613682642,2585014496434208254,17028741305221023156,13094362933912136939,831064456640706693,7713376993931633631,7736170007414514655,13087706030545398620,3312480754847166651,3240877327830739149,3311654652562165515,15195005185347750713,18240668475263889036,16781043286711163405,3737807739358011217,1034433192570609280,13086065494766356491,795750915986135440,12840852961295568012,16072514787332718000,824789794586409747,3310340009833208846,4463272636377653152,12733140554531670851,1011976337155390205,16099088002926763995,2584905456589134867,4463560588328875704,1412754360628284211,13962511050326672177,818278936708914305,14831161899938978571,13085583396324815076,13025169561723914447,1034433242594328511,10757986645292320779,16085745141918993241,856033572836260817,2020746370241751819,13885442295445599199,14969881327387656643,18068481148596600304,2433291954101719613,12695077814866254747,10609909198824934172,18136908269172534701,16112732873608650747,17706002597025910738,5989221190942319421,6455077784055917467,11181078447760641212,4463887186468473611,1458594192849887219,16108158136712146043,17350892491448562243,14609899772166544583,2515747204144089792,11542147622825044891,13463287051901928159,6070279745234516691,12998582533010603956,17420180312498024681,1165851773682625821,16133914745514324703,16112588837644907666,12811282759044153298,8376119067015098831,10681969730093859807,9587701091233521307,6438533243708217752,12589433624259708300,10609903687752377770,6416303225052811753,6533293047161621483,17524689085446986086,5316996470756713277,11436147458662523615,10787315130411068203,16094056039703140549,12731880214785593570,795879340227890049,10791818711070194303,13804341948321696601,1011985326965170356,13885773223648550707,14266788667177613512,13315118595327865311,5454490245503532532,3737914835649465419,811442694130627381,15123896293401529412,15578478704684718987,4463561786691596987,3110787822762169812,13901435447144025021,10127720616867646408,6455458899632242109,3087064785646366071,3311271931960589010,15039185284071393582,6396682873015033690,2677765043247036845,13052874639614950901,6378520232722775536,6396683330737009931,7157310064102709755,2027214227442936555,3311271932930702231,11066438158293621054,12295710850141231509,13411616317807338463,12991688659266679872,17589682748787765807,18157206952557170221,11670201982030384060,2273223083001941006,10095960461833056954,140]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_10 : List (List Nat) := [[w91,w11,w5,w0,w2,w3,w1,w4],[w11,w5,w0,w2,w6,w3,w1,w4],[w11,w5,w0,w2,w6,w1,w4],[w19,w11,w5,w0,w2,w1,w4],[w5,w0,w224,w2,w3,w1,w4],[w5,w169,w0,w2,w3,w1,w4],[w5,w0,w2,w153,w3,w1,w4],[w5,w0,w2,w153,w3,w1],[w5,w0,w225,w2,w3,w1,w4],[w5,w51,w0,w2,w3,w1,w4],[w5,w0,w2,w50,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_10 : LevelN true s32_T 8 s32_d_8_10 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 810 [6142334107865850034,2055422497370415554,16071951912372276827,17924825254321506131,4773242454766463888,17946681151196101290,13313837953041177744,2048115482011877601,1049609067942415388,14435127025944398876,16112021681495304392,4465166697677002002,13059863924810053013,4268167471983712117,16088190537651996533,11048939964199180002,6724964706835303253,16108457060141519839,6193924971129575138,10570706891201627545,11899600842555037081,7418059661640712415,2285034611589118361,17823070154456429051,16079607626544907837,1953309397539574627,17362588516840381324,9177973113005531871,13108622069039062718,3665925677878974814,7196565553654521691,10113164984725159414,17364078605520277278,16081945630647253849,10779822072444024915,4294403012980345945,7332398459574794649,12592857167064981484,16112077020895371100,16077764888229705523,13959123153096405059,14252078823897612728,17031748294504531406,2206418359330419167,10143001362224755167,10513867638464968990,10045198203729667678,281314610787546082,4261004160782229310,536974246622143410,16111132817994291968,1530644098710198883,8890633560758581730,8350270094185294006,8224613312024143390,12689736407052663671,3124621691951378433,4480347017058316981,4464578934108718055,7052670487922074149,13149218670001775134,14856800255665905272,17950787256750830309,2500119283328745005,4285031981074526779,2306318114201498551,2442743227339695906,16077324991996225086,2162264340902010467,12011432747800099298,13437452160748403307,12014032732588949032,814920583039817442,2428032982497420095,1945562820183267090,12786808989231874480,2761796235570705072,13437451689881829790,16331946069772973752,4479511143066377747,1418980327872901659,2827680031098732551,17489200474127332063,279572978157434685,6043582631041490750,495773357519773223,12085044436136520478,12817277631053130635,3311961978098576294,8349540934382509887,7295263446502161913,1112158180707533281,2428050572829204969,12682261049222721982,8349393411559660289,65048092]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_11 : List (List Nat) := [[w91,w5,w0,w2,w6,w4],[w5,w15,w0,w7,w2,w3,w1,w4],[w5,w0,w7,w2,w16,w3,w1,w4],[w5,w0,w2,w16,w3,w1,w4],[w12,w5,w0,w7,w2,w3,w1,w4],[w12,w5,w0,w2,w3,w1,w4],[w14,w5,w0,w7,w2,w3,w1,w4],[w5,w0,w119,w7,w2,w3,w1,w4],[w120,w5,w0,w7,w2,w3,w1,w4],[w5,w0,w99,w7,w2,w3,w1,w4],[w49,w5,w0,w7,w2,w3,w1,w4],[w5,w0,w7,w2,w6,w3,w1,w4],[w5,w0,w7,w2,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_11 : LevelN true s32_T 8 s32_d_8_11 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 1033 [4256198633432414433,7757094614044906417,2169164534225583642,16069388963503010276,6593802216004261971,12966086256583820728,17639882719929352303,13672774399023638333,11171246989582340445,17475056274340024799,18068396891214657597,16074523533868263229,11357313266170312114,16126206539306730463,9817278404775032707,11216283015275185119,4971832486562495565,1746822402648280909,13511888739692086239,4340054981664587248,12917132779353948895,3311213295532785149,17639337360604675279,4467152877635033149,14753954966073970680,4333223440279151283,10655288034185301006,10655273394297287201,14164911321287048690,18223240709072270547,13308338886137609293,16124258602436249520,14937580024826748868,15783989823108071605,850066898727535327,16085744273885598431,4340357194054880242,14028908600298847243,14713537897321909292,14716368806983179836,17415618123145874235,2458435379394190128,4463642460999658251,16126318227961929593,16553705968586967443,17995667089951112688,3301665378626484285,3459698090111093794,15551539928225227484,17859498250367064022,4466092911669911478,10655474103635664824,4912861846372556286,14912226937538556639,16110465613268200948,15263160790480189656,16130801280794377715,11808312106791334819,10045910049193710789,13238229809958186379,18285376215592180215,3110663857547439389,16085605780999939039,4403180451470997923,14030052372108271387,9038017936406921908,7889528053691768671,2183240304843124093,15123048134297612767,3311626630357447886,2895243745663573764,5524278418177954527,4457505748672089406,15726003254600813788,9648063504960011661,9802997118758003679,11212809950538269663,1347666289974424543,16083677941010259729,12961138398763943347,15188146613186674167,14605015390514893504,4463276635596266994,10655456511389786056,3314015808940228093,18075999420969573279,4467500168272390973,18281200624296729803,10214080253175524157,17658985062670383195,17619171709475032125,17409576952437659709,1818066184812065837,8443713912490185049,1230917690141219911,17666563562987174035,1525350467864968253,7665725860473876485,4464619600768749914,3310615483612651496,1690285345773393284,10471313204427998238,13523102109524373985,17510206586034327034,17763286777291820093,17346526497793374269,1945733099843195949,17428988906475413251,289107804368486561,13094216135623712542,34971012814467973,2306776585503648539,18067223111843644082,16082355163195529229,4463810359005673347,17511084982878990539,289148274349772688,3461231676230274942,9301364410897412867,17906839132852041819,17388730199358535997,6540316946019497005,8437938121202684181,14114224323690249719,4258001128253546333,1016406653407572283,18175953129098515459,1021078039093141010,1265811666542780309,13541122314250293649,5813785086188239851,413024602308066032,9358348350394055454,4196783741767073273,437658246539224031,17425516970578477313,1089320885305027901,10444127978333945343,4464426086389643088,1953187880265572189,1157728607089394096,135390632428691200,15267020153319252368,12958654528548872]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_12 : List (List Nat) := [[w19,w5,w0,w7,w2,w1,w4],[w5,w0,w7,w2,w3,w30,w1],[w5,w0,w458,w2,w3,w1,w4],[w5,w318,w0,w2,w3,w1,w4],[w5,w0,w2,w3,w25,w1,w4],[w24,w5,w0,w2,w3,w1,w4],[w47,w5,w0,w2,w3,w1,w4],[w32,w5,w0,w2,w3,w1,w4],[w5,w0,w2,w6,w25,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_12 : LevelN true s32_T 8 s32_d_8_12 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 750 [16214613677223163617,13469253555122521779,207696584096017510,18050954626444945694,16089740760871549245,3321144003142745763,16816509148761768671,16212988352595499281,6594879932547994008,412226379665933752,9635552032640959928,11808237278533508955,10656693139445333493,3112796835733777977,1946031892066833166,2585119078661226528,3465855896171709184,13164270968704417264,13166467813708191408,7718608878281732311,12961392811216432091,3108096929959034301,509946050171249330,12735543884913842944,16213414052585717170,8893355462094429701,1432897209911446444,5632233717753831454,8151606443853884203,1946030029946950577,11212603642711284480,11186380590401058018,10259728120728511038,13153721168558113247,12817221578431826791,8273929749742531391,279016730937975854,8958749323546344955,802710824703745822,6468258810886836959,13194266763588646709,4270588024195019475,4269891631404135483,3121757522273096671,7192493994835959563,7545371659071256187,2157474770432014262,3332085260327527387,12805831296260338103,4464109684813740865,4463829378476007230,8233107396497760078,3585392021498881566,3276217352241622515,16158349231147336167,4749016386491375445,16664135787566325534,8892558174099742273,3689905992270290419,1979115929336918503,4256212885641081115,3687131661238924091,3178962299665193446,6192517596690936289,16213273606195467231,2193585560163728884,7545371656273486304,16092867816156805046,5931907854558911315,1979115929360341877,8591532955946693659,13970023528094461543,5149634690011755315,16437700935511046430,8593685157441167249,8975549142052795095,4161853323558643230,16077425514654281203,4917101709314914019,7196564605701002207,16104377426701073908,4274724867065067747,2107108774598538305,3347431738412856149,17589727208728617951,13708380795660090637,16131399056443106271,4195632431971]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8_13 : List (List Nat) := [[w24,w5,w0,w2,w6,w1,w4],[w47,w5,w0,w2,w6,w1,w4],[w32,w5,w0,w2,w6,w1,w4],[w5,w0,w2,w6,w30,w4],[w5,w0,w2,w3,w1,w138,w4],[w22,w5,w0,w2,w3,w1,w4],[w459,w5,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8_13 : LevelN true s32_T 8 s32_d_8_13 := levelStep_fast (nl := 807) (nx := s32_x_7) (decHints s32_P 582 [16644193677064664678,1404030168709691251,4465071906457116435,1005458594402158446,16082140911271353165,17572833806431900691,17718883268606004836,16514122846618758173,8608318286687326943,17803819236369232868,8520236978863964477,4464268228368286183,16081863780978611501,17524487043107677392,1241611487931512109,16083396279973976859,2193427167530538707,2193254241552762342,7196564811859222592,76579887366895480,16651901361647247108,18162443723195941889,7196564549160358886,8453627408914797907,12805213357841532025,7054866200713968449,16102345787110109054,6079030404591352547,16088017258237531103,6168116461908018640,5428496127655113847,5588861611550680250,7124413603584232286,17987112229859712577,18378926475748574448,4916598249681362237,13424004193915757627,5430853790548544244,13423976666715699835,16071996101510025124,9154595361886455138,16100155319185305786,9161243230127405043,5135146414270742330,1964330416663094331,13438507139805475300,13327241633703506098,13238880720002984120,2531967449392170055,12886052867260806111,16087619243259675571,2245936410689387200,17434207248106779071,5449794579144002331,18035690233864134138,7362808382595489053,2182769034737967839,12483414252331462431,6862909981136515571,13526766589784603364,230918191679123255,193782581864723460,12694241830821277723,2180833672754305794,136266920175055328,12745061609264701214,128880770564]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_d_8 : List (List Nat) := (((s32_d_8_0 ++ (s32_d_8_1 ++ s32_d_8_2)) ++ ((s32_d_8_3 ++ s32_d_8_4) ++ (s32_d_8_5 ++ s32_d_8_6))) ++ ((s32_d_8_7 ++ (s32_d_8_8 ++ s32_d_8_9)) ++ ((s32_d_8_10 ++ s32_d_8_11) ++ (s32_d_8_12 ++ s32_d_8_13))))
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := (LevelN_append (LevelN_append (LevelN_append s32_l_8_0 (LevelN_append s32_l_8_1 s32_l_8_2)) (LevelN_append (LevelN_append s32_l_8_3 s32_l_8_4) (LevelN_append s32_l_8_5 s32_l_8_6))) (LevelN_append (LevelN_append s32_l_8_7 (LevelN_append s32_l_8_8 s32_l_8_9)) (LevelN_append (LevelN_append s32_l_8_10 s32_l_8_11) (LevelN_append s32_l_8_12 s32_l_8_13))))
def s32_x_8 := toC16 s32_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_8 : 175 = s32_d_8.length := by decide +kernel
def s32_d_9_0 : List (List Nat) := [[w10,w0,w2,w3,w1,w4],[w20,w0,w2,w3,w1,w4],[w5,w13,w0,w2,w3,w1,w4],[w5,w0,w2,w29,w3,w1,w4],[w44,w5,w0,w2,w3,w1,w4],[w9,w5,w0,w2,w3,w1,w4],[w5,w43,w0,w2,w3,w1,w4],[w57,w5,w0,w2,w3,w1,w4],[w5,w26,w0,w2,w3,w1,w4],[w36,w5,w0,w2,w3,w1,w4],[w5,w8,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_9_0 : LevelN true s32_T 9 s32_d_9_0 := levelStep_fast (nl := 175) (nx := s32_x_8) (decHints s32_P 873 [17448387371732778619,3387533783117927970,2242827941185714313,7017723343050801660,10018412673186055409,17448123214324464414,17298114877564272466,2387334368822177651,5720400950094405664,17391595278851575824,10073843258474847093,2291507545419264287,4826963957511224529,2291487862657454367,5702949259441208529,4556257100965073651,5286974181622759280,6857745469198826079,5702949256335374331,55728193101827571,1305304588947553663,18410479649213776386,17409543277563150821,17777818151769108509,8874539307750449783,9181465258752682162,15200741742605760183,5709504428124413458,12842901841598455332,12618560254781694499,2500256605241613818,10025711105908543506,2157830841385398923,12835947486286963408,17450079329647205153,1432834035418098618,2823593632893886494,14217615542053646126,16167377415665153220,2273189214633542129,134884729158772660,17805249069335431933,17604885342246863894,4103550785872424742,4755752965384565871,15065701094800892463,4755752965380260351,17501817330646274045,12610174592974000602,1303352132247821822,17499622074412564994,10338277933490597736,8626378663349312280,4315564337993856907,8246785194409190942,8194149144252129759,2159242318051755803,4484418583084982162,12834688953464331847,4258469759472115259,13225796359074210743,17809246643753286520,13194270872191095325,7606424426685887601,2053463729629908846,2180555545720724977,1449661014633713855,16408648746196393748,13009570782246746994,513212053415758663,13423856216129355680,2158385444370127780,12978094549086008355,17524033102658880577,17599534210638348485,4631162628851188509,12977979741980189104,16263030616091729393,16264667089585077057,5136410209970947136,12989537194304844859,5450686280779443010,2169360936867987503,16495260525964606027,15986144661926003121,832917557467195645,16263653971143536861,9850981763182721921,3412468173076019291,16336165926581328778,11813714840130358770,2157296648143711087,10321005395744775956,1975984488324390780,8063680515945483663,11070443811088848112,3593710239903248575,17984916064235152058,3164050071868268532,4746786250046521823,103540319677597]) s32_cfg s32_l_8 s32_n_8 rfl (by decide +kernel)
def s32_d_9_1 : List (List Nat) := [[w11,w5,w0,w2,w3,w1,w4],[w5,w0,w61,w2,w3,w1,w4],[w38,w5,w0,w2,w3,w1,w4],[w5,w0,w152,w2,w3,w1,w4],[w91,w5,w0,w2,w3,w1,w4],[w5,w0,w7,w2,w3,w1,w4],[w226,w5,w0,w2,w3,w1,w4],[w5,w0,w2,w6,w3,w1,w4],[w5,w0,w2,w6,w1,w4],[w19,w5,w0,w2,w1,w4],[w5,w0,w2,w167,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_9_1 : LevelN true s32_T 9 s32_d_9_1 := levelStep_fast (nl := 175) (nx := s32_x_8) (decHints s32_P 863 [6596519959805147064,1021045508826593419,16078503638807433695,5899444981828887377,11490742993478203766,3117228832757353537,13483642836226323647,6594879932621347717,7274527078414988728,17307860694172825199,5472641622909670173,14803269275415948843,17795022979582064840,13195095982538201289,1594949967237581687,1689256093133708859,8367111964666868002,13220100247909539737,1669554219173485425,8336745729038106171,13308743494358294075,2157825085206072104,12834761022949696022,3106956122026353187,7052415043729797675,2730996546347867748,8041727929331104542,4283967653602337724,12716769773966450782,1242995833762249480,3315787026807251380,2157753859986956804,63540156916440980,4619322912723254039,4475207080343175856,16262851489216725506,12837707050224089889,13168281380433569719,2429449772392915169,8511225137879720475,3322282220871662187,16263027249088538292,2174798338511071473,17415731050266604059,6593799483550472967,13094137350277793208,3412464251506391176,16336165926581328779,18114004899833276913,17541492090033128989,18083517422246752947,13515021723773296401,12788462959356812786,4715795958873406227,12838428219591557552,5702650807346926098,12767189865095854585,13308743494797039090,2157825085206072104,2453946706286486135,1955039574270616498,2892921038829660930,9635552032637985583,135504856182827867,3326790914321296158,8516146804254957825,4283970768749508475,17374745655886591790,12042053207073453942,16263654334602361719,11489376942153136369,1360569971636417145,8583362927956400463,1954064898097640119,1962227418692791867,13897949849260777908,8092964192300449647,16100299258525235046,17401759903334662080,16077317900996818875,13765242361425755457,17361510637346102140,12718692559483888560,1999100285088701937,17919590980360543803,15050768017378979085,1007003869585806578,13771474916799975213,1808370202040465813,10049703141494365723,16335090340971902903,8753158710451369457,8606909616551551927,16334909074698303858,8194048246880056241,4268052755587916724,7723]) s32_cfg s32_l_8 s32_n_8 rfl (by decide +kernel)
def s32_d_9_2 : List (List Nat) := [[w5,w0,w2,w3,w30,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_9_2 : LevelN true s32_T 9 s32_d_9_2 := levelStep_fast (nl := 175) (nx := s32_x_8) (decHints s32_P 83 [17706002900970079672,9850981762380183669,16077335128070380411,2890735798463760129,4747555067320904180,16263063812541005888,4878651969269789361,1952343362411117383,3124965063394208558,6939]) s32_cfg s32_l_8 s32_n_8 rfl (by decide +kernel)
def s32_d_9 : List (List Nat) := (s32_d_9_0 ++ (s32_d_9_1 ++ s32_d_9_2))
theorem s32_l_9 : LevelN true s32_T 9 s32_d_9 := (LevelN_append s32_l_9_0 (LevelN_append s32_l_9_1 s32_l_9_2))
def s32_x_9 := toC16 s32_d_9
theorem s32_n_9 : 23 = s32_d_9.length := rfl
def s32_d_10 : List (List Nat) := [[w5,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_10 : LevelN true s32_T 10 s32_d_10 := levelStep_fast (nl := 23) (nx := s32_x_9) (decHints s32_P 64 [13309578889244937083,8902344927424477367,2273046275941956491,12951261477660984055,5720681697208402419,17560577489560056508,13780967519311249234,1962307173211173554,5709204486685929275,28488112]) s32_cfg s32_l_9 s32_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 11 := lowSearch s32_B s32_l_10 (by decide +kernel)

def T_raw : Nat := 9164891474388380908
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s32_T) (V := 13) (p0 := 2) (p1 := 38) (p2 := 62) (p3 := 63) (by decide +kernel) (by decide +kernel) s32_B (by change LowN true s32_R s32_T 11; exact s32_L) h hlt

end PEqualNP.Outside.V_meta_133797__k13

theorem PEqualNP.Outside.V_meta_133797__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9164891474388380908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9164891474388380908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133797__k13.upper, PEqualNP.Outside.V_meta_133797__k13.lower⟩
