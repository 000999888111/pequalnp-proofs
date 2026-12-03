import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130964__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 9982943851654580874
def w7 : Nat := 723401728380766730
def w8 : Nat := 2459565876494606882
def w9 : Nat := 13889313184910721216
def w10 : Nat := 18182435037542415444
def w11 : Nat := 18422818335611355050
def w12 : Nat := 16888756304609340
def w13 : Nat := 18229723555195321596
def w14 : Nat := 14088037550761624450
def w15 : Nat := 18374966859414961920
def w16 : Nat := 70932776479359228
def w17 : Nat := 1083695196212432650
def w18 : Nat := 14738254668489084040
def w19 : Nat := 4340410370284600380
def w20 : Nat := 18411559164741615490
def w21 : Nat := 66429108131463404
def w22 : Nat := 66992066674950382
def w23 : Nat := 18420003542893920160
def w24 : Nat := 21955383195992142
def w25 : Nat := 18413248040372076424
def w26 : Nat := 18442521884633399280
def w27 : Nat := 18396922242610954062
def w28 : Nat := 14771469222554815742
def w29 : Nat := 6799976246779207262
def w30 : Nat := 18377781652132396810
def w31 : Nat := 18394107449893519172
def w32 : Nat := 57421771435671756
def w33 : Nat := 15983518966682279376
def w34 : Nat := 1084258154755919628
def w35 : Nat := 15914838024376868060
def w36 : Nat := 13901135314323947754
def w37 : Nat := 47851476196393130
def w38 : Nat := 18429010879589711808
def w39 : Nat := 4551519824092217130
def w40 : Nat := 14974134298210127822
def w41 : Nat := 18230286513738808574
def w42 : Nat := 868082074056920076
def w43 : Nat := 18220716218499529948
def w44 : Nat := 4485090715960753726
def w45 : Nat := 14033993530586874562
def w46 : Nat := 18375529817958448898
def w47 : Nat := 13744632839234567870
def w48 : Nat := 9404222468949967490
def w49 : Nat := 18391855615719571260
def w50 : Nat := 4556586450983599932
def w51 : Nat := 6221254864074593878
def w52 : Nat := 6076574518398440532
def w53 : Nat := 9838826464521914506
def w54 : Nat := 13455272147882261178
def w55 : Nat := 6150322087595234650
def w56 : Nat := 6144129543616877892
def w57 : Nat := 17362204439681888498
def w58 : Nat := 1097769159799607100
def w59 : Nat := 12302333050820930234
def w60 : Nat := 17072280789786094828
def w61 : Nat := 17940362863843014904
def w62 : Nat := 18441395967546425324
def w63 : Nat := 1083132237668945672
def w64 : Nat := 5642533481369980494
def w65 : Nat := 18085043209519168250
def w66 : Nat := 11574427654092267680
def w67 : Nat := 6655295901103053916
def w68 : Nat := 18374403900871474942
def w69 : Nat := 6866968313454157644
def w70 : Nat := 9869789184413698296
def w71 : Nat := 14770906264011328764
def w72 : Nat := 1012762419733073422
def w73 : Nat := 3617008641903833650
def w74 : Nat := 18432388630850633676
def w75 : Nat := 18378907569219370766
def w76 : Nat := 3940709804408846
def w77 : Nat := 17213020425657839328
def w78 : Nat := 17153909778591706638
def w79 : Nat := 14902075604643794638
def w80 : Nat := 18432951589394120654
def w81 : Nat := 57984729979158734
def w82 : Nat := 4919131752989213764
def w83 : Nat := 18384537154654240546
def w84 : Nat := 1081443362038484738
def w85 : Nat := 3472328296227680304
def w86 : Nat := 778571665642490574
def w87 : Nat := 17365019232399323388
def w88 : Nat := 17651002172490708212
def w89 : Nat := 18436892299198529500
def w90 : Nat := 61925439783567580
def w91 : Nat := 18443647801720373236
def w92 : Nat := 10127624197330734220
def w93 : Nat := 1082006320581971716
def w94 : Nat := 17364456273855836410
def w95 : Nat := 12649678472152395660
def w96 : Nat := 5787213827046133840
def w97 : Nat := 4968672104816067828
def w98 : Nat := 18206079296368868520
def w99 : Nat := 216739039242486530
def w100 : Nat := 14954993707731570570
def w101 : Nat := 3684563667122271010
def w102 : Nat := 18225219886847425772
def w103 : Nat := 868645032600407054
def w104 : Nat := 913681716079365294
def w105 : Nat := 14719114078010526788
def w106 : Nat := 18227471721021373684
def w107 : Nat := 904111420840086668
def w108 : Nat := 17316604797659443280
def w109 : Nat := 12153149036796881064
def w110 : Nat := 144680345676153346
def w111 : Nat := 18445899635894321148
def w112 : Nat := 14754017507706719424
def w113 : Nat := 18162168529976884236
def w114 : Nat := 48977393283367086
def w115 : Nat := 12587190073825341102
def w116 : Nat := 18413810998915563402
def w117 : Nat := 18378344610675883788
def w118 : Nat := 18423944252698329006
def w119 : Nat := 38844139500601482
def w120 : Nat := 18388477864458649392
def w121 : Nat := 3688504376926679856
def w122 : Nat := 12288259087233755784
def w123 : Nat := 18441958926089912302
def w124 : Nat := 14755143424793693380
def w125 : Nat := 2814792717434890
def w126 : Nat := 6147507294877799760
def w127 : Nat := 12298955299560008366
def w128 : Nat := 12288822045777242762
def w129 : Nat := 3377751260921868
def w130 : Nat := 12659248767391674286
def w131 : Nat := 11574990612635754658
def w132 : Nat := 14766965554206919918
def w133 : Nat := 16204198715729174752
def w134 : Nat := 11719107999768421026
def w135 : Nat := 14468034567615334600
def w136 : Nat := 18014673391583296000
def w137 : Nat := 1080880403494997760
def w138 : Nat := 70369817935872250
def w139 : Nat := 9857404096456984780
def w140 : Nat := 18134583561346022314
def w141 : Nat := 13474975696904305408
def w142 : Nat := 18445336677350834170
def w143 : Nat := 360293467831665920
def w144 : Nat := 6124988953138320640
def w145 : Nat := 15982393049595305420
def w146 : Nat := 17721934948970067440
def w147 : Nat := 17510262536618963712
def w148 : Nat := 17197820544983690922
def w149 : Nat := 18226345803934399728
def w150 : Nat := 12316969972951591662
def w151 : Nat := 12658122850304700330
def w152 : Nat := 14699973487531969536
def w153 : Nat := 5497853135693827148
def w154 : Nat := 6845575888801652480
def w155 : Nat := 17149969068787297792
def w156 : Nat := 14916149568230969088
def w157 : Nat := 281406257299440
def w158 : Nat := 4966983083156718796
def w159 : Nat := 18442240478376099840
def w160 : Nat := 12259510672091678720
def w161 : Nat := 18443363011028843760
def w162 : Nat := 18446462603027742720
def w163 : Nat := 12297828652328593920
def w164 : Nat := 9809552474231703552
def w165 : Nat := 18443366309563727856
def w166 : Nat := 12297791853048793224
def w167 : Nat := 14753848663952339760
def w168 : Nat := 71776995251257548
def w169 : Nat := 2459678464767330440
def w170 : Nat := 17578671933911989500
def w171 : Nat := 18446612720724707464
def w172 : Nat := 18443366361103335420
def w173 : Nat := 68399501688373500
def w174 : Nat := 17362485957608337660
def w175 : Nat := 14356099988914380
def w176 : Nat := 15986934238777507836
def w177 : Nat := 12259548055487031808
def w178 : Nat := 18429011085748142064
def w179 : Nat := 18433514685376561136
def w180 : Nat := 12249977906276641280
def w181 : Nat := 17216923606038006988
def w182 : Nat := 66991920646062284
def w183 : Nat := 15986896855382154748
def w184 : Nat := 9847833801217706154
def w185 : Nat := 18443365278771576576
def w186 : Nat := 12297791268933240832
def w187 : Nat := 17578658688232845552
def w188 : Nat := 3732415143318664140
def w189 : Nat := 18227177034725191920
def w190 : Nat := 18389266008137518080
def w191 : Nat := 12259548201515919906
def w192 : Nat := 18446687779573189836
def w193 : Nat := 14355223815585792
def w194 : Nat := 18397485338593394544
def w195 : Nat := 67555025218437360
def w196 : Nat := 18442520853841248000
def w197 : Nat := 18442465603381939392
def w198 : Nat := 18442296759627559728
def w199 : Nat := 18442521059999678256
def w200 : Nat := 9720412936243370
def w201 : Nat := 12297829236444146312
def w202 : Nat := 14758238807724641280
def w203 : Nat := 14757394382794312704
def w204 : Nat := 3689348595698578176
def w205 : Nat := 18432387754677305088
def w206 : Nat := 9757650302708360
def w207 : Nat := 14636475454062540
def w208 : Nat := 4878825151354180
def w209 : Nat := 17362502450282758140
def w210 : Nat := 17347865974828695600
def w211 : Nat := 18443349816889307376
def w212 : Nat := 71776119077928960
def w213 : Nat := 18389041707765399552
def w214 : Nat := 54324601798328304
def w215 : Nat := 68399450148765936
def w216 : Nat := 18436892453817352192
def w217 : Nat := 14754073788958179312
def w218 : Nat := 18445843354642861260
def w219 : Nat := 14771750482783227084
def w220 : Nat := 12316932443527350476
def w221 : Nat := 57702353059250172
def w222 : Nat := 9847833655188818056
def w223 : Nat := 12316969826922703564
def w224 : Nat := 18389322083230547712
def w225 : Nat := 54044226333180144
def w226 : Nat := 14714328711347555328
def w227 : Nat := 3674993371882992384
def w228 : Nat := 14768372937680735472
def w229 : Nat := 3729037598216172528
def w230 : Nat := 2459715994191571626
def w231 : Nat := 15992376769796658672
def w232 : Nat := 3689517697150995660
def w233 : Nat := 17506328449654126840
def w234 : Nat := 11719114622607993000
def w235 : Nat := 12259548639602584200
def w236 : Nat := 18389322959403876300
def w237 : Nat := 2459715264047131136
def w238 : Nat := 17578675180907266032
def w239 : Nat := 67611100311466992
def w240 : Nat := 18374910784321932288
def w241 : Nat := 6192581361752111088
def w242 : Nat := 12249940522881288192
def w243 : Nat := 47851330167505032
def w244 : Nat := 6147544815712106352
def w245 : Nat := 6148895926524396612
def w246 : Nat := 12249978052305529378
def w247 : Nat := 6196747256691901644
def w248 : Nat := 18374967005443850018
def w249 : Nat := 17361654726817545468
def w250 : Nat := 13889326636748295420
def w251 : Nat := 48001009777805482
def w252 : Nat := 18374967735588290508
def w253 : Nat := 3689292520605548544
def w254 : Nat := 18443141184557888304
def w255 : Nat := 225176545447116
def w256 : Nat := 12295014589755599520
def w257 : Nat := 2964876054661258
def w258 : Nat := 18155130435786767088
def w259 : Nat := 12295577539709151904
def w260 : Nat := 17578661986767729648
def w261 : Nat := 6183818254076696048
def w262 : Nat := 18443084903306428416
def w263 : Nat := 12313592281820211952
def w264 : Nat := 3689573926862847984
def w265 : Nat := 18446518884279202608
def w266 : Nat := 9836049192638786208
def w267 : Nat := 2461780189834248202
def w268 : Nat := 12297791861638727818
def w269 : Nat := 2459528347070365696
def w270 : Nat := 9838301035402668714
def w271 : Nat := 9839388873309587468
def w272 : Nat := 3692670220326862848
def w273 : Nat := 12297791818689054848
def w274 : Nat := 71776943711649984
def w275 : Nat := 14757451540219101180
def w276 : Nat := 3434032512381756
def w277 : Nat := 12297641735351828480
def w278 : Nat := 187647121205930
def w279 : Nat := 14758070788603982640
def w280 : Nat := 13527180715161695024
def w281 : Nat := 14754017713865149680
def w282 : Nat := 18394108034009071564
def w283 : Nat := 47850746051952640
def w284 : Nat := 4919132337104766156
def w285 : Nat := 14766965408178031820
def w286 : Nat := 6147507982072567280
def w287 : Nat := 6195902831761573068
def w288 : Nat := 3602876266761420
def w289 : Nat := 3743392822031758320
def w290 : Nat := 18429010931129319372
def w291 : Nat := 3729881868527678412
def w292 : Nat := 18374686483949813760
def w293 : Nat := 72056494543077120
def w294 : Nat := 17362489204603614192
def w295 : Nat := 7378698067570484940
def w296 : Nat := 3689349471871906764
def w297 : Nat := 17578662038307337212
def w298 : Nat := 13889312566435430448
def w299 : Nat := 12297828798357482018
def w300 : Nat := 13889313442608759036
def w301 : Nat := 13889313391069151472
def w302 : Nat := 18374967941746720764
def w303 : Nat := 18229722472863562752
def w304 : Nat := 6076575239952946428
def w305 : Nat := 6148914326164296960
def w306 : Nat := 12297828686688332296
def w307 : Nat := 17578393774649966592
def w308 : Nat := 18446518678120772352
def w309 : Nat := 12295576852514384384
def w310 : Nat := 17578660955975578368
def w311 : Nat := 12587189378040638988
def w312 : Nat := 4557430669755498252
def w313 : Nat := 1085099229611756544
def w314 : Nat := 1085086035472220160
def w315 : Nat := 18446686903399861248
def w316 : Nat := 9809552620260591650
def w317 : Nat := 18446519554294100940
def w318 : Nat := 14714104410975436800
def w319 : Nat := 18446743854666219468
def w320 : Nat := 18446463479201071308
def w321 : Nat := 14757170082422194176
def w322 : Nat := 3689573772244025292
def w323 : Nat := 17361588498421825728
def w324 : Nat := 1085099281151364108
def w325 : Nat := 18432332555757604044
def w326 : Nat := 18085041001905977592
def w327 : Nat := 5787249148857184368
def w328 : Nat := 17348130476094714048
def w329 : Nat := 17361376567555522560
def w330 : Nat := 18432107379212156928
def w331 : Nat := 9757796331596458
def w332 : Nat := 14580400361032908
def w333 : Nat := 18432163454305186560
def w334 : Nat := 67779377130163452
def w335 : Nat := 18445674459348874032
def w336 : Nat := 17362485906068730096
def w337 : Nat := 281251638476748
def w338 : Nat := 6129774027743515904
def w339 : Nat := 3743336746938728688
def w340 : Nat := 18446742978492890880
def w341 : Nat := 67835452223193084
def w342 : Nat := 1085102579686248204
def w343 : Nat := 17361658025352429564
def w344 : Nat := 9570295239278626
def w345 : Nat := 12297641881380716578
def w346 : Nat := 18446473606733957634
def w347 : Nat := 17725323712527138816
def w348 : Nat := 18446462749056630818
def w349 : Nat := 18082780371639005424
def w350 : Nat := 71777149870080240
def w351 : Nat := 18379188984066604800
def w352 : Nat := 12259548785631472298
def w353 : Nat := 6129755336045839360
def w354 : Nat := 54097002891325680
def w355 : Nat := 3746714292041220300
def w356 : Nat := 18445619054270742732
def w357 : Nat := 3675837796813320960
def w358 : Nat := 17577817561837401072
def w359 : Nat := 13889369466162181104
def w360 : Nat := 17577830755976937456
def w361 : Nat := 3675217672255110912
def w362 : Nat := 3688729501932519408
def w363 : Nat := 17505767664364092144
def w364 : Nat := 2450145114836740608
def w365 : Nat := 9570879354831018
def w366 : Nat := 17361657973812822000
def w367 : Nat := 17216886076613765802
def w368 : Nat := 12288258503118203392
def w369 : Nat := 2461967794005781162
def w370 : Nat := 3689572896070696704
def w371 : Nat := 17723288258805613764
def w372 : Nat := 18422818189582466952
def w373 : Nat := 6148948909240972404
def w374 : Nat := 18379189035606212364
def w375 : Nat := 18442518586098515184
def w376 : Nat := 14757451334060670924
def w377 : Nat := 17361644779673285616
def w378 : Nat := 17506319619201364208
def w379 : Nat := 14902073397030603980
def w380 : Nat := 18446471433480505352
def w381 : Nat := 17207353456827616460
def w382 : Nat := 18082226217778477296
def w383 : Nat := 18446612136609155072
def w384 : Nat := 15982430432990658508
def w385 : Nat := 17721937147993323504
def w386 : Nat := 17361650311591164152
def w387 : Nat := 14973571339666640844
def w388 : Nat := 13892690936171643084
def w389 : Nat := 48000863748917384
def w390 : Nat := 57646071807790284
def w391 : Nat := 18442505391958978800
def w392 : Nat := 14757170958595522764
def w393 : Nat := 280375465148160
def w394 : Nat := 4447301197089996
def w395 : Nat := 56281251459888
def w396 : Nat := 14758014507352522752
def w397 : Nat := 37529424241186
def w398 : Nat := 12297794052072049288
def w399 : Nat := 12297791999077681322
def w400 : Nat := 71833070344287180
def w401 : Nat := 67555076758044924
def w402 : Nat := 48038393173158570
def w403 : Nat := 17361429550272098352
def w404 : Nat := 18374742559042843392
def w405 : Nat := 18442521936173006844
def w406 : Nat := 47850892080840738
def w407 : Nat := 67554200584716336
def w408 : Nat := 12294864506418373152
def w409 : Nat := 17361432848806982448
def w410 : Nat := 13889366167627297008
def w411 : Nat := 14700029562624999168
def w412 : Nat := 18082791366755285744
def w413 : Nat := 18446649520004508160
def w414 : Nat := 5823243311268253936
def w415 : Nat := 1081724828425326336
def w416 : Nat := 17216960989433360076
def w417 : Nat := 4957412933946328268
def w418 : Nat := 38281326986002602
def w419 : Nat := 6147788769854575952
def w420 : Nat := 14757450457887342336
def w421 : Nat := 3692726295419892480
def w422 : Nat := 2459715959831833250
def w423 : Nat := 18446687728033582272
def w424 : Nat := 14757170133961801740
def w425 : Nat := 3688448095675219968
def w426 : Nat := 18433232179607633664
def w427 : Nat := 70932570320928972
def w428 : Nat := 18432387806216912652
def w429 : Nat := 12153676664939382920
def w430 : Nat := 18389322289388977968
def w431 : Nat := 12259548192925985312
def w432 : Nat := 6129774096462992656
def w433 : Nat := 9847833792627771560
def w434 : Nat := 14974412466062085324
def w435 : Nat := 13889326430589865164
def w436 : Nat := 14703351187253283840
def w437 : Nat := 18433233055780962252
def w438 : Nat := 12261800001330129442
def w439 : Nat := 54044071714357452
def w440 : Nat := 17361656943020670720
def w441 : Nat := 48037663028718080
def w442 : Nat := 57645195634461696
def w443 : Nat := 14411298908615424
def w444 : Nat := 17506321818224620272
def w445 : Nat := 17723341293061797120
def w446 : Nat := 17361641532678009084
def w447 : Nat := 6148915356956448240
def w448 : Nat := 14757395207428033728
def w449 : Nat := 3689348801857008432
def w450 : Nat := 14974415764596969420
def w451 : Nat := 13889313236450328780
def w452 : Nat := 9838262921862875136
def w453 : Nat := 2459565730465718784
def w454 : Nat := 14902075596053860044
def w455 : Nat := 14178673910622766284
def w456 : Nat := 14719114662126079180
def w457 : Nat := 12297829339523361440
def w458 : Nat := 1085102528146640640
def w459 : Nat := 876173328588
def w460 : Nat := 730144440490
def w461 : Nat := 9838263652007315626
def w462 : Nat := 868926498987248652
def w463 : Nat := 18446463685359501564
def w464 : Nat := 18445898553562562304
def w465 : Nat := 18446743030032498444
def w466 : Nat := 280427004755724
def w467 : Nat := 68398419356614656
def w468 : Nat := 18446475848706886668
def w469 : Nat := 71776170617536524
def w470 : Nat := 18378077429350272012
def w471 : Nat := 868349255382531852
def w472 : Nat := 936480493413534732
def w473 : Nat := 14920368394347727872
def w474 : Nat := 3675218548428439500
def w475 : Nat := 18445618178097414144
def w476 : Nat := 281457796907004
def w477 : Nat := 18446479147241770764
def w478 : Nat := 17362220992485851136
def w479 : Nat := 17348147020308742092
def w480 : Nat := 14699974363705298124
def w481 : Nat := 17361376773713952816
def w482 : Nat := 721149894206818818
def w483 : Nat := 12259361138510266368
def w484 : Nat := 187063005653538
def w485 : Nat := 18446727516610621680
def w486 : Nat := 57420895262343168
def w487 : Nat := 1085086087011827724
def w488 : Nat := 1139130107186577612
def w489 : Nat := 1085089334007104256
def w490 : Nat := 14771525306237779968
def w491 : Nat := 4543906625191097088
def w492 : Nat := 144689176128915978
def w493 : Nat := 18445899584354713584
def w494 : Nat := 14753792382700879872
def w495 : Nat := 14973359357260730112
def w496 : Nat := 723399520767576072
def w497 : Nat := 18446740762289765628
def w498 : Nat := 56075093029632
def w499 : Nat := 6125026336533673728
def w500 : Nat := 150117696964744
def w501 : Nat := 18446691078108073932
def w502 : Nat := 17365810674613076172
def w503 : Nat := 12297827174859843752
def w504 : Nat := 72001295623376076
def w505 : Nat := 18374911660495260876
def w506 : Nat := 4222176191250444
def w507 : Nat := 18442508690493862896
def w508 : Nat := 225125005839552
def w509 : Nat := 1081092385900908492
def w510 : Nat := 18226349102469283824
def w511 : Nat := 4554000141936430848
def w512 : Nat := 228475080331212
def w513 : Nat := 18446674585433653452
def w514 : Nat := 14757183276561730560
def w515 : Nat := 18446479095702163200
def w516 : Nat := 3689295819140432640
def w517 : Nat := 18230514997409074380
def w518 : Nat := 18432388579311026112
def w519 : Nat := 14771750688941657340
def w520 : Nat := 14916146269696084992
def w521 : Nat := 58266196366000332
def w522 : Nat := 18445896337359437052
def w523 : Nat := 1084254856221035532
def w524 : Nat := 18085043166569495280
def w525 : Nat := 723401685431093760
def w526 : Nat := 18446744009285042160
def w527 : Nat := 11574427697041940650
def w528 : Nat := 2459715410076019234
def w529 : Nat := 18226345855474007292
def w530 : Nat := 18229445395933298688
def w531 : Nat := 278159262022908
def w532 : Nat := 3746713415867891712
def w533 : Nat := 17365598692207165440
def w534 : Nat := 14757382013288497344
def w535 : Nat := 3689345503322124336
def w536 : Nat := 18446744069414584320

def s0_T : Nat := 9114861777597660798
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1],[0],[1,0],[0,1],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,4,14,1,5,3,2,17,12,13,8,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w6,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w7,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 4 [8448]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 12 [205163978892336]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 2170205185142300190
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16]
def s1_QM : List Nat := [1,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w1,w2],[w1,w2],[w8,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 16782920098433788136
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,32,64,128]
def s2_QM : List Nat := [1,2,4,16]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,3,2]]
def s3_d_1 : List (List Nat) := [[w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w4,w1,w2],[w7,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [801]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 251642468938679166
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(71777214294589695,5,[0,1,2],false),(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],true),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_4
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(3,[(2,0,1)]),(0,[(1,1,2)]),(4,[(2,0,1)]),(3,[(1,0,1)]),(4,[(1,0,2)]),(3,[(1,0,2)]),(4,[(1,0,1)]),(4,[(2,0,2)]),(0,[(1,0,1)]),(3,[(2,0,2)]),(0,[(2,0,2),(1,3,1)]),(0,[(2,0,2)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(0,[(3,0,2),(1,3,1)]),(0,[(3,0,1),(1,3,2)]),(0,[(3,0,1)]),(0,[(2,1,2)]),(0,[(0,1,2)]),(0,[(1,1,2),(0,1,2)]),(0,[(3,1,2),(3,3,0)]),(3,[(2,0,2),(1,3,1)]),(4,[(2,0,2),(1,3,1)]),(0,[(2,1,2),(1,3,0)]),(0,[(3,1,2)]),(3,[(2,0,1),(1,3,2)]),(0,[(2,0,1)]),(0,[(1,0,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[1,2,3,4,5,6,8,9],[0,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64,256,512]
def s4_QM : List Nat := [1,128,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 35 35 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,2,3,0,4,6,8,11,16,14,12,7,24,19,26,18],[15,48,5,35,36,38,68,37,39,13,47,59,25,50,51,56],[57,23,20,43,44,42,45,52,101,58,61,69,71,76,100,102],[41,95,49,53,55,60,66,74,77,81,80,78,167,175,91,22],[46,54,107,63,64,113,65,67,70,72,130,79,82,88,105,146],[162,168,87,89,40,94,27,62,73,75,128,129,131,132,10,221],[84,85,86,103,104,106,109,115,116,118,119,121,133,152,153,156],[157,158,161,163,31,108,28,30,127,194,195,192,189,17,227,21],[90,92,243,96,111,114,117,120,124,126,282,134,135,291,139,136],[142,147,148,138,144,150,151,154,159,160,165,170,176,177,182,164],[98,93,97,9,29,32,190,198,200,203,206,207,208,209,199,212],[216,217,219,229,237,241,247,240,248,251,252,253,256,232,201,260],[264,233,112,265,271,270,276,277,279,278,250,283,290,292,140,295],[297,298,145,137,149,155,204,211,234,235,318,320,315,322,319,316],[169,171,172,173,328,326,33,332,179,34,180,334,181,335,337,184],[185,340,338,187,188,330,239,122,125,123,83,174,99,141,186,191],[193,196]]
def s4_d_2 : List (List Nat) := [[w9,w10,w11],[w12,w13,w11],[w14,w13,w15],[w16,w17,w18],[w19,w13,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [229]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3_0 : List (List Nat) := [[w21,w4,w2,w11],[w22,w4,w2,w23],[w24,w4,w2,w15],[w3,w13,w25,w26],[w4,w2,w15,w27],[w0,w28,w2,w15],[w17,w0,w13,w15],[w29,w4,w13,w15],[w4,w2,w30,w31],[w32,w3,w13,w30],[w3,w33,w13,w15],[w34,w3,w35,w15],[w36,w4,w2,w11],[w37,w9,w13,w11],[w4,w2,w10,w11],[w3,w13,w11,w38],[w39,w3,w13,w15],[w16,w17,w3,w4],[w13,w11,w38],[w39,w13,w15,w11],[w19,w13,w15,w11],[w16,w9,w13,w11],[w17,w18,w13,w15],[w16,w18,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_0 : LevelN true s4_T 3 s4_d_3_0 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 17 [6463705984332260645,188753541569294]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_1 : List (List Nat) := [[w16,w17,w4,w11],[w18,w40,w2,w15],[w3,w9,w41,w15],[w3,w9,w10,w15],[w37,w9,w41,w15],[w37,w42,w43,w15],[w37,w9,w10,w15],[w37,w19,w13,w15],[w16,w3,w13,w38],[w12,w3,w13,w15],[w44,w3,w13,w15],[w3,w45,w13,w15],[w3,w9,w13,w46],[w19,w47,w13,w15],[w19,w48,w13,w15],[w3,w13,w15,w49],[w50,w3,w13,w15],[w51,w4,w2,w15],[w52,w4,w2,w46],[w53,w13,w15,w26],[w34,w54,w4,w15],[w55,w4,w2,w15],[w56,w4,w57,w15],[w58,w3,w4,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_1 : LevelN true s4_T 3 s4_d_3_1 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 17 [11172965246636348843,534545019109]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_2 : List (List Nat) := [[w34,w59,w4,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_2 : LevelN true s4_T 3 s4_d_3_2 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 0 []) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3 : List (List Nat) := (s4_d_3_0 ++ (s4_d_3_1 ++ s4_d_3_2))
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := (LevelN_append s4_l_3_0 (LevelN_append s4_l_3_1 s4_l_3_2))
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 49 = s4_d_3.length := by decide +kernel
def s4_d_4_0 : List (List Nat) := [[w4,w60,w2,w15,w11],[w3,w4,w61,w15,w26],[w32,w3,w60,w2,w15],[w3,w4,w2,w15,w62],[w21,w3,w4,w2,w15],[w4,w1,w2,w15,w23],[w3,w4,w13,w15,w23],[w3,w4,w2,w25,w26],[w63,w3,w4,w2,w15],[w64,w4,w2,w15],[w0,w2,w65,w13,w15],[w22,w66,w4,w2,w15],[w0,w2,w13,w15,w11],[w17,w0,w4,w2,w15],[w67,w3,w4,w13,w15],[w0,w2,w13,w68,w15],[w0,w3,w13,w15,w26],[w32,w66,w3,w13,w15],[w69,w3,w4,w2,w15],[w70,w3,w4,w2,w15],[w0,w3,w71,w2,w15],[w37,w72,w4,w2,w15],[w72,w3,w4,w13,w15],[w42,w73,w3,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 49) (nx := s4_x_3) (decHints s4_P 48 [2819066224727077771,795953900904712880,8490863655069779700,2678147211528053341,4482853637]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w22,w3,w4,w2,w74],[w3,w4,w2,w15,w75],[w76,w3,w4,w2,w15],[w3,w4,w28,w2,w15],[w34,w3,w4,w65,w15],[w3,w4,w77,w2,w15],[w3,w4,w78,w2,w15],[w4,w79,w2,w15,w11],[w3,w4,w5,w13,w15],[w42,w3,w79,w2,w15],[w3,w4,w2,w15,w80],[w81,w3,w4,w2,w15],[w82,w4,w2,w15,w30],[w3,w4,w13,w15,w30],[w42,w3,w2,w15,w83],[w32,w3,w4,w2,w30],[w84,w3,w4,w2,w15],[w3,w4,w2,w30,w26],[w7,w4,w2,w15,w31],[w7,w4,w13,w15,w11],[w7,w85,w4,w15,w11],[w7,w52,w4,w13,w15],[w7,w3,w13,w15,w74],[w32,w7,w3,w13,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 49) (nx := s4_x_3) (decHints s4_P 44 [2669239368452866323,11265151439172812850,1935294603640963762,2750040212089867]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_2 : List (List Nat) := [[w3,w4,w33,w2,w15],[w86,w3,w4,w2,w15],[w7,w3,w4,w87,w15],[w37,w4,w35,w2,w15],[w3,w4,w88,w15,w26],[w32,w3,w35,w2,w15],[w3,w4,w2,w15,w89],[w90,w3,w4,w2,w15],[w37,w4,w88,w15],[w3,w4,w88,w15,w91],[w90,w3,w35,w2,w15],[w37,w92,w2,w15],[w93,w3,w4,w2,w15],[w82,w4,w2,w94,w15],[w3,w95,w4,w2,w15],[w34,w96,w3,w4,w15],[w97,w3,w4,w2,w15],[w37,w9,w4,w2,w11],[w37,w4,w2,w13,w11],[w37,w42,w4,w2,w11],[w3,w4,w2,w11,w38],[w39,w3,w4,w2,w15],[w3,w9,w13,w15,w11],[w17,w3,w4,w13,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_2 : LevelN true s4_T 4 s4_d_4_2 := levelStep_fast (nl := 49) (nx := s4_x_3) (decHints s4_P 48 [7863532353309774012,79256157223945231,13865313345482724623,1313963428126376706,52317]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_3 : List (List Nat) := [[w16,w3,w4,w2,w11],[w3,w4,w2,w98,w15],[w99,w3,w4,w2,w15],[w3,w4,w100,w2,w15],[w42,w101,w3,w2,w15],[w3,w4,w40,w2,w15],[w4,w2,w11,w38],[w39,w4,w2,w15,w11],[w9,w13,w15,w11],[w18,w2,w13,w15,w11],[w17,w4,w13,w15,w11],[w16,w4,w2,w13,w11],[w16,w4,w2,w11],[w4,w2,w98,w15,w11],[w99,w4,w2,w15,w11],[w4,w100,w2,w15,w11],[w4,w100,w2,w15],[w42,w101,w2,w15,w11],[w4,w2,w102,w15,w11],[w17,w18,w4,w2,w15],[w4,w40,w2,w15,w11],[w3,w9,w4,w94,w15],[w42,w3,w4,w94,w15],[w3,w4,w2,w41,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_3 : LevelN true s4_T 4 s4_d_4_3 := levelStep_fast (nl := 49) (nx := s4_x_3) (decHints s4_P 77 [15537439606018202624,4285693331766249336,8554952785080149901,21445724145314908,8588367841365475308,15405362468204781312,18173522787455975546]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_4 : List (List Nat) := [[w103,w3,w4,w2,w15],[w3,w36,w4,w2,w15],[w37,w3,w9,w13,w15],[w3,w4,w2,w10,w15],[w104,w3,w4,w2,w15],[w105,w4,w2,w94,w15],[w37,w9,w4,w94,w15],[w37,w42,w4,w94,w15],[w37,w4,w2,w41,w15],[w37,w103,w4,w2,w15],[w37,w4,w2,w43,w15],[w37,w4,w106,w15],[w37,w107,w2,w15],[w37,w42,w4,w108,w15],[w37,w36,w4,w2,w15],[w37,w9,w13,w15],[w37,w4,w2,w10,w15],[w37,w104,w4,w2,w15],[w104,w4,w2,w15],[w3,w13,w15,w38],[w109,w3,w9,w13,w15],[w3,w9,w13,w68,w15],[w110,w3,w9,w13,w15],[w52,w3,w9,w13,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_4 : LevelN true s4_T 4 s4_d_4_4 := levelStep_fast (nl := 49) (nx := s4_x_3) (decHints s4_P 106 [6179501386102942465,3135089339197281131,12718437800002404249,652898987632710914,11028897740136751333,1105065883596425003,17859371482789687544,8034723794150512048,6031367545356338169,1031573608457106357,1448416280121101]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_5 : List (List Nat) := [[w19,w3,w13,w15],[w3,w9,w13,w15,w111],[w16,w3,w9,w13,w15],[w109,w4,w2,w68,w15],[w3,w4,w2,w13,w46],[w110,w52,w4,w2,w15],[w34,w3,w4,w13,w15],[w16,w3,w4,w2,w74],[w3,w112,w13,w15,w26],[w34,w3,w13,w15,w74],[w16,w3,w4,w13,w26],[w3,w4,w113,w13,w15],[w16,w3,w4,w2,w111],[w34,w3,w4,w15,w111],[w114,w4,w2,w15],[w115,w4,w2,w15,w26],[w4,w2,w15,w116],[w6,w4,w2,w15,w74],[w4,w2,w15,w117,w118],[w119,w4,w2,w15,w120],[w3,w4,w2,w117,w26],[w42,w121,w3,w2,w15],[w122,w4,w2,w15,w123],[w3,w4,w57,w15,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_5 : LevelN true s4_T 4 s4_d_4_5 := levelStep_fast (nl := 49) (nx := s4_x_3) (decHints s4_P 60 [15833761447845814517,13903961915968846809,3629288673541903661,17434016018869834739,576592311364843499,1067356353298641431]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_6 : List (List Nat) := [[w3,w124,w2,w15,w26],[w125,w126,w4,w2,w15],[w3,w112,w2,w15,w111],[w127,w4,w2,w15,w26],[w128,w4,w2,w15,w74],[w129,w121,w3,w2,w15],[w130,w4,w2,w15,w74],[w53,w4,w2,w15,w26],[w34,w130,w4,w2,w15],[w34,w131,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_6 : LevelN true s4_T 4 s4_d_4_6 := levelStep_fast (nl := 49) (nx := s4_x_3) (decHints s4_P 11 [17379147910142169085,268498722]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4 : List (List Nat) := ((s4_d_4_0 ++ (s4_d_4_1 ++ s4_d_4_2)) ++ ((s4_d_4_3 ++ s4_d_4_4) ++ (s4_d_4_5 ++ s4_d_4_6)))
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append (LevelN_append s4_l_4_0 (LevelN_append s4_l_4_1 s4_l_4_2)) (LevelN_append (LevelN_append s4_l_4_3 s4_l_4_4) (LevelN_append s4_l_4_5 s4_l_4_6)))
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 154 = s4_d_4.length := by decide +kernel
def s4_d_5_0 : List (List Nat) := [[w3,w4,w60,w2,w15],[w3,w4,w2,w15,w25],[w0,w4,w2,w65,w15],[w0,w4,w2,w15,w11],[w0,w3,w2,w13,w15],[w0,w3,w4,w2,w15,w26],[w32,w66,w3,w4,w2,w15],[w37,w4,w1,w2,w15],[w3,w4,w1,w2,w13,w15],[w42,w3,w4,w2,w65,w15],[w3,w4,w1,w2,w15,w74],[w72,w3,w4,w2,w15],[w22,w3,w4,w2,w15],[w3,w4,w1,w2,w15,w26],[w32,w3,w4,w2,w65,w15],[w3,w4,w79,w2,w15],[w3,w4,w2,w15,w30],[w7,w82,w4,w2,w15],[w7,w4,w2,w15,w11],[w7,w3,w4,w2,w13,w15],[w7,w3,w4,w13,w15],[w7,w42,w3,w4,w2,w15],[w7,w85,w3,w4,w15],[w7,w3,w4,w2,w15,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_0 : LevelN true s4_T 5 s4_d_5_0 := levelStep_fast (nl := 154) (nx := s4_x_4) (decHints s4_P 399 [2070370791790785504,64158856513270050,3404492634825285755,14124683143347777806,1026757978520358408,8002900038471856060,1166567779664331021,4747447118952274683,13911157201453442802,5314088389385892178,270234115294299052,14712332166336881023,1495634885479501856,6647965075412048659,17015495498745843728,16941996646878425616,798259379757514784,6577496006213102353,18183270507580809523,870797684249821460,143016842128134235,12961371882455503137,5745259351971326720,274984366853203186,14833640298016797,17441646223928844531,11245734642076822919,15294471784826470411,5418122872554720029,90365570474512432,2180028440579818224,3341124543825454418,18362377451290563851,8938325926824906769,4903879567949832420,9151543673843921077,971017]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_1 : List (List Nat) := [[w32,w7,w3,w4,w2,w15],[w7,w3,w4,w2,w15,w26],[w3,w4,w35,w2,w15],[w3,w4,w88,w15],[w92,w3,w2,w15],[w3,w4,w2,w15,w31],[w37,w82,w4,w2,w15],[w82,w3,w4,w2,w15,w26],[w32,w96,w3,w4,w2,w15],[w37,w4,w2,w11],[w3,w9,w4,w2,w15,w11],[w3,w4,w2,w13,w15,w11],[w42,w3,w4,w2,w15,w11],[w17,w3,w4,w2,w15],[w9,w4,w2,w15,w11],[w4,w2,w13,w15,w11],[w42,w4,w2,w15,w11],[w18,w4,w2,w15,w11],[w17,w4,w2,w15,w11],[w3,w4,w132,w2,w15],[w37,w3,w9,w4,w2,w15],[w37,w3,w4,w2,w13,w15],[w37,w42,w3,w4,w2,w15],[w37,w4,w132,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_1 : LevelN true s4_T 5 s4_d_5_1 := levelStep_fast (nl := 154) (nx := s4_x_4) (decHints s4_P 432 [17567774889388167920,72867947012631825,9170720703080755681,17879061968343474682,4680895959217869652,1648931077268960847,1302072568130180126,1399547542261260765,78483642303655970,14407314279424651393,2247696700423607055,17866344767432225095,3882140395350657265,1179399459601923342,2275145822329847056,1157426150313099187,1097241430723862492,1234005037631513591,3533442402286019983,221005339610449678,10350103938479516464,11597269556547335352,8948505833446519671,17753444457811426711,7732584861523349458,1280416418929767987,11790902569291505727,13234527411707186714,12506339024582277793,8897895906614999863,18248481768622629345,18108718122867431939,5408285814668808168,17937978260272455169,5023115160457371739,157347884404244239,17568824742099743986,16502861327183925779,2312017952376946945,5560678975489110706,17295423569441882592,4175786376105729829,3518777]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_2 : List (List Nat) := [[w37,w105,w4,w2,w15],[w37,w9,w4,w2,w15],[w37,w4,w2,w13,w15],[w37,w42,w4,w2,w15],[w3,w4,w2,w15,w38],[w3,w9,w13,w15],[w109,w3,w4,w2,w13,w15],[w3,w4,w2,w13,w68,w15],[w110,w3,w4,w2,w13,w15],[w52,w3,w4,w2,w13,w15],[w3,w4,w2,w13,w15,w74],[w3,w4,w13,w15,w26],[w32,w3,w2,w13,w15],[w3,w4,w2,w13,w15,w111],[w3,w4,w2,w15,w111],[w16,w3,w4,w2,w13,w15],[w16,w3,w4,w2,w15],[w115,w4,w2,w15],[w6,w4,w2,w15],[w3,w4,w2,w13,w15],[w3,w4,w2,w15,w117],[w42,w3,w2,w15,w74],[w42,w3,w4,w2,w15,w26],[w122,w3,w4,w2,w15,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_2 : LevelN true s4_T 5 s4_d_5_2 := levelStep_fast (nl := 154) (nx := s4_x_4) (decHints s4_P 395 [9872066323830308992,1640253617562055839,6886137904209764227,2033824482075385730,3886639848506759225,1051663052956263920,17903480010067839078,15663385306541883545,13369097679119358372,1160834281531518849,1027703821156958736,4549756434639627075,17383827436130256371,16331725888601340737,1316216252456498096,4591968250367459157,1099705540347576086,4845844544462085916,14266945260023120930,14070992493952844002,9507774207009155571,2536159218280406818,14276603388423906371,17599842382543983100,1157537465132072730,2382235011688102207,17722701733914686020,3612788788466573583,5906030210726191375,13106061710154156790,481742276229007102,5413057899774862350,4747469176381395486,1953214663400236610,3666511304272162576,7125287480029482802,2612847210088481331,3630800766386505458,10453522162]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_3 : List (List Nat) := [[w3,w4,w2,w15,w74,w123],[w125,w3,w4,w2,w15,w26],[w56,w3,w4,w2,w15,w74],[w3,w112,w4,w2,w15,w26],[w3,w4,w2,w15,w74,w111],[w129,w3,w4,w2,w15,w26],[w34,w3,w4,w2,w15,w74],[w34,w3,w4,w2,w15],[w3,w4,w71,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_3 : LevelN true s4_T 5 s4_d_5_3 := levelStep_fast (nl := 154) (nx := s4_x_4) (decHints s4_P 86 [15779679612351484527,3512544904327913135,13804643484763657204,17743042816182804978,4838765251325273632,1015771755968590959,2465265538899642815,13795635829121450227,7354396591032218042,956794733486564]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5 : List (List Nat) := ((s4_d_5_0 ++ s4_d_5_1) ++ (s4_d_5_2 ++ s4_d_5_3))
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := (LevelN_append (LevelN_append s4_l_5_0 s4_l_5_1) (LevelN_append s4_l_5_2 s4_l_5_3))
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 81 = s4_d_5.length := by decide +kernel
def s4_d_6_0 : List (List Nat) := [[w0,w3,w4,w2,w15],[w3,w4,w1,w2,w15],[w7,w3,w4,w2,w15],[w82,w3,w4,w2,w15],[w3,w4,w2,w15,w11],[w4,w2,w15,w11],[w37,w3,w4,w2,w15],[w37,w4,w2,w15],[w3,w9,w4,w2,w15],[w3,w4,w2,w13,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6_0 : LevelN true s4_T 6 s4_d_6_0 := levelStep_fast (nl := 81) (nx := s4_x_5) (decHints s4_P 381 [3477026108918993632,915321577381169584,8885089357927590702,3319155126472276255,120472458548601584,1563518925317653006,18090417704397639188,3187991904380476209,3521880892203081952,1011286832984146656,14899233321952043252,1215987381483422896,1828252411613241118,2306142089497874195,2427704154987954448,1273118773036805214,1787948787173492208,15055765429839470129,3743301772655083293,2234698075024396771,1237678682355662045,12915709195551913535,16150154558396436027,12397850136705816048,17357132383680262368,14996720933736080193,13763316046370045663,5977326964326285071,1297703207441724975,2237475506152935938,2532199613066052093,6783018357689820959,4775488372583637476,585267660318899279,15057246932769379663,2459515300101488077,16313957739211465444,17538731038785720128,951968075313028]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_d_6_1 : List (List Nat) := [[w42,w3,w4,w2,w15],[w3,w4,w2,w15,w74],[w32,w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6_1 : LevelN true s4_T 6 s4_d_6_1 := levelStep_fast (nl := 81) (nx := s4_x_5) (decHints s4_P 125 [2553261855100445186,16298776103490833710,17424906674405279217,17448139170868358625,18141092224102883986,16385782920633381420,12893828760376222451,3733364184746192673,8572970522632925726,2315469942084814287,16315680403747774753,1084379449180496704,3606874100622048828,78]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_d_6 : List (List Nat) := (s4_d_6_0 ++ s4_d_6_1)
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := (LevelN_append s4_l_6_0 s4_l_6_1)
def s4_x_6 := toC16 s4_d_6
theorem s4_n_6 : 13 = s4_d_6.length := rfl
def s4_d_7 : List (List Nat) := [[w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelN true s4_T 7 s4_d_7 := levelStep_fast (nl := 13) (nx := s4_x_6) (decHints s4_P 26 [4380732963934739339,14540086542037286323,4238101927743667915]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_l_7 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w4,w133],[w35,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w4,w1,w2],[w8,w4,w2],[w66,w4,w2],[w96,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7957419012188434030
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64]
def s6_QM : List Nat := [1,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,0,2,3]]
def s6_d_1 : List (List Nat) := [[w134,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w66,w3,w4],[w7,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12801]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 570277004552308714
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false),(3689348814741910323,3,[0,3,2],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(0,[(0,0,2)]),(2,[(0,0,2)]),(0,[(2,0,1)]),(2,[(0,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64,128,256,512,1024]
def s8_QM : List Nat := [1,4,16,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 9 9 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,3,2,12,13,14,16,10,11,22,40,9,15,17,19],[21,4,31,5,6,7,8,18,20,23,24,25,26,27,28,29],[30,32,33,34,35,36,37,38,39,41]]
def s8_d_3 : List (List Nat) := [[w93,w3,w4,w15],[w135,w2,w15,w11],[w4,w2,w136,w11],[w137,w3,w135,w15],[w138,w137,w3,w4],[w139,w2,w15,w11],[w4,w2,w140,w15],[w137,w3,w112,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 8 = s8_d_3.length := rfl
def s8_d_4_0 : List (List Nat) := [[w3,w4,w2,w88,w15],[w3,w4,w2,w15,w31],[w3,w141,w4,w2,w15],[w82,w4,w2,w15,w11],[w4,w2,w65,w15,w11],[w3,w135,w2,w65,w15],[w3,w135,w2,w15],[w73,w3,w2,w65,w15],[w137,w3,w4,w65,w15],[w3,w4,w2,w136,w15],[w3,w4,w2,w15,w142],[w138,w3,w4,w2,w15],[w143,w3,w4,w2,w15],[w144,w4,w2,w15,w11],[w17,w3,w4,w2,w15],[w144,w3,w145,w2,w15],[w144,w139,w3,w2,w15],[w139,w3,w2,w15],[w3,w4,w2,w146,w15],[w3,w115,w4,w2,w15],[w3,w4,w2,w15,w117],[w3,w4,w2,w147,w15],[w42,w137,w3,w4,w15],[w3,w4,w148,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 8) (nx := s8_x_3) (decHints s8_P 41 [2934132556062268209,2328645314121189810,864974929265174]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1 : List (List Nat) := [[w3,w4,w2,w149,w15],[w3,w150,w4,w2,w15],[w3,w4,w2,w87,w15],[w126,w3,w4,w2,w15],[w3,w112,w2,w15,w26],[w3,w112,w2,w15],[w121,w3,w2,w15,w26],[w137,w3,w4,w15,w26],[w3,w151,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 8) (nx := s8_x_3) (decHints s8_P 9 [485997899810]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4 : List (List Nat) := (s8_d_4_0 ++ s8_d_4_1)
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append s8_l_4_0 s8_l_4_1)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 33 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := [[w82,w3,w4,w2,w15],[w3,w4,w2,w65,w15],[w3,w4,w2,w15,w11],[w144,w3,w4,w2,w15],[w42,w3,w4,w2,w15],[w3,w152,w4,w2,w15],[w32,w3,w4,w2,w15],[w3,w4,w2,w15,w26],[w137,w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 33) (nx := s8_x_4) (decHints s8_P 177 [1160002510378962448,5986161412498653505,3535448990954960561,2167710658425768763,11609914024919050778,12881170286210251553,16154732649680789813,12907844512470158368,227364720101911575,14051814180124680224,5409069589107573545,16360944268413250241,150235899581116592,808311692728666912,51]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 9 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 9) (nx := s8_x_5) (decHints s8_P 24 [5779271791622074625,4069263585376]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 16765468383585691818
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[1,3,5,7,11,13,14,15],[0,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,128,2048,8192,16384,32768]
def s9_QM : List Nat := [1,4,16,64,256,512,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,7,1,10,11,5,6,12,16,2,4,8,9,3,14]]
def s9_d_3 : List (List Nat) := [[w3,w4,w61,w15],[w153,w3,w2,w15],[w154,w3,w4,w2],[w3,w135,w2,w15],[w72,w3,w4,w15],[w3,w4,w155,w2],[w3,w9,w13,w15],[w3,w4,w156,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 8 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w0,w3,w4,w2,w15],[w3,w4,w1,w2,w15],[w7,w3,w4,w2,w15],[w82,w3,w4,w2,w15],[w3,w9,w4,w2,w15],[w3,w4,w2,w13,w15],[w42,w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 8) (nx := s9_x_3) (decHints s9_P 12 [140810609180722]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 7 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 7) (nx := s9_x_4) (decHints s9_P 16 [7286265830315893650,10355633]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 3385632680530685692
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13],[0,1,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192]
def s10_QM : List Nat := [1,2,256,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [45024]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 791519712142691068
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,64,128,512,2048]
def s11_QM : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 4539134736135503614
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s12_QM : List Nat := [1,256,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 12 4 16 18764998447377 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1504]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 215613122155512574
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,512]
def s13_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12948046500200494
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32]
def s14_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 16918030148870662856
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12442509728149187756
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,128]
def s16_QM : List Nat := [1,2,16,64]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 3 := lowSearch s16_B s16_l_2 (by decide +kernel)

def s17_T : Nat := 13079773147199484
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,8,[2,1,4,3],false) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (1085102592571150095,7,[1,0,4,3],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (17361641481138401520,6,[4,1,3,0],true) := mkSlice (w := 4) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (47851476196393130,5,[1,2,4],false) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (281470681808895,5,[2,1,3,0],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (187647121205930,4,[2,1,3],false) := mkSlice (w := 1) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (16557098929935,4,[1,3,0],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (11574427654092267680,4,[1,3,4],true) := mkSlice (w := 5) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (14757395258967641292,4,[3,4,2,0],true) := mkSlice (w := 2) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_19 : SliceProp true s17_R s17_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,8,[2,1,4,3],false),(1085102592571150095,7,[1,0,4,3],false),(17361641481138401520,6,[4,1,3,0],true),(71777214294589695,6,[0,1,2,4],false),(47851476196393130,5,[1,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(281470681808895,5,[2,1,3,0],false),(217020518514230019,4,[0,3,4],false),(187647121205930,4,[2,1,3],false),(16557098929935,4,[1,3,0],false),(11574427654092267680,4,[1,3,4],true),(723401728380766730,4,[1,4,3],false),(2459565876494606882,4,[2,3,4],false),(6148914691236517205,4,[1,2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(14757395258967641292,4,[3,4,2,0],true),(71776119077928960,3,[0,1,2],false),(14355442858917939,3,[0,2,4],false),(23925738098196565,3,[1,2,4],false),(361700864190383365,3,[1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_19
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(0,[(1,0,1)]),(0,[(1,0,1),(1,1,3)]),(2,[(1,1,2)]),(0,[(1,0,1),(3,1,3)]),(3,[(1,1,2)]),(7,[(2,0,1)]),(2,[(3,1,2),(3,4,3)]),(2,[(3,1,2)]),(0,[(1,0,1),(1,1,2)]),(0,[(1,1,2)]),(7,[(0,0,2)]),(2,[(1,0,1),(0,4,3)]),(2,[(1,0,1)]),(2,[(1,0,1),(2,4,2)]),(0,[(1,0,1),(3,1,2)]),(2,[(2,0,1)]),(0,[(1,0,1),(2,4,3)]),(2,[(1,0,2),(0,4,3)]),(2,[(1,0,2),(2,4,1)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(0,[(1,0,1),(2,4,2)]),(0,[(1,0,1),(0,2,3)]),(0,[(1,0,1),(1,2,3)]),(1,[(1,2,3),(0,4,1)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(2,[(1,0,2),(0,4,1)]),(1,[(1,2,3),(2,4,0)]),(0,[(1,2,3),(2,4,1)]),(0,[(1,0,1),(3,2,3)]),(1,[(3,2,3)]),(2,[(3,0,2)]),(0,[(1,0,1),(2,2,3)]),(0,[(2,2,3)]),(0,[(3,0,1)]),(0,[(3,0,1),(1,4,3)]),(1,[(1,0,3)]),(1,[(1,2,3),(1,4,0)]),(0,[(3,0,1),(1,4,2)]),(1,[(1,0,2)]),(0,[(1,1,3)]),(1,[(3,0,3),(3,4,1)]),(1,[(3,0,3)]),(9,[(0,0,2)]),(0,[(1,1,2),(2,4,3)]),(0,[(3,1,2)]),(3,[(3,1,3)]),(0,[(3,1,2),(1,4,3)]),(4,[(2,0,1)]),(0,[(1,2,3),(3,0,1)]),(1,[(3,2,3),(1,4,0)]),(0,[(3,0,1),(2,2,3)]),(0,[(2,1,3)]),(0,[(3,1,2),(1,4,0)]),(0,[(3,0,2)]),(0,[(1,1,2),(2,1,3)]),(1,[(1,0,2),(0,4,1)]),(4,[(3,0,2),(1,3,1)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,1,3)]),(2,[(0,1,2)]),(3,[(3,2,3)]),(0,[(3,0,2),(0,1,3)]),(2,[(2,1,2),(3,4,3)]),(0,[(1,1,3),(1,1,2)]),(0,[(1,2,3),(1,4,1)]),(2,[(2,1,2)]),(0,[(0,1,2)]),(0,[(1,1,3),(2,1,2)]),(4,[(1,0,2)]),(1,[(1,0,3),(1,0,2)]),(3,[(0,2,3)]),(0,[(2,1,2),(1,4,0)]),(12,[(1,0,1)]),(0,[(2,1,2)]),(0,[(1,1,3),(1,4,0)]),(1,[(3,0,3),(1,4,0)]),(4,[(2,0,2),(3,3,1)]),(4,[(2,0,2)]),(0,[(1,1,3),(3,1,2)]),(0,[(1,1,3),(2,4,2)]),(1,[(1,0,3),(2,4,2)]),(0,[(1,0,3)]),(0,[(1,1,3),(1,4,2)]),(0,[(1,1,2),(1,4,3)]),(0,[(1,0,3),(0,4,2)]),(4,[(0,0,1)]),(3,[(3,1,2)]),(4,[(3,0,1)]),(6,[(0,2,3),(1,0,2)]),(1,[(3,2,3),(1,2,3)]),(4,[(0,0,2)]),(4,[(3,0,2)]),(0,[(2,0,3)]),(0,[(1,1,3),(1,0,2)]),(0,[(1,1,3),(3,0,2)]),(0,[(0,1,2),(1,4,3)]),(0,[(2,1,2),(1,4,3)]),(0,[(1,1,3),(3,4,2)]),(0,[(2,2,3),(1,4,1)]),(3,[(2,0,1),(1,1,2)]),(12,[(2,0,1)]),(0,[(2,1,3),(1,4,2)]),(4,[(3,0,2),(3,3,1)]),(12,[(1,0,2)]),(11,[(1,0,1)]),(0,[(1,1,2),(2,4,0)]),(0,[(1,0,3),(0,4,1)]),(0,[(1,0,2),(2,1,3)]),(0,[(3,0,2),(2,1,3)]),(0,[(1,2,3),(0,4,1)]),(1,[(3,0,3),(1,4,2)]),(0,[(1,0,2),(3,1,3)]),(0,[(3,0,2),(3,1,3)]),(2,[(0,0,1),(3,4,3)]),(0,[(0,1,2),(1,0,3)]),(0,[(2,1,2),(1,0,3)]),(2,[(0,0,1),(1,4,2)]),(8,[(1,0,2)]),(2,[(0,0,1)]),(2,[(0,0,1),(3,4,2)]),(0,[(3,1,2),(1,0,3)]),(0,[(1,1,2),(1,0,3)]),(1,[(1,0,2),(2,4,3)]),(7,[(3,0,2)]),(8,[(1,0,1)]),(8,[(2,0,1)]),(9,[(2,0,2)]),(2,[(3,0,1)]),(0,[(2,0,3),(0,1,2)]),(9,[(0,1,2)]),(0,[(1,1,2),(0,0,1)]),(0,[(1,1,2),(0,0,2)]),(0,[(1,1,2),(2,2,3)]),(0,[(2,0,3),(1,1,2)]),(1,[(1,0,2),(0,4,3)]),(2,[(1,0,1),(0,4,2)]),(0,[(1,0,3),(2,4,2)]),(1,[(3,2,3),(1,0,2)]),(0,[(1,0,3),(2,4,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(3,0,2),(1,4,3)]),(1,[(3,2,3),(2,4,0)]),(0,[(1,2,3),(1,1,2)]),(4,[(2,0,2),(1,3,1)]),(8,[(2,0,2)]),(0,[(2,0,3),(2,1,2)]),(0,[(1,0,2),(2,1,2)]),(0,[(1,2,3),(2,1,2)]),(12,[(2,0,1),(1,3,2)]),(0,[(2,0,3),(3,1,2)]),(0,[(3,1,2),(1,2,3)]),(4,[(2,1,2)]),(4,[(0,1,2)]),(9,[(2,1,2)]),(4,[(1,1,2)]),(9,[(2,1,2),(3,3,0)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,0,2),(1,2,3)]),(0,[(1,0,2),(2,4,3)]),(0,[(3,0,2),(1,4,1)]),(2,[(0,1,2),(1,1,2)]),(4,[(1,0,1)]),(0,[(1,2,3),(3,4,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,6,7,8,9,10,12,13,14,17,18,19,21],[0,1,11,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,64,128,256,512,1024,4096,8192,16384,131072,262144,524288,2097152]
def s17_QM : List Nat := [1,2,2048,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 185 185 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[7,5,16,3,2,4,9,6,14,8,15,1,12,17,18,13],[0,10,19,67,94,35,37,39,32,90,22,86,31,44,11,28],[87,33,57,48,30,46,38,77,124,82,60,24,49,78,149,64],[113,139,151,84,85,40,65,63,110,76,58,143,99,108,29,339],[51,68,144,27,136,102,140,158,45,137,52,92,103,192,195,101],[142,160,185,194,245,288,89,186,199,202,221,239,242,264,268,334],[336,364,367,412,120,132,61,187,189,193,197,220,243,244,265,266],[269,316,317,327,328,118,188,190,212,237,258,259,263,267,272,276],[295,349,366,91,737,131,123,106,198,201,204,210,214,215,222,224],[230,236,240,246,248,26,252,257,262,275,279,310,318,326,329,330],[335,348,379,381,184,604,679,117,73,191,196,25,205,209,211,229],[231,238,249,250,251,253,277,278,281,284,285,286,289,290,298,301],[303,304,305,307,312,313,315,319,320,321,323,324,325,332,346,363],[368,386,405,417,81,112,62,628,738,95,66,166,200,203,213,216],[225,227,234,235,247,254,256,261,273,291,292,294,296,297,314,322],[333,337,338,342,343,351,354,356,365,371,376,380,382,384,391,392],[395,407,410,413,415,427,440,138,521,611,56]]
def s17_d_2 : List (List Nat) := [[w157,w158,w112],[w121,w158,w159]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w160,w74,w161,w162],[w157,w163,w4,w38],[w164,w4,w165,w162],[w166,w167,w4,w15],[w168,w3,w167,w4],[w169,w167,w4,w15],[w169,w170,w15,w171],[w169,w15,w172,w162],[w173,w169,w15,w162],[w169,w174,w15,w162],[w175,w169,w26,w162],[w166,w176,w15,w159],[w157,w177,w4,w178],[w157,w177,w4,w179],[w157,w180,w112,w181],[w157,w182,w3,w112],[w121,w180,w181,w159],[w163,w183,w15,w159]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 3 [13329196019935]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 18 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[w184,w4,w2,w185,w162],[w186,w4,w187,w15,w162],[w188,w3,w4,w189,w162],[w160,w2,w190,w74,w162],[w3,w190,w74,w161,w162],[w160,w4,w187,w15,w162],[w160,w4,w15,w161,w162],[w191,w74,w26,w162,w192],[w121,w191,w74,w26,w162],[w193,w191,w4,w26,w162],[w32,w166,w74,w26,w162],[w166,w2,w194,w74,w162],[w195,w166,w74,w26,w162],[w166,w2,w15,w74,w159],[w166,w15,w74,w159,w26],[w166,w2,w74,w196,w162],[w195,w3,w74,w197,w162],[w3,w74,w198,w199,w162],[w200,w2,w15,w111,w162],[w177,w4,w74,w26,w162],[w177,w4,w74,w165,w162],[w201,w4,w2,w15,w159],[w163,w112,w74,w26,w162],[w3,w202,w74,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 8 [12705700318528272159,3]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w121,w163,w74,w26,w162],[w163,w203,w74,w26,w162],[w204,w163,w74,w26,w162],[w163,w4,w205,w26,w162],[w163,w4,w74,w159,w26],[w157,w163,w4,w74,w26],[w201,w4,w15,w159,w26],[w206,w207,w4,w2,w15],[w208,w207,w4,w2,w15],[w207,w3,w4,w209,w15],[w207,w3,w4,w210,w15],[w168,w191,w4,w26,w162],[w191,w15,w211,w162,w192],[w212,w191,w4,w213,w26],[w214,w191,w4,w15,w162],[w215,w191,w4,w15,w162],[w191,w15,w161,w162,w192],[w191,w4,w216,w26,w162],[w191,w187,w15,w162,w192],[w191,w217,w4,w15,w162],[w191,w2,w15,w218,w162],[w191,w4,w219,w26,w162],[w212,w191,w4,w159,w26],[w157,w212,w191,w4,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 5 [990186527]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_2 : List (List Nat) := [[w191,w15,w26,w218,w162],[w32,w166,w15,w211,w162],[w214,w32,w212,w3,w4],[w32,w166,w187,w15,w162],[w220,w2,w15,w190,w162],[w32,w166,w15,w161,w162],[w32,w160,w15,w161,w162],[w160,w15,w161,w162,w192],[w3,w190,w178,w162,w192],[w32,w166,w2,w15,w159],[w32,w166,w15,w159,w26],[w157,w32,w212,w3,w112],[w221,w3,w112,w15,w162],[w32,w222,w4,w26,w162],[w223,w203,w2,w15,w162],[w204,w223,w2,w15,w162],[w164,w4,w2,w224,w162],[w184,w4,w224,w165,w162],[w225,w184,w4,w224,w162],[w3,w226,w4,w165,w162],[w227,w177,w4,w165,w162],[w3,w4,w228,w224,w162],[w229,w3,w4,w224,w162],[w230,w4,w231,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_2 : LevelN true s17_T 4 s17_d_4_2 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 6 [17018887380414177180,1]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_3 : List (List Nat) := [[w168,w230,w4,w26,w162],[w166,w4,w205,w26,w162],[w175,w3,w4,w26,w162],[w169,w4,w170,w15,w162],[w3,w167,w4,w15,w162],[w232,w163,w4,w2,w15],[w232,w166,w4,w170,w15],[w232,w166,w4,w15,w26],[w3,w167,w4,w15,w192],[w168,w232,w3,w4,w26],[w169,w232,w181,w2,w15],[w169,w232,w4,w233,w15],[w169,w232,w4,w170,w15],[w169,w232,w4,w15,w26],[w232,w234,w4,w170,w15],[w232,w3,w4,w15,w172],[w173,w232,w3,w4,w15],[w232,w235,w4,w2,w15],[w232,w3,w4,w174,w15],[w175,w232,w3,w4,w26],[w232,w3,w167,w4,w15],[w232,w166,w170,w15,w162],[w169,w170,w15,w162,w192],[w169,w232,w233,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_3 : LevelN true s17_T 4 s17_d_4_3 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 15 [18243998507177032715,15043131904709681106,1306988020]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_4 : List (List Nat) := [[w169,w232,w2,w15,w171],[w169,w232,w170,w15,w162],[w169,w170,w15,w162],[w169,w2,w15,w236,w162],[w175,w169,w2,w15,w162],[w169,w232,w15,w26,w162],[w232,w234,w170,w15,w162],[w232,w3,w15,w172,w162],[w173,w232,w3,w15,w162],[w232,w235,w2,w15,w162],[w232,w3,w174,w15,w162],[w175,w232,w3,w26,w162],[w232,w3,w167,w15,w162],[w237,w4,w238,w15,w162],[w166,w217,w4,w15,w162],[w239,w166,w4,w26,w162],[w166,w4,w240,w159,w26],[w168,w166,w4,w159,w26],[w241,w166,w4,w26,w162],[w242,w166,w4,w159,w26],[w243,w244,w4,w26,w162],[w243,w166,w4,w159,w26],[w157,w243,w166,w4,w26],[w157,w166,w9,w4,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_4 : LevelN true s17_T 4 s17_d_4_4 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 24 [1005306430243077743,2449447070224772937,2255496316466624543,12843143669168988914,1246]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_5 : List (List Nat) := [[w166,w176,w15,w26,w162],[w244,w166,w4,w15,w159],[w157,w166,w112,w4,w15],[w121,w166,w4,w15,w159],[w168,w3,w217,w4,w162],[w177,w15,w165,w162,w192],[w157,w168,w3,w9,w4],[w157,w168,w3,w112,w4],[w168,w121,w3,w4,w159],[w239,w3,w4,w197,w162],[w168,w245,w4,w159,w26],[w243,w3,w4,w159,w26],[w157,w243,w3,w4,w26],[w246,w3,w4,w159,w26],[w247,w3,w4,w159,w26],[w180,w166,w4,w159,w26],[w37,w166,w4,w159,w26],[w3,w4,w248,w159,w26],[w157,w37,w166,w4,w26],[w169,w232,w249,w15,w162],[w177,w4,w249,w15,w162],[w204,w3,w250,w15,w162],[w251,w4,w199,w162],[w177,w4,w2,w252,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_5 : LevelN true s17_T 4 s17_d_4_5 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 5 [350841925369528175]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_6 : List (List Nat) := [[w169,w232,w4,w187,w15],[w232,w3,w4,w15,w165],[w232,w177,w4,w2,w15],[w232,w3,w217,w4,w15],[w253,w3,w167,w4,w15],[w253,w3,w4,w15,w254],[w255,w169,w170,w15,w162],[w255,w177,w15,w165,w162],[w37,w256,w4,w198,w162],[w257,w37,w4,w198,w162],[w177,w4,w15,w165,w162],[w177,w4,w258,w15,w162],[w177,w4,w224,w178,w162],[w177,w4,w15,w178,w162],[w177,w4,w178,w162],[w157,w3,w4,w224,w178],[w259,w4,w15,w178,w162],[w177,w217,w4,w15,w162],[w177,w4,w224,w179,w162],[w177,w4,w260,w15,w162],[w157,w177,w4,w2,w15],[w261,w4,w15,w224,w162],[w180,w177,w4,w165,w162],[w261,w177,w4,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_6 : LevelN true s17_T 4 s17_d_4_6 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 12 [17509383769531977951,17131748554424111]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_7 : List (List Nat) := [[w261,w4,w15,w165,w162],[w177,w4,w15,w262,w165],[w157,w177,w4,w15,w165],[w263,w4,w15,w224,w162],[w177,w4,w179,w162],[w177,w4,w15,w159,w26],[w157,w177,w4,w15,w26],[w201,w4,w15,w165,w162],[w37,w177,w4,w165,w162],[w264,w3,w217,w4,w15],[w37,w256,w217,w4,w162],[w3,w217,w4,w15,w265],[w37,w266,w217,w4,w162],[w267,w180,w217,w4,w162],[w37,w0,w217,w4,w162],[w8,w180,w217,w4,w162],[w268,w217,w4,w15,w162],[w163,w217,w4,w15,w162],[w157,w269,w180,w4,w26],[w157,w37,w270,w4,w26],[w163,w183,w2,w15,w162],[w271,w163,w2,w15,w162],[w157,w163,w9,w4,w15],[w272,w3,w4,w15,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_7 : LevelN true s17_T 4 s17_d_4_7 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 6 [13976848119276171439]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_8 : List (List Nat) := [[w157,w273,w112,w4,w15],[w157,w274,w3,w112,w4],[w157,w163,w112,w4,w15],[w180,w3,w112,w275,w162],[w37,w3,w112,w275,w162],[w276,w3,w275,w15,w162],[w157,w180,w277,w112,w4],[w278,w157,w37,w112,w4],[w157,w3,w112,w181,w15],[w3,w4,w279,w15,w26],[w121,w163,w4,w15,w159],[w121,w180,w277,w4,w159],[w278,w37,w121,w4,w159],[w3,w280,w4,w15,w159],[w121,w3,w181,w15,w159],[w163,w281,w4,w15,w162],[w182,w163,w4,w26,w162],[w163,w4,w282,w26,w162],[w283,w284,w4,w26,w162],[w163,w4,w285,w26,w162],[w157,w283,w163,w4,w26],[w163,w183,w15,w26,w162],[w271,w163,w15,w26,w162],[w286,w163,w4,w15,w159]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_8 : LevelN true s17_T 4 s17_d_4_8 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 14 [18324895083256740895,18311366764500057060,59561155341]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_9 : List (List Nat) := [[w222,w4,w15,w159,w26],[w37,w0,w26,w218,w162],[w8,w180,w26,w218,w162],[w287,w3,w4,w26,w162],[w288,w3,w275,w15,w162],[w37,w0,w275,w26,w162],[w3,w275,w33,w15,w162],[w8,w180,w275,w26,w162],[w289,w163,w4,w15,w162],[w163,w4,w2,w290,w162],[w291,w3,w2,w15,w162],[w163,w4,w260,w292,w162],[w293,w3,w4,w260,w162],[w293,w3,w4,w294,w162],[w212,w163,w4,w260,w162],[w204,w163,w4,w178,w162],[w295,w4,w2,w15,w162],[w296,w3,w297,w15,w162],[w296,w3,w298,w15,w162],[w299,w4,w260,w15,w162],[w204,w3,w300,w15,w162],[w296,w3,w260,w15,w162],[w296,w3,w301,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_9 : LevelN true s17_T 4 s17_d_4_9 := levelStep_fast (nl := 18) (nx := s17_x_3) (decHints s17_P 0 []) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := (((s17_d_4_0 ++ s17_d_4_1) ++ (s17_d_4_2 ++ (s17_d_4_3 ++ s17_d_4_4))) ++ ((s17_d_4_5 ++ s17_d_4_6) ++ (s17_d_4_7 ++ (s17_d_4_8 ++ s17_d_4_9))))
set_option maxRecDepth 16384 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append (LevelN_append (LevelN_append s17_l_4_0 s17_l_4_1) (LevelN_append s17_l_4_2 (LevelN_append s17_l_4_3 s17_l_4_4))) (LevelN_append (LevelN_append s17_l_4_5 s17_l_4_6) (LevelN_append s17_l_4_7 (LevelN_append s17_l_4_8 s17_l_4_9))))
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 239 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := [[w177,w4,w2,w13,w15,w162],[w16,w163,w4,w2,w15,w162],[w16,w204,w3,w2,w15,w162],[w37,w3,w4,w2,w302,w162],[w163,w203,w2,w13,w15,w162],[w204,w163,w2,w13,w15,w162],[w163,w4,w2,w303,w15,w162],[w304,w163,w4,w2,w15,w162],[w204,w305,w2,w13,w15,w162],[w305,w4,w2,w303,w15,w162],[w166,w4,w2,w15,w117,w162],[w168,w3,w4,w2,w117,w162],[w3,w4,w2,w117,w224,w162],[w163,w4,w2,w15,w117,w162],[w204,w3,w2,w15,w117,w162],[w306,w4,w2,w15,w117,w162],[w306,w4,w2,w15,w162],[w3,w4,w2,w74,w185,w162],[w184,w4,w2,w307,w15,w162],[w3,w4,w2,w307,w15,w308],[w227,w3,w4,w2,w185,w162],[w309,w4,w2,w15,w185,w162],[w309,w4,w2,w15,w162],[w42,w166,w2,w15,w74,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 33 [1962579356131511221,13527788216687206858,13093968763217293538,254397860763]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w42,w201,w4,w2,w15,w162],[w42,w253,w184,w2,w15,w162],[w42,w177,w4,w2,w15,w162],[w163,w4,w2,w310,w15,w162],[w305,w4,w2,w310,w15,w162],[w42,w163,w203,w2,w15,w162],[w42,w204,w163,w2,w15,w162],[w163,w311,w4,w2,w15,w162],[w42,w204,w305,w2,w15,w162],[w204,w312,w3,w2,w15,w162],[w42,w222,w4,w2,w15,w162],[w166,w4,w149,w15,w162],[w253,w186,w4,w2,w15,w162],[w313,w186,w4,w2,w15,w162],[w186,w4,w181,w2,w15,w162],[w314,w186,w4,w2,w15,w162],[w3,w4,w187,w15,w162,w315],[w188,w316,w4,w2,w162],[w188,w3,w4,w2,w162,w317],[w188,w3,w318,w4,w2,w162],[w3,w2,w190,w74,w162],[w3,w152,w187,w74,w162],[w3,w4,w187,w15,w190,w162],[w253,w160,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 41 [3153576265553525627,6467716311318209051,17418585305349031925,12232895951083352274,2076438708]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w160,w4,w2,w15,w190,w162],[w160,w4,w2,w15,w162],[w3,w4,w15,w190,w161,w162],[w191,w2,w15,w74,w162,w192],[w191,w4,w74,w26,w162],[w212,w191,w4,w2,w74,w162],[w191,w4,w2,w15,w162,w319],[w193,w191,w4,w2,w15,w162],[w3,w4,w74,w26,w162,w320],[w32,w166,w2,w15,w74,w162],[w32,w3,w74,w26,w162,w192],[w32,w121,w3,w74,w26,w162],[w193,w32,w3,w4,w26,w162],[w32,w163,w4,w2,w74,w162],[w32,w201,w4,w2,w15,w162],[w32,w166,w2,w74,w162],[w230,w2,w15,w74,w162,w192],[w230,w4,w2,w15,w162,w319],[w166,w321,w2,w15,w74,w162],[w232,w3,w2,w15,w74,w162],[w201,w321,w4,w2,w15,w162],[w322,w3,w4,w2,w15,w162],[w166,w9,w2,w15,w74,w162],[w166,w4,w15,w74,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 78 [1966801894105628507,1962192278199683915,4254726230180313915,1009404326040195615,3495339275692023595,12835149201385575211,9363019784378331640,5436605311871586501,5022838155715525081,3273227]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w195,w166,w4,w15,w74,w162],[w168,w3,w4,w74,w26,w162],[w195,w168,w3,w4,w74,w162],[w168,w0,w3,w2,w74,w162],[w166,w323,w2,w15,w74,w162],[w324,w166,w2,w15,w74,w162],[w166,w2,w240,w74,w162],[w168,w166,w2,w74,w162],[w166,w2,w15,w325,w162],[w166,w2,w326,w15,w74,w162],[w327,w166,w2,w15,w74,w162],[w166,w2,w15,w74,w26,w162],[w166,w15,w74,w26,w162],[w195,w166,w2,w15,w74,w162],[w195,w166,w15,w74,w162],[w166,w328,w2,w15,w74,w162],[w34,w166,w2,w15,w74,w162],[w166,w329,w2,w15,w74,w162],[w314,w166,w2,w15,w74,w162],[w166,w2,w15,w330,w74,w162],[w3,w2,w15,w74,w159,w192],[w3,w2,w15,w74,w197,w162],[w3,w15,w74,w159,w26,w192],[w3,w15,w74,w197,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 47 [11653660111560291228,3453032720810779150,17506109617986524415,11250821996946988834,17574450162650915247,15004625]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w324,w3,w2,w240,w74,w162],[w3,w323,w2,w240,w74,w162],[w168,w166,w3,w2,w74,w162],[w331,w2,w15,w74,w162,w192],[w332,w3,w2,w15,w74,w162],[w200,w4,w2,w15,w162],[w255,w3,w187,w15,w74,w162],[w255,w3,w2,w224,w74,w162],[w3,w249,w15,w333,w162],[w255,w3,w74,w199,w162],[w200,w2,w15,w74,w162],[w3,w2,w15,w333,w111,w162],[w3,w2,w15,w74,w198,w162],[w3,w15,w74,w198,w26,w162],[w3,w15,w74,w198,w162],[w334,w3,w15,w74,w162],[w3,w2,w15,w74,w335,w162],[w255,w3,w336,w15,w74,w162],[w0,w3,w187,w15,w74,w162],[w122,w3,w4,w187,w15,w162],[w215,w3,w4,w15,w74,w162],[w337,w3,w4,w187,w15,w162],[w177,w4,w2,w15,w74,w162],[w3,w4,w224,w74,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 50 [12804492093119998779,193825208861307570,3110565342030728735,10711382998588187,18396927838967172639,46068]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w195,w3,w4,w224,w74,w162],[w0,w3,w2,w224,w74,w162],[w177,w4,w2,w224,w74,w162],[w338,w4,w2,w224,w74,w162],[w122,w3,w4,w2,w224,w162],[w3,w4,w224,w74,w165,w162],[w225,w3,w4,w224,w74,w162],[w3,w217,w4,w15,w74,w162],[w339,w3,w4,w15,w74,w162],[w163,w4,w2,w74,w26,w162],[w201,w4,w2,w15,w26,w162],[w3,w4,w2,w15,w159,w319],[w3,w112,w74,w26,w162,w340],[w157,w3,w112,w15,w74,w162],[w121,w3,w120,w74,w26,w162],[w121,w3,w74,w26,w162,w340],[w121,w3,w15,w74,w159,w162],[w163,w4,w74,w26,w162,w340],[w163,w4,w74,w26,w162],[w3,w203,w74,w26,w162,w340],[w3,w203,w74,w26,w162],[w204,w3,w74,w26,w162,w340],[w3,w4,w205,w26,w162,w340],[w3,w4,w205,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 62 [811441227807424267,17009525060378093488,9154988942763737311,17320586941042134514,1005800130371993399,18293014424210014204,145153792872111930,11228586022804742367,47429597995]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w3,w4,w74,w159,w26,w340],[w157,w3,w4,w74,w26,w340],[w331,w4,w15,w26,w162],[w201,w4,w15,w74,w26,w162],[w201,w4,w15,w26,w162],[w168,w3,w4,w26,w162],[w3,w4,w15,w159,w26,w319],[w157,w193,w3,w4,w15,w26],[w3,w15,w74,w26,w218,w162],[w195,w201,w4,w15,w74,w162],[w195,w201,w4,w15,w162],[w341,w3,w4,w15,w162],[w331,w4,w2,w15,w111,w162],[w34,w201,w4,w2,w15,w162],[w314,w201,w4,w2,w15,w162],[w163,w203,w2,w15,w74,w162],[w204,w163,w2,w15,w74,w162],[w212,w163,w4,w2,w74,w162],[w163,w4,w2,w15,w330,w340],[w163,w4,w2,w15,w205,w162],[w212,w3,w203,w2,w74,w162],[w222,w2,w15,w74,w162],[w331,w4,w2,w15,w162,w319],[w201,w4,w2,w15,w330,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 47 [12948622301424120751,2735851265696096946,7792901276090180530,9173937041730679604,12738796175354576771,164]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w207,w3,w4,w2,w15,w162],[w207,w3,w4,w2,w15],[w342,w201,w4,w2,w15,w162],[w8,w3,w343,w15,w74,w162],[w344,w3,w4,w343,w15,w162],[w193,w3,w4,w343,w15,w162],[w337,w3,w4,w336,w15,w162],[w345,w3,w4,w343,w15,w162],[w0,w3,w336,w15,w74,w162],[w122,w3,w4,w336,w15,w162],[w191,w4,w15,w26,w162,w320],[w191,w4,w2,w15,w320,w340],[w212,w191,w4,w2,w15,w320],[w168,w191,w4,w2,w15,w162],[w191,w2,w15,w213,w162,w192],[w191,w4,w15,w213,w26,w162],[w191,w4,w15,w213,w211,w162],[w191,w4,w15,w211,w162],[w191,w4,w2,w15,w224,w162],[w191,w4,w2,w15,w213,w340],[w212,w191,w4,w2,w15,w213],[w191,w2,w15,w190,w162,w192],[w32,w160,w2,w15,w162,w192],[w32,w160,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 56 [18001133223558798155,5094330648242400525,17311645310054189583,1006786923872708081,6885176031642066941,1960743213985402884,16407090328897697199,15899668912]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w32,w191,w15,w26,w162,w192],[w191,w4,w15,w120,w26,w162],[w32,w121,w191,w15,w26,w162],[w32,w212,w191,w4,w26,w162],[w32,w177,w4,w2,w15,w162],[w32,w204,w191,w2,w15,w162],[w32,w191,w219,w2,w15,w162],[w191,w4,w2,w15,w162,w346],[w191,w4,w2,w347,w15,w162],[w191,w4,w2,w15,w162,w348],[w191,w4,w2,w15,w216,w162],[w344,w191,w4,w26,w162],[w191,w4,w349,w15,w162],[w160,w4,w2,w15,w162,w192],[w253,w191,w2,w15,w162,w192],[w191,w4,w15,w26,w162,w192],[w253,w191,w4,w187,w15,w162],[w191,w4,w187,w15,w162],[w253,w191,w4,w15,w26,w162],[w212,w191,w4,w2,w26,w162],[w191,w4,w2,w15,w159,w162],[w157,w191,w4,w2,w15,w162],[w121,w191,w4,w15,w26,w162],[w212,w191,w4,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 65 [16355227624858169887,16092400246692376639,5972018550391329504,6246300147189920693,12611960238030058811,1006792145788439814,16352658573328580686,9175240374004693819,9309685]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w191,w4,w15,w159,w26,w162],[w157,w191,w4,w15,w26,w162],[w350,w191,w4,w2,w15,w162],[w191,w4,w2,w15,w351,w162],[w177,w4,w2,w15,w162,w340],[w204,w191,w4,w2,w15,w162],[w212,w191,w4,w2,w162,w340],[w191,w4,w219,w2,w15,w162],[w352,w4,w15,w26,w162],[w3,w4,w15,w211,w162,w320],[w32,w212,w3,w4,w26,w320],[w32,w168,w3,w4,w26,w162],[w3,w4,w187,w15,w162,w320],[w3,w4,w2,w15,w159,w320],[w3,w4,w15,w159,w26,w320],[w299,w4,w15,w26,w162],[w32,w166,w2,w15,w213,w162],[w32,w3,w15,w211,w162,w192],[w32,w212,w3,w4,w213,w26],[w214,w32,w3,w4,w15,w162],[w32,w215,w3,w4,w15,w162],[w157,w3,w4,w15,w213,w26],[w163,w4,w2,w15,w213,w340],[w166,w4,w2,w15,w190,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 52 [1005716134890692831,6103794599562106254,7783344612956091743,2277830721980466098,1008173594621999871,11939522299720937469,8068123]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w32,w253,w166,w2,w15,w162],[w32,w166,w4,w15,w26,w162],[w32,w3,w187,w15,w162,w192],[w150,w2,w15,w190,w162,w192],[w32,w166,w2,w15,w190,w162],[w32,w3,w15,w161,w162,w192],[w32,w160,w2,w15,w190,w162],[w32,w3,w15,w190,w161,w162],[w160,w2,w15,w190,w162,w192],[w353,w2,w15,w190,w162,w192],[w3,w15,w190,w161,w162,w192],[w354,w3,w15,w190,w162,w192],[w324,w3,w2,w15,w190,w162],[w32,w324,w166,w2,w15,w162],[w32,w166,w2,w326,w15,w162],[w32,w166,w2,w15,w26,w162],[w32,w166,w15,w26,w162],[w32,w195,w166,w15,w162],[w32,w314,w166,w2,w15,w162],[w32,w3,w2,w15,w159,w192],[w32,w3,w2,w15,w197,w162],[w32,w3,w15,w159,w26,w192],[w32,w3,w15,w197,w26,w162],[w32,w3,w15,w198,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 55 [7706537729577477625,7489973143455659615,3437370488894369692,1978753350318094784,2237716581143412287,17563671391361724639,13984787529081758257,3548575864602608569]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w32,w3,w15,w198,w162],[w355,w3,w4,w187,w15,w162],[w32,w3,w217,w4,w15,w162],[w157,w32,w212,w3,w4,w2],[w3,w4,w2,w15,w356,w162],[w32,w3,w2,w15,w218,w162],[w221,w3,w4,w2,w15,w162],[w32,w212,w3,w112,w26,w162],[w157,w32,w3,w112,w15,w162],[w32,w212,w121,w3,w26,w162],[w32,w121,w3,w15,w159,w162],[w32,w3,w4,w219,w26,w162],[w32,w212,w3,w4,w159,w26],[w157,w32,w212,w3,w4,w26],[w3,w4,w15,w26,w356,w162],[w32,w3,w15,w26,w218,w162],[w221,w3,w4,w15,w26,w162],[w32,w357,w3,w2,w15,w162],[w163,w4,w2,w15,w224,w162],[w32,w163,w203,w2,w15,w162],[w32,w204,w163,w2,w15,w162],[w32,w223,w4,w2,w15,w162],[w32,w204,w3,w260,w15,w162],[w32,w204,w3,w301,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 41 [17871656473386295520,2589730255363158855,2762948236871947760,3719425667301433567,17697730071285567990,2453]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_12 : List (List Nat) := [[w32,w222,w4,w2,w15,w162],[w32,w222,w2,w15,w162],[w184,w4,w249,w15,w162],[w184,w4,w187,w15,w162],[w184,w4,w2,w224,w162],[w230,w4,w358,w15,w162],[w166,w4,w358,w15,w162],[w168,w3,w4,w358,w162],[w3,w359,w4,w15,w162],[w230,w4,w2,w15,w162,w308],[w3,w4,w187,w15,w162,w308],[w3,w4,w260,w15,w162,w308],[w3,w226,w4,w2,w224,w162],[w227,w177,w4,w2,w224,w162],[w227,w3,w4,w224,w165,w162],[w225,w227,w3,w4,w224,w162],[w230,w4,w205,w26,w162],[w230,w4,w360,w15,w162],[w230,w361,w4,w26,w162],[w230,w362,w4,w15,w26,w162],[w230,w4,w363,w15,w162],[w364,w230,w4,w26,w162],[w365,w230,w4,w26,w162],[w169,w4,w2,w15,w162,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_12 : LevelN true s17_T 5 s17_d_5_12 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 67 [1020808305085228217,17499403951678823195,1020628918261996919,12103282943099603723,17356776184040781951,4263552076533700607,4275528972817839072,11185581563191176091,605083]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_13 : List (List Nat) := [[w169,w4,w2,w15,w162],[w230,w4,w15,w26,w162,w192],[w168,w230,w4,w2,w15,w162],[w230,w121,w4,w15,w26,w162],[w230,w4,w15,w26,w162,w340],[w157,w230,w4,w15,w26,w162],[w237,w4,w2,w15,w162,w340],[w237,w4,w2,w15,w162],[w230,w204,w4,w2,w15,w162],[w230,w4,w366,w15,w162],[w255,w3,w205,w26,w162],[w4,w367,w205,w26,w162],[w362,w3,w4,w205,w26,w162],[w166,w4,w2,w15,w205,w162],[w3,w4,w205,w26,w162,w192],[w168,w3,w4,w2,w205,w162],[w175,w3,w4,w2,w15,w162],[w3,w205,w26,w162,w192],[w368,w3,w4,w26,w162],[w365,w3,w4,w205,w26,w162],[w365,w3,w4,w26,w162],[w256,w3,w4,w205,w26,w162],[w121,w3,w4,w205,w26,w162],[w157,w3,w4,w205,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_13 : LevelN true s17_T 5 s17_d_5_13 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 79 [12948332409321638809,13573785448206099377,9286206082513607091,3461494257695997447,12726033449675239435,16312606232153883890,12876551937988931585,12876548557534050739,433384275287062963]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_14 : List (List Nat) := [[w361,w362,w3,w4,w26,w162],[w362,w253,w3,w4,w15,w26],[w232,w166,w4,w2,w15,w162],[w166,w321,w4,w15,w26,w162],[w169,w232,w4,w2,w15,w162],[w232,w3,w4,w170,w15,w162],[w3,w4,w2,w15,w236,w162],[w232,w3,w4,w15,w26,w162],[w232,w3,w4,w2,w15,w340],[w168,w3,w321,w4,w26,w162],[w163,w321,w4,w2,w15,w192],[w232,w166,w4,w2,w15],[w166,w321,w4,w15,w26,w192],[w169,w232,w4,w2,w15,w192],[w232,w3,w4,w170,w15,w192],[w232,w3,w4,w15,w26,w192],[w168,w232,w3,w4,w2,w15],[w169,w232,w4,w2,w15],[w232,w3,w4,w170,w15],[w232,w3,w4,w2,w15,w236],[w175,w232,w3,w4,w2,w15],[w232,w3,w4,w15,w26],[w362,w3,w4,w15,w26,w192],[w168,w3,w321,w4,w26,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_14 : LevelN true s17_T 5 s17_d_5_14 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 88 [4556494362004656139,4620121145249585967,17533552062955719531,16934927256550831108,11246888067400645727,16074746898606600090,4896179919852404080,4583594566404903999,1005780034794682821,5753082437888311511,6846403347316988659,5704824739872395022,4895423458206233844]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_15 : List (List Nat) := [[w232,w166,w2,w15,w162],[w169,w232,w2,w15,w162,w192],[w232,w3,w170,w15,w162,w192],[w169,w232,w2,w15,w162],[w232,w3,w170,w15,w162],[w232,w3,w2,w15,w236,w162],[w175,w232,w3,w2,w15,w162],[w232,w3,w15,w26,w162],[w369,w4,w15,w26,w162],[w362,w4,w367,w15,w26,w162],[w362,w180,w3,w4,w26,w162],[w37,w362,w3,w4,w26,w162],[w163,w321,w4,w15,w26,w162],[w370,w163,w4,w2,w15,w162],[w237,w370,w4,w2,w15,w162],[w370,w3,w4,w238,w15,w162],[w166,w4,w2,w371,w15,w162],[w168,w166,w4,w2,w372,w162],[w243,w166,w4,w26,w162,w192],[w166,w4,w187,w15,w162],[w166,w4,w2,w15,w224,w162],[w253,w166,w4,w15,w26,w162],[w166,w4,w2,w240,w26,w162],[w168,w166,w4,w2,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_15 : LevelN true s17_T 5 s17_d_5_15 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 109 [6886612419143827353,16111954281942218239,5593785171078076433,18410688840443040223,16080399312195898632,17294544807197014801,17406309147995009309,9155447550505029607,11673241340410329855,16654304457073119,4556329161260778245,8866450460886022493,13743175947437650111,13959559832043675566,614662714004981681]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_16 : List (List Nat) := [[w166,w4,w2,w15,w159,w192],[w166,w4,w2,w15,w197,w162],[w166,w4,w240,w26,w162],[w168,w166,w4,w26,w162],[w166,w4,w15,w159,w26,w192],[w166,w4,w15,w197,w26,w162],[w373,w166,w4,w2,w15,w162],[w166,w4,w2,w15,w374,w162],[w166,w4,w15,w375,w162],[w166,w376,w2,w15,w162],[w166,w4,w377,w15,w162],[w166,w4,w249,w15,w162],[w166,w4,w378,w15,w162],[w166,w379,w2,w15,w162],[w166,w4,w2,w15,w380],[w166,w381,w2,w15,w162],[w166,w4,w382,w15,w162],[w166,w4,w2,w15,w383],[w242,w166,w4,w26,w162],[w243,w166,w4,w26,w162],[w166,w384,w2,w15,w162],[w166,w4,w385,w15,w162],[w166,w4,w386,w15,w162],[w244,w166,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_16 : LevelN true s17_T 5 s17_d_5_16 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 106 [2503750639242914082,13773009376387326523,3324151427556849906,1953188029704938012,1954812626521006632,6102970248860908066,2440685069512350501,16339655337562780203,2470492395997545392,4255375782152380895,8874802806316450274]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_17 : List (List Nat) := [[w166,w4,w2,w15,w159],[w157,w166,w4,w2,w15],[w244,w166,w4,w15,w26,w162],[w166,w112,w4,w15,w26,w162],[w121,w166,w4,w15,w26,w162],[w166,w4,w15,w159,w26,w162],[w166,w4,w15,w159,w26],[w157,w166,w4,w15,w26],[w166,w387,w2,w15,w162],[w166,w388,w2,w15,w162],[w166,w4,w2,w15,w351,w162],[w389,w4,w2,w15,w162],[w390,w166,w2,w15,w162],[w166,w4,w15,w391,w162],[w166,w392,w2,w15,w162],[w166,w4,w366,w15,w162],[w393,w166,w4,w329,w2,w15],[w3,w4,w15,w198,w26,w192],[w3,w4,w15,w198,w192],[w168,w3,w4,w187,w15,w162],[w177,w4,w2,w15,w162,w192],[w168,w3,w4,w2,w224,w162],[w3,w217,w4,w15,w162,w192],[w168,w253,w3,w4,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_17 : LevelN true s17_T 5 s17_d_5_17 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 91 [2022957699680718108,17429524744937969997,17451975535441537912,2160639163499667336,13925079411001859298,2432755359916695025,1991085938086913423,2430305671445592610,2035101164820441406,7786195993944072648,16131010222809789723,356984997169]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_18 : List (List Nat) := [[w177,w2,w15,w224,w162,w192],[w3,w15,w224,w165,w162,w192],[w168,w3,w4,w2,w15,w159],[w168,w245,w4,w2,w26,w162],[w157,w168,w3,w4,w2],[w394,w3,w4,w2,w15,w192],[w157,w166,w3,w4,w2,w15],[w245,w4,w2,w15,w197,w162],[w268,w4,w2,w15,w162],[w168,w3,w112,w4,w26,w162],[w157,w3,w112,w4,w15,w192],[w395,w3,w112,w4,w15,w162],[w3,w4,w396,w15,w26,w192],[w168,w121,w3,w4,w26,w162],[w121,w3,w4,w15,w159,w192],[w121,w3,w4,w15,w197,w162],[w239,w3,w4,w26,w162,w192],[w3,w4,w240,w159,w26,w192],[w3,w4,w240,w197,w26,w162],[w168,w3,w4,w15,w159,w26],[w243,w3,w4,w26,w162,w192],[w168,w166,w3,w4,w26,w162],[w168,w245,w4,w26,w162],[w168,w3,w4,w159,w26,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_18 : LevelN true s17_T 5 s17_d_5_18 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 57 [1045894796973371503,17297809770974142242,10307251465348485016,17296931614125842186,7794602378757141787,2572465693657382667,17550354819389312690,8888]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_19 : List (List Nat) := [[w168,w3,w4,w197,w26,w162],[w243,w168,w3,w4,w26,w162],[w243,w3,w4,w26,w162],[w246,w3,w4,w26,w162],[w193,w168,w3,w4,w26,w162],[w168,w0,w3,w4,w26,w162],[w168,w8,w3,w4,w26,w162],[w168,w256,w3,w4,w26,w162],[w168,w277,w3,w4,w26,w162],[w168,w3,w4,w159,w26,w162],[w168,w3,w4,w159,w26],[w157,w168,w3,w4,w26],[w180,w3,w4,w159,w26,w192],[w37,w3,w4,w159,w26,w192],[w166,w3,w4,w15,w159,w26],[w397,w3,w4,w15,w159,w26],[w245,w4,w15,w159,w26,w192],[w394,w3,w4,w15,w26,w192],[w157,w37,w3,w4,w26,w192],[w157,w166,w3,w4,w15,w26],[w245,w4,w15,w197,w26,w162],[w180,w3,w4,w197,w26,w162],[w37,w3,w4,w197,w26,w162],[w268,w4,w15,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_19 : LevelN true s17_T 5 s17_d_5_19 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 85 [12948043206744613643,4262445270826922942,7791631023152512060,2572611690205198095,12175132091501244966,7825269207955063010,5062020650518510735,13326649097468837263,17470588371091239019,12849813221677450744,8064547]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_20 : List (List Nat) := [[w395,w37,w3,w4,w26,w162],[w398,w4,w2,w15,w162],[w168,w3,w4,w2,w351,w162],[w3,w4,w2,w240,w374,w162],[w168,w3,w4,w2,w374,w162],[w324,w201,w4,w2,w15,w162],[w324,w399,w4,w2,w15,w162],[w168,w3,w4,w366,w162],[w393,w168,w3,w4,w329,w2],[w400,w3,w4,w2,w162],[w168,w3,w4,w377,w162],[w168,w3,w4,w336,w15,w162],[w251,w4,w249,w15,w162],[w232,w3,w249,w15,w162],[w3,w4,w15,w198,w162],[w3,w4,w249,w15,w224,w162],[w401,w277,w3,w4,w15,w162],[w402,w4,w249,w15,w162],[w3,w249,w15,w325,w162],[w163,w3,w4,w249,w15,w162],[w163,w4,w249,w15,w162],[w204,w3,w4,w249,w15,w162],[w204,w3,w249,w15,w162],[w3,w4,w252,w199,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_20 : LevelN true s17_T 5 s17_d_5_20 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 51 [9711366475003679685,12726906609850281068,795745163516321889,18140573937065963935,459561432081556006]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_21 : List (List Nat) := [[w251,w4,w403,w15,w162],[w3,w4,w404,w199,w162],[w3,w4,w15,w199,w405,w162],[w3,w4,w15,w198,w199,w162],[w3,w4,w187,w15,w252,w162],[w3,w4,w2,w252,w224,w162],[w37,w3,w4,w252,w405,w162],[w406,w3,w4,w15,w405,w162],[w37,w407,w3,w4,w252,w162],[w3,w4,w2,w252,w351,w162],[w163,w3,w4,w2,w252,w162],[w163,w4,w2,w252,w162],[w255,w177,w4,w2,w15,w162],[w253,w3,w4,w15,w198,w162],[w255,w3,w217,w4,w15,w162],[w255,w253,w163,w4,w2,w15],[w232,w3,w4,w187,w15],[w232,w3,w4,w2,w15,w224],[w169,w253,w232,w4,w2,w15],[w253,w232,w3,w4,w170,w15],[w253,w232,w3,w4,w15,w26],[w255,w253,w3,w4,w15,w165],[w255,w253,w177,w4,w2,w15],[w253,w3,w4,w15,w198,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_21 : LevelN true s17_T 5 s17_d_5_21 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 63 [17472592337521062322,796608296363499651,5093613724598091620,4412282951985734235,10623945327245995183,319644805789675264,17707918389655749487,773596655430]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_22 : List (List Nat) := [[w253,w3,w4,w15,w198],[w255,w253,w3,w217,w4,w15],[w255,w169,w232,w2,w15,w162],[w255,w232,w3,w170,w15,w162],[w255,w177,w2,w15,w224,w162],[w255,w3,w15,w224,w165,w162],[w180,w3,w4,w2,w198,w162],[w37,w3,w4,w2,w198,w162],[w180,w3,w4,w198,w26,w162],[w37,w3,w4,w198,w26,w162],[w256,w3,w4,w15,w198,w162],[w121,w3,w4,w15,w198,w162],[w3,w4,w15,w159,w198,w162],[w180,w3,w4,w198,w162],[w37,w3,w4,w198,w162],[w408,w3,w4,w15,w198,w162],[w257,w3,w4,w15,w198,w162],[w277,w3,w4,w15,w198,w162],[w204,w322,w3,w2,w15,w162],[w255,w204,w3,w260,w15,w162],[w255,w204,w3,w301,w15,w162],[w3,w4,w409,w15,w162],[w177,w4,w187,w15,w224,w162],[w177,w4,w187,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_22 : LevelN true s17_T 5 s17_d_5_22 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 66 [17482862889004183298,3411184621114662747,7778760007418794741,3115431161563103058,17992639939454493227,13599788678654927483,12974727111870915183,564093005234249207]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_23 : List (List Nat) := [[w3,w4,w15,w224,w165,w162],[w3,w217,w4,w15,w162],[w215,w0,w3,w4,w15,w162],[w215,w8,w3,w4,w15,w162],[w163,w4,w187,w15,w162,w340],[w163,w4,w187,w15,w162],[w177,w410,w4,w15,w224,w162],[w177,w410,w4,w15,w162],[w3,w4,w15,w224,w178,w162],[w3,w4,w224,w178,w162],[w3,w411,w4,w178,w162],[w3,w4,w15,w178,w165,w162],[w3,w217,w4,w15,w178,w162],[w157,w253,w3,w4,w15,w178],[w253,w177,w4,w15,w165,w162],[w253,w177,w4,w412,w15,w162],[w253,w177,w4,w2,w15,w413],[w253,w177,w4,w15,w26,w162],[w3,w217,w4,w15,w224,w162],[w177,w4,w412,w15,w224,w162],[w414,w177,w4,w15,w224,w162],[w177,w4,w2,w15,w162,w319],[w204,w177,w4,w2,w15,w162],[w177,w4,w15,w224,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_23 : LevelN true s17_T 5 s17_d_5_23 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 84 [795972596803220495,8881368197167045561,14465416298965286686,8906982420045826883,2157477156620730477,10745010256128736133,8018749154943583804,4980401398324518352,14096049079093902203,16103536325796344941,8892064154404322129,2067856853]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_24 : List (List Nat) := [[w195,w177,w4,w15,w224,w162],[w177,w4,w2,w15,w165,w162],[w177,w4,w15,w224,w165,w162],[w177,w4,w15,w165,w162],[w225,w177,w4,w15,w224,w162],[w225,w177,w4,w15,w162],[w415,w177,w4,w2,w15,w162],[w177,w4,w416,w2,w15,w162],[w417,w177,w4,w2,w15,w162],[w177,w4,w412,w15,w162],[w414,w177,w4,w15,w162],[w177,w4,w2,w15,w162,w413],[w177,w4,w2,w15,w26,w162],[w177,w4,w15,w26,w162],[w195,w177,w4,w15,w162],[w201,w4,w2,w15,w224,w162],[w3,w4,w15,w165,w162,w319],[w3,w4,w260,w15,w224,w162],[w204,w3,w4,w15,w165,w162],[w157,w3,w4,w2,w15,w224],[w3,w4,w15,w224,w159,w26],[w157,w3,w4,w15,w224,w26],[w259,w4,w2,w15,w224,w162],[w180,w3,w4,w224,w165,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_24 : LevelN true s17_T 5 s17_d_5_24 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 93 [16099072314587984911,16131238520741027409,12101593569767059553,13825449962140528751,1104822254966283771,10083814337634874308,8879756491020630463,12949363914970135371,4320343902873687987,2159020685487995707,17706248343366876022,17782102909219735069,2158461103561403238,12644777040841662310,7056368]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_25 : List (List Nat) := [[w37,w3,w4,w224,w165,w162],[w177,w3,w4,w15,w165,w162],[w418,w3,w4,w15,w165,w162],[w338,w4,w15,w224,w165,w162],[w259,w4,w15,w224,w165,w162],[w419,w4,w15,w224,w165,w162],[w3,w4,w15,w224,w262,w165],[w157,w3,w4,w15,w224,w165],[w225,w180,w3,w4,w224,w162],[w37,w225,w3,w4,w224,w162],[w225,w338,w4,w15,w224,w162],[w180,w3,w217,w4,w2,w162],[w37,w3,w217,w4,w2,w162],[w157,w270,w3,w4,w2,w15],[w157,w253,w3,w217,w4,w15],[w180,w3,w217,w4,w26,w162],[w37,w3,w217,w4,w26,w162],[w256,w3,w217,w4,w15,w162],[w3,w112,w217,w4,w15,w162],[w121,w3,w217,w4,w15,w162],[w157,w3,w217,w4,w15,w162],[w266,w3,w217,w4,w15,w162],[w267,w3,w217,w4,w15,w162],[w0,w3,w217,w4,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_25 : LevelN true s17_T 5 s17_d_5_25 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 55 [2160249237501517302,4326548290401472406,12628364624070620175,12925857624200311744,16509623071568260454,13063361280410872685,5331635083800820579,8284177845718027179]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_26 : List (List Nat) := [[w8,w3,w217,w4,w15,w162],[w180,w3,w217,w4,w162],[w37,w3,w217,w4,w162],[w3,w217,w4,w275,w15,w162],[w395,w3,w217,w4,w15,w162],[w3,w217,w4,w15,w162,w340],[w157,w253,w3,w112,w4,w15],[w253,w3,w4,w15,w26,w265],[w121,w253,w3,w4,w15,w159],[w253,w163,w4,w15,w26,w162],[w253,w264,w3,w4,w15,w26],[w157,w269,w3,w4,w15,w26],[w157,w270,w3,w4,w15,w26],[w157,w253,w180,w3,w4,w26],[w157,w37,w253,w3,w4,w26],[w8,w339,w3,w4,w15,w162],[w163,w4,w420,w2,w15,w162],[w273,w4,w2,w15,w162],[w163,w112,w4,w2,w15,w162],[w421,w3,w4,w2,w15,w162],[w3,w4,w202,w2,w15,w162],[w121,w163,w4,w2,w15,w162],[w163,w4,w2,w15,w159,w340],[w286,w163,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_26 : LevelN true s17_T 5 s17_d_5_26 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 62 [17360747384321983903,18288500014476942452,14607106317302619355,8205385888181984765,15947316675835817410,17002397140782276539,13002419253808493023,13237524179733581302,8887416118715478608]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_27 : List (List Nat) := [[w163,w4,w2,w15,w159],[w157,w163,w4,w2,w15],[w204,w3,w4,w2,w15,w159],[w157,w204,w3,w4,w2,w15],[w222,w4,w2,w15,w26,w162],[w0,w3,w275,w2,w15,w162],[w157,w422,w4,w2,w15,w162],[w3,w112,w4,w15,w162,w265],[w121,w272,w3,w4,w15,w162],[w273,w112,w4,w15,w26,w162],[w274,w3,w112,w4,w26,w162],[w157,w3,w112,w4,w15,w423],[w37,w3,w4,w26,w162,w423],[w273,w4,w15,w26,w162],[w157,w272,w3,w112,w4,w15],[w163,w112,w4,w15,w26,w162],[w421,w3,w4,w15,w26,w162],[w157,w3,w112,w4,w15,w340],[w157,w212,w3,w112,w4,w15],[w157,w3,w112,w275,w15,w162],[w3,w112,w4,w275,w15,w162],[w3,w112,w275,w15,w162],[w157,w3,w112,w424,w15,w162],[w157,w180,w3,w112,w4,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_27 : LevelN true s17_T 5 s17_d_5_27 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 60 [16760565732457807291,13530146037887868401,2161656649166795415,2159882701696266391,14389249553104328359,8000486391403588641,8002049579949624823,17352330516281228728,63261]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_28 : List (List Nat) := [[w157,w37,w3,w112,w4,w162],[w157,w277,w3,w112,w4,w15],[w278,w157,w3,w112,w4,w15],[w425,w3,w4,w15,w26,w265],[w121,w3,w4,w15,w159,w265],[w37,w3,w4,w26,w162,w265],[w121,w268,w4,w15,w26,w162],[w395,w3,w4,w396,w15,w26],[w121,w3,w4,w426,w26,w162],[w121,w3,w4,w396,w15,w159],[w3,w4,w202,w15,w26,w162],[w121,w163,w4,w15,w26,w162],[w121,w3,w4,w15,w159,w340],[w212,w121,w3,w4,w15,w159],[w121,w180,w3,w4,w159,w162],[w37,w121,w3,w4,w159,w162],[w121,w277,w3,w4,w15,w159],[w278,w121,w3,w4,w15,w159],[w121,w3,w15,w159,w218,w162],[w288,w121,w3,w15,w159,w162],[w283,w163,w4,w26,w162,w340],[w163,w203,w4,w15,w26,w162],[w204,w163,w4,w15,w26,w162],[w212,w163,w4,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_28 : LevelN true s17_T 5 s17_d_5_28 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 49 [2157648492019347420,17992538703858421751,17473820688737235049,5196576054249994269,17568375149277863835,17713771506978211869,2689633371088082181,196852480989]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_29 : List (List Nat) := [[w163,w4,w15,w159,w26,w340],[w163,w4,w15,w196,w26,w162],[w163,w4,w416,w15,w26,w162],[w284,w163,w4,w15,w26,w162],[w283,w163,w4,w26,w162],[w286,w163,w4,w15,w26,w162],[w163,w4,w15,w159,w26,w162],[w163,w4,w15,w159,w26],[w157,w163,w4,w15,w26],[w212,w3,w203,w4,w26,w162],[w3,w281,w4,w15,w162,w340],[w204,w3,w281,w4,w15,w162],[w204,w3,w4,w15,w159,w26],[w157,w204,w3,w4,w15,w26],[w222,w4,w15,w26,w162],[w3,w4,w219,w15,w159,w26],[w427,w3,w4,w159,w26,w162],[w0,w3,w15,w26,w218,w162],[w8,w3,w15,w26,w218,w162],[w180,w3,w4,w26,w218,w162],[w37,w3,w4,w26,w218,w162],[w3,w4,w240,w26,w218,w162],[w427,w3,w4,w26,w218,w162],[w157,w288,w3,w4,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_29 : LevelN true s17_T 5 s17_d_5_29 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 105 [2158890169392411357,2158725945459072920,6697891569166138312,15572882179391283003,1005759535953904095,17500387248734068730,4247054838725995021,15986995953663910111,18267126942369233789,5544559730081853973,6855106641981621980,2157814787871322664,10511208192832597017,17655115352412910339,452505397773412637]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_30 : List (List Nat) := [[w3,w4,w275,w15,w159,w162],[w0,w3,w275,w15,w26,w162],[w8,w3,w275,w15,w26,w162],[w180,w3,w4,w275,w26,w162],[w37,w3,w4,w275,w26,w162],[w157,w422,w4,w15,w26,w162],[w157,w3,w4,w428,w26,w162],[w422,w4,w15,w26,w162],[w195,w163,w203,w4,w15,w162],[w195,w204,w163,w4,w15,w162],[w195,w163,w4,w416,w15,w162],[w195,w284,w163,w4,w15,w162],[w289,w3,w4,w15,w162,w340],[w204,w289,w3,w4,w15,w162],[w289,w3,w4,w15,w162],[w195,w222,w4,w15,w162],[w429,w4,w2,w15,w162],[w180,w3,w4,w2,w430,w162],[w37,w3,w4,w2,w430,w162],[w431,w4,w2,w15,w430,w162],[w431,w4,w2,w15,w162],[w432,w4,w2,w15,w430,w162],[w433,w4,w2,w15,w162],[w163,w4,w434,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_30 : LevelN true s17_T 5 s17_d_5_30 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 55 [16099512599765591967,15856316349079746705,2453837752458187231,16103633246453215926,2860580522394048913,6587459396606765582,3056619489870957453,14]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_31 : List (List Nat) := [[w3,w4,w2,w290,w162,w340],[w163,w435,w4,w2,w15,w162],[w204,w3,w435,w2,w15,w162],[w3,w436,w2,w15,w437,w162],[w438,w4,w2,w15,w351,w162],[w439,w357,w3,w2,w15,w162],[w163,w4,w2,w440,w15,w162],[w204,w163,w4,w2,w292,w162],[w293,w163,w4,w2,w162],[w293,w3,w203,w4,w2,w162],[w3,w4,w260,w292,w162,w340],[w293,w204,w3,w4,w2,w162],[w441,w293,w4,w2,w162],[w442,w293,w3,w4,w2,w162],[w443,w293,w3,w4,w2,w162],[w163,w203,w416,w2,w15,w162],[w204,w163,w416,w2,w15,w162],[w182,w163,w4,w2,w162,w340],[w163,w4,w444,w15,w162,w340],[w284,w163,w203,w2,w15,w162],[w204,w284,w163,w2,w15,w162],[w163,w4,w2,w445,w15,w162],[w163,w4,w446,w15,w162],[w163,w4,w260,w15,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_31 : LevelN true s17_T 5 s17_d_5_31 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 36 [2159552424363890639,6598300158129135545,6236633154140330031,13072636276755103013,2633413157]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_32 : List (List Nat) := [[w212,w204,w163,w4,w2,w162],[w204,w163,w4,w260,w15,w162],[w163,w4,w260,w15,w162],[w204,w163,w301,w4,w15,w162],[w447,w163,w4,w2,w15,w162],[w163,w448,w4,w2,w15,w162],[w449,w163,w4,w2,w15,w162],[w163,w4,w450,w2,w15,w162],[w163,w451,w4,w2,w15,w162],[w452,w4,w416,w2,w15,w162],[w284,w4,w416,w2,w15,w162],[w182,w163,w4,w2,w15,w162],[w163,w4,w444,w15,w162],[w453,w284,w4,w2,w15,w162],[w163,w4,w2,w15,w282,w162],[w283,w284,w4,w2,w15,w162],[w163,w4,w454,w2,w15,w162],[w163,w455,w4,w2,w15,w162],[w163,w4,w285,w2,w15,w162],[w163,w456,w4,w2,w15,w162],[w3,w203,w4,w260,w15,w162],[w201,w203,w4,w2,w15,w162],[w296,w3,w4,w2,w15,w162],[w296,w3,w203,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_32 : LevelN true s17_T 5 s17_d_5_32 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 28 [13389064218250557903,9940989160221974011,11473830000179856875,9358292901427682808,64975997772]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_33 : List (List Nat) := [[w296,w3,w2,w15,w162],[w457,w203,w4,w2,w15,w162],[w3,w203,w450,w2,w15,w162],[w458,w201,w4,w2,w15,w162],[w204,w299,w4,w2,w15,w162],[w458,w299,w4,w2,w15,w162],[w163,w3,w4,w446,w15,w162],[w204,w3,w4,w446,w15,w162],[w204,w3,w446,w15,w162],[w459,w3,w4,w260,w15,w162],[w204,w296,w3,w2,w15,w162],[w459,w204,w3,w260,w15,w162],[w459,w204,w3,w301,w15,w162],[w204,w305,w4,w260,w15,w162],[w163,w3,w4,w260,w15,w162],[w460,w3,w4,w260,w15,w162],[w305,w4,w260,w15,w162,w340],[w212,w3,w4,w260,w162,w340],[w204,w305,w301,w4,w15,w162],[w204,w3,w4,w178,w162,w340],[w204,w457,w4,w2,w15,w162],[w204,w3,w451,w2,w15,w162],[w461,w3,w4,w260,w15,w162],[w215,w204,w3,w4,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_33 : LevelN true s17_T 5 s17_d_5_33 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 38 [11664079192918761951,17776312056358372356,11664158236873083421,17843789198945811399,7754341745562507805,6969540633644637680]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_34 : List (List Nat) := [[w204,w3,w4,w15,w178,w162],[w462,w222,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_34 : LevelN true s17_T 5 s17_d_5_34 := levelStep_fast (nl := 239) (nx := s17_x_4) (decHints s17_P 4 [1030]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := (((((s17_d_5_0 ++ s17_d_5_1) ++ (s17_d_5_2 ++ s17_d_5_3)) ++ ((s17_d_5_4 ++ s17_d_5_5) ++ (s17_d_5_6 ++ s17_d_5_7))) ++ (((s17_d_5_8 ++ s17_d_5_9) ++ (s17_d_5_10 ++ s17_d_5_11)) ++ ((s17_d_5_12 ++ s17_d_5_13) ++ (s17_d_5_14 ++ (s17_d_5_15 ++ s17_d_5_16))))) ++ ((((s17_d_5_17 ++ s17_d_5_18) ++ (s17_d_5_19 ++ s17_d_5_20)) ++ ((s17_d_5_21 ++ s17_d_5_22) ++ (s17_d_5_23 ++ (s17_d_5_24 ++ s17_d_5_25)))) ++ (((s17_d_5_26 ++ s17_d_5_27) ++ (s17_d_5_28 ++ s17_d_5_29)) ++ ((s17_d_5_30 ++ s17_d_5_31) ++ (s17_d_5_32 ++ (s17_d_5_33 ++ s17_d_5_34))))))
set_option maxRecDepth 16384 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) (LevelN_append s17_l_5_2 s17_l_5_3)) (LevelN_append (LevelN_append s17_l_5_4 s17_l_5_5) (LevelN_append s17_l_5_6 s17_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_8 s17_l_5_9) (LevelN_append s17_l_5_10 s17_l_5_11)) (LevelN_append (LevelN_append s17_l_5_12 s17_l_5_13) (LevelN_append s17_l_5_14 (LevelN_append s17_l_5_15 s17_l_5_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_17 s17_l_5_18) (LevelN_append s17_l_5_19 s17_l_5_20)) (LevelN_append (LevelN_append s17_l_5_21 s17_l_5_22) (LevelN_append s17_l_5_23 (LevelN_append s17_l_5_24 s17_l_5_25)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_26 s17_l_5_27) (LevelN_append s17_l_5_28 s17_l_5_29)) (LevelN_append (LevelN_append s17_l_5_30 s17_l_5_31) (LevelN_append s17_l_5_32 (LevelN_append s17_l_5_33 s17_l_5_34))))))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 818 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w337,w3,w4,w2,w13,w15,w162],[w184,w4,w2,w13,w15,w162],[w3,w4,w2,w13,w15,w162,w308],[w166,w4,w2,w13,w15,w162],[w168,w3,w4,w2,w13,w15,w162],[w3,w4,w2,w13,w15,w224,w162],[w3,w4,w2,w15,w162,w463],[w16,w3,w4,w2,w15,w162,w340],[w16,w212,w3,w4,w2,w15,w162],[w3,w4,w2,w15,w464,w162],[w3,w4,w2,w15,w302,w162],[w402,w4,w2,w13,w15,w162],[w3,w2,w13,w15,w325,w162],[w163,w4,w2,w13,w15,w162,w340],[w163,w4,w2,w13,w15,w162],[w3,w203,w2,w13,w15,w162,w340],[w204,w3,w2,w13,w15,w162,w340],[w204,w3,w2,w13,w15,w162],[w3,w4,w2,w303,w15,w162,w340],[w3,w4,w2,w15,w117,w162,w192],[w253,w3,w4,w2,w15,w117,w162],[w3,w4,w2,w15,w117,w162,w340],[w212,w3,w4,w2,w15,w117,w162],[w3,w4,w2,w15,w117,w162,w465]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 380 [6103868053559443636,13404947600258071323,15724985536627134897,4629771587273391920,11652977972354529915,14538114041212869662,291494317922066889,813580819974504516,216273161326116928,4662363611952185859,4631802889398137480,320895475832503327,6599384297373725236,2194391290908180737,6578452061404414772,811282008076456416,8897762953449709632,15182168892917462347,4284725554849189472,819855301928269221,819851992827049578,3225700138235619126,13022078864448188347,1043633876362196155,13977965683979062971,2368623043640133781,10072527271160275087,839933475230022568,3435059905538210827,1635685484298958988,5059916704604491194,12326681483093471984,8089533458246522096,2826805329067984968,12467138859250397615,30763]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w3,w4,w2,w15,w162,w465],[w466,w3,w4,w2,w15,w162],[w467,w3,w4,w2,w15,w117,w162],[w3,w4,w2,w15,w74,w162,w468],[w3,w4,w2,w292,w15,w468],[w393,w3,w4,w2,w15,w468],[w469,w3,w4,w2,w15,w162],[w3,w4,w2,w307,w15,w74,w162],[w227,w3,w4,w2,w307,w15,w162],[w3,w4,w2,w15,w185,w162],[w393,w3,w4,w2,w307,w15],[w42,w3,w2,w15,w74,w162,w192],[w42,w3,w4,w2,w15,w162,w319],[w42,w184,w4,w2,w15,w162],[w42,w3,w4,w2,w15,w162,w308],[w42,w227,w253,w3,w2,w15,w162],[w42,w166,w4,w2,w15,w162,w192],[w42,w166,w4,w2,w15,w162],[w168,w42,w3,w4,w2,w15,w162],[w42,w3,w4,w2,w15,w224,w162],[w3,w4,w2,w15,w470,w162],[w402,w42,w4,w2,w15,w162],[w42,w3,w2,w15,w325,w162],[w3,w4,w2,w310,w15,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 417 [13094316295802124363,810843820491541376,1492298639209932836,4830967673502347571,15769577313951451188,7401534494644287338,7081424710707275371,9531887764384917126,13022202861961380966,9274108663613928885,1910230900949271096,3130766482466604193,12102569921813424889,13898086519709184383,18311474137666393535,13027577500943876375,3653339001344914528,1041094636240705940,940679662902146603,12733009214901372459,3581122157275821393,1016541497516995099,17488234225556204411,13586313681343381413,5578637225924214964,1990839201616894890,14389485812341388063,1949229571196959169,5072350727018138907,15315602099450343604,3101656085161806927,3127104208792535263,820415310042696550,8373377410504110772,13143670529226749764,7113002847082558306,12928210917301052086,3133145753307198130,12947800485318598838,726191292]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w3,w4,w2,w310,w15,w162],[w42,w163,w4,w2,w15,w162,w340],[w42,w163,w4,w2,w15,w162],[w42,w3,w203,w2,w15,w162,w340],[w42,w204,w3,w4,w2,w15,w162],[w42,w204,w3,w2,w15,w162,w340],[w42,w204,w3,w2,w15,w162],[w471,w3,w4,w2,w15,w162],[w472,w3,w4,w2,w15,w162],[w42,w3,w4,w219,w2,w15,w162],[w3,w4,w149,w15,w162,w192],[w253,w3,w4,w149,w15,w162],[w186,w4,w2,w15,w162,w315],[w186,w4,w2,w15,w162],[w253,w3,w4,w2,w15,w162,w315],[w314,w3,w4,w2,w15,w162,w315],[w313,w3,w4,w2,w15,w162,w315],[w188,w3,w4,w2,w74,w162],[w188,w3,w4,w2,w162],[w253,w3,w152,w2,w74,w162],[w166,w152,w4,w2,w15,w162],[w355,w3,w4,w2,w15,w162],[w253,w3,w4,w2,w15,w190,w162],[w3,w4,w2,w15,w190,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 432 [13261848332760472395,14750568659704613792,12876973603711143096,2734071365513022386,13237411589458177211,10991417234212764599,8875675103346260859,1951731572113353915,9845067784405442492,13586441558599819030,8901572273537470687,10140992605165194107,3678116376423926972,4830967305740159755,16336034550604399668,13093570190810018033,2900516349962318004,13533562493961716788,1968553540689005382,3748153784373731621,12322167118105743922,2369237244902768868,16263999851858888209,3889007491289127808,5412002927448536549,12806480010977954683,12963033122934046295,17370483757748189319,17343560714346240497,136583751210920757,16546992675262960433,12622215374091193842,16167388184954401462,1382610991355261345,1953318362896460334,12804209002839481325,1955047241179839687,3536200211600450075,16226772040060453899,11016049961337823265,13235971612591827834,9190458180733612469,626301674840994068,3977816468531901451,78615]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w253,w3,w152,w4,w187,w15,w162],[w3,w152,w4,w187,w15,w162],[w3,w4,w473,w2,w15,w162],[w191,w4,w2,w15,w74,w162],[w3,w4,w2,w15,w74,w162,w320],[w3,w4,w2,w15,w213,w74,w162],[w32,w3,w2,w15,w74,w162,w192],[w32,w3,w4,w74,w26,w162],[w32,w3,w4,w2,w74,w162,w340],[w32,w212,w3,w4,w2,w74,w162],[w32,w3,w4,w2,w15,w162,w319],[w193,w32,w3,w4,w2,w15,w162],[w32,w3,w2,w74,w162,w192],[w230,w4,w2,w15,w74,w162],[w474,w3,w4,w2,w15,w162],[w3,w321,w2,w15,w74,w162,w192],[w3,w321,w4,w2,w15,w162,w319],[w166,w4,w2,w15,w74,w162],[w255,w3,w2,w15,w74,w192],[w3,w4,w15,w74,w26,w162,w192],[w195,w3,w4,w15,w74,w162,w192],[w168,w3,w4,w2,w15,w74,w162],[w168,w3,w4,w2,w74,w162],[w3,w4,w2,w15,w330,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 370 [4818901700581197183,3244568307768385550,13021512577745683807,306819882593555477,11460309799988824843,17358303313008067081,5859711249687052645,4185919017001858687,4185876192565522655,6889710779885031345,3615039206341146806,8935338352554870099,17455674193541722335,6367988245362434067,3390104012194816417,6886105133686042480,11652078468079915511,1949516831239813471,9163438417723373851,8266497239663258391,4758918532880358171,1407431032477626382,13501677297133748766,13452140484511188866,18378625727654910627,17379139318715321850,6898100840116054677,1839880640158934972,8136334377549961742,2503789402156850095,2739581656223408931,5761223395949306659,16094513232410256048,11063807633770062849,7111437897902496375,684730]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w337,w3,w4,w2,w15,w192],[w166,w2,w15,w74,w162,w192],[w166,w2,w15,w74,w162],[w3,w2,w15,w74,w26,w162,w192],[w3,w15,w74,w26,w162,w192],[w195,w3,w15,w74,w162,w192],[w34,w3,w2,w15,w74,w162,w192],[w314,w3,w2,w15,w74,w162,w192],[w324,w3,w2,w15,w74,w162,w192],[w3,w2,w240,w74,w162,w192],[w168,w3,w2,w74,w162,w192],[w3,w2,w15,w330,w74,w162,w192],[w3,w2,w15,w330,w74,w192],[w337,w3,w2,w15,w74,w192],[w3,w2,w15,w325,w162,w192],[w3,w4,w249,w15,w74,w162],[w3,w4,w2,w15,w333,w162],[w255,w253,w3,w2,w15,w74,w162],[w255,w3,w249,w15,w74,w162],[w255,w3,w403,w15,w74,w162],[w255,w3,w2,w15,w333,w162],[w3,w2,w15,w333,w74,w162],[w255,w3,w2,w15,w74,w26,w162],[w255,w3,w15,w74,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 431 [3064799707236145281,14623797796013613706,11721204044867133354,10442215837693223471,12948452507763293090,17482166969274350371,3387234548427603762,17447527559535960911,4968000997819494373,17489715101089069610,17357528213691771591,7111802987567444499,9303859543428768610,16078897744663867618,2750330695900606209,194426293253781046,11796853757172436575,12254821399689580879,11719389938601613306,16871322792701960865,17866540927019506211,11593033628278503282,16868810916985807374,10778578434480803360,16692436138138461733,1159309352317858209,1243063877460169230,3106176541052856454,3112234917598441615,4662363620423897873,17374319324838695699,12763484034815205872,1274912392758761714,1153641822718464528,1346877628202620513,12876555980835566002,3656834022403404467,369821917692239379,13766979259626357682,7071179253313852656,6]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w255,w195,w3,w15,w74,w162],[w255,w3,w2,w15,w74,w111,w162],[w255,w314,w3,w2,w15,w74,w162],[w255,w193,w3,w2,w15,w74,w162],[w3,w4,w187,w15,w74,w162],[w3,w4,w2,w15,w224,w74,w162],[w3,w4,w2,w224,w74,w162],[w253,w3,w4,w15,w74,w26,w162],[w195,w253,w3,w4,w15,w74,w162],[w337,w253,w3,w4,w2,w15,w162],[w337,w253,w3,w4,w2,w15],[w3,w112,w2,w15,w74,w162],[w121,w3,w2,w15,w74,w162],[w3,w4,w2,w74,w26,w162,w340],[w3,w4,w2,w15,w26,w162,w319],[w337,w3,w4,w2,w15,w26,w162],[w3,w4,w2,w15,w74,w159,w162],[w157,w3,w4,w2,w15,w74,w162],[w3,w112,w15,w74,w26,w162],[w121,w3,w4,w15,w74,w26,w162],[w121,w3,w15,w74,w26,w162],[w3,w4,w74,w26,w162,w340],[w3,w4,w15,w330,w26,w162],[w3,w4,w15,w74,w26,w162,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 380 [193711112708013824,5693323963545944578,2440803796680439800,6193241800050859947,5064578977081794208,6165285098844782662,8651335235771447947,2159633948108335987,17431807651912736579,3988842862529769377,18425178473446406778,4003454503754304408,17341984129769551395,12876101583931171357,1274847635936290946,4623859996158530353,4841549550963462395,4945340380945210164,433400000091131386,14126455848846290950,12988579285759976438,13254551236033004640,11634556004557325156,4263616122675310691,1020962736321912619,4912067595556889339,2373595136842465200,14479982352603984447,2500255027131462159,16078965357085139186,3117249673228693856,6885805861885438196,17338579485103223605,13126694075613245465,14154592584193770482,7184760289150841607,6932781638352585183,448459331043484339,11485956909662874470,107940916277842]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w3,w4,w15,w26,w162,w319],[w337,w3,w4,w15,w26,w162],[w193,w3,w4,w15,w74,w26,w162],[w193,w3,w4,w15,w26,w162],[w3,w4,w15,w74,w159,w26,w162],[w157,w3,w4,w15,w74,w26,w162],[w195,w3,w4,w15,w74,w162,w319],[w195,w3,w4,w15,w162,w319],[w337,w195,w3,w4,w15,w162],[w193,w195,w3,w4,w15,w74,w162],[w3,w4,w2,w15,w330,w111,w162],[w337,w3,w4,w2,w15,w111,w162],[w3,w4,w2,w15,w74,w475,w162],[w476,w3,w4,w2,w15,w74,w162],[w131,w3,w4,w2,w15,w74,w162],[w3,w4,w2,w15,w74,w162,w477],[w3,w4,w2,w478,w15,w74,w162],[w34,w8,w3,w2,w15,w74,w162],[w344,w34,w3,w4,w2,w15,w162],[w34,w3,w4,w2,w15,w162,w319],[w193,w34,w3,w4,w2,w15,w162],[w350,w3,w4,w2,w15,w74,w162],[w3,w434,w2,w15,w74,w162],[w3,w435,w2,w15,w74,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 306 [10039177047594745522,4661884171044715810,2522913247645803531,1220724427283767856,18097309443632865970,7184743524986751868,6967268795963116386,5977656120044804278,9004382920859447327,6266267067864200947,1653431341525512742,6322863602345658098,12973515748322332555,2937795173862751040,12836474858832530222,3459612444439421104,2326375438368771874,744534258797127567,11581014832639680756,9556913771184830999,9418914350247555258,810119500042537856,4353691299009491064,18260975796385216043,4271377430323862020,12800149557022534042,1842448847234958591,4623859996292748081,124850427]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w3,w4,w2,w15,w351,w74,w162],[w3,w4,w2,w15,w437,w162],[w3,w4,w479,w2,w15,w162],[w314,w3,w4,w2,w15,w162,w319],[w337,w314,w3,w4,w2,w15,w162],[w163,w4,w2,w15,w74,w162,w340],[w163,w4,w2,w15,w74,w162],[w3,w203,w2,w15,w74,w162,w340],[w3,w203,w2,w15,w74,w162],[w204,w3,w2,w15,w74,w162,w340],[w204,w3,w2,w15,w74,w162],[w212,w3,w4,w2,w74,w162,w340],[w3,w4,w2,w15,w330,w340],[w337,w3,w4,w2,w15,w340],[w3,w4,w2,w15,w205,w162,w340],[w3,w219,w2,w15,w74,w162],[w3,w480,w2,w15,w74,w162],[w337,w212,w3,w4,w2,w15],[w8,w3,w2,w15,w330,w74,w162],[w331,w3,w4,w2,w15,w74,w162],[w331,w4,w2,w15,w74,w162],[w344,w3,w4,w2,w15,w330,w162],[w3,w4,w2,w15,w330,w162,w319],[w3,w4,w2,w15,w330,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 321 [13093284949237431201,14126455849014175156,6578452058578881445,12746360172334232628,12875994197568602290,813352706023423922,10745017316498519293,9687114507250955455,6167390570927569816,6885814435648002143,11482032097510274997,718917349066508435,3608248693160445519,5704672173568764675,9398833842379372678,12945653935097756174,12153680186813494069,16072916569662550920,1041235500024175441,16743038175919966347,8612001133106178209,4193109522853280627,8825543312748796727,1225570820906095025,5886812238835212919,4263665691574483801,10716679505811126603,5899540563853524523,1222493841438681957,12179455205054370997,12259055656829853170,12917696761387]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w331,w4,w2,w15,w162],[w201,w4,w2,w15,w74,w162],[w337,w3,w4,w2,w15,w319],[w201,w4,w2,w15,w162,w319],[w201,w4,w2,w15,w162],[w204,w3,w2,w15,w162,w319],[w342,w3,w4,w2,w15,w162,w319],[w168,w3,w4,w2,w162,w319],[w3,w4,w343,w15,w74,w162],[w337,w193,w3,w4,w2,w15,w162],[w337,w193,w3,w4,w2,w15],[w337,w3,w4,w2,w343,w15,w162],[w337,w3,w4,w343,w15,w162],[w337,w3,w4,w481,w15,w162],[w3,w4,w336,w15,w74,w162],[w191,w4,w2,w15,w162,w320],[w191,w4,w2,w15,w213,w162],[w32,w191,w2,w15,w162,w192],[w32,w191,w4,w15,w26,w162],[w32,w191,w4,w2,w15,w162,w340],[w32,w212,w191,w4,w2,w15,w162],[w482,w191,w4,w2,w15,w162],[w344,w191,w4,w2,w15,w162],[w483,w191,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 453 [2193783747203987945,11796588848081919846,3022529575935851083,16116605757262641087,2929738556763570273,9834492188929607694,885982831424266719,12847427557381602123,18026264415263542148,6628048689449925274,9811583856105754491,9420547631105969826,14432847904582339342,3136876474662238246,3128689052831890623,4805388279554911227,16097586871233852667,17825774430930825569,3360444791415552672,7740421921174982187,13407078343221207519,14422815374976385664,7251068114031850435,7052399668701857280,3360488629521735593,8816999438170960783,1520898229543509498,13790854253112283473,1968549225810636637,1519246830080209333,8205292463398679281,6872140448377806321,1949519267519471095,7430360436209742096,1953431903581179419,17654925351849652703,332996381638185187,8570443573450659231,7130619831502074335,9727422321397101023,17687308596131197211,2265837652802387815,12949258180479680719,12688924886925527892,12703382426290991105,16516984570254412625,9358294984286359984,2012294618811774292,5429122300520715547,11033286187710480459,65125047016219]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_9 : List (List Nat) := [[w484,w191,w4,w2,w15,w162],[w191,w4,w2,w15,w162,w192],[w253,w191,w4,w2,w15,w162],[w191,w4,w2,w15,w26,w162],[w191,w4,w15,w26,w162],[w195,w191,w4,w15,w162],[w191,w4,w2,w15,w162,w485],[w314,w191,w4,w2,w15,w162],[w191,w4,w2,w15,w162,w340],[w212,w191,w4,w2,w15,w162],[w352,w4,w2,w15,w162],[w486,w3,w4,w15,w26,w162],[w3,w4,w2,w15,w213,w162,w320],[w32,w3,w4,w15,w26,w162,w320],[w32,w3,w4,w2,w15,w320,w340],[w32,w212,w3,w4,w2,w15,w320],[w32,w168,w3,w4,w2,w15,w162],[w253,w3,w4,w2,w15,w162,w320],[w3,w4,w2,w15,w26,w162,w320],[w3,w4,w15,w26,w162,w320],[w195,w3,w4,w15,w162,w320],[w314,w3,w4,w2,w15,w162,w320],[w487,w3,w4,w2,w15,w162,w320],[w3,w4,w2,w15,w320,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_9 : LevelN true s17_T 6 s17_d_6_9 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 447 [339934161810037579,1966748323676468149,2157472372292795150,6850064871520186216,16162561233441988118,13065418707651538770,9358209004096011505,1950436183120354826,13317150485040132379,3315129476055545091,10160372569074569237,15572880721244608720,9358302286482366349,4295092207532981076,16071324030400943515,16502690757196320641,2159706445766532594,6796459948355128617,16548210696252350267,5412001878469058049,635535918647803931,13019910447780386189,2158641290136564145,39688577810271561,11032494293137203019,635101457421501169,5428364727215515021,1684215547355142939,6232716175307495632,14919951202972893663,1290033430144095574,425324124074606750,12745355299380006480,11181136101379904498,16938900752377646598,16082923816884237471,1015389087146654609,8904143231856324883,1192600882943315901,16099313909966440211,5932294807069560465,16285125254548943071,5055799943137272369,4251591609531031618,158244050740184357,9333714628725748766,6571176832660415105,49]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_10 : List (List Nat) := [[w212,w3,w4,w2,w15,w320],[w299,w4,w2,w15,w162],[w459,w3,w4,w15,w26,w162],[w32,w3,w2,w15,w213,w162,w192],[w32,w3,w4,w15,w213,w26,w162],[w32,w3,w4,w15,w213,w211,w162],[w32,w3,w4,w15,w211,w162],[w32,w3,w4,w2,w15,w224,w162],[w32,w3,w4,w2,w15,w213,w340],[w32,w212,w3,w4,w2,w15,w213],[w3,w4,w15,w213,w26,w162],[w3,w4,w2,w15,w213,w340],[w3,w4,w2,w15,w190,w162,w192],[w32,w166,w4,w2,w15,w162,w192],[w32,w166,w4,w2,w15,w162],[w32,w253,w3,w2,w15,w162,w192],[w32,w3,w4,w15,w26,w162,w192],[w32,w3,w2,w15,w190,w162,w192],[w32,w3,w2,w15,w190,w162],[w3,w2,w15,w190,w162,w192],[w32,w166,w2,w15,w162,w192],[w32,w166,w2,w15,w162],[w32,w3,w2,w15,w26,w162,w192],[w32,w3,w15,w26,w162,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_10 : LevelN true s17_T 6 s17_d_6_10 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 399 [16149366418772066321,45562664995643825,16085451477634024014,792884226055602337,8284690501931769867,17712991766874464017,11664202032828383833,14922428846842967491,17296517335370035319,4682351641244981005,16201433510819198820,6493616443427254992,14462000064512129280,2159808178108102917,6223283341822726743,12925436910538732859,1108136258870183480,11664158236826685685,8300142318964537239,13304160611746130702,9358282195417002401,13376217678101487094,13235880411697299889,1984294921166242017,13959401488980562361,1955047531246367161,11081847814833959346,18354879736291587023,17510346484688587596,2160152349767753602,16869905575966612343,1306404500362235408,10023636164782710555,17415946554766466544,12817028064317942557,15195552131528646436,3288155054040096254,2788254984060410651,13779638193568488222,15663258892924207551,8871514815258632633,12804361715092462651,12817135254556626721,14924414258105195562,12887927687277835019,2489195512039153150,2449996246907239403,18094885969478169379,2]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_11 : List (List Nat) := [[w32,w195,w3,w15,w162,w192],[w32,w314,w3,w2,w15,w162,w192],[w32,w324,w3,w2,w15,w162,w192],[w255,w32,w3,w15,w26,w162],[w253,w355,w3,w4,w2,w15,w162],[w32,w253,w3,w4,w187,w15,w162],[w32,w3,w4,w187,w15,w162],[w32,w253,w3,w4,w15,w26,w162],[w32,w121,w3,w2,w15,w162],[w32,w212,w3,w4,w2,w26,w162],[w32,w3,w4,w2,w15,w159,w162],[w157,w32,w3,w4,w2,w15,w162],[w32,w3,w4,w15,w120,w26,w162],[w32,w3,w112,w15,w26,w162],[w32,w121,w3,w4,w15,w26,w162],[w32,w121,w3,w15,w26,w162],[w32,w212,w3,w4,w26,w162],[w32,w3,w4,w15,w159,w26,w162],[w157,w32,w3,w4,w15,w26,w162],[w32,w350,w3,w4,w2,w15,w162],[w488,w3,w4,w2,w15,w162],[w32,w3,w434,w2,w15,w162],[w32,w3,w4,w2,w15,w351,w162],[w3,w4,w2,w15,w224,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_11 : LevelN true s17_T 6 s17_d_6_11 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 377 [17454544918786613472,13483197705138383645,3993886296224223,16072254090569057083,11179638526981571009,2159212328014520832,11028764424203532588,4674921259970125568,15496306259043786852,6493616445622243552,2158852732220143058,4296504691901722684,14249395552372415547,10719093780935876086,8168436743831126495,12816988086453834207,12696229436842773308,5484806450887269878,50802553012445407,193712006953305539,13848572819144376388,16094893228568928293,234459988199791041,16112173921798779455,12971510084977229152,2373995150887154611,18068968512546496735,2243970363977153565,7364239839950861657,17461927030490370527,16092824919261301789,18285141302110451905,2157419461587233821,59073915676549372,13969888877481804255,7723708554390925501,2159091051130950111,16099071527263007388,6582938139665654673,6675472934543573835,16183999745989087412,3691609704536250864,1893276086667598865,16093506846682373908,1337727882193]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_12 : List (List Nat) := [[w32,w163,w4,w2,w15,w162,w340],[w32,w163,w4,w2,w15,w162],[w32,w3,w203,w2,w15,w162,w340],[w32,w204,w3,w4,w2,w15,w162],[w32,w204,w3,w2,w15,w162,w340],[w32,w204,w3,w2,w15,w162],[w32,w212,w3,w4,w2,w162,w340],[w32,w3,w4,w219,w2,w15,w162],[w32,w3,w219,w2,w15,w162],[w184,w321,w4,w2,w15,w162],[w184,w4,w2,w15,w162,w192],[w255,w184,w4,w2,w15,w162],[w253,w184,w4,w2,w15,w162],[w184,w4,w2,w15,w162,w485],[w314,w184,w4,w2,w15,w162],[w3,w321,w4,w358,w15,w162],[w3,w4,w358,w15,w162,w192],[w255,w3,w4,w358,w15,w162],[w253,w3,w4,w358,w15,w162],[w3,w321,w4,w2,w15,w162,w308],[w3,w4,w2,w15,w308,w192],[w253,w3,w4,w2,w15,w162,w308],[w253,w3,w4,w2,w15,w308],[w204,w3,w4,w2,w15,w162,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_12 : LevelN true s17_T 6 s17_d_6_12 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 421 [16107290788786315020,17968551025608446929,5442311455062650141,9653390741207340559,2691005590456076437,10023690186644796754,1047703036775756242,13965483371675852273,9015629982286392267,14940845193425375711,2159678957984905094,8205536308000695709,12474392880110774463,5427318154098455330,12803873439178854171,12803874073085684535,5416470372262457778,12833898126284002042,4195771188663946913,572486793905103282,2574361004582097375,5408297455766844187,12452980348477393749,12525037829534382010,1984856393381950266,11481000686142562746,8872832036564542971,6102626200313000162,6911954648553338037,17072224772449598266,5787169168704535135,14790962494807339067,18031038527214650035,16862042865300536605,18024430055388459040,16437579767229713949,2162466899710823680,13406725615002165250,724520613147713018,12142138502546411618,12770018531490666514,9332226089933467957,16108121398083533480,15948197328097]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_13 : List (List Nat) := [[w314,w3,w4,w2,w15,w162,w308],[w489,w3,w4,w2,w15,w162,w308],[w3,w4,w490,w2,w15,w192],[w230,w227,w4,w2,w15,w162],[w227,w166,w4,w2,w15,w162],[w168,w227,w3,w4,w2,w162],[w227,w3,w4,w249,w15,w162],[w227,w3,w4,w187,w15,w162],[w227,w3,w4,w2,w224,w162],[w491,w3,w4,w2,w15,w162],[w230,w4,w2,w15,w205,w162],[w230,w361,w4,w2,w15,w162],[w230,w321,w4,w15,w26,w162],[w492,w230,w4,w2,w15,w162],[w364,w230,w4,w2,w15,w162],[w365,w230,w4,w2,w15,w162],[w230,w4,w2,w15,w162,w192],[w230,w4,w2,w15,w26,w162],[w230,w4,w15,w26,w162],[w195,w230,w4,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_13 : LevelN true s17_T 6 s17_d_6_13 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 440 [16650259189277081631,3106236592213418656,17086076628807422095,1185206335137976800,12253234283248947889,2157728527353982795,10991346171783129853,7795347475033864731,16623263105759109599,1027384952710175520,2453918734950142176,12307526285551114912,4476005185770022054,15053894736292126842,8601345267483876853,16104342247941005791,13018293220096129249,807343947929895968,1147552189763226419,3098885429862215368,4509201713169293791,1288220937034596833,53513173748227697,17488005785107602295,16072188043817164317,4469266332610660224,10892882841759715329,12804178700216078457,5425674396389126161,16810698626481756416,5416471278547810224,8759584266907228953,17561701987019503513,2159890645575794205,1693089777117683471,17488286796003874590,4295027854801841031,80512063561512880,8072145990723517953,17158136994079639398,13381235455045876539,193702089746770355,17428654519822549215,7362082598154012162,1125344031203098847,136844372077141513,124510]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_14 : List (List Nat) := [[w137,w230,w4,w2,w15,w162],[w230,w4,w2,w15,w162,w340],[w393,w230,w4,w2,w15,w162],[w255,w3,w2,w15,w205,w162],[w255,w3,w321,w15,w26,w162],[w3,w321,w4,w205,w26,w162],[w3,w4,w2,w15,w205,w162,w192],[w3,w2,w15,w205,w162,w192],[w3,w4,w2,w15,w205,w26,w162],[w3,w4,w2,w205,w26,w162],[w3,w4,w15,w205,w26,w162],[w3,w4,w205,w26,w162],[w195,w3,w4,w15,w205,w162],[w137,w3,w4,w2,w205,w162],[w3,w4,w2,w15,w205,w493,w162],[w3,w321,w4,w360,w15,w162],[w361,w3,w321,w4,w26,w162],[w253,w3,w321,w4,w15,w26],[w166,w321,w4,w2,w15,w162,w192],[w166,w321,w4,w2,w15,w162],[w232,w3,w4,w2,w15,w162,w192],[w232,w3,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_14 : LevelN true s17_T 6 s17_d_6_14 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 499 [10443894883613382987,10377050259593783040,9156637793290023391,434138996439899928,3103517989638682486,28902990843412779,5627092391383477111,137097008562172423,16078021231555510448,2157394706043898865,698815085349477327,17351507564856024560,17230193695381315357,206932482601361689,7577184339595111280,8584554756333121010,810845892985753890,556107473412426564,12685458106768298270,1202656127996330672,5959030451630470923,153970122341156155,6968265674607293982,3471697728111314483,16081035052754067355,7411155442089965058,8083381669193253552,17428651294318337520,4566843591213394795,16170177622313427640,13054599086896050864,3523519178205093971,3131972701249016163,793773517707085371,1010405135022248016,16168028422260068164,364238786096902833,1004549402139755445,794322798219423960,3310955633116734982,207043476390150304,2159840288586699195,13374725219582798111,17418174665401163671,11295078378171472791,16072802653311136223,16113038198995786498,8174342678823416305,792885185911763169,16226754093223113483,13110261096098765206,5312225492394273,2017677622603783]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_15 : List (List Nat) := [[w3,w321,w4,w15,w26,w162,w192],[w3,w321,w4,w2,w15,w192,w340],[w168,w3,w321,w4,w2,w15,w162],[w166,w321,w4,w2,w15,w192],[w232,w3,w4,w2,w15,w192],[w232,w3,w4,w2,w15],[w3,w321,w4,w15,w26,w192],[w168,w3,w321,w4,w2,w15,w192],[w166,w321,w2,w15,w162,w192],[w232,w3,w2,w15,w162,w192],[w232,w3,w2,w15,w162],[w3,w321,w15,w26,w162,w192],[w362,w3,w4,w2,w15,w162],[w3,w494,w4,w15,w26,w162],[w362,w3,w321,w4,w15,w26,w162],[w362,w3,w4,w15,w26,w162],[w121,w3,w321,w4,w15,w26,w162],[w3,w321,w4,w15,w26,w162,w340],[w157,w3,w321,w4,w15,w26,w162],[w3,w4,w495,w2,w15,w162],[w163,w321,w4,w2,w15,w162,w340],[w163,w321,w4,w2,w15,w162],[w370,w3,w4,w2,w15,w162,w340],[w370,w3,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_15 : LevelN true s17_T 6 s17_d_6_15 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 438 [16112683395430080491,3310908787503607793,11606585012457040673,2160550738377175569,12804317440091807551,10669836349268355489,1276228296015687161,11651253210788524401,17803206210562036447,10461293086144233773,2166708306453913371,1359852951804501760,1954001354939772412,16204283443169825209,699486068716276146,3312418275170901806,3310184068011811041,16798683387129946001,13341999117382115201,8225316942473473521,3355501540847197719,3312697866591428706,2739967780655851842,78657353225216735,9380424086915551385,7072382949934397024,586276242494336498,4905745686138454560,12732532669971230897,432540117126891312,11181128506182710533,796859163996783360,16114492925574266374,3310160912569990369,4453783230412569504,17745413997933035699,17378810472007971373,2159110804686373599,2158702106721312591,13309126432453222239,5055293740388579002,450713298075863979,8378677799573734411,11394915850891776043,13369314764687455637,1359974221747682203,9159749746286333587,3312289923562958005,10787732285330160114,13118493351811431043,7545624164866404528,119]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_16 : List (List Nat) := [[w204,w3,w321,w4,w2,w15,w162],[w3,w4,w420,w2,w15,w162],[w3,w321,w4,w366,w15,w162],[w166,w4,w2,w326,w15,w162,w192],[w496,w166,w4,w2,w15,w162,w192],[w166,w4,w2,w15,w372,w162,w192],[w243,w166,w4,w2,w15,w162,w192],[w255,w166,w4,w2,w15,w192],[w253,w166,w2,w15,w162,w192],[w253,w166,w4,w2,w15,w162],[w166,w4,w2,w15,w26,w162,w192],[w166,w4,w15,w26,w162,w192],[w195,w166,w4,w15,w162,w192],[w314,w166,w4,w2,w15,w162,w192],[w166,w4,w2,w15,w162,w497],[w324,w166,w4,w2,w15,w162,w192],[w324,w166,w4,w2,w15,w162],[w166,w4,w2,w240,w15,w162],[w166,w4,w2,w15,w162,w319],[w498,w166,w4,w2,w15,w162],[w168,w166,w4,w2,w15,w162],[w255,w166,w4,w2,w15,w162],[w269,w166,w4,w2,w15,w162],[w166,w4,w2,w326,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_16 : LevelN true s17_T 6 s17_d_6_16 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 460 [11135697494217896179,12988583030205823323,6230557122695991600,4929301594953366358,64786962638910735,1007285175241389744,14317280626314442889,16049008534686135216,12805079740871552507,9361059008181115809,5519322442602027340,11043721227735175609,11666901746910350459,3312709347437312589,3310640698763857251,3312559351577894771,5974925603065596067,2752507574121324322,3310676460291894466,13992177026404114371,5975093779104580129,9915886399593290786,12142283641958116856,8901409204486046248,11652141873250192747,9881390450871927225,12817198337136642331,12949177743282853078,15139751689523968916,3310739643343776414,16079876928659684116,16971975417764391730,2056028618177915480,9386310486246235778,2939860481687286216,15110222791477963400,9910208099201553070,11683167161541327131,9379928057939418914,16112783370115924408,1955051279121232962,1953315057540235698,4818706026207089193,1988666046470928789,16409564160535605737,11651306911897728176,2038806248470888361,10991360009993747323]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_17 : List (List Nat) := [[w496,w166,w4,w2,w15,w162],[w242,w166,w4,w2,w15,w162],[w166,w4,w2,w15,w372,w162],[w243,w166,w4,w2,w15,w162],[w499,w166,w4,w2,w15,w162],[w500,w166,w4,w2,w15,w162],[w166,w4,w2,w15,w26,w162],[w166,w4,w15,w26,w162],[w195,w166,w4,w15,w162],[w137,w166,w4,w2,w15,w162],[w166,w4,w2,w15,w162,w485],[w314,w166,w4,w2,w15,w162],[w166,w4,w2,w292,w15,w162],[w166,w4,w2,w15,w162,w340],[w393,w166,w4,w2,w15,w162],[w212,w166,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_17 : LevelN true s17_T 6 s17_d_6_17 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 512 [13358852947712887627,4272644235843203508,5412047118003835467,2178470146091847161,13367860146967628619,10677462647063892404,17891554798910262091,16981119234335286317,2860389759072750411,5414647006560469727,1025599852126647010,5447254705782356764,8884330252434283339,16482001152788478795,3311192133489439264,4818748881543838660,16442063630742172333,16976469751860329250,3355712052683492155,12804225509529164571,2962103781885590727,14101370434082683211,17632090309472863153,17523449096236172589,14755958948166769596,2052369415970491948,10543735426128358905,13493592825231576891,17560031594657215411,4592249861763183917,5971537474854985205,3171342644558283204,3310675754280496626,2055099323029577573,11275778145145027387,17560891914923789516,4261447252129331469,18000608296233487650,5412804287208270621,3068409273453425211,10529432542435794715,13279751571190262152,3034161376034870481,14521901537511905202,5971659382569126804,16570099572266341019,13373361667326063071,4583144513228983443,10504965664913985971,10561550034833134303,13282606150851307928,12838103931626544817,12806127280944433287,13295262578316626819,9251201898222267889,7124446294979692472,1989065708424825217,2995424346447096105,9]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_18 : List (List Nat) := [[w3,w4,w249,w15,w162,w192],[w255,w253,w3,w2,w15,w192],[w255,w3,w4,w15,w26,w192],[w3,w4,w187,w15,w162,w192],[w3,w4,w2,w15,w224,w162,w192],[w253,w3,w4,w15,w26,w162,w192],[w168,w253,w3,w4,w2,w15,w162],[w3,w2,w15,w224,w162,w192],[w253,w3,w15,w26,w162,w192],[w3,w4,w2,w240,w26,w162,w192],[w168,w3,w4,w2,w15,w26,w162],[w168,w3,w4,w2,w26,w162,w192],[w168,w3,w4,w2,w26,w162],[w3,w4,w2,w15,w159,w192],[w157,w3,w4,w2,w15,w192],[w3,w4,w2,w15,w197,w162,w192],[w3,w4,w2,w15,w197,w162],[w395,w3,w4,w2,w15,w162],[w3,w112,w4,w15,w26,w162,w192],[w121,w3,w4,w15,w26,w162,w192],[w3,w4,w240,w26,w162,w192],[w168,w3,w4,w15,w26,w162],[w168,w3,w4,w26,w162,w192],[w168,w3,w4,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_18 : LevelN true s17_T 6 s17_d_6_18 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 506 [1975703009051408411,4630228346098029163,8218630483561490562,17073817848272558097,2306406019996191520,11989401632757124754,4631509873354832591,6209883843879479853,10019861015930547705,8515741416609440479,7124566132415213040,17802525015253653256,7124581937098941997,2443038295758901913,15135230444035973490,8299556192681091622,7843315559823367941,2356579632704172264,3310990337389831951,16747798982950051715,2792806862690957232,14323433679981382411,3073442229053882038,16106781485333377266,11030773410637520226,13218377931597280987,13127419240475031405,1459597393084689911,16107164946671218164,16736645216583139216,3313016412836853792,6578452059483333127,5598501861827076059,5599113194879432519,4689385415791231499,9327763293615798347,1012046626705146042,5971641225179727928,16079871515087079092,2622628660865090418,7434864707897732596,4317584830775128799,2500101584620563954,4823963724213816078,1004913439227409119,12836211331253871321,2516363352409683008,16077330665716252479,1017829104149277810,16943319350237408755,16072819454290374130,2414737680951617634,2558852901962393282,9430300328276652779,2170931197867659045,16135122228927169247,2492792965760993410,7434869893384822763,9430403676631077599,489910354348355066]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_19 : List (List Nat) := [[w3,w4,w15,w159,w26,w162,w192],[w3,w4,w15,w159,w26,w192],[w157,w3,w4,w15,w26,w192],[w3,w4,w15,w197,w26,w162,w192],[w3,w4,w15,w197,w26,w162],[w395,w3,w4,w15,w26,w162],[w195,w168,w3,w4,w15,w162],[w3,w387,w2,w15,w162,w192],[w3,w388,w2,w15,w162,w192],[w3,w4,w2,w15,w162,w501],[w3,w4,w2,w502,w15,w162],[w168,w137,w3,w4,w2,w162],[w3,w4,w2,w15,w351,w162,w192],[w168,w314,w3,w4,w2,w15,w162],[w166,w3,w4,w2,w15,w162,w497],[w503,w3,w4,w2,w15,w162,w192],[w503,w4,w2,w15,w162,w192],[w3,w4,w2,w15,w374,w162,w192],[w324,w3,w4,w2,w240,w15,w162],[w324,w3,w4,w2,w15,w162,w319],[w498,w324,w3,w4,w2,w15,w162],[w168,w324,w3,w4,w2,w15,w162],[w402,w4,w2,w15,w162,w192],[w390,w3,w2,w15,w162,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_19 : LevelN true s17_T 6 s17_d_6_19 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 422 [12118606189981749983,16730306929282523709,17821552773561287391,12817233482419734829,3310680600641122318,17330660362637635495,2468697033253500973,16079016430592336388,16322502943107314578,16346697393983925745,18316947981301460465,1742325101648566573,10583293295379759323,12817105030188061623,16084732374937819983,849225332183219058,2171863403557851359,2570192623620530405,3310395156933512715,802444673109926553,2689691517082091700,1017900583415330403,8825385019497118267,45944417326417012,8149856281229652507,3312480063177622049,12837692949043829673,16726571375597456192,4663274303875560624,2598929595377001483,4825258086359573426,18358432242970320776,17344558450893437229,11046086010910980397,9563029555576680624,16763142978814045004,9811235035178739872,10583217290662134495,810719072631729660,10439067786863743711,5460261136252931581,793764902588563408,12029843318271504452,16582507984582972821,2986293241830322738,3316622233356292831,287515506]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_20 : List (List Nat) := [[w3,w4,w15,w391,w162,w192],[w504,w3,w4,w2,w15,w162],[w163,w4,w2,w15,w162,w192],[w3,w203,w2,w15,w162,w192],[w204,w3,w2,w15,w162,w192],[w168,w3,w4,w2,w162,w340],[w3,w376,w2,w15,w162,w192],[w3,w392,w2,w15,w162,w192],[w3,w4,w366,w15,w162,w192],[w393,w168,w3,w4,w2,w162],[w3,w4,w2,w505,w15,w162],[w3,w4,w15,w375,w162,w192],[w3,w4,w2,w240,w162,w319],[w201,w4,w2,w15,w162,w192],[w399,w4,w2,w15,w162,w192],[w3,w4,w377,w15,w162,w192],[w498,w168,w3,w4,w2,w162],[w193,w168,w3,w4,w2,w15,w162],[w506,w168,w3,w4,w2,w15,w162],[w3,w4,w249,w15,w252,w162],[w3,w4,w249,w404,w15,w162],[w255,w253,w3,w249,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_20 : LevelN true s17_T 6 s17_d_6_20 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 510 [8584522080091037481,5063848231633555058,8744683800106078759,3639765310718928691,6825336500069216531,3310745723274745944,6609181652292307249,8149012294596592216,9288579747138110081,10072338535653476122,9634088228058359848,4818714954868230686,2825359193201027202,3312427286002874418,3675642568657017845,2703713412893391633,5600466938513351346,16720227110337348424,3596135494985484832,8292738091917651443,6968234155110971155,13218928242292302859,3108137206343196451,12887933391917986018,2488951460329570893,13295368130807795192,9955870603589733508,3355990449618848270,13354498135309189768,17908478330830103205,3312462981828442413,2927595543050159412,3312436573681241520,9948032262947792954,5345195645141704556,6354006415059580687,14000392577293147915,2323319410299822518,7530322089421717984,16078333019079947912,2513326426929149346,16149979595678949601,7651041927169073424,2384128675501052337,0]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_21 : List (List Nat) := [[w255,w3,w4,w15,w405,w162],[w253,w3,w4,w249,w15,w162],[w401,w3,w4,w15,w162],[w3,w4,w249,w292,w15,w162],[w3,w4,w249,w15,w162,w340],[w393,w3,w4,w249,w15,w162],[w212,w3,w4,w249,w15,w162],[w3,w4,w403,w15,w252,w162],[w3,w4,w403,w404,w15,w162],[w255,w3,w4,w15,w199,w162],[w253,w3,w4,w2,w15,w252,w162],[w3,w4,w2,w15,w252,w26,w162],[w3,w4,w15,w252,w26,w162],[w195,w3,w4,w15,w252,w162],[w3,w4,w2,w15,w252,w405,w162],[w3,w4,w15,w252,w405,w162],[w407,w3,w4,w15,w252,w162],[w314,w3,w4,w2,w15,w252,w162],[w3,w4,w2,w252,w162,w340],[w393,w3,w4,w2,w252,w162],[w255,w251,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_21 : LevelN true s17_T 6 s17_d_6_21 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 464 [17568577471951603376,13114519361558814902,17730109763868826470,1301559743699388973,12852711368197583126,2790440524595203574,16099074225341849707,16096623089732772496,2595767062871022498,17927191779378358370,9331858129252244013,4621531242992119281,17777591089812234816,580480573302200845,2768418719580849760,7359557466859771425,279570739543022434,50700727425379826,12952834700279353355,12804791139536319425,17438133337689497873,194463062473837494,698123949556916496,3111408999584363038,17632400683337703168,7124739630509990070,2788536334864573952,12727360637121867251,2382158686454025024,12835786910565684149,2319955288385446944,2382162357577327627,2531586147514078133,12860923678476730418,144872615952723446,3310710746429530670,8880018413492379659,12334785581973626940,17922969653888744770,9443529524295289645,9300231260499981075,13021403727694168590,12804214926722200033,12835737342117096951,926177]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_22 : List (List Nat) := [[w255,w3,w4,w15,w507,w162],[w255,w3,w4,w187,w15,w162],[w255,w3,w4,w2,w15,w224,w162],[w255,w253,w3,w4,w15,w26,w162],[w255,w253,w3,w4,w2,w15,w340],[w253,w232,w3,w4,w2,w15],[w255,w253,w3,w4,w187,w15],[w255,w253,w3,w4,w2,w15,w224],[w255,w253,w3,w4,w15,w26],[w255,w232,w3,w2,w15,w162],[w255,w3,w2,w15,w224,w162],[w255,w253,w3,w15,w26,w162],[w3,w4,w2,w15,w198,w162],[w508,w3,w4,w15,w26,w162],[w255,w3,w4,w15,w198,w26,w162],[w255,w3,w4,w15,w198,w162],[w3,w4,w15,w198,w26,w162],[w3,w4,w15,w198,w162],[w255,w121,w3,w4,w15,w26,w162],[w255,w3,w4,w15,w159,w26,w162],[w334,w3,w4,w15,w162],[w509,w3,w4,w2,w15,w162],[w255,w3,w387,w2,w15,w162],[w255,w3,w4,w2,w15,w351,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_22 : LevelN true s17_T 6 s17_d_6_22 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 473 [1026824022970840400,2440996843064587216,7350125282525745376,17728709116787633648,16070923572250472733,206946465218521250,2889656873082915615,16946476607002841149,18019234101754781501,8581494290010147885,3183472092991204848,3310452598245290679,2030550587932536908,16097768181233811575,487197552611893954,16081806793606180336,17781019481115326658,10489289254539865133,2387294905395179537,2453550162656812913,3312845225371640289,1233554104701561308,64781086888222562,14041946396674780448,16166598142849789439,4399458370207227377,2594271560536689440,326582110715629600,17568595681847819093,274793107809247414,148066491869323999,16152638269283384578,4264114938837925921,17992964302635488181,17310996957921140491,12937766348592729389,6714291047450544944,7867210247670086946,3310846312364171163,12478904719015648141,2026039655026170658,1067107152565386498,5417252679397061343,2476185887026380811,16090715861447020349,17468904421957940690,27626490772301581,13093290275535454655,792884363481322677,148885180970111246,1874394707680494512,15270768650399786865,4058143]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_23 : List (List Nat) := [[w255,w402,w4,w2,w15,w162],[w255,w3,w2,w15,w325,w162],[w255,w3,w4,w15,w391,w162],[w255,w163,w4,w2,w15,w162],[w255,w204,w3,w4,w2,w15,w162],[w255,w204,w3,w2,w15,w162],[w255,w3,w376,w2,w15,w162],[w255,w3,w4,w366,w15,w162],[w3,w4,w187,w15,w224,w162],[w3,w411,w4,w187,w15,w162],[w253,w3,w4,w15,w165,w162],[w215,w3,w4,w15,w162],[w3,w4,w187,w15,w162,w340],[w393,w3,w4,w187,w15,w162],[w3,w410,w4,w15,w224,w162],[w3,w410,w411,w4,w15,w162],[w253,w3,w4,w15,w178,w162],[w253,w177,w4,w2,w15,w224,w162],[w253,w177,w4,w2,w15,w162],[w253,w3,w4,w15,w224,w26,w162],[w253,w3,w4,w15,w224,w165,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_23 : LevelN true s17_T 6 s17_d_6_23 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 464 [16621147909994812761,10819742464389358129,2530578387905440085,8621985430616307506,6981747319116371289,9278823119024452110,8901604554529343893,9823908568409212204,18063694635546413346,15195013271104842285,17359169361077582987,9376801728338316589,2458429398458742843,17570809650841105752,3136232158962904365,1021753971633459206,7588397670994715369,10801673381776520222,8135205457012367422,7401233941301471806,18065676885570729581,16097742670846060249,16577264135413065410,15471240069129317873,17622353475519305394,17717969718933805597,5074635432300998189,11537820725594126144,3276103063255969802,17359537275821027575,3311885810153782829,5282547224522448798,10945894031260956171,6968770504295844670,16648295335666253254,7420919356322183843,16130880863615967967,3311945412674743266,436293733584838622,10821585729999495174,17959116706286654175,16110705593164889645,8906165328696415586,16111974657587471071,3310402046241788146,5707857867540658556,17322483482319859193,3311257191400777261,421374]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_24 : List (List Nat) := [[w177,w4,w2,w15,w224,w162],[w177,w4,w2,w15,w162],[w3,w4,w2,w15,w224,w162,w319],[w204,w3,w4,w2,w15,w224,w162],[w3,w4,w2,w15,w224,w26,w162],[w3,w4,w15,w224,w26,w162],[w195,w3,w4,w15,w224,w162],[w3,w4,w2,w15,w224,w165,w162],[w3,w4,w15,w224,w165,w162],[w225,w3,w4,w15,w224,w162],[w415,w3,w4,w2,w15,w224,w162],[w253,w3,w4,w510,w15,w162],[w3,w217,w4,w2,w15,w162],[w157,w253,w3,w4,w2,w15],[w425,w3,w4,w15,w26,w162],[w253,w3,w217,w4,w15,w26,w162],[w253,w3,w217,w4,w15,w162],[w3,w217,w4,w15,w26,w162],[w3,w217,w4,w15,w162],[w253,w3,w112,w4,w15,w26,w162],[w121,w253,w3,w4,w15,w26,w162],[w253,w3,w4,w15,w26,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_24 : LevelN true s17_T 6 s17_d_6_24 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 491 [1051044464504926943,17500772021120307035,16111115259919435510,17850565640053456322,8921399946979028781,11525520614756315871,12683226491299274542,12827341884314631668,17359471432794240948,12934181963610931261,7124575555874780087,16091429585599278581,13247685132149044739,895985399337974167,16140215235403842527,17544451863236785762,14628781805040140077,810845893964086776,4277728878861421380,6724918093555495647,4495200127929772277,3702153189668769547,10020067183864856048,15615118317974778891,4275890630194754485,16612708344642098645,279060102054425347,16122954797243721375,3310730524858642451,7724022965858394047,1431952533100958687,10393730524062353142,14042124879579570012,4465021048761052782,18006199650588286833,16109725462761483821,14912227465819044371,3593657759611209651,281066026308607479,5098060342992629862,12349121305629119846,7376205035820760479,6578452061260637739,15077484289789180598,5383009577354021028,12349226501806960822,7714418130389001899,16458525869856959249,6226994727452139360,18065680490733200309,480588176330417881,13145283588582667947,14285187079610431050,8003986567902713453,4464539836340776438,12370018450937208578,460223729669682396,2584973462904632900,2584895915884744292,14421616569672924614,14565731759532686845,7412299212907216333,13628982922709246943,13141703874755558858,13970052784847994362,7420575351562005955,3620318898752988127,4464233190392834816,7139117953095517699,6711275982493573067]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_25 : List (List Nat) := [[w253,w3,w4,w15,w159,w26],[w157,w253,w3,w4,w15,w26,w162],[w157,w253,w3,w4,w15,w26],[w339,w3,w4,w15,w162],[w511,w3,w4,w2,w15,w162],[w3,w4,w420,w2,w15,w162,w340],[w253,w163,w4,w2,w15,w162,w340],[w253,w163,w4,w2,w15,w162],[w253,w3,w4,w366,w15,w162],[w3,w4,w2,w15,w162,w423],[w3,w112,w4,w2,w15,w162,w340],[w212,w3,w112,w4,w2,w15,w162],[w121,w3,w4,w2,w15,w162,w265],[w3,w4,w2,w15,w162,w265],[w121,w3,w4,w396,w2,w15,w162],[w121,w3,w4,w2,w15,w162,w340],[w212,w121,w3,w4,w2,w15,w162],[w163,w4,w2,w15,w26,w162,w340],[w163,w4,w2,w15,w26,w162],[w204,w3,w4,w2,w15,w26,w162],[w3,w4,w2,w15,w159,w340],[w157,w3,w4,w2,w15,w340],[w3,w4,w219,w2,w15,w26,w162],[w157,w212,w3,w4,w2,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_25 : LevelN true s17_T 6 s17_d_6_25 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 431 [1028629428308764374,18065633581687260256,4464387721387184957,7349930933166760530,278979442837304287,16136747044683076350,7691906131190216243,16144952096541007934,2189280279061721808,13020722386172946672,1029829754771256757,15614336221658013878,17803742199996397157,13067644241858813485,8906270881877694612,11592152574431458604,15146695784614792860,12349121307239732583,460125714260899087,12805345847453792950,12691496971817824693,12915744384069405504,12703585681966981995,4645650135060322080,9377578746045487947,12973604681516586010,755213917570349120,16374522219416215604,3194798162183929963,3210842094318592556,5439031975601224072,3223375756037847483,4466369868171531199,2462358844928120291,1458596437995009467,811786555665386424,4465543102148117568,4467346390733020980,12917413776664008980,10286475756320356204,15712484825257699384,10141931399039696376,4464870724034905055,6936676750785033556,5063842747235066407,1729264951678598]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_26 : List (List Nat) := [[w3,w4,w2,w15,w218,w162],[w157,w3,w4,w275,w2,w15,w162],[w3,w4,w275,w2,w15,w162],[w157,w3,w424,w4,w2,w15,w162],[w121,w3,w112,w4,w15,w162],[w3,w112,w4,w15,w26,w162,w423],[w3,w4,w15,w26,w162,w423],[w272,w3,w112,w4,w15,w26,w162],[w272,w3,w4,w15,w26,w162],[w3,w112,w4,w15,w26,w162,w340],[w212,w3,w112,w4,w15,w26,w162],[w157,w3,w112,w4,w15,w162],[w121,w3,w4,w15,w120,w26,w162],[w425,w121,w3,w4,w15,w26,w162],[w121,w3,w4,w15,w26,w162,w265],[w3,w4,w15,w26,w162,w265],[w395,w121,w3,w4,w15,w26,w162],[w121,w3,w4,w396,w15,w26,w162],[w3,w4,w396,w15,w26,w162],[w121,w3,w4,w15,w26,w162,w340],[w212,w121,w3,w4,w15,w26,w162],[w121,w3,w4,w15,w159,w162],[w163,w4,w15,w26,w162,w340],[w163,w4,w15,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_26 : LevelN true s17_T 6 s17_d_6_26 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 451 [7790658247950971113,217088349073945063,7526656247614423316,13021512610250356292,11820554465464461445,1007312372605399220,7722408556275752820,4903087962786841567,4943593162422869760,4890630715078541355,4466238081252460218,17454778143335904452,4773817963573011517,15793479743425359878,4890682962017780772,7080702424226066441,15707067055296916532,2164335723861077248,264704148366601062,2683572803294064818,10096496626733550340,17520092519721030623,6142334107871125465,4613748563895538655,11906947128465112564,4890740218229642207,17996910875674689020,16079326210624010029,415677999560315731,17781686822525459232,15365708173904151613,2682990057249624799,233609101718712869,16302295230859853888,7737432925593871312,8277370910504080351,7196578508509989368,2755626836700839408,3311276053444770646,4900820651805652567,805253982538590991,18270940162696635359,3909166398471755325,16097629123999613407,4463114988028818642,16102125628976734933,16787840372926445667,7196483253133099487,16072451190901124604,15437764771817846115,16078666773448880357,8349433057382260579,13484383381308784112,5133527102340938581,17562828763295511013,4463320088130709309,15145029831709408005,16081882326827786018,17449324159862435955,12293949]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_27 : List (List Nat) := [[w3,w203,w4,w15,w26,w162,w340],[w3,w203,w4,w15,w26,w162],[w204,w3,w4,w15,w26,w162,w340],[w204,w3,w4,w15,w26,w162],[w212,w3,w4,w26,w162,w340],[w3,w4,w15,w159,w26,w162,w340],[w3,w4,w15,w159,w26,w340],[w157,w3,w4,w15,w26,w340],[w3,w4,w15,w196,w26,w162,w340],[w3,w4,w219,w15,w26,w162],[w3,w480,w4,w15,w26,w162],[w212,w3,w4,w15,w159,w26],[w157,w212,w3,w4,w15,w26],[w3,w4,w15,w159,w26,w218,w162],[w3,w4,w15,w26,w218,w162],[w288,w3,w4,w15,w159,w26,w162],[w288,w3,w4,w15,w26,w162],[w3,w4,w15,w159,w196,w26,w162],[w157,w3,w4,w15,w159,w162],[w157,w3,w4,w275,w15,w26,w162],[w3,w4,w275,w15,w26,w162],[w157,w3,w424,w4,w15,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_27 : LevelN true s17_T 6 s17_d_6_27 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 483 [718521519977685983,11181122536906940162,15294277150822826752,1004304500036875020,7180776243424403698,17716989268719820747,7544411439004066342,14356896052127071443,13586105934773696000,4466853809394295484,17460651344475084263,7360617318140151613,17361911161170419507,11592241311459009570,16865409356120145406,4466638578557821151,3342625124547653462,2531643537369272098,16130220348602074059,17457907265399893408,3220890936775746877,7971616700081783822,4463695099683130126,16078526779792631287,235014984875519169,593896972566540868,216788550271874306,9854084610788928,4374790207542484998,2264468344858165428,3906419539136224752,15712485581690642918,11592023979436879650,16622000340077764397,109176015514123761,17547113937096727332,17670809601984907325,17527567461255339883,12715981649817593917,6714291841990410829,9817274094041040091,4899969356626376016,11170123353198883792,436290413845519147,7076950201545389008,4662428903510242507,7089378563138678052,6043716616743699554,12123121424112279332,14428958416321610719,18065437698015724511,17512180229729903933,4640021865978118717,12364700923971297124,17887733137327988907,43241188312162]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_28 : List (List Nat) := [[w3,w424,w4,w15,w26,w162],[w195,w163,w4,w15,w162,w340],[w195,w163,w4,w15,w162],[w195,w3,w203,w4,w15,w162,w340],[w195,w204,w3,w4,w15,w162,w340],[w195,w204,w3,w4,w15,w162],[w195,w3,w4,w219,w15,w162],[w512,w3,w4,w2,w15,w162],[w3,w4,w2,w15,w162,w513],[w3,w514,w4,w2,w15,w162,w515],[w516,w3,w4,w2,w15,w162,w515],[w516,w3,w4,w2,w15,w162],[w3,w4,w2,w517,w15,w162],[w3,w4,w2,w15,w518,w162],[w3,w4,w2,w15,w430,w162],[w163,w4,w2,w15,w162,w485],[w204,w3,w4,w2,w15,w162,w485],[w3,w4,w376,w2,w15,w162,w485],[w3,w4,w519,w2,w15,w162],[w3,w4,w520,w434,w2,w15,w162],[w521,w3,w4,w434,w2,w15,w162],[w521,w3,w4,w2,w15,w162],[w3,w4,w434,w2,w15,w162,w340],[w393,w3,w4,w434,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_28 : LevelN true s17_T 6 s17_d_6_28 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 444 [11170344612390457424,3675073820110134059,145805017200260160,8875509837052644111,16078441373491342370,13237123094940635795,13054900437491626935,16085513432328225319,17430475519897261203,6430559900943718717,17924522392451014406,13887061345689364797,7363987602404848104,819851020148421379,5931901051327459942,5417833865603850854,1029084696476867419,12838089643864928440,16150261486519956913,1774719760761307312,13295951791930245476,4699351227461330080,13372277637895653396,4663322002725624725,12804878620656280587,194045399459541429,10655365428425045003,4466607517702110714,7331459830924401625,4663016058473654876,9589959377131975772,12837467340860999637,50815190535411863,5405516099469688900,7330271722722639354,13016540965121468942,11547482482579555376,6578367775024743516,12252962026103720795,738017559309873431,18078379196025353]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_29 : List (List Nat) := [[w3,w4,w2,w15,w290,w162],[w3,w435,w4,w2,w15,w162,w340],[w3,w436,w4,w2,w15,w351,w162],[w3,w4,w2,w15,w351,w437,w162],[w439,w3,w4,w2,w15,w351,w162],[w357,w3,w4,w2,w15,w351,w162],[w357,w3,w4,w2,w15,w162],[w3,w4,w2,w440,w15,w162,w340],[w314,w163,w4,w2,w15,w162,w340],[w314,w163,w4,w2,w15,w162],[w314,w204,w3,w4,w2,w15,w162],[w314,w3,w4,w376,w2,w15,w162],[w3,w2,w15,w325,w522,w162],[w523,w3,w2,w15,w325,w162],[w163,w4,w2,w292,w162,w340],[w3,w203,w4,w2,w292,w162,w340],[w204,w3,w4,w2,w292,w162,w340],[w293,w3,w4,w2,w162,w340],[w293,w3,w4,w2,w162],[w452,w163,w4,w2,w15,w162,w340],[w163,w4,w416,w2,w15,w162,w340],[w453,w163,w4,w2,w15,w162,w340],[w284,w163,w4,w2,w15,w162,w340],[w163,w4,w2,w524,w15,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_29 : LevelN true s17_T 6 s17_d_6_29 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 292 [4846402455444590107,18104482883145761459,16102769086856818960,3393483322653446819,11808339542931660570,13423609742915903252,7231160291718221791,7207384235619851003,6578506166226378657,12734506607529577307,17497011936526812208,807977870472219776,17963545652327235063,10576010114470840893,10577744737757542805,4196786012794689465,811409500080423092,2188984324549226719,8531900226073946730,7364144824355345707,11989344448240383591,15588517683975311846,4465413151490857303,4465499210516783018,16544604317867528906,2192307299088481778,16878912947965785395,11408149050755268082,1953939974648656358,4464504558452989708,11885777543897842987,4464390901448869149,97331399322459]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_30 : List (List Nat) := [[w525,w163,w4,w2,w15,w162,w340],[w283,w163,w4,w2,w15,w162,w340],[w163,w203,w4,w2,w15,w162,w340],[w163,w203,w4,w2,w15,w162],[w163,w4,w2,w15,w162,w319],[w459,w163,w4,w2,w15,w162],[w204,w163,w4,w2,w15,w162,w340],[w204,w163,w4,w2,w15,w162],[w163,w4,w2,w15,w162,w526],[w458,w163,w4,w2,w15,w162,w340],[w458,w163,w4,w2,w15,w162],[w212,w163,w4,w2,w162,w340],[w212,w163,w4,w2,w15,w162],[w452,w163,w4,w2,w15,w162],[w163,w4,w416,w2,w15,w162],[w453,w163,w4,w2,w15,w162],[w284,w163,w4,w2,w15,w162],[w163,w4,w2,w524,w15,w162],[w525,w163,w4,w2,w15,w162],[w283,w163,w4,w2,w15,w162],[w204,w3,w203,w4,w2,w15,w162],[w3,w203,w4,w2,w15,w162,w319],[w3,w203,w2,w15,w162,w319],[w3,w203,w4,w2,w15,w162,w526]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_30 : LevelN true s17_T 6 s17_d_6_30 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 406 [13646996548540085215,810073211889287633,6321852899693736927,17392852254252701295,16590689851643233565,2486499060021826527,868102374164236411,13296794198340052216,16078564025896698567,12961227913498380467,12339290925937546425,8920291638332612539,16110881481800152364,16079535393640149427,18402798279136770385,16112540229958576445,10282808369211018675,2371351397187403256,9045598028206829800,18136211065108387147,13354744727648869437,15553325124513673931,4492297314596572759,11482224501063231785,6165679709137239379,6319878163940707915,1006918516617075003,12949173508480388042,17632124394332598708,16111332739554946109,13237403935853036483,9607519267840310203,1029979878024535896,13021529262225312524,5446357564156725172,13020420770818678542,5407763489314027447,8952581546061822795,12953442467948353903,1985029677289061876,8884275220361502491,8915926027404737355,13525923194908396363,13385787769961874775,10778157874382913012,10760141536246413653,13365448684236162015,16543283003941578135,4465377671670355889,18175949472769474780,9377008856054620040,3260026585189654751,438846328948251]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_31 : List (List Nat) := [[w458,w3,w203,w4,w2,w15,w162],[w212,w3,w203,w4,w2,w162,w340],[w212,w3,w203,w4,w2,w15,w162],[w201,w4,w2,w15,w162,w340],[w458,w3,w4,w2,w15,w162,w319],[w299,w4,w2,w15,w162,w340],[w3,w4,w446,w15,w162,w340],[w459,w204,w3,w4,w2,w15,w162],[w459,w204,w3,w2,w15,w162],[w459,w458,w3,w4,w2,w15,w162],[w204,w3,w4,w260,w15,w162,w340],[w3,w4,w260,w15,w162,w340],[w204,w3,w301,w4,w15,w162,w340],[w204,w3,w4,w2,w15,w162,w526],[w458,w204,w3,w4,w2,w15,w162],[w212,w204,w3,w4,w2,w162,w340],[w212,w204,w3,w4,w2,w15,w162],[w204,w3,w4,w2,w260,w15,w162],[w204,w3,w4,w260,w15,w162],[w204,w3,w301,w4,w15,w162],[w163,w3,w4,w2,w15,w162,w526],[w457,w3,w4,w2,w15,w162,w340],[w457,w4,w2,w15,w162,w340],[w3,w448,w4,w2,w15,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_31 : LevelN true s17_T 6 s17_d_6_31 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 303 [1006063298051880036,16097262625736458738,17705071028575976051,4465468229825391677,5565868659601998413,1966695715428918379,577065294168069557,4463322458755617759,7748082980706187389,11330485523047350657,16072927118958280738,14471155619235749827,4466396412357983736,2371318093352855581,18240384699108417416,18285704542422294379,18218150859615742781,7762866521082166589,16098994544446596063,5527829527203392963,16419893044342609099,915038930602949330,11881585700354438111,13967320366382437343,16114077809466275979,16096678567974684387,14170412205456193971,16099079678517354680,11546659947149174755,13594977100986557146,279167299279986170,10135267139918904827,10133286280430488228,16116362025085035487,15712484378857950674,5434520299550477157,3260031864824097621,9387832253719240584,13120884244141212174,6304]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_32 : List (List Nat) := [[w449,w3,w4,w2,w15,w162,w340],[w527,w3,w4,w2,w15,w162,w340],[w3,w4,w450,w2,w15,w162,w340],[w3,w451,w4,w2,w15,w162,w340],[w458,w163,w3,w4,w2,w15,w162],[w460,w458,w3,w4,w2,w15,w162],[w458,w305,w4,w2,w15,w162,w340],[w528,w4,w2,w15,w162],[w212,w222,w4,w2,w15,w162],[w222,w4,w219,w2,w15,w162],[w222,w4,w2,w15,w162],[w462,w3,w4,w219,w2,w15,w162],[w212,w3,w4,w529,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_32 : LevelN true s17_T 6 s17_d_6_32 := levelStep_fast (nl := 818) (nx := s17_x_5) (decHints s17_P 191 [9830226855121873611,4464954775799116940,17343791678172916492,9273784911149079613,818340135304032609,13491864451750253899,2169360982510295147,5899784033245483489,10561665268755015966,6561342893459057042,3075463741565381273,5447566309383117354,12867429803392453499,2160085962749279124,3069956440263352293,16103736738073272105,16072100402445232275,1594597985785133795,27696845646332992]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := (((((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3)) ++ ((s17_d_6_4 ++ s17_d_6_5) ++ (s17_d_6_6 ++ s17_d_6_7))) ++ (((s17_d_6_8 ++ s17_d_6_9) ++ (s17_d_6_10 ++ s17_d_6_11)) ++ ((s17_d_6_12 ++ s17_d_6_13) ++ (s17_d_6_14 ++ s17_d_6_15)))) ++ ((((s17_d_6_16 ++ s17_d_6_17) ++ (s17_d_6_18 ++ s17_d_6_19)) ++ ((s17_d_6_20 ++ s17_d_6_21) ++ (s17_d_6_22 ++ s17_d_6_23))) ++ (((s17_d_6_24 ++ s17_d_6_25) ++ (s17_d_6_26 ++ s17_d_6_27)) ++ ((s17_d_6_28 ++ s17_d_6_29) ++ (s17_d_6_30 ++ (s17_d_6_31 ++ s17_d_6_32))))))
set_option maxRecDepth 16384 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3)) (LevelN_append (LevelN_append s17_l_6_4 s17_l_6_5) (LevelN_append s17_l_6_6 s17_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_8 s17_l_6_9) (LevelN_append s17_l_6_10 s17_l_6_11)) (LevelN_append (LevelN_append s17_l_6_12 s17_l_6_13) (LevelN_append s17_l_6_14 s17_l_6_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_16 s17_l_6_17) (LevelN_append s17_l_6_18 s17_l_6_19)) (LevelN_append (LevelN_append s17_l_6_20 s17_l_6_21) (LevelN_append s17_l_6_22 s17_l_6_23))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_24 s17_l_6_25) (LevelN_append s17_l_6_26 s17_l_6_27)) (LevelN_append (LevelN_append s17_l_6_28 s17_l_6_29) (LevelN_append s17_l_6_30 (LevelN_append s17_l_6_31 s17_l_6_32))))))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 755 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w3,w4,w2,w13,w15,w74,w162],[w227,w3,w4,w2,w13,w15,w162],[w3,w4,w2,w13,w15,w162,w192],[w253,w3,w4,w2,w13,w15,w162],[w16,w3,w4,w2,w15,w162],[w3,w4,w2,w530,w15,w162],[w531,w3,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 445 [7757086492263600288,1200783314501107969,334404644791586737,4662082343813722363,1270191305627011914,1007133322253901734,792884913227177841,793833396356821771,6507877841948250379,941709725954605313,721435802278039296,12014266407780420106,1157601988437260907,792842098258810374,16177053696701120692,4661238019279293296,17756392733819931975,12731691840571843085,12731751412758416240,761284332125699936,770414698370564353,16172672996763279456,12695719977191933360,12962497769421933312,16172673544368426560,16098975716544220657,2368729860466455584,4629216494889223860,16352801277788176398,6591428932285645280,1660545621588603369,4662367390432886967,2266283560164133646,6561183799013740152,12685233914136954288,17307345483618533632,2442109887118893105,317621862666395499,4485660003780133348,26758]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w3,w4,w2,w13,w292,w15,w162],[w3,w4,w2,w13,w15,w162,w340],[w393,w3,w4,w2,w13,w15,w162],[w212,w3,w4,w2,w13,w15,w162],[w3,w4,w2,w15,w117,w162],[w3,w4,w2,w15,w162,w468],[w3,w4,w2,w307,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 461 [6031792843137884383,8029753350044739254,441123421102156558,15279412488673373030,4845979053941853792,15447582525906538707,17711338930363633248,2368730478662365709,7833638180406294203,16284540858212741390,841060199814663883,9741883901580361908,14645847036011409528,13164268898621415636,16432802824345292278,4847013599583973584,2525952802465775828,3126260357760430303,1103646688384561382,940521732933750079,13120851942479129446,8378507786132537520,16514945466159334980,12514692383744830800,7383202155906019558,4754941073800762893,18226831576856734494,14941654923099462507,12760882355497662143,3101593843965014290,16464102788786245395,14115419759476359344,1005075402444185159,17488179997078662140,2442096374300507909,7524225691423924075,6587555752589713259,4544664580293594616,1497459065511547421,16432331362039789067,2744372792419172528,10452364761558581123,10788257849729475609,8120380334760621854,15050771221940580684,8120803815190524185,1006333808882246628,15050781949909067693,123]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w42,w3,w4,w2,w15,w74,w162],[w42,w227,w3,w4,w2,w15,w162],[w42,w3,w4,w2,w15,w162,w192],[w42,w253,w3,w4,w2,w15,w162],[w42,w3,w4,w2,w292,w15,w162],[w42,w3,w4,w2,w15,w162,w340],[w393,w42,w3,w4,w2,w15,w162],[w212,w42,w3,w4,w2,w15,w162],[w3,w4,w149,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 497 [12768033903966532945,1953177605737749714,1347105157458631531,813533808074702635,7115440438025863344,12898556840297087665,12804219522337870610,12732005132241383654,15050855204007185986,16225079735144768191,1952610059413046768,7021535276890652897,7723125759842917142,1170655396304218907,5350470812190512670,7706432052974891019,1156881608636915937,1974466084732604799,16096059338422356758,1156881605670429920,6137005560212886623,5185379588903757371,7113209879508247652,13138141349057815471,13143015976035380070,820043637578208866,3107029318356743268,7209688356943702886,8344022279302925158,5206864361499084680,4674628721081114571,7209689851568517350,1633904406833454955,3415978389442336351,13027577518142180528,3102525727854082752,3653393407968297771,1531469525758460971,804752638010796843,7366575262075151883,6882264608949865771,4674503029216979841,1148684754353859429,1007353056199388005,4674567871251572511,819906236125359896,9515531358197036555,7438503754027412838,7698485808570883958,3595031757988981462,1242731689340429598,2176052306954699327]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w3,w4,w2,w15,w162,w315],[w532,w3,w4,w2,w15,w162],[w3,w152,w4,w2,w74,w162],[w3,w152,w4,w2,w15,w162,w192],[w253,w3,w152,w4,w2,w15,w162],[w3,w152,w4,w2,w15,w162,w485],[w314,w3,w152,w4,w2,w15,w162],[w32,w3,w4,w2,w15,w74,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 381 [6367968883422148069,16357356813377660251,1246513144186110227,795271297237219759,12746856229460029512,8149110449088322389,3883666593561397003,1662142929253426462,3737521373744194417,77092910490672689,13105674970410660065,12101764911631838114,4539943782717280693,12619492432451207441,3617199887670448666,17437671613982159122,3594140718080201402,17306789904534178699,1184898539560374563,39143854686206129,792724053806091769,3965544819189616192,148062848280707120,2531902745378557968,17337156745710353152,14051811384686281732,16155834601594657278,9290938173152821424,11092382103775516151,3747521904711303680,6185115517192306958,221045191419966803,3692725058417992435,896287280116799]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w32,w3,w4,w2,w74,w162],[w3,w321,w4,w2,w15,w74,w162],[w3,w4,w2,w15,w74,w162,w192],[w3,w2,w15,w74,w162,w192],[w255,w3,w4,w2,w15,w74,w162],[w255,w3,w2,w15,w74,w162],[w253,w3,w4,w2,w15,w74,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 428 [12746064428266508625,5887617607344143893,1216849400321651995,11725732262554194929,1951712432738750801,3463297933700610331,16258540141200617771,16153023407576519345,11361066126129721618,6508284063828781469,1509024322292305754,12564797996653258047,724429319404015374,17724699132706361851,11780712433236172666,16848273494665906339,3015681848419130657,12326879538174814674,17892792516992887258,9583398184403923464,1509145312684023586,4225265900320014317,17485034367086488306,2856313734622247435,17302286288864803615,17487812889745035547,10500453769000624427,16569324813066240257,1695729585589270769,2157254041922550559,12907636610754871730,711110442912532722,3106272019634396955,122190590971158299,3593593746117686671,2170982998653020930,16092952750185391915,5989224253966951520,12047655699253543082,3722127289881948986,11138634292045864721,4103237819725904049,8620200507675834767,33167753130]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := [[w3,w4,w2,w15,w74,w26,w162],[w3,w4,w15,w74,w26,w162],[w195,w3,w4,w15,w74,w162],[w3,w4,w2,w15,w74,w111,w162],[w34,w3,w4,w2,w15,w74,w162],[w3,w4,w2,w15,w74,w162,w485],[w314,w3,w4,w2,w15,w74,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelN true s17_T 7 s17_d_7_5 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 405 [4017984591861461989,13410140790287380494,8948708916905079807,13240781895684501683,4591366733288450880,4945146672408096816,7894749630876550209,2176335912424685199,3111479570780251445,17487933693132521359,17526197105801002820,3102472646491386658,4551744476711025419,4746590540478256120,16571912919873169915,793614538234118145,8937323625070658684,3328193358632727525,3722497285583517680,17488936778506903088,6980474285372981099,12275212111347164848,2530453941555691728,14567819060489256187,5899614421399769015,6137184458288258980,13839804671400383,10745011159437355787,7761142478240194347,13768030787792449706,562870556733735138,3967097666674291376,13057921008605722894,11646640826883996767,18104668463448161531,17580698350950317060,12991308411995415837,8133313988586284098,7052390428095216404,12988294884275240880,17491898097351719746,16109627040533067293,1147308224966005872,4663424330756128456,8939557577360979195,129063226963712]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_6 : List (List Nat) := [[w3,w4,w2,w15,w74,w162,w340],[w212,w3,w4,w2,w15,w74,w162],[w3,w4,w2,w15,w330,w74,w162],[w3,w4,w2,w15,w330,w162],[w3,w4,w2,w15,w74,w162,w319],[w3,w4,w2,w15,w162,w319],[w337,w3,w4,w2,w15,w74,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_6 : LevelN true s17_T 7 s17_d_7_6 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 418 [3339245260837352677,9664145503976374067,5330680722064237023,916143201124823407,3904355015220769019,8428534590426232367,1734106499467375287,3051745242669856634,3904356717920984561,11813701011494281495,16376197528574711091,3764792507211395616,2157834619891955247,16092123618794977063,16110138202826912881,3103872058147968625,2440945475431119647,17738288806641771189,2251284225060943424,8803406936811703972,17840829009888779927,16335090341947873053,16102399953094275441,13190594980121311249,14336983907668030576,6980366657251645239,9659641528978562984,3360430402839191034,12321099784064203426,12429831960963712623,8037513525182050143,18234135962562530983,9803246501155900428,902330190062882316,3094530385041447692,14924272244941792506,18241038630329814817,16072085383711342472,17882945100422729585,2238924486667104065,1737826174158189115,3110634029318155051,4751595760317020839,2359650969965439787,16337387387769381562,252728700376119459]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_7 : List (List Nat) := [[w337,w3,w4,w2,w15,w162],[w193,w3,w4,w2,w15,w74,w162],[w193,w3,w4,w2,w15,w162],[w32,w191,w4,w2,w15,w162],[w191,w4,w2,w15,w162],[w486,w3,w4,w2,w15,w162],[w32,w3,w4,w2,w15,w162,w320],[w3,w4,w2,w15,w162,w320]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_7 : LevelN true s17_T 7 s17_d_7_7 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 460 [17590879299291791864,17345634527026550849,11598040374452373533,9961719936394363359,2238555855877276449,2382195231501185716,12758566086179352847,12838402622392857074,15632760613586698114,17909143527290369135,2818675604772247069,13404295420428809562,2157346987793071359,18047909367865191027,2158045057031698189,7275185299490201411,9358315075971752751,10590066595279343219,8120191838943932599,2189285562100703479,7106511155538098827,1013562095403656974,17357224936205192720,1950311080151540044,16221432945522843137,1910052982453507409,16091889577870951694,12687121038494882945,6882027014013328881,79685034808742367,2962789461150004481,549238072579530225,9880317508200075743,13092493518555389429,12817729552856996629,8150511544624747536,8638219034864517601,1251561856027328737,63416470702083867,10156053613790294273,2387155543553415959,10511141031609708769,2662482928567537166,17415439213916162547,9348152432864731316,13040272895609884443,1234490909329021723,17515844964236259608,5340692609688349213,11664042109708148208,2628446252110973702,9451263272843615736,60596303884]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_8 : List (List Nat) := [[w459,w3,w4,w2,w15,w162],[w32,w3,w4,w2,w15,w213,w162],[w3,w4,w2,w15,w213,w162],[w32,w227,w3,w4,w2,w162],[w32,w3,w4,w2,w15,w162,w192],[w32,w3,w2,w15,w162,w192],[w255,w32,w3,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_8 : LevelN true s17_T 7 s17_d_7_8 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 362 [16076462377733042657,1243349812122622625,16263889249371228939,12461471032485289473,17415729344890283232,17426099319792048157,1954026565899341708,2157568028832806171,16269849525073735114,16134741535409970672,3671290344499974049,1842219822896755167,13229142548022888848,1779438558868741749,1689157119860231283,825953388691064689,137156428119361351,12816996545770517367,3339840447922114164,16536709162451668529,1950424299582021145,1736718267446366687,1274995586066669335,5887747456479911707,1530965423918421275,11177366717146803730,1949522760720921312,5692833225541530093,8980704402262021105,914758194087768543,2012295313680821531,12817203986396271026,18094883779010961854,17302866884911219167,3666559145913363485,1967531060403184418,18005933443327800545,17295478098077475249,129467698205]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_9 : List (List Nat) := [[w32,w253,w3,w4,w2,w15,w162],[w32,w3,w4,w2,w15,w26,w162],[w32,w3,w4,w15,w26,w162],[w32,w195,w3,w4,w15,w162],[w32,w3,w4,w2,w15,w162,w485],[w32,w314,w3,w4,w2,w15,w162],[w32,w3,w4,w2,w15,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_9 : LevelN true s17_T 7 s17_d_7_9 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 435 [12761390562928238065,17411198737681292785,2003850411549731357,16175836880051237101,1949516798205484849,10096491041375432929,793535760468815440,1369288557822492683,49733402345081611,16153940440620704223,2158842771615723569,1022370111277883292,16117290096022783424,17790727934742744001,793516381646222684,9435054259364430940,16117521367573631455,3827553792943848865,2157239830211081701,59074544059571436,5484803856040309215,2098100058250068447,12708099447419228639,2158639177196113408,405850692713046889,5899768511216899598,63895795179578174,13330688092283870704,796581670622720006,1659716856766006283,9286147967190056976,153931996267548145,14077132865504280833,17708228570411818805,43065963511373085,4614782832084156639,7646540399765401614,17319738611672112240,15122859245713779997,14042267678482118087,5766226028849274366,7149906271943122734,16107633635967290315,1491218631044860065,801061845304758039,2158723222558265823,3689559900164317085,2157546317165752610,13849673992162631629,2158346951477910533,13309]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_10 : List (List Nat) := [[w32,w212,w3,w4,w2,w15,w162],[w184,w4,w2,w15,w162],[w3,w4,w358,w15,w162],[w3,w4,w2,w15,w162,w308],[w3,w4,w490,w2,w15,w162],[w227,w3,w321,w4,w2,w15,w162],[w227,w3,w4,w2,w15,w162,w192],[w255,w227,w3,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_10 : LevelN true s17_T 7 s17_d_7_10 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 381 [8299872548972786033,7149410933991747159,2351406166618582445,2186342252390490591,2535278229177098017,1026769995868520465,4233910462686950229,5998743984626848223,6900072764935365470,16275778284520978931,11474668144816954867,16392572660223974907,2180275612472843857,2160005846579147235,16432298808502771630,6175812906947780146,18433479303341497102,16005222214894085026,14852308491727412728,4481592841458945153,9275778193216277039,5647200859434453892,2184777013677581659,2175773494167664407,5136086125461495671,1953223247460708535,17378034293283139817,16180903428539624235,5859590745754661137,3463283598132375835,1300997894054162731,2161370019385705137,12241311396555237950,12168196196993727498,4048956669344816631,6509374779260743594,11538801280485007706,8006830743510810864,16220652074568720609,3540899136623730433,2157702035432741793,784153010008691278,153932871156306206]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_11 : List (List Nat) := [[w227,w253,w3,w4,w2,w15,w162],[w227,w3,w4,w2,w15,w162,w485],[w314,w227,w3,w4,w2,w15,w162],[w230,w321,w4,w2,w15,w162],[w230,w4,w2,w15,w162],[w255,w3,w321,w2,w15,w162],[w3,w321,w4,w2,w15,w205,w162],[w3,w4,w2,w15,w205,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_11 : LevelN true s17_T 7 s17_d_7_11 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 430 [11144010193314685811,12367071897965681166,2160163310759829983,4275507566636818414,15035987664808419498,1239521922836380220,13308728542194910714,2158773292354998824,795765923335090798,2613007127588407040,2314992031864535910,2533291421048414625,17428909121544126499,13065983997287862090,15780105823562259,16098132255845248236,15052297626076497889,9133847461243171004,14808115679341631503,10511434608804962336,1013325379081987870,8150655365950468575,16203702900963244001,17230201532542180976,11058870557452738032,17428682076333281303,17438745928575147796,8431546919132606509,1688900394897340166,16797867927085865806,8278038524937182833,8005453894745181952,16073662156387512732,3652748318331639810,11542148258041487729,17942652701052572640,11272276335433789638,1700519775076904795,3652721324506288144,13848000418985224977,3313808057741356529,3310147023180849120,1359817716023634705,8133905990810644547,3653390106018673399,119]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_12 : List (List Nat) := [[w361,w3,w321,w4,w2,w15,w162],[w253,w3,w321,w4,w2,w15],[w3,w321,w4,w2,w15,w162,w192],[w3,w321,w4,w2,w15,w192],[w3,w321,w2,w15,w162,w192],[w3,w321,w4,w2,w15,w26,w162],[w3,w321,w4,w15,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_12 : LevelN true s17_T 7 s17_d_7_12 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 376 [193687891448345065,1518248610104611551,1157440591066165653,12687045738859932467,6563736864779480562,1290595787415122289,10452298463293997566,8185592558910543041,16825780222029698969,1304639674124340754,72516287839002391,3312141828830082289,13920053731610620081,2094982156130629419,13338414914542115198,18077760691944631793,17295931501709357357,2462900147967758893,8752498007208959601,1663818280603613454,17591868622471441911,16674021417232126509,63376409081808385,11170369832444032261,16183983850992371983,795734433226338480,3675183784057298691,3313258461810393345,5622181253838037106,533236777062936619,17946733846906648847,11212561207760248605,3139284503693947568,10446581589931047183,206931596815486726,13271826707950611962,1117506167217663474,17771817627612561483,1081620559338365229,2512921928141037323,7002524424417193457,12751487955124576480,7152351]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_13 : List (List Nat) := [[w195,w3,w321,w4,w15,w162],[w137,w3,w321,w4,w2,w15,w162],[w3,w321,w4,w2,w15,w162,w340],[w393,w3,w321,w4,w2,w15,w162],[w166,w4,w2,w15,w162,w192],[w166,w4,w2,w15,w162],[w255,w3,w4,w2,w15,w162,w192],[w255,w3,w4,w2,w15,w192],[w253,w3,w4,w2,w15,w162,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_13 : LevelN true s17_T 7 s17_d_7_13 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 441 [10446064198793343712,3310261234704602336,13447653872183038016,16145736648752111202,12818966401515913264,2512730089560078738,1081621474316402766,16069886928591679497,12988574885003089154,6931884393958125616,17840294622840021088,229119681310842925,8320170747552625385,1359844292716322574,16083249211053772412,12819262656051440674,12876146674328346258,8072250651278749714,6269819343502537399,8266202577535199111,14601531421369969422,3226603593057303748,9813610301985665759,18026320491720678988,18076074474765000989,17884407639503237421,14064172858825417517,16370018615495963359,4818720536856289228,16126406489925274816,3310753215757021762,17466135799437064260,18028718017117451309,16126348565016678192,18177337116309977666,1149594374953227309,12969457357223309555,17442968744375804127,16135023039663288605,9524536034875799025,5971514918175519455,18213773911616519362,8443675712192009517,1896824224890770143,1968881182889286425,3312448219985869825,17811193483932842372,9809552638917177766,2162257078348021266,4472604094789266971,15361197831636262495,16097968955578655968,2879258079881821778,7127442487528820961,12031110706524824094,16116847462548792031,921954]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_14 : List (List Nat) := [[w253,w3,w2,w15,w162,w192],[w3,w4,w2,w15,w26,w162,w192],[w3,w4,w15,w26,w162,w192],[w195,w3,w4,w15,w162,w192],[w137,w3,w4,w2,w15,w162,w192],[w3,w4,w2,w15,w162,w192,w485],[w314,w3,w4,w2,w15,w162,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_14 : LevelN true s17_T 7 s17_d_7_14 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 459 [10787464604027845095,7358489483971520350,2442954728708927183,18220398595636949640,3665649694833434639,14195615409932414461,2283852673575665087,18229447594571336218,4665659659949949154,16082359609069800258,3311661811934114914,9827663067916459878,11974505949188454619,14280343614156137183,16933814631032442292,12686393928080621810,17298303225031474621,17461059584737337088,17866992642034100992,15433257631924990431,16118715111939496923,16128848159549813026,14938985746418954338,2591309158072512462,1670255412984882031,17450497715496710879,8587791037707802413,18306891535568728642,14970494009556915501,12753104186709639423,12829507254890778560,1007558230746214078,17461077176940158905,9152925287311980813,27023917548833019,17452102706194949094,18023946226627548973,18280875245397780269,3312437264990535680,13741282005396784327,6927189690404757283,2540228149713571424,11591984958783234851,9900803796300390273,9683036549903735657,4662927041738444385,470734497977238539,793831196796696094,3312229402147264267,17312645727149041655,2160073527291110701,13188640716989953836,14753770666965289024,117976574]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_15 : List (List Nat) := [[w3,w4,w2,w15,w162,w192,w497],[w324,w3,w4,w2,w15,w162,w192],[w3,w4,w2,w292,w15,w162,w192],[w3,w4,w2,w15,w162,w192,w340],[w393,w3,w4,w2,w15,w162,w192],[w212,w3,w4,w2,w15,w162,w192],[w3,w4,w2,w240,w15,w162,w192],[w3,w4,w2,w15,w162,w192,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_15 : LevelN true s17_T 7 s17_d_7_15 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 471 [7748075109713281759,9887703525741164216,2467515611830963337,9811332891601043592,16112149983494572066,13007204038863363952,18406456915408291629,17802156151846937645,16075874463982346091,616937833630139329,9430353099325179012,8750503434168839670,5971537232780032332,16100743565366876503,16102090994683640450,9740836716797168514,3616644679138746599,5971637457402954354,9430401971213850712,9782150383647889565,16107714402726711527,3292272938725814146,8111791629229635463,3711389458754645639,1765854018201893272,9815927430567858911,9443072263672266688,9625650322751158403,16078429530149234053,9471782435311488912,10923349269095654275,16683311483863934743,11902436123073503008,16582507984582972821,11437210602548176754,3032370766091776571,13412440052941854031,7578980770388839970,17739100890514783264,9824653105261764386,10583321173144269191,3312562512551098423,17912519895712303188,1047696371530434861,17910765344576735882,8731908127659681837,4075053075569375272]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_16 : List (List Nat) := [[w498,w3,w4,w2,w15,w162,w192],[w168,w3,w4,w2,w15,w162,w192],[w168,w3,w4,w2,w15,w162],[w255,w3,w4,w249,w15,w162],[w3,w4,w249,w15,w162],[w255,w3,w4,w403,w15,w162],[w255,w3,w4,w2,w15,w252,w162],[w3,w4,w2,w15,w252,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_16 : LevelN true s17_T 7 s17_d_7_16 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 450 [12148792041850325384,9847452627959386847,903215945592508352,11719920413259462715,16107187898862313704,9851956203699582850,2312443028836620733,17491191671272538331,16929782870843749421,2405730402764513186,8138604253865730783,2508366628069236514,15398578695962177016,16110205142069749179,3311307596630228114,17452024893193004249,3160350867873469108,17775658212817445565,2157938901380493936,17444180724827742063,16070864335833880109,8277380213481992818,3310744422532149502,16243091952741773833,10583193114182029744,13055356012727307806,2158316440738726369,11736099197671629234,16434117387256745473,17779455824445640177,2181639224551003405,13055356423082417137,16445507506235125233,7651041421852028402,3319628881770453871,3310393709709812032,2169360638944219546,16267597737311187382,7531793234412896358,2203068366902202801,2391994409997754113,2243603098678922779,117901872557346331,1274995300750594334,1220961754287436208,11814544610957572671,1275112035514956351,1381216544464375824,11736111948105913121,793453967405886972,17343433301998674655,3111406938920524589,5417252262784409825,55258815144738]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_17 : List (List Nat) := [[w255,w3,w4,w2,w404,w15,w162],[w255,w253,w3,w4,w2,w15,w162],[w255,w253,w3,w4,w2,w15],[w255,w253,w3,w2,w15,w162],[w255,w3,w4,w2,w15,w26,w162],[w255,w3,w4,w15,w26,w162],[w255,w195,w3,w4,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_17 : LevelN true s17_T 7 s17_d_7_17 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 404 [1295116877165606225,1311420774943960560,6570173573809418782,1310014362124136889,152566802694537790,1878809673280816913,6922360479035562265,8753158298715958769,16100376878532986737,1700515236489099442,12031117992529956880,12334787014964130527,1162737648837662507,3310270687949068270,16225200289738655691,17295477959978327553,16104787465241422637,74922853041509666,14042134004043485718,16653907458881818224,5791196326006748673,4630827075725484277,85790691619965700,198966786715108353,17946528890289238235,2162010419502123488,9727842273953197574,16211187369391485048,982593010289073392,3311222984966089423,6642234143247713306,15361200519191642847,17995837793743077391,11232252065355796240,16070689735327231503,14918388028762236097,12889191280383549229,14041975289712225790,12406837393523724841,16070256403040743904,1012926044918646688,17464411864691621891,544654501481615120,102917742]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_18 : List (List Nat) := [[w255,w137,w3,w4,w2,w15,w162],[w255,w3,w4,w2,w15,w162,w485],[w255,w314,w3,w4,w2,w15,w162],[w255,w3,w4,w2,w292,w15,w162],[w255,w3,w4,w2,w15,w162,w340],[w255,w393,w3,w4,w2,w15,w162],[w255,w212,w3,w4,w2,w15,w162],[w253,w3,w4,w187,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_18 : LevelN true s17_T 7 s17_d_7_18 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 470 [4900199777292125249,792884226021373264,2382678608879559435,1013030713232731632,2333392514547419248,4614913677994266848,798828191529611278,9899106252063260683,6922050318246092809,1010645116165488678,64177082699681735,8579005631874206475,9062051074255362425,276813530742654834,3311876871026208887,3612829380035864138,1723803298700957554,2819941051063465771,7093292615016603879,11100798415086450567,12423326506687366775,3569159364892553859,11100796078785611907,9737375621853294072,3255523644184113887,9737856068053970424,1735046426277740775,18379056450976973624,3310853059827493421,9300207631286372427,17570795151005245227,9737495389019856173,14424456929091921707,3595762520825501017,1040913677302571810,2842459828674131569,16102498316946188150,7867208999205568082,16689936592993644775,16692242235309104737,16612985136766201330,24176]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_19 : List (List Nat) := [[w3,w4,w187,w15,w162],[w253,w3,w410,w4,w15,w162],[w253,w3,w4,w2,w15,w224,w162],[w3,w4,w2,w15,w224,w162],[w253,w3,w411,w4,w2,w15,w162],[w253,w3,w4,w2,w15,w26,w162],[w253,w3,w4,w15,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_19 : LevelN true s17_T 7 s17_d_7_19 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 427 [17430226061250674911,5159288593645675533,17852795945951903518,8625202411779624733,15194989993986486756,8615640701003967994,16703057105694521158,11024980116972056048,17090586838401752720,16646121849781909088,8242396512172611475,8994497041280458599,3310402424379247422,11646777228332818429,11484294839926972279,1086747459038555645,1120153926026792854,17730496882170793878,17730490953000500781,17760393024236796256,2157346865994063811,10060793046522519411,16082549840883363315,2751135678794421986,16347898474386731743,13153781056912895479,820990136676134384,7382769978060890847,2157760283041199079,17921957443428463501,17759801291920844640,1434729052231949613,6946501356442812842,7545547493636731255,795850388987532919,16347838707908502598,18065702221432386407,16510032109113507373,727919216344804240,2191765015936501254,7426204848018126336,3311587655461229855,3312766094271237894,12822556707706762894,17506300194433347066,17752958786187771693,15357095861008949549,17921264778048829621,10044951135567719249,13182844849711085967,16096197079917787834,16946475519521386594,7546048215760618207,3313227518355385846,1727]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_20 : List (List Nat) := [[w195,w253,w3,w4,w15,w162],[w137,w253,w3,w4,w2,w15,w162],[w253,w3,w4,w2,w15,w162,w340],[w393,w253,w3,w4,w2,w15,w162],[w3,w112,w4,w2,w15,w162],[w121,w3,w4,w2,w15,w162],[w3,w4,w2,w15,w26,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_20 : LevelN true s17_T 7 s17_d_7_20 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 428 [13117592576910581936,17358562226164074080,11592095450850680913,1038610638159464043,6740494052860173827,39136631091268445,3312022898530975846,11627618774662014175,6230280385586440986,795836293152138165,434040842311919795,3311966000187400363,8320631068260988845,17976473252455964430,16102390188761677613,6947069467522333362,16102823541896607584,16098310496454611506,10761202563979567363,5833982021708707719,7451406979306846387,6562221136692082871,1975703008362512865,12776220325682289515,16072805082542576400,7201503530481226243,16081017461844886753,7737740788623389443,12818478149119208283,12685458424608935488,11962650570956186368,750701941545001695,17779473416619880932,280574780390730593,5335088374207247354,16078116634711346462,5989322427612592131,14043824793258811198,3476201767422442682,16072378434765966283,2498387538832735235,801838800579595211,17855474415423409332,828103640156262461,3779658497244007340,3]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_21 : List (List Nat) := [[w212,w3,w4,w2,w15,w26,w162],[w3,w4,w2,w15,w159,w162],[w157,w3,w4,w2,w15,w162],[w3,w112,w4,w15,w26,w162],[w121,w3,w4,w15,w26,w162],[w3,w4,w15,w26,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_21 : LevelN true s17_T 7 s17_d_7_21 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 410 [795835789083607525,825109468827378758,5994485400909137419,2158186134569374494,10393739332807810988,3906364590941156915,16820966458519877475,13229142548022894145,16784950320810237557,1242420750413709791,2179996783129782039,5138122338222519366,4465161487765959540,6587571051583039440,1431890423668759403,1432081107266911730,2558243665688441876,17779101982886245899,7402808840294788032,16451918183738555407,3312506154746429217,4976229377569155222,7557108311764783348,11193327991419573215,17487648237027360991,580396320484427789,9286258638999118955,12731688426694133424,17880098680250168370,17564846718189527357,1121162150226657597,365881453247906271,3116568951078609631,17430251337454064607,7734569655959077181,16082933773273883125,16087738512229580051,16077619764014302483,3310466641816321811,13123263080817745799,16099068985234645494,7737731598155644256,16076144911119201823,1431935838939119553,16133633271746473541,17442244357379717314,4464283556638573117,9102709307754013794,17525165872530269151,16126206784119563046,17938645606149780515,14925895816817119805,4234294199432920570,16128021330479275838,12696737115673591331,5526112739506994684,227]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_22 : List (List Nat) := [[w212,w3,w4,w15,w26,w162],[w3,w4,w15,w159,w26,w162],[w157,w3,w4,w15,w26,w162],[w195,w3,w4,w15,w162,w340],[w195,w212,w3,w4,w15,w162],[w3,w4,w387,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_22 : LevelN true s17_T 7 s17_d_7_22 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 347 [11484799033293104613,13131691530025951010,16365607031985693728,17518191050280031057,2478426613535846717,6981655010830672694,14192622801225266143,17779172298804973419,5716963826205478852,17779172710813189372,15122907160610885572,17740769107352355314,17767613091138204477,3311942594185142061,11470094976629382967,820501690539302710,2301970521272575076,6794581496833498976,7734576183274845151,4464125919427018997,4465445333399494595,2355957800811880419,17779102051737001795,13906006704886279104,1091766735531533419,16087488017780909756,8277384267925703699,5833497621556289317,4986574549605544484,14315924952456049631,822688043845790778,5900593312082998850,3883532509933461310,5976842146007885342,7197671662333189890,5047143615932806707,7342343364083081701,2176980308266835808,3595594552148111845,6561275951140713998,280188831122993636,813687180376878586,8264302004439921380,5162888648618094074,8106427166]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_23 : List (List Nat) := [[w3,w388,w4,w2,w15,w162],[w3,w4,w2,w15,w162,w515],[w3,w4,w2,w533,w15,w162],[w3,w534,w4,w2,w15,w162],[w535,w3,w4,w2,w15,w162],[w3,w4,w2,w15,w162,w485,w340],[w393,w3,w4,w2,w15,w162,w485]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_23 : LevelN true s17_T 7 s17_d_7_23 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 379 [2180838823822733541,805652516126478819,8376115731324874931,8277353598986514657,16509689239657778715,12746694712281472577,9529043452204097093,16110569874663858049,12746325344846236227,4841564088617022528,1032926187653031182,16100775367401399131,811183524868619075,3509234585365950692,1562996727922035502,13164498779096068379,805652516126484145,12745522166653382961,1015067021176539920,7329145835816747492,821031768491733215,13147749930116183606,16077358804421839616,4748600689770803888,16457848900353539654,16093704416712344673,7401833793094386608,7130392213190117067,9514769788364027510,7453710512400336740,819853611397855246,6043549984620119092,8577962426035646592,820854993584173928,7091065982778103307,16589068839017150070,2]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_24 : List (List Nat) := [[w350,w3,w4,w2,w15,w162],[w3,w4,w434,w2,w15,w162],[w3,w435,w4,w2,w15,w162],[w3,w4,w2,w15,w351,w162],[w314,w3,w4,w2,w15,w162,w340],[w393,w314,w3,w4,w2,w15,w162],[w402,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_24 : LevelN true s17_T 7 s17_d_7_24 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 384 [1606393043834220774,795839782903430646,819855475465040868,7731288538556194614,2190632542471397860,5556877142834406500,7053869450413743714,1005904566038401086,16454910250427201883,11058970475561160177,12020634117686193735,16071990550642231927,4464003876050842195,4663213860465359429,4464566824778136606,1250612774959978341,11058900672553684505,17379684621352640071,16234369109979133245,16214680428803408048,6043676780718580853,10565690546668401336,11592145185519092196,16080680768504466930,14610491352024847008,4467227584602971646,13059871294973931925,8277472439320264177,12746502228858908159,5387400318047428160,4233578159882925854,6142337687585780716,1041310918526713335,16137872980767036383,16072431206077993059,13007534227190493539,17072053817315691360,12748606692642429639,17039099858677723376,7434165712508769655,8570621605690179267,16509692543662585703,3312149269674159969,3992005540631994264,30]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_25 : List (List Nat) := [[w3,w4,w2,w15,w325,w162],[w3,w2,w15,w325,w162],[w390,w3,w4,w2,w15,w162],[w390,w3,w2,w15,w162],[w3,w4,w15,w391,w162],[w3,w4,w2,w292,w162,w340],[w163,w4,w2,w15,w162,w340],[w163,w4,w2,w15,w162],[w3,w203,w4,w2,w15,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_25 : LevelN true s17_T 7 s17_d_7_25 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 380 [6561275925371959781,7374629817794585061,18171446932049197283,4805541231539250039,8154695832472614503,16096959487392554583,6789007613362135907,6174687426017973495,12772561533983216987,11409603663264570928,16357321240502751715,4483067461098212885,16357356551320858631,5900593296241254161,3595313099205501726,17806742420391584798,4903087870687819821,16518699741412975371,8350551539883326962,16390356031477374750,7196527299412762227,16115636421411618296,17495749940159052643,18234884466933753405,3196199319547217725,16097586856932867407,18387626147272677841,3980610493092033503,7439372037501959672,4463849137567186421,3183188683155227908,16106910705268506104,4463724009572620659,1034266469124141735,18335244623506338783,1746816679665268541,18234884142595634476,17666648258021971408,17308141899099371037,17654178648126642221,1458588795747151933,5792718929629409989,11886588191402056975,1956600670356219125,13598205777204591183,9502440419765711724,9664151263741333971,4465398461537964511,17952437972279329112,8664345588637115453,16107192179941957419,47465969351043]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_26 : List (List Nat) := [[w3,w203,w4,w2,w15,w162],[w3,w4,w2,w15,w162,w340,w319],[w459,w3,w4,w2,w15,w162,w340],[w204,w3,w4,w2,w15,w162,w340],[w204,w3,w4,w2,w15,w162],[w3,w4,w2,w15,w162,w340,w526],[w458,w3,w4,w2,w15,w162,w340],[w212,w3,w4,w2,w15,w162,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_26 : LevelN true s17_T 7 s17_d_7_26 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 439 [16149369164204978401,12772561534204633521,1373055887722091280,16255212834034620179,11690764094304431602,14520695002116568288,868210426862886784,5205586698132012536,2890498390143548920,3221910709301972946,17431192450779062504,16111337457462642804,15581888154759564419,16107189135819327112,5133532477440690337,9502456130287286299,10655244048862011278,9355473758621591584,14639300219264819048,4002888576208704479,17424889799069627191,16497496696194815805,17910202051617224319,17935653624781355069,10102768012946831421,16108066614922220511,17839848192048936803,11939554823710140733,17346190233365716315,17925633052761884989,17790026918453291325,11749642902270868064,15619005371231972851,18311540177762828753,15122887414166597603,3313016748460809724,17927208534258409464,4917359923817332797,1602710611494407307,13348097085078707595,16099109419601051128,12418773131410246803,16089459281375780811,9694036651796893331,9504431573379335852,17680200534726008606,4466640247837100605,13143530608577972266,10898139849856531952,7735563439764135787,16120702999451380939,5082502168863174803,1084926360896177736,16386179187068526287,17523043753368302929,17449623226095361890,3906540890308704573,7221734]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_27 : List (List Nat) := [[w212,w3,w4,w2,w162,w340],[w3,w4,w376,w2,w15,w162],[w3,w392,w4,w2,w15,w162],[w3,w4,w366,w15,w162],[w393,w212,w3,w4,w2,w162],[w212,w3,w4,w219,w2,w15,w162],[w3,w4,w219,w2,w15,w162],[w212,w3,w480,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_27 : LevelN true s17_T 7 s17_d_7_27 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 364 [10778685883028501847,6438586021401949589,16107273866923417193,13178955492046567059,3595313077175389781,16114640206954113806,11579522432569094546,910056283249984180,17816485584192151339,16367838027879220541,11808180205847776849,1022850508339370838,1014966927762919601,17371477906073459535,2175766652709316909,3595031739600093669,15194926537321406238,3332861684733722101,2186460482181755875,10873693265472665063,8247909995935688599,2843343208987882135,7077251998610777970,10590548339779924599,3433354363055678431,2995730917448702873,7002998595403620025,11664849761591467938,12267229931120306807,3979701169264135012,4467293613355771082,2483566360743769635,16654618816893516151,2771782336455837537,8589246512045374966,7866067415587]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_28 : List (List Nat) := [[w3,w480,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_28 : LevelN true s17_T 7 s17_d_7_28 := levelStep_fast (nl := 755) (nx := s17_x_6) (decHints s17_P 65 [16149369164204978401,801103731647812017,17379684579161490449,1373057756381110691,4463075331325157182,2008219340824627]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_7 : List (List Nat) := ((((s17_d_7_0 ++ (s17_d_7_1 ++ s17_d_7_2)) ++ ((s17_d_7_3 ++ s17_d_7_4) ++ (s17_d_7_5 ++ s17_d_7_6))) ++ ((s17_d_7_7 ++ (s17_d_7_8 ++ s17_d_7_9)) ++ ((s17_d_7_10 ++ s17_d_7_11) ++ (s17_d_7_12 ++ s17_d_7_13)))) ++ (((s17_d_7_14 ++ (s17_d_7_15 ++ s17_d_7_16)) ++ ((s17_d_7_17 ++ s17_d_7_18) ++ (s17_d_7_19 ++ s17_d_7_20))) ++ (((s17_d_7_21 ++ s17_d_7_22) ++ (s17_d_7_23 ++ s17_d_7_24)) ++ ((s17_d_7_25 ++ s17_d_7_26) ++ (s17_d_7_27 ++ s17_d_7_28)))))
set_option maxRecDepth 16384 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_0 (LevelN_append s17_l_7_1 s17_l_7_2)) (LevelN_append (LevelN_append s17_l_7_3 s17_l_7_4) (LevelN_append s17_l_7_5 s17_l_7_6))) (LevelN_append (LevelN_append s17_l_7_7 (LevelN_append s17_l_7_8 s17_l_7_9)) (LevelN_append (LevelN_append s17_l_7_10 s17_l_7_11) (LevelN_append s17_l_7_12 s17_l_7_13)))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_14 (LevelN_append s17_l_7_15 s17_l_7_16)) (LevelN_append (LevelN_append s17_l_7_17 s17_l_7_18) (LevelN_append s17_l_7_19 s17_l_7_20))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_21 s17_l_7_22) (LevelN_append s17_l_7_23 s17_l_7_24)) (LevelN_append (LevelN_append s17_l_7_25 s17_l_7_26) (LevelN_append s17_l_7_27 s17_l_7_28)))))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 210 = s17_d_7.length := by decide +kernel
def s17_d_8_0 : List (List Nat) := [[w3,w4,w2,w13,w15,w162],[w42,w3,w4,w2,w15,w162],[w3,w152,w4,w2,w15,w162],[w3,w4,w2,w15,w74,w162],[w32,w3,w4,w2,w15,w162],[w227,w3,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelN true s17_T 8 s17_d_8_0 := levelStep_fast (nl := 210) (nx := s17_x_7) (decHints s17_P 395 [1005447168573640176,6576399906936762433,1215808351564574948,12975116178200327860,17325893322019037366,12973476019037204673,3390721530371195056,17604130100637273677,6561255509729357601,811176485306975668,17505742650240069860,1975799365261127908,13200295827951005919,17777731790206864886,1216169871804166925,13699701916432276767,3094220008474755248,6561250705222926159,3683471582217745235,4898805837151812975,16360748362444245811,1360938053648066544,17310412267858105215,18099785687849100053,3401716744649688498,6582907726005121787,15129596092140706607,3329478602059543420,18145248833032540383,6916699940945075971,3318573172489123780,5624423932635428804,17531103153313054588,11389032677393298261,17762166102676928431,13068139722551259394,16365814953035559349,12620758170575309584,17375997040528569076,17417063467100692369,15488817233185277398,12620760918529529589,9158209995382808372,17356603238462502393,17578661802030067775,17668566049344316164,17596420517889523741,15416915585991394250,15124528140419133667,4134073821700276732,15268087793167102511,33214052512508]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := [[w3,w321,w4,w2,w15,w162],[w3,w4,w2,w15,w162,w192],[w255,w3,w4,w2,w15,w162],[w253,w3,w4,w2,w15,w162],[w3,w4,w2,w15,w26,w162],[w3,w4,w15,w26,w162],[w195,w3,w4,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelN true s17_T 8 s17_d_8_1 := levelStep_fast (nl := 210) (nx := s17_x_7) (decHints s17_P 462 [6594692578384612849,17302264627425775097,599224560305903025,8761639073188696287,12700502840664077553,17379129355025445648,17366163811174675429,6901761477434252557,17875313605616029471,466986638541451479,1102309850374635383,3527658878608143555,14055536735195172684,14920952269985755380,3527924632981140916,17546020733672488027,17906162566873197837,10349834205516234547,16933428122356754673,17347861719275253756,863613606015532116,16089991335573734287,10329285166807710753,10318364532438175542,1265487280789986808,2206512420454776479,3593591790106440527,12733701305329020741,4321519516377477904,1274994993291829747,13735728080086495664,1157444614645082609,5698249350362296383,8355936222191788531,17359403554532431600,17469210000860180555,18012528745834477443,10661721756662428303,3966276296237332212,3872817465146425823,18012703029549024503,8789330999826315625,6905134104132413337,12621606577763235315,8017241264585947390,8932738572477607781,1011991736221660175,2257730523756183732,2259415330593043505,810845905339096913,2158414442798117643,17875313952677880901,12732905448944005114,1011973875112479552,16466600548975741939,5845480036086652400,6071168068511666675,4228675486464561439,2161023812076061599,7418288453076160338,813673025795745011,17665103395892043646,17665103402141820685,17581786819135350541,16083814253022126365,5936984161]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_2 : List (List Nat) := [[w137,w3,w4,w2,w15,w162],[w3,w4,w2,w15,w162,w485],[w314,w3,w4,w2,w15,w162],[w3,w4,w2,w292,w15,w162],[w3,w4,w2,w15,w162,w340],[w393,w3,w4,w2,w15,w162],[w212,w3,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_2 : LevelN true s17_T 8 s17_d_8_2 := levelStep_fast (nl := 210) (nx := s17_x_7) (decHints s17_P 436 [13542575130462761188,1292731053300904164,2157475786081439243,16516140408023147862,6123507768322285745,3810243257169608335,7778857809797504798,17585983421239205387,4674532952254101099,811176478864857935,17740518612513190831,17502226330708918043,812583846670988829,5086285781792678923,1027067806151028291,11461180843700368475,17358011236355083844,11187186725798601947,11187186794525049055,12973475768433328351,8448689079865176288,4470738182840316607,6798028569054339252,12923628145054429411,3903198243670269493,13777199413500960526,13987607864222539582,3851104571626844319,16390401410722738955,2177052673333988850,6705680690745138447,18234895736813598035,15057141022975975376,16355602412546514191,16713970877292269391,16111379141841515663,17951080901957319281,16117370384997797766,8429269975267291233,14919207647807736748,1737812446399116098,7635343952993711775,2157474168662504419,4841566721744626488,3328354408348352991,17658366000998800655,16138633748323336065,17658401057256439329,2158318729317815837,17968049375864026984,17819885896300192525,6969223795072687874,1110684323218678900,6210709447424020029,6437672824394014550,5717305908977938934,5736446248170878768,16083328879852380006,1831645500535169]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := (s17_d_8_0 ++ (s17_d_8_1 ++ s17_d_8_2))
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := (LevelN_append s17_l_8_0 (LevelN_append s17_l_8_1 s17_l_8_2))
def s17_x_8 := toC16 s17_d_8
theorem s17_n_8 : 20 = s17_d_8.length := rfl
def s17_d_9 : List (List Nat) := [[w3,w4,w2,w15,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 20) (nx := s17_x_8) (decHints s17_P 28 [3390016411648384603,2449518134893196284,862143693350633007,1941259380436827951,269323170086479]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def stop_T : Nat := 1383519038813044732
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,22,23),(1,0,2),(2,0,4),(3,0,8),(4,2,18),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[5,2,3,1,4],false) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[5,2,3,1,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,6,7,8,9,15,21,22,30,34,35,48,49,57],[0,1,16,17,18,23,24,25,29,32,33,38,39,46,47,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,64,128,256,512,32768,2097152,4194304,1073741824,17179869184,34359738368,281474976710656,562949953421312,144115188075855872]
def stop_QM : List Nat := [1,2,65536,131072,262144,8388608,16777216,33554432,536870912,4294967296,8589934592,274877906944,549755813888,70368744177664,140737488355328,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w15,w162,w536]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [245728]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17063225034896506883
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 22) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130964__k13

theorem PEqualNP.Outside.V_meta_130964__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063225034896506883 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063225034896506883 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130964__k13.upper, PEqualNP.Outside.V_meta_130964__k13.lower⟩
