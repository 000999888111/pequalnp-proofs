import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128500__k12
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
def w1 : Nat := 12297829382473034410
def w2 : Nat := 18374966859414961920
def w3 : Nat := 14757395258967641292
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18374686483949813760
def w6 : Nat := 18158790778715962368
def w7 : Nat := 18229723555195321596
def w8 : Nat := 723401728380766730
def w9 : Nat := 12249977906276641280
def w10 : Nat := 1080880403494997760
def w11 : Nat := 868082074056920076
def w12 : Nat := 18226345803934399728
def w13 : Nat := 14699973487531969536
def w14 : Nat := 11574427654092267680
def w15 : Nat := 17510262536618963712
def w16 : Nat := 47851476196393130
def w17 : Nat := 18085043209519168250
def w18 : Nat := 3674993371882992384
def w19 : Nat := 6124988953138320640
def w20 : Nat := 17294086455919964160
def w21 : Nat := 864704322795998208
def w22 : Nat := 17577817561837401072
def w23 : Nat := 191968863329059498
def w24 : Nat := 12295014589755599520
def w25 : Nat := 12153149036796881064
def w26 : Nat := 768438411859724970
def w27 : Nat := 18082228416801733360
def w28 : Nat := 12249790989299875840
def w29 : Nat := 17654379923751630080
def w30 : Nat := 5787213827046133840
def w31 : Nat := 216176080698999552
def w32 : Nat := 18084767257870336000
def w33 : Nat := 720586935663331840
def w34 : Nat := 18082217421685453040
def w35 : Nat := 18442521884633399280
def w36 : Nat := 67555025218437360
def w37 : Nat := 18422818335611355050
def w38 : Nat := 1080863910820577280
def w39 : Nat := 18014673391583296000
def w40 : Nat := 12150897202622933152
def w41 : Nat := 12297641735351828480
def w42 : Nat := 12105860519143974912
def w43 : Nat := 18014398513676288000
def w44 : Nat := 2459565876494606882
def w45 : Nat := 12295003594639319200
def w46 : Nat := 13889313184910721216
def w47 : Nat := 17721934948970067440
def w48 : Nat := 1083695196212432650
def w49 : Nat := 11577242446809702570
def w50 : Nat := 18398611856975790080
def w51 : Nat := 18062524867779689130
def w52 : Nat := 48038393173158570
def w53 : Nat := 18158513701785698304
def w54 : Nat := 9838263505978427528
def w55 : Nat := 18350759642045021866
def w56 : Nat := 18442240478376099840
def w57 : Nat := 12610271374108307200
def w58 : Nat := 18442505391958978800
def w59 : Nat := 17699416607230588320
def w60 : Nat := 17050888365133589664
def w61 : Nat := 18037191733322775120
def w62 : Nat := 2497847057451721386
def w63 : Nat := 913681716079365294
def w64 : Nat := 11719107999768421026
def w65 : Nat := 17216961135462248174
def w66 : Nat := 912555798992391338
def w67 : Nat := 12439131976888265888
def w68 : Nat := 18182435037542415444
def w69 : Nat := 6845575888801652480
def w70 : Nat := 360293467831665920
def w71 : Nat := 12658122850304700330
def w72 : Nat := 922126094231669964
def w73 : Nat := 624321024727058602
def w74 : Nat := 1011636502646099466
def w75 : Nat := 280375465148160
def w76 : Nat := 6125175870115086080
def w77 : Nat := 5832250510525092080
def w78 : Nat := 18216212550151634124
def w79 : Nat := 6076574518398440532
def w80 : Nat := 6147507294877799760
def w81 : Nat := 1085086035472220160
def w82 : Nat := 3472328296227680304
def w83 : Nat := 3526372316402430192
def w84 : Nat := 765623619142290080
def w85 : Nat := 1148435428713435120
def w86 : Nat := 6052930259571987456
def w87 : Nat := 18226067696211984384
def w88 : Nat := 15924971278159633664
def w89 : Nat := 57421771435671756
def w90 : Nat := 146932179850101258
def w91 : Nat := 6124895494649937920
def w92 : Nat := 3674937296789962752
def w93 : Nat := 4919131752989213764
def w94 : Nat := 9847833801217706154
def w95 : Nat := 18378344610675883788
def w96 : Nat := 11718545041224934048
def w97 : Nat := 17555862178641408930
def w98 : Nat := 15875430926332779600
def w99 : Nat := 6269106340270987008
def w100 : Nat := 12442509728149187756
def w101 : Nat := 12252792698994076170
def w102 : Nat := 1012762419733073422
def w103 : Nat := 18206079296368868520
def w104 : Nat := 17938111029669066992
def w105 : Nat := 17364456273855836410
def w106 : Nat := 17339123139398922400
def w107 : Nat := 12294826985584066560
def w108 : Nat := 12943542831852598176
def w109 : Nat := 18377781652132396810
def w110 : Nat := 17725886662480691200
def w111 : Nat := 6148820867675914240
def w112 : Nat := 17294102948594384640
def w113 : Nat := 3038287259199220266
def w114 : Nat := 11529390970613309440
def w115 : Nat := 14747824963728362666
def w116 : Nat := 283731105917436912
def w117 : Nat := 17197820544983690922
def w118 : Nat := 12587190073825341102
def w119 : Nat := 11673508357745975808
def w120 : Nat := 18081952508102574080
def w121 : Nat := 71209853409623292
def w122 : Nat := 17577814263302516976
def w123 : Nat := 287948901242044416
def w124 : Nat := 11577253441925982890
def w125 : Nat := 18422537230001766400
def w126 : Nat := 18422724877122972330
def w127 : Nat := 17072280789786094828
def w128 : Nat := 8574984534393648896
def w129 : Nat := 12538212680541974016
def w130 : Nat := 5859272520612467024
def w131 : Nat := 17149969068787297792
def w132 : Nat := 6075448601311466576
def w133 : Nat := 14754017507706719424
def w134 : Nat := 866956156969946120
def w135 : Nat := 216739039242486530
def w136 : Nat := 360568345738673920
def w137 : Nat := 70644695842880250
def w138 : Nat := 6147501797319659600
def w139 : Nat := 18350479635947061248
def w140 : Nat := 18432332555757604044
def w141 : Nat := 18378908608601456640
def w142 : Nat := 13835269164735971328
def w143 : Nat := 4539697694678990592
def w144 : Nat := 8309268101867795280
def w145 : Nat := 13892690936171643084
def w146 : Nat := 17940362863843014904
def w147 : Nat := 10088217099286645760
def w148 : Nat := 70932776479359228
def w149 : Nat := 5832426432385577200
def w150 : Nat := 1083689698654292490
def w151 : Nat := 12153711995340368042
def w152 : Nat := 13902824189954408688
def w153 : Nat := 5497853135693827148
def w154 : Nat := 6244899122901046954
def w155 : Nat := 17798497310884296448
def w156 : Nat := 17365019232399323388
def w157 : Nat := 2814792717434890
def w158 : Nat := 2522054274821661440
def w159 : Nat := 932259348014435568
def w160 : Nat := 17508573660988502778
def w161 : Nat := 12176793295623334140
def w162 : Nat := 12321567108377804800
def w163 : Nat := 220394906815758336
def w164 : Nat := 17293822573129236480
def w165 : Nat := 67818908009165040
def w166 : Nat := 12898506148373639936
def w167 : Nat := 3377751260921868
def w168 : Nat := 12655308057587265440
def w169 : Nat := 13522827173100698538
def w170 : Nat := 1128731879691390890
def w171 : Nat := 14846905667382070794
def w172 : Nat := 12541590431802895884
def w173 : Nat := 18227471721021373684
def w174 : Nat := 48977393283367086
def w175 : Nat := 18134583561346022314
def w176 : Nat := 16186184042337591456
def w177 : Nat := 12322036599842974464
def w178 : Nat := 18432388630850633676
def w179 : Nat := 723390690314813440
def w180 : Nat := 720575940547051520
def w181 : Nat := 17654390918867910400
def w182 : Nat := 18182157599834898432
def w183 : Nat := 17364467268972116730
def w184 : Nat := 15914838024376868060
def w185 : Nat := 17506321826814554866
def w186 : Nat := 16927600444109941482
def w187 : Nat := 15046755950319947984
def w188 : Nat := 9982943851654580874
def w189 : Nat := 12441946769605700778
def w190 : Nat := 382811809571145040
def w191 : Nat := 17582321230185296896
def w192 : Nat := 18154287110368066544
def w193 : Nat := 17005851681654631424
def w194 : Nat := 868645032600407054
def w195 : Nat := 14766965554206919918
def w196 : Nat := 3688504376926679856
def w197 : Nat := 6701458501668986112
def w198 : Nat := 5836754178872987904
def w199 : Nat := 18373277983784500986
def w200 : Nat := 5495601301519879236
def w201 : Nat := 17651002172490708212
def w202 : Nat := 13474975696904305408
def w203 : Nat := 14719114078010526788
def w204 : Nat := 12259548201515919906
def w205 : Nat := 6053114977525496832
def w206 : Nat := 18062530365337829290
def w207 : Nat := 14700029562624999168
def w208 : Nat := 214487205068538618
def w209 : Nat := 192153581282568874
def w210 : Nat := 18205801497884098560
def w211 : Nat := 12105675801190465536
def w212 : Nat := 6124047754004856060
def w213 : Nat := 18205986937392113832
def w214 : Nat := 18182250319588906068
def w215 : Nat := 12176885654600088828
def w216 : Nat := 18375530908880142336
def w217 : Nat := 6124999948254600960
def w218 : Nat := 17509995355293351936
def w219 : Nat := 17361376567555522560
def w220 : Nat := 17438203843052630528
def w221 : Nat := 17654110543402762240
def w222 : Nat := 18086174632754216960
def w223 : Nat := 16204198715729174752
def w224 : Nat := 12731870419501494448
def w225 : Nat := 12144141700101089416
def w226 : Nat := 8102099357864587376
def w227 : Nat := 3074316605982386858
def w228 : Nat := 3029279922503428618
def w229 : Nat := 3458817291183992832
def w230 : Nat := 9799982325021313024
def w231 : Nat := 4957412933946328268
def w232 : Nat := 14916149568230969088
def w233 : Nat := 12253355657537563148
def w234 : Nat := 14558670893116738058
def w235 : Nat := 11790603734791267232
def w236 : Nat := 45036683478958240
def w237 : Nat := 17657194716469064970
def w238 : Nat := 264027556895392682
def w239 : Nat := 18420566501437407138
def w240 : Nat := 6552837446188423920
def w241 : Nat := 15010726603536781392
def w242 : Nat := 18302908165848628736
def w243 : Nat := 12613086166825742090
def w244 : Nat := 11532205763330744330
def w245 : Nat := 918748342970748096
def w246 : Nat := 229687085742687024
def w247 : Nat := 788141960881769200
def w248 : Nat := 504410854964332288
def w249 : Nat := 10342674360942759816
def w250 : Nat := 4968672104816067828
def w251 : Nat := 5476460711041321984
def w252 : Nat := 12252229740450589192
def w253 : Nat := 14757958217511128270
def w254 : Nat := 865830239882972164
def w255 : Nat := 17063273453090303180
def w256 : Nat := 9946914504871414282
def w257 : Nat := 11596945995831746800
def w258 : Nat := 15348501729628968192
def w259 : Nat := 795460421947099914
def w260 : Nat := 18082791375345220338
def w261 : Nat := 18157101903085501434
def w262 : Nat := 579284341248100362
def w263 : Nat := 10126498280243760264
def w264 : Nat := 17072843748329581806
def w265 : Nat := 1008821709928664576
def w266 : Nat := 3673304496252531450
def w267 : Nat := 6704836252929907980
def w268 : Nat := 153687682371944994
def w269 : Nat := 2459002917951119904
def w270 : Nat := 17940089119807373312
def w271 : Nat := 14772087156679704320
def w272 : Nat := 720856316012199680
def w273 : Nat := 12659337080509235200
def w274 : Nat := 6196671613727866880
def w275 : Nat := 12173415544362412272
def w276 : Nat := 6269010682759348224
def w277 : Nat := 12321848583354580992
def w278 : Nat := 189154070611624608
def w279 : Nat := 12250356146866618882
def w280 : Nat := 6340786801837277184
def w281 : Nat := 191965934161362944
def w282 : Nat := 18254496668866379776
def w283 : Nat := 12250071364765024000
def w284 : Nat := 12393624702432509952
def w285 : Nat := 18230849472282295552
def w286 : Nat := 1152640029898506240
def w287 : Nat := 3689292520605548544
def w288 : Nat := 3616953451574067200
def w289 : Nat := 18037004816346009680
def w290 : Nat := 9847871184613059242
def w291 : Nat := 15852912584593300480
def w292 : Nat := 12288221703838402696
def w293 : Nat := 71776119077928960
def w294 : Nat := 17505758868271067888
def w295 : Nat := 17721929451411927280
def w296 : Nat := 18372997634089156608
def w297 : Nat := 12658117352746560170
def w298 : Nat := 6655295901103053916
def w299 : Nat := 1084258154755919628
def w300 : Nat := 18432107379212156928
def w301 : Nat := 18225219886847425772
def w302 : Nat := 935637099275357436
def w303 : Nat := 18162168529976884236
def w304 : Nat := 17940925822386501882
def w305 : Nat := 768614333720210090
def w306 : Nat := 3617008641903833650
def w307 : Nat := 9259542123273814144
def w308 : Nat := 16861734294521965056
def w309 : Nat := 405330151310624160
def w310 : Nat := 909741006274956448
def w311 : Nat := 261212764177957792
def w312 : Nat := 18059710075062254240
def w313 : Nat := 18203827462194920608
def w314 : Nat := 17555299220097921952
def w315 : Nat := 17676898265491109200
def w316 : Nat := 724527645467740686
def w317 : Nat := 18181309120455441488
def w318 : Nat := 17532780878358442832
def w319 : Nat := 12394095293409307648
def w320 : Nat := 867519115513433098
def w321 : Nat := 12396910086126742538
def w322 : Nat := 11577805405353189548
def w323 : Nat := 6651918149842132048
def w324 : Nat := 6848390681519087370
def w325 : Nat := 5835065303242526970
def w326 : Nat := 17558114012815356842
def w327 : Nat := 13883120640932364458
def w328 : Nat := 6461075203600046506
def w329 : Nat := 17433700174704734704
def w330 : Nat := 6222380781161567834
def w331 : Nat := 6438556861860567386
def w332 : Nat := 17009792391459040270
def w333 : Nat := 5545141653346733300
def w334 : Nat := 5543452777716272366
def w335 : Nat := 2350914877601620128
def w336 : Nat := 17070028955612146916
def w337 : Nat := 11934721121923933600
def w338 : Nat := 70369817935872250
def w339 : Nat := 14902075604643794638
def w340 : Nat := 17510825495162450690
def w341 : Nat := 45599642022445218
def w342 : Nat := 11863788345444574372
def w343 : Nat := 17207390840222969548
def w344 : Nat := 15920467609811737840
def w345 : Nat := 4947842638707049642
def w346 : Nat := 408144944028059050
def w347 : Nat := 6653044066929106004
def w348 : Nat := 12946357624570033066
def w349 : Nat := 14844090874664635904
def w350 : Nat := 1012199461189586444
def w351 : Nat := 2531624570060940066
def w352 : Nat := 427848493050103280
def w353 : Nat := 17153909778591706638
def w354 : Nat := 16208139425533583598
def w355 : Nat := 11937535914641368490
def w356 : Nat := 11793418527508702122
def w357 : Nat := 17870556004450629632
def w358 : Nat := 17866052336102733808
def w359 : Nat := 17908837185407744136
def w360 : Nat := 8606510212828919664
def w361 : Nat := 9869789184413698296
def w362 : Nat := 792645629229665024
def w363 : Nat := 17601461820663854148
def w364 : Nat := 13524516048731159472
def w365 : Nat := 5711777382218878788
def w366 : Nat := 1369115177760330496
def w367 : Nat := 11595820078744772844
def w368 : Nat := 18028747355170470450
def w369 : Nat := 18377218693588909832
def w370 : Nat := 14702225321705917448
def w371 : Nat := 14755143424793693380
def w372 : Nat := 14612714913291487946
def w373 : Nat := 778571665642490574
def w374 : Nat := 721149894206818818
def w375 : Nat := 18017488184300730890
def w376 : Nat := 8286749760128316160
def w377 : Nat := 17279449533789302732
def w378 : Nat := 4669178159680995532
def w379 : Nat := 5826620925090222300
def w380 : Nat := 8138128704647753968
def w381 : Nat := 5533882482476993740
def w382 : Nat := 10091594850547567628
def w383 : Nat := 16915778314696714944
def w384 : Nat := 3026465129785993728
def w385 : Nat := 12307399677712313036
def w386 : Nat := 6192543978356758000
def w387 : Nat := 4551519824092217130
def w388 : Nat := 18228597638108347640
def w389 : Nat := 14974134298210127822
def w390 : Nat := 13890439101997695172
def w391 : Nat := 18230286513738808574
def w392 : Nat := 13901135314323947754
def w393 : Nat := 15402545749803718080
def w394 : Nat := 9271364252687040682
def w395 : Nat := 11576679488266215592
def w396 : Nat := 614750729487779976
def w397 : Nat := 14911082941339586286
def w398 : Nat := 14142644529479861316
def w399 : Nat := 9836011671804479616
def w400 : Nat := 17216398176918761196
def w401 : Nat := 4921383587163161676
def w402 : Nat := 14973571339666640844
def w403 : Nat := 578721382704613384
def w404 : Nat := 14178673876263027908
def w405 : Nat := 10127624197330734220
def w406 : Nat := 18397485201154441040
def w407 : Nat := 14738254668489084040
def w408 : Nat := 14703351238792891404
def w409 : Nat := 17579221638186397936
def w410 : Nat := 18154275015740158192
def w411 : Nat := 867521314536689162
def w412 : Nat := 17578658688232845552
def w413 : Nat := 5934146006896235098
def w414 : Nat := 17937837319993163776
def w415 : Nat := 2497809674056368298
def w416 : Nat := 6007608733861892176
def w417 : Nat := 12297642465496268970
def w418 : Nat := 17361657973812822000
def w419 : Nat := 240098155190091776
def w420 : Nat := 6336661365489424368
def w421 : Nat := 12108675311861409802
def w422 : Nat := 283726776590401536
def w423 : Nat := 18302628889895108608
def w424 : Nat := 48130752149913258
def w425 : Nat := 12249978636421081770
def w426 : Nat := 264026457383764650
def w427 : Nat := 18206644453935611562
def w428 : Nat := 12105952878120729600
def w429 : Nat := 283727807382552816
def w430 : Nat := 18082780371639005424
def w431 : Nat := 17441018635770065418
def w432 : Nat := 17508308747405623818
def w433 : Nat := 17514481362735722496
def w434 : Nat := 18158794077250846464
def w435 : Nat := 18014662396467015680
def w436 : Nat := 15852947768965397504
def w437 : Nat := 10091454113059179532
def w438 : Nat := 18370447797904273648
def w439 : Nat := 17213005032495046880
def w440 : Nat := 16208154818696376046
def w441 : Nat := 18298390203849568496
def w442 : Nat := 14699749187159851008
def w443 : Nat := 57646071807790284
def w444 : Nat := 17050628193194606592
def w445 : Nat := 1395834409833136128
def w446 : Nat := 17699323148742205600
def w447 : Nat := 6866947422733225036
def w448 : Nat := 12943521941131665568
def w449 : Nat := 14481887555135078400
def w450 : Nat := 18360274961702898892
def w451 : Nat := 18070914270350592200
def w452 : Nat := 14482163506783910650
def w453 : Nat := 18446727516610621680
def w454 : Nat := 12649639989245414540
def w455 : Nat := 8309229618960814160
def w456 : Nat := 12397473044670229516
def w457 : Nat := 17578377213256069360
def w458 : Nat := 17578095738279293168
def w459 : Nat := 264305003192844288
def w460 : Nat := 18206642254912355498
def w461 : Nat := 18399174806929342464
def w462 : Nat := 12250353939253428224
def w463 : Nat := 11673330236862234624
def w464 : Nat := 6773132366165508096
def w465 : Nat := 12609797484596625408
def w466 : Nat := 13416276275776991280
def w467 : Nat := 3511324168332950202
def w468 : Nat := 12150711797474656256
def w469 : Nat := 6295750805553086464
def w470 : Nat := 18299532665150570496
def w471 : Nat := 12371106704290414592
def w472 : Nat := 216172782164115456
def w473 : Nat := 11718366233146425344
def w474 : Nat := 6728096369881317376
def w475 : Nat := 12587279486454530048
def w476 : Nat := 15923880545444756732
def w477 : Nat := 4957562467527740620
def w478 : Nat := 12317609897309040880
def w479 : Nat := 18084478051952425208
def w480 : Nat := 17940928021409757946
def w481 : Nat := 17216395977895505132
def w482 : Nat := 4921392383256185932
def w483 : Nat := 768427416743444650
def w484 : Nat := 13892704130311179468
def w485 : Nat := 17149707385019826176
def w486 : Nat := 18298404497500732912
def w487 : Nat := 15924728286089838592
def w488 : Nat := 6510615555426900570
def w489 : Nat := 6845471435196989440
def w490 : Nat := 18443647853259980800
def w491 : Nat := 722838769837279752
def w492 : Nat := 12610078959573401600
def w493 : Nat := 6123863036051346684
def w494 : Nat := 9944099712153979392
def w495 : Nat := 17578380520380888050
def w496 : Nat := 886096747448503372
def w497 : Nat := 3684507446000353280
def w498 : Nat := 1083678660588339200
def w499 : Nat := 3679722371395158016
def w500 : Nat := 1082271285704458240
def w501 : Nat := 47288517652906152
def w502 : Nat := 12250540864820128258
def w503 : Nat := 14915921969323966464
def w504 : Nat := 3688448095675219968
def w505 : Nat := 12252605739067637760
def w506 : Nat := 3675781721720291328
def w507 : Nat := 12369888076039367594
def w508 : Nat := 17207353456827616460
def w509 : Nat := 1084254856221035532
def w510 : Nat := 18062436906849446570
def w511 : Nat := 18216159773593488588
def w512 : Nat := 12252616777133591050
def w513 : Nat := 14770959040569474300
def w514 : Nat := 14973568041131756748
def w515 : Nat := 144680345676153346
def w516 : Nat := 2449995581255328256
def w517 : Nat := 3684563667122271010
def w518 : Nat := 17316604797659443280
def w519 : Nat := 12288259087233755784
def w520 : Nat := 17348130476094714048
def w521 : Nat := 14770906264011328764
def w522 : Nat := 18446744069414584320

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
def s0_d_1 : List (List Nat) := [[w65,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w65,w0],[w65,w0],[w44,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w1,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w1,w46,w3],[w1,w46],[w11,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_1 : List (List Nat) := [[w17,w7],[w8,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w0,w7],[w8,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12306]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 2893606913523066920
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,32]
def s4_QM : List Nat := [1,2,4,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,2]]
def s4_d_1 : List (List Nat) := [[w54,w14],[w8,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w54,w1,w0],[w8,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [4896]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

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
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w3,w223],[w184,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w3,w65,w0],[w44,w3,w0],[w14,w3,w0],[w30,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1736164148113840152
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16]
def s6_QM : List Nat := [1,2,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s6_d_2 : List (List Nat) := [[w54,w65,w0],[w1,w3,w185],[w1,w224,w3],[w1,w127,w0],[w113,w3,w0],[w25,w3,w0],[w306,w1,w0],[w8,w30,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 8 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w54,w1,w3,w0],[w1,w3,w65,w0],[w44,w1,w3,w0],[w14,w1,w3,w0],[w1,w3,w0,w17],[w8,w1,w3,w0],[w82,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 10 [581519483136]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 7 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 7) (nx := s6_x_3) (decHints s6_P 12 [451118976617130256]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 502721979333871354
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,512,1024]
def s7_QM : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,1,3]]
def s7_d_5 : List (List Nat) := [[w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 15 [16226770852801160160,7713]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 1880844493789993498
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16]
def s8_QM : List Nat := [1,4,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w1,w224],[w186,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w1,w65,w0],[w93,w1,w0],[w1,w46,w0],[w82,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 1939392182312639210
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,64,128,512,2048,4096]
def s9_QM : List Nat := [1,4,16,256,1024,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2]]
def s9_d_5 : List (List Nat) := [[w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 9 [1093043712039904]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1799215504984381688
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,64,128,2048,4096]
def s10_QM : List Nat := [1,2,4,256,512,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [36832]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 2920628923610441864
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,7,11,13],[0,1,2,4,5,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,128,2048,8192]
def s11_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2272]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 2938643597002025160
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(0,[(2,0,1)]),(1,[]),(2,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(1,[(2,1,2)]),(0,[(0,0,2)]),(3,[]),(2,[(2,0,2)]),(2,[(2,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,2048,8192]
def s12_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,4,3,9,1,2,12,14,6,17,18,13,15,16,19,20],[24,26,21,22,28,30,5,7,8,23,25,27,40,10,29,31],[34,35,42,43,48,51,11,32,33,36,37,38,39,41,44,45],[46,47,49,50,52,53,54,55,56,57,58,59]]
def s12_d_2 : List (List Nat) := [[w225,w46,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w226,w1,w3,w20],[w54,w14,w46,w2],[w36,w54,w14,w3],[w54,w1,w46,w20],[w1,w3,w187,w20],[w44,w1,w46,w20],[w77,w1,w3,w20],[w46,w3,w186,w20],[w113,w46,w3,w20],[w227,w3,w0,w2],[w1,w46,w20,w78],[w72,w1,w46,w20],[w83,w1,w3,w20],[w228,w3,w0,w2],[w1,w152,w3,w20],[w72,w18,w1,w0],[w227,w3,w20,w0],[w225,w3,w20,w0],[w72,w229,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 1) (nx := s12_x_2) (decHints s12_P 6 [6579264]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 19 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w307,w1,w3,w0,w2],[w226,w1,w3,w0,w2],[w230,w1,w3,w0,w2],[w128,w1,w3,w0,w2],[w54,w14,w3,w0,w2],[w54,w9,w3,w0,w2],[w54,w1,w46,w0,w2],[w82,w54,w1,w0,w2],[w54,w1,w3,w20,w0],[w36,w54,w1,w3,w0],[w1,w3,w187,w0,w2],[w1,w3,w88,w0,w2],[w44,w1,w46,w0,w2],[w44,w1,w3,w20,w0],[w36,w44,w1,w3,w0],[w153,w1,w3,w0,w2],[w114,w1,w3,w0,w2],[w69,w1,w3,w0,w2],[w14,w1,w46,w3,w2],[w36,w14,w1,w3],[w231,w1,w3,w0,w2],[w77,w1,w3,w0,w2],[w9,w1,w13,w3,w0],[w9,w1,w3,w20,w0],[w46,w3,w186,w0,w2],[w113,w1,w3,w0,w2],[w113,w46,w3,w0,w2],[w113,w3,w0,w2],[w1,w142,w3,w0,w2],[w143,w1,w3,w0,w2],[w1,w46,w3,w20,w2],[w1,w46,w3,w20],[w188,w1,w3,w0,w2],[w1,w3,w232,w0,w2],[w62,w1,w3,w0,w2],[w83,w1,w3,w0,w2],[w1,w13,w3,w20,w0],[w94,w1,w3,w0,w2],[w1,w152,w3,w0,w2],[w18,w1,w3,w20,w0],[w26,w1,w3,w0,w2],[w72,w1,w3,w0,w2],[w114,w1,w3,w20,w0],[w26,w1,w3,w20,w0],[w1,w142,w3,w20,w0],[w1,w3,w20,w0,w78],[w72,w1,w3,w20,w0],[w229,w1,w3,w20,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 19) (nx := s12_x_3) (decHints s12_P 108 [121793706554229349,5958426280999721798,2069122684808210521,6146045380457931424,1964893504061654962,2715770694090690569,198176829147099387,6600943088700340748,13168167625824973884,10]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 48 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w54,w1,w3,w0,w2],[w44,w1,w3,w0,w2],[w14,w1,w3,w0,w2],[w9,w1,w3,w0,w2],[w1,w46,w3,w0,w2],[w82,w1,w3,w0,w2],[w1,w13,w3,w0,w2],[w18,w1,w3,w0,w2],[w1,w3,w20,w0,w2],[w1,w3,w20,w0],[w36,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 48) (nx := s12_x_4) (decHints s12_P 237 [2457577197347938851,5457161238294440739,16938382002135114619,486313731873381923,3115384400222368610,8220415251212010018,12837830541094669363,3369362588075954733,3458952923870727676,10122969361004171712,5553272798305198848,1250916382302810939,3574787047582335425,1238833838559427874,1255448944500742849,12398862806289297860,5464268520337522177,72021163390141645,8863374204610676928,103374507437003]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 11 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 11) (nx := s12_x_5) (decHints s12_P 26 [3107802266291276582,10020644733943130368,0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 16918030148870662856
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s13_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 477388844876957344
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,4,[2,1,3],false),(1085102592571150095,4,[3,0,1],false),(14757395258967641292,5,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2)]),(1,[]),(2,[(0,1,2)]),(3,[(2,0,1)]),(1,[(2,0,2)]),(0,[(0,0,1)]),(3,[(0,0,2)]),(3,[(0,0,1)]),(0,[]),(0,[(2,0,1)]),(2,[(3,0,1)]),(3,[]),(3,[(2,0,2)]),(1,[(2,1,2)]),(0,[(0,0,2)]),(1,[(1,1,2)]),(1,[(1,0,2)]),(4,[]),(2,[(1,0,1)]),(2,[]),(2,[(3,1,2)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[(0,0,1)]),(4,[(0,1,2)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(1,1,2)]),(4,[(1,0,2)]),(4,[(3,1,2)]),(4,[(2,1,2)]),(4,[(3,0,2)]),(4,[(1,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,7,9,10],[0,1,2,3,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,128,512,1024]
def s14_QM : List Nat := [1,2,4,8,16,64,256,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 33 33 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[8,11,19,17,1,6,10,12,13,2,4,7,15,9,14,0],[5,18,21,25,3,29,16,43,37,65,20,23,26,24,27,31],[32,35,40,36,52,55,88,34,96,41,38,22,28,33,42,73],[128,130,176,56,66,39,68,90,174,46,49,57,63,67,69,84],[120,48,54,77,86,91,129,133,159,172,202,309,360,463,47,51],[59,83,85,87,106,107,108,121,127,138,149,150,155,158,160,167],[175,192,206,208,315,44,45,50,53,76,79,80,82,89,92,93],[94,95,97,98,111,115,118,123,125,131,142,162,163,169,185,187],[191,193,203,204,207,212,61,62,70,71,81,99,100,101,102,103],[104,105,110,117,124,126,132,135,137,140,141,145,153,154,156,157],[161,164,168,170,171,173,178,180,188,190,194,195,198,201,209,221],[342,365,455,64,72,74,109,114,119,122,134,136,139,143,148,151],[152,165,166,181,183,184,186,189,196,197,199,200,214,234,239,259],[327,328,461,58,60,75,78,116,144,146,147,177,205,210,211,213],[217,226,232,254,258,286,302,304,317,330,338,380,30,412,413,433],[464,465,474,112,113,179,182,216,220,223,229,230,231,233,244,247],[255,256,263,265,270,282,283,285,287,288,289]]
def s14_d_1 : List (List Nat) := [[w15,w59],[w8,w66],[w9,w67],[w233,w100],[w308,w60],[w61,w12],[w31,w309],[w84,w21],[w33,w310],[w311,w70],[w234,w115],[w312,w6],[w39,w313],[w314,w29],[w22,w315],[w316,w63],[w73,w74],[w27,w317],[w40,w129],[w318,w47],[w24,w319],[w26,w320],[w1,w321],[w101,w189],[w116,w190]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 25 = s14_d_1.length := rfl
def s14_d_2_0 : List (List Nat) := [[w1,w22,w191],[w1,w192,w6],[w1,w22,w29],[w8,w15,w37],[w16,w8,w21],[w48,w1,w166],[w1,w193,w27],[w9,w1,w67],[w30,w9,w60],[w9,w67,w3],[w21,w14,w9],[w167,w9,w100],[w11,w9,w67],[w9,w67,w2],[w21,w9,w67],[w14,w9,w67],[w9,w67],[w11,w322,w9],[w11,w14,w233],[w19,w14,w15],[w9,w60,w20],[w9,w142,w60],[w30,w9,w12],[w323,w9,w0],[w9,w67,w13],[w9,w67,w0],[w31,w9,w168],[w10,w9,w67],[w10,w235,w9],[w66,w14,w1],[w16,w1,w67],[w3,w15,w59],[w21,w59,w2],[w11,w59,w95],[w11,w15,w59],[w15,w59,w2],[w15,w59],[w19,w100,w95],[w19,w67,w2],[w19,w15,w59],[w14,w15,w59],[w19,w108,w20],[w22,w59,w2],[w324,w1,w15],[w1,w15,w59],[w1,w60,w39],[w236,w33,w21],[w236,w31,w70],[w3,w61,w12],[w13,w61,w12],[w0,w61,w12],[w61,w12],[w21,w0,w61],[w83,w13,w61],[w17,w68,w35],[w16,w17,w12],[w0,w61,w6],[w66,w0,w17],[w83,w115,w17],[w16,w61,w12],[w61,w17,w12],[w16,w234,w13],[w24,w17,w6],[w1,w27,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2_0 : LevelN true s14_T 2 s14_d_2_0 := levelStep_fast (nl := 25) (nx := s14_x_1) (decHints s14_P 30 [10118616860104379437,7839831732541774637,4462077865353817389,224076163382445]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_d_2_1 : List (List Nat) := [[w14,w39,w6],[w117,w39,w12],[w30,w39,w12],[w325,w1,w12],[w39,w12,w37],[w1,w61,w12],[w61,w12,w2],[w60,w0,w39],[w11,w1,w237],[w11,w24,w29],[w194,w1,w29],[w14,w15,w29],[w108,w0,w29],[w26,w22,w29],[w22,w29,w37],[w169,w22,w29],[w30,w22,w29],[w96,w22,w29],[w130,w22,w29],[w144,w0,w29],[w8,w15,w59],[w8,w66,w3],[w0,w15,w59],[w8,w66,w0],[w8,w326,w2],[w8,w11,w66],[w8,w66,w2],[w15,w59,w37],[w8,w66,w15],[w8,w66,w37],[w8,w66],[w8,w63,w37],[w8,w66,w1],[w8,w63,w35],[w167,w8,w63],[w16,w8,w66],[w8,w21,w66],[w8,w142,w115],[w8,w327,w13],[w8,w66,w13],[w31,w8,w170],[w8,w66,w10],[w238,w8,w10],[w8,w71,w15],[w8,w15,w239],[w73,w102,w2],[w73,w8,w21],[w94,w171,w0],[w9,w61,w12],[w30,w61,w12],[w30,w9,w67],[w9,w67,w12],[w26,w13,w27],[w240,w1,w13],[w27,w68,w2],[w16,w27,w12],[w24,w27,w6],[w30,w27,w6],[w79,w27,w6],[w27,w6,w37],[w27,w103,w2],[w27,w6,w55],[w23,w27,w6],[w25,w172,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2_1 : LevelN true s14_T 2 s14_d_2_1 := levelStep_fast (nl := 25) (nx := s14_x_1) (decHints s14_P 24 [15194823191944165935,14756995242731188734,3457917667297242572,699982136060]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_d_2_2 : List (List Nat) := [[w9,w71,w12],[w9,w241,w12],[w40,w131,w0],[w21,w40,w9],[w1,w57,w173],[w63,w1,w47],[w30,w15,w47],[w118,w15,w47],[w15,w47,w37],[w63,w47,w2],[w16,w22,w47],[w26,w19,w22],[w30,w24,w6],[w11,w24,w6],[w21,w24,w6],[w116,w21,w1],[w104,w55,w2],[w154,w0,w2],[w73,w131,w0],[w73,w129,w0],[w328,w0,w2],[w73,w329,w2],[w102,w40,w2],[w26,w13,w22],[w74,w40,w2],[w330,w0,w2],[w40,w0,w242],[w331,w0,w2],[w130,w0,w155],[w26,w22,w37],[w26,w21,w22],[w31,w1,w243],[w21,w244,w1],[w31,w101,w71],[w21,w49,w101],[w84,w21,w10],[w84,w21,w3],[w84,w21,w85],[w84,w21,w1],[w84,w21],[w190,w21,w85],[w31,w84,w10],[w84,w145,w3],[w84,w245,w10],[w246,w84,w10],[w247,w21,w1],[w116,w1,w71],[w36,w1,w189],[w116,w70,w1],[w10,w1,w332],[w10,w333,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2_2 : LevelN true s14_T 2 s14_d_2_2 := levelStep_fast (nl := 25) (nx := s14_x_1) (decHints s14_P 23 [17997186497289976940,10195213513089953585,15763416457829715373,2760]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_d_2 : List (List Nat) := (s14_d_2_0 ++ (s14_d_2_1 ++ s14_d_2_2))
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := (LevelN_append s14_l_2_0 (LevelN_append s14_l_2_1 s14_l_2_2))
def s14_x_2 := toC16 s14_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_2 : 179 = s14_d_2.length := by decide +kernel
def s14_d_3_0 : List (List Nat) := [[w24,w3,w146,w2],[w36,w248,w1,w3],[w26,w128,w3,w0],[w36,w249,w1,w3],[w18,w1,w0,w191],[w1,w192,w7,w2],[w10,w250,w1,w3],[w18,w1,w0,w29],[w8,w1,w15,w2],[w16,w8,w11,w2],[w1,w166,w0,w37],[w19,w1,w166,w0],[w334,w1,w0,w2],[w69,w1,w22,w2],[w1,w127,w27,w2],[w21,w14,w9,w1],[w9,w1,w60,w0],[w14,w9,w13,w27],[w21,w14,w9,w3],[w11,w14,w9,w13],[w89,w11,w14,w9],[w11,w9,w100,w2],[w21,w11,w14,w9],[w21,w14,w9,w2],[w21,w14,w9],[w167,w11,w14,w9],[w14,w9,w15,w2],[w14,w9,w46,w13],[w9,w60,w0,w2],[w14,w9,w13,w20],[w10,w14,w9,w13],[w14,w9,w60,w0],[w9,w13,w60,w0],[w335,w9,w13,w0],[w251,w14,w9,w0],[w77,w14,w9,w13],[w14,w9,w142,w13],[w14,w9,w0,w12],[w21,w14,w9,w13],[w21,w14,w9,w0],[w14,w9,w13,w0],[w14,w9,w3,w156],[w9,w108,w0,w2],[w14,w9,w22,w2],[w10,w18,w14,w9],[w10,w9,w168,w3],[w21,w10,w14,w9],[w31,w10,w14,w9],[w14,w9,w145,w3],[w1,w336,w0,w2],[w63,w14,w1,w2],[w16,w21,w14,w1],[w16,w1,w60,w0],[w11,w3,w59,w2],[w11,w59,w2],[w19,w14,w3,w15],[w11,w19,w100,w2],[w21,w19,w14,w2],[w11,w19,w14,w95],[w11,w19,w14,w15],[w19,w14,w15,w2],[w19,w14,w15],[w19,w60,w0,w2],[w19,w108,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_0 : LevelN true s14_T 3 s14_d_3_0 := levelStep_fast (nl := 179) (nx := s14_x_2) (decHints s14_P 81 [12536978869018479661,12896673035263536252,18171967310576951277,17641440577864740673,14670211679708236754,1138159104130748313,11095098302269196784,18211518727851823051,13628167207396563728,16977696471892095759,15136389413972299723,184662375634939]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_1 : List (List Nat) := [[w19,w14,w22,w2],[w18,w19,w14,w20],[w64,w1,w100,w2],[w1,w100,w2,w95],[w1,w67,w2],[w11,w14,w252,w2],[w14,w1,w15,w37],[w19,w14,w1,w15],[w1,w60,w17,w2],[w10,w1,w60,w2],[w10,w1,w108,w2],[w31,w1,w168,w2],[w33,w21,w14,w2],[w10,w337,w3,w2],[w31,w70,w14,w2],[w10,w1,w67,w2],[w10,w235,w1,w2],[w13,w3,w0,w61],[w13,w0,w61],[w0,w17,w68,w2],[w16,w17,w7,w35],[w16,w0,w17,w6],[w63,w0,w17,w2],[w16,w21,w0,w17],[w16,w3,w17,w12],[w13,w115,w0,w17],[w16,w13,w17,w12],[w16,w0,w17,w12],[w16,w17,w12],[w16,w83,w13,w17],[w24,w17,w7,w2],[w1,w27,w7,w2],[w1,w17,w6,w35],[w1,w17,w12,w2],[w1,w0,w39,w6],[w64,w17,w7,w2],[w21,w1,w0,w39],[w0,w15,w17,w37],[w70,w1,w0,w15],[w62,w17,w12,w2],[w62,w13,w0,w39],[w117,w17,w12,w2],[w1,w13,w39,w12],[w1,w0,w39,w12],[w40,w17,w12,w2],[w132,w17,w12,w2],[w9,w1,w17,w12],[w17,w12,w2,w37],[w16,w1,w17,w12],[w16,w17,w12,w2],[w1,w39,w17,w12],[w1,w39,w12,w2],[w338,w1,w17,w12],[w70,w1,w12,w2],[w83,w1,w13,w39],[w14,w13,w0,w39],[w1,w133,w0,w39],[w1,w339,w0,w155],[w8,w11,w49,w2],[w1,w3,w0,w237],[w33,w11,w1,w109],[w33,w1,w0,w6],[w33,w1,w22,w2],[w8,w1,w15,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_1 : LevelN true s14_T 3 s14_d_3_1 := levelStep_fast (nl := 179) (nx := s14_x_2) (decHints s14_P 88 [8995089906505730719,14857248610643344877,5905727340655133945,18397121987039461167,2274589525428018963,18220370296458834104,17383790105090309233,1126168253244325729,15880815738946321353,849998186226859964,13934062825493493823,13566517045030626810,6857669397387890783,603121804790]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_2 : List (List Nat) := [[w8,w1,w340,w2],[w16,w8,w11,w109],[w8,w1,w22,w109],[w24,w3,w0,w29],[w8,w11,w24,w2],[w1,w253,w0,w29],[w157,w11,w1,w29],[w16,w8,w11,w29],[w8,w1,w15,w29],[w18,w14,w0,w29],[w8,w1,w22,w29],[w26,w18,w0,w29],[w1,w195,w0,w29],[w31,w1,w0,w29],[w1,w0,w15,w29],[w11,w1,w29,w35],[w1,w3,w22,w29],[w1,w22,w29,w2],[w18,w169,w0,w29],[w18,w94,w0,w29],[w18,w1,w22,w29],[w1,w0,w22,w29],[w1,w22,w29],[w18,w1,w152,w29],[w18,w30,w0,w29],[w196,w1,w0,w29],[w8,w21,w9,w1],[w8,w11,w59,w2],[w8,w0,w103,w2],[w8,w3,w15,w37],[w8,w3,w97,w2],[w8,w0,w15,w37],[w8,w0,w97,w2],[w8,w21,w2,w37],[w8,w11,w95,w37],[w8,w11,w15,w37],[w8,w15,w2,w37],[w8,w15,w37],[w8,w11,w97,w2],[w8,w97,w2],[w8,w63,w1,w2],[w16,w8,w21,w1],[w16,w8,w143,w3],[w16,w8,w46,w13],[w8,w0,w68,w2],[w16,w8,w10,w7],[w16,w8,w0,w6],[w16,w8,w21,w3],[w16,w8,w11,w13],[w16,w89,w8,w11],[w8,w63,w0,w2],[w16,w8,w21,w0],[w16,w8,w11,w35],[w16,w8,w11,w10],[w16,w8,w63,w2],[w8,w11,w63,w2],[w341,w8,w11,w2],[w16,w8,w254,w2],[w16,w8,w21,w11],[w16,w8,w21,w2],[w16,w8,w21],[w167,w16,w8,w11],[w16,w8,w15,w2],[w8,w13,w115,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_2 : LevelN true s14_T 3 s14_d_3_2 := levelStep_fast (nl := 179) (nx := s14_x_2) (decHints s14_P 87 [18023302325108602566,8501528963849805713,10516305818984827423,14409759090643276791,13819848267725535807,4577900636838522025,15835211331496040443,18176455424986811549,2280507234179440517,13671590495580648925,13104839083611453149,13113426480622658557,13978680504960023567,260037516]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_3 : List (List Nat) := [[w16,w8,w142,w13],[w16,w8,w0,w12],[w16,w8,w21,w13],[w8,w10,w170,w3],[w16,w8,w21,w10],[w16,w31,w8,w10],[w16,w8,w145,w3],[w8,w10,w1,w6],[w174,w8,w11,w0],[w8,w10,w1,w15],[w8,w102,w64,w2],[w8,w11,w342,w2],[w174,w8,w11,w2],[w174,w8,w11],[w8,w64,w15,w2],[w8,w11,w2,w239],[w73,w8,w11,w2],[w8,w15,w175,w2],[w73,w8,w15,w2],[w8,w1,w15,w37],[w8,w19,w1,w15],[w18,w1,w171,w0],[w8,w96,w22,w2],[w8,w130,w22,w2],[w8,w22,w2,w37],[w16,w8,w22,w2],[w8,w72,w2,w37],[w16,w8,w72,w2],[w8,w21,w71,w2],[w8,w21,w49,w2],[w1,w57,w12,w2],[w1,w57,w3,w12],[w1,w57,w13,w12],[w1,w57,w12],[w158,w147,w1,w0],[w147,w1,w57,w12],[w9,w13,w0,w61],[w9,w3,w98,w0],[w30,w9,w3,w12],[w9,w98,w0,w2],[w30,w9,w12,w2],[w9,w13,w98,w0],[w9,w98,w0],[w30,w9,w13,w12],[w30,w9,w0,w12],[w30,w9,w12],[w21,w30,w9,w0],[w83,w30,w9,w13],[w144,w9,w0,w2],[w18,w1,w98,w0],[w158,w1,w98,w0],[w1,w67,w12,w2],[w30,w9,w1,w12],[w16,w30,w1,w12],[w30,w19,w12,w2],[w144,w147,w1,w0],[w1,w343,w104,w2],[w26,w3,w27,w2],[w26,w9,w13,w0],[w1,w255,w27,w2],[w240,w1,w3,w2],[w114,w1,w13,w27],[w16,w27,w7,w2],[w9,w1,w27,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_3 : LevelN true s14_T 3 s14_d_3_3 := levelStep_fast (nl := 179) (nx := s14_x_2) (decHints s14_P 86 [18283433290586651743,15416261200247233288,17723623824332217307,1092396450778706934,9212668058394407160,13220539492877181948,8060277738960374205,1086492123210839280,4679363063527203312,13195455159057579935,6880433650917243596,17562576535867345601,18077201526947782641,298754]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_4 : List (List Nat) := [[w9,w1,w27,w12],[w24,w27,w7,w2],[w1,w3,w27,w6],[w1,w0,w27,w6],[w25,w27,w7,w2],[w79,w27,w7,w2],[w27,w7,w2,w37],[w1,w27,w6,w7],[w1,w27,w6,w2],[w1,w27,w6],[w148,w1,w27,w7],[w31,w1,w27,w2],[w1,w27,w12,w2],[w1,w13,w20,w27],[w1,w27,w78,w2],[w49,w9,w13,w0],[w33,w77,w1,w13],[w77,w9,w1,w6],[w9,w1,w344,w0],[w77,w9,w1,w12],[w9,w1,w0,w12],[w14,w9,w0,w6],[w30,w9,w0,w6],[w9,w0,w6,w55],[w23,w9,w0,w6],[w1,w172,w7,w2],[w19,w1,w0,w15],[w9,w13,w176,w2],[w10,w9,w1,w12],[w62,w9,w131,w0],[w345,w9,w13,w0],[w9,w13,w176,w0],[w9,w13,w176],[w9,w13,w241,w0],[w62,w9,w0,w12],[w40,w9,w13,w0],[w40,w9,w0,w12],[w132,w9,w0,w12],[w10,w9,w1,w22],[w14,w9,w133,w0],[w30,w9,w133,w0],[w21,w9,w71,w0],[w346,w10,w3,w0],[w21,w49,w9,w0],[w134,w1,w103,w2],[w48,w1,w3,w15],[w1,w97,w7,w2],[w11,w48,w1,w15],[w48,w1,w0,w15],[w48,w1,w15],[w66,w1,w0,w15],[w66,w1,w0],[w135,w1,w97,w2],[w135,w134,w1,w2],[w134,w48,w1,w15],[w1,w17,w173,w2],[w30,w1,w173,w2],[w1,w0,w105,w6],[w10,w1,w0,w68],[w63,w19,w1,w0],[w63,w10,w1,w0],[w62,w1,w115,w0],[w83,w1,w115,w0],[w16,w256,w13,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_4 : LevelN true s14_T 3 s14_d_3_4 := levelStep_fast (nl := 179) (nx := s14_x_2) (decHints s14_P 66 [1365068352266618255,8013857772308492043,10366403232274523889,15853512698511883717,2806220029888801964,6468066064288853932,17388275355361056111,18071745440133393510,1138782872770693974,17838592053687046395,160]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_5 : List (List Nat) := [[w31,w170,w1,w0],[w16,w33,w21,w0],[w16,w31,w70,w0],[w66,w10,w1,w0],[w238,w10,w1,w0],[w1,w0,w15,w47],[w11,w64,w47,w2],[w21,w1,w47,w2],[w11,w1,w47,w95],[w11,w1,w15,w47],[w1,w15,w47,w2],[w16,w11,w47,w2],[w1,w22,w47,w2],[w72,w1,w47,w2],[w19,w64,w0,w15],[w19,w118,w0,w15],[w19,w1,w15,w47],[w19,w257,w1,w15],[w19,w14,w0,w15],[w30,w19,w0,w15],[w19,w0,w15,w175],[w73,w19,w0,w15],[w62,w18,w19,w0],[w19,w1,w20,w22],[w26,w18,w19,w0],[w18,w1,w258,w0],[w24,w1,w0,w6],[w11,w24,w7,w2],[w24,w0,w6,w7],[w24,w0,w6],[w11,w80,w7,w2],[w21,w1,w6,w35],[w347,w1,w0,w2],[w49,w1,w0,w6],[w10,w1,w6,w12],[w1,w104,w6,w2],[w42,w0,w55,w2],[w74,w1,w6,w2],[w23,w86,w0,w2],[w73,w65,w0,w2],[w80,w3,w0,w15],[w73,w118,w0,w2],[w1,w129,w0,w15],[w119,w1,w129,w0],[w197,w1,w0,w15],[w11,w80,w0,w15],[w119,w0,w175,w2],[w259,w1,w15,w2],[w73,w198,w0,w2],[w10,w1,w15,w22],[w80,w1,w0,w15],[w80,w0,w15],[w159,w1,w0,w15],[w1,w71,w0,w15],[w33,w11,w24,w2],[w40,w65,w0,w2],[w3,w51,w12,w2],[w18,w13,w0,w51],[w26,w18,w13,w0],[w40,w117,w0,w2],[w74,w1,w12,w2],[w90,w74,w1,w2],[w1,w160,w12,w2],[w13,w51,w12,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_5 : LevelN true s14_T 3 s14_d_3_5 := levelStep_fast (nl := 179) (nx := s14_x_2) (decHints s14_P 68 [18311359004465821771,17901567688967466776,14001581322269387926,7819427121848646089,15971723882665147919,3401676889359740893,18117900970779932629,10308395396674273267,5444394307769305336,3814734638758820127,14213771599]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_6 : List (List Nat) := [[w40,w0,w199,w2],[w90,w132,w0,w2],[w1,w177,w0,w12],[w1,w51,w12,w2],[w51,w12,w2],[w159,w1,w12,w2],[w1,w71,w12,w2],[w33,w26,w13,w0],[w1,w260,w7,w2],[w96,w0,w261,w2],[w1,w0,w22,w155],[w262,w130,w0,w2],[w1,w129,w0,w22],[w26,w1,w22,w2],[w26,w22,w2],[w21,w1,w20,w22],[w49,w1,w22,w2],[w26,w18,w22,w2],[w1,w348,w0,w2],[w26,w102,w3,w2],[w26,w3,w131,w0],[w26,w3,w0,w155],[w26,w3,w349,w0],[w26,w3,w22,w2],[w102,w24,w3,w2],[w24,w3,w131,w0],[w24,w3,w104,w2],[w350,w24,w3,w2],[w24,w3,w0,w6],[w10,w1,w243,w3],[w10,w244,w1,w3],[w10,w101,w71,w3],[w10,w49,w101,w3],[w21,w10,w101,w1],[w31,w10,w101,w1],[w21,w10,w85,w1],[w21,w85,w1,w3],[w21,w85,w1],[w31,w10,w85,w1],[w85,w1,w145,w3],[w84,w10,w85,w3],[w84,w10,w1,w3],[w84,w10,w3],[w190,w10,w85,w3],[w245,w10,w85,w1],[w246,w10,w85,w1],[w247,w10,w1,w3],[w36,w33,w21,w1],[w36,w31,w1,w71],[w36,w10,w263,w1],[w36,w10,w351,w1],[w352,w10,w1,w3],[w36,w31,w70,w1],[w36,w21,w49,w1],[w36,w10,w1,w264],[w36,w10,w200,w1],[w159,w10,w1,w3],[w36,w31,w21,w1],[w21,w159,w10,w1],[w159,w10,w1],[w116,w10,w1,w3],[w31,w116,w10,w1],[w116,w10,w1],[w10,w1,w3,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_6 : LevelN true s14_T 3 s14_d_3_6 := levelStep_fast (nl := 179) (nx := s14_x_2) (decHints s14_P 88 [13073871602720242575,10364749287157342037,8601847792163813068,15748992204327040335,574700913718944509,15634236168651404879,17338850806509067919,9175890662117494567,16788733285276550385,5715771233664037023,18388042209558638424,4555382430516604820,4247650375479289072,4033342341587129725]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_7 : List (List Nat) := [[w36,w265,w1,w3],[w36,w1,w3,w354],[w355,w3,w0,w2],[w356,w1,w0,w2],[w1,w189,w0,w2],[w194,w49,w1,w2],[w49,w1,w193,w0],[w10,w1,w15,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_7 : LevelN true s14_T 3 s14_d_3_7 := levelStep_fast (nl := 179) (nx := s14_x_2) (decHints s14_P 2 [22575]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3 : List (List Nat) := (((s14_d_3_0 ++ s14_d_3_1) ++ (s14_d_3_2 ++ s14_d_3_3)) ++ ((s14_d_3_4 ++ s14_d_3_5) ++ (s14_d_3_6 ++ s14_d_3_7)))
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := (LevelN_append (LevelN_append (LevelN_append s14_l_3_0 s14_l_3_1) (LevelN_append s14_l_3_2 s14_l_3_3)) (LevelN_append (LevelN_append s14_l_3_4 s14_l_3_5) (LevelN_append s14_l_3_6 s14_l_3_7)))
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 456 = s14_d_3.length := by decide +kernel
def s14_d_4_0 : List (List Nat) := [[w14,w1,w3,w146,w2],[w8,w1,w3,w146,w2],[w1,w3,w146,w2,w35],[w36,w1,w3,w146,w2],[w1,w3,w0,w357,w2],[w248,w1,w3,w0,w2],[w1,w3,w0,w358,w2],[w128,w9,w1,w3,w0],[w16,w128,w1,w3,w0],[w128,w1,w3,w20,w0],[w36,w128,w1,w3,w0],[w1,w3,w0,w359,w2],[w26,w54,w3,w0,w2],[w360,w1,w3,w0,w2],[w54,w24,w3,w0,w2],[w361,w1,w3,w0,w2],[w36,w10,w54,w1,w3],[w249,w1,w3,w0,w2],[w1,w3,w20,w201,w2],[w10,w1,w3,w201,w2],[w1,w3,w0,w191,w2],[w362,w1,w3,w0,w2],[w1,w3,w0,w192,w2],[w1,w202,w3,w0,w35],[w10,w1,w202,w3,w0],[w1,w3,w0,w363,w2],[w26,w93,w3,w0,w2],[w1,w364,w3,w0,w2],[w93,w24,w3,w0,w2],[w250,w1,w3,w0,w2],[w36,w10,w93,w1,w3],[w365,w1,w3,w0,w2],[w33,w1,w3,w0,w2],[w1,w3,w0,w29,w2],[w8,w11,w1,w2],[w8,w1,w13,w0,w2],[w8,w10,w1,w3,w2],[w1,w166,w0,w2],[w153,w9,w1,w0,w2],[w16,w153,w1,w0,w2],[w49,w1,w3,w0,w2],[w251,w69,w1,w0,w2],[w366,w69,w1,w0,w2],[w69,w9,w1,w3,w0],[w16,w69,w1,w3,w0],[w69,w1,w13,w0,w2],[w18,w69,w1,w0,w2],[w14,w1,w3,w27,w2],[w11,w14,w9,w1,w2],[w14,w9,w1,w13,w0],[w10,w14,w9,w1,w3],[w14,w9,w3,w27,w2],[w11,w14,w9,w3,w2],[w11,w14,w9,w2],[w14,w9,w13,w3,w0],[w14,w9,w13,w0,w2],[w14,w9,w13,w0],[w89,w14,w9,w3,w0],[w18,w14,w9,w0,w2],[w10,w14,w9,w3,w2],[w10,w14,w9,w3],[w14,w1,w203,w0,w2],[w14,w1,w3,w105,w2],[w16,w11,w14,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 456) (nx := s14_x_3) (decHints s14_P 197 [14713315834377090736,3687533765261799474,3227043585781343946,18177613525604640963,1935091211023949859,7980627789860028720,4192793677772536381,3473595495249047555,15002339942950366471,1123995541530685950,11259547462490190374,17298200463819210031,11475724225758961545,1223940667010402761,3429808848774922052,17978340014092778460,16355560725243972864,9291224293348275277,68715022622178207,89802660600148031,4413792298058341211]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w16,w14,w1,w13,w0],[w16,w10,w14,w1,w3],[w3,w0,w59,w2],[w11,w19,w14,w3,w2],[w11,w19,w14,w2],[w19,w14,w13,w0,w2],[w18,w19,w14,w0,w2],[w10,w19,w14,w3,w2],[w14,w1,w3,w15,w2],[w11,w1,w100,w2],[w11,w14,w64,w1,w2],[w21,w14,w1,w2],[w11,w14,w1,w2,w95],[w11,w14,w1,w15,w2],[w14,w1,w15,w2],[w1,w3,w60,w0,w2],[w1,w13,w60,w0,w2],[w1,w60,w0,w2],[w10,w14,w1,w13,w2],[w367,w1,w3,w0,w2],[w14,w204,w3,w0,w2],[w14,w1,w3,w156,w2],[w1,w108,w0,w2],[w14,w1,w22,w2],[w10,w18,w14,w1,w2],[w10,w1,w168,w3,w2],[w33,w10,w14,w3,w2],[w70,w10,w14,w3,w2],[w21,w10,w14,w1,w2],[w31,w10,w14,w1,w2],[w3,w0,w61,w2],[w16,w0,w17,w7,w2],[w16,w11,w0,w17,w2],[w16,w13,w3,w0,w17],[w16,w13,w0,w17],[w16,w10,w3,w0,w17],[w1,w17,w7,w2,w35],[w1,w0,w39,w7,w2],[w1,w0,w17,w6,w2],[w64,w3,w0,w17,w2],[w11,w64,w0,w17,w2],[w21,w1,w0,w17,w2],[w1,w0,w15,w17,w2],[w11,w1,w0,w39,w2],[w62,w3,w0,w17,w2],[w1,w3,w17,w12,w2],[w266,w1,w3,w0,w2],[w1,w13,w3,w0,w39],[w62,w13,w0,w17,w2],[w1,w13,w17,w12,w2],[w1,w0,w17,w12,w2],[w1,w17,w12,w2],[w83,w1,w13,w17,w2],[w266,w1,w13,w0,w2],[w1,w13,w0,w39,w2],[w1,w13,w0,w39],[w1,w3,w0,w368,w2],[w89,w1,w3,w0,w39],[w1,w0,w22,w17,w2],[w18,w1,w0,w39,w2],[w24,w3,w0,w17,w2],[w1,w133,w0,w17,w2],[w1,w3,w0,w39,w35],[w1,w3,w0,w27,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 456) (nx := s14_x_3) (decHints s14_P 323 [1083982191235562061,12286375831669545892,14815474951783229986,17993661669702892047,18288227754218403457,2000736971449649779,3700575643920980827,6569403513076709135,17930535645245810165,6890779103684988672,5904755589191261027,6582947588831835231,7345623599440157488,388425708436706645,17623136992320761947,8483232510516069136,13232128760433388023,6590806823850675575,13399530470300589915,10660221939513006913,17707924329871228827,12731745936568612251,12734978779927791600,18104336347099238944,13555773253473995735,10807583179284408319,1083988354847014207,13176142030431608741,12751620460156771600,15181834389315239487,10290583913091518710,3674950623247268959,4542159636889864441,2010286996535701516,8059739708244057941,17550521082295871984,3787428273509642225,6411390810918205780,13906657260273439897,15833846471529280655,102535618893558]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w49,w3,w0,w17,w2],[w10,w1,w3,w0,w39],[w8,w64,w3,w0,w2],[w8,w1,w3,w0,w369],[w8,w1,w3,w0,w155],[w8,w49,w3,w0,w2],[w8,w1,w3,w27,w2],[w33,w1,w3,w0,w109],[w33,w1,w3,w0,w29],[w33,w8,w11,w1,w2],[w33,w49,w3,w0,w2],[w33,w1,w3,w27,w2],[w33,w1,w0,w7,w2],[w33,w11,w1,w0,w2],[w33,w1,w13,w0,w2],[w33,w18,w1,w0,w2],[w8,w11,w1,w2,w109],[w8,w18,w1,w0,w109],[w8,w1,w370,w0,w2],[w8,w10,w1,w3,w109],[w8,w24,w3,w0,w2],[w8,w1,w371,w0,w2],[w8,w1,w3,w105,w2],[w157,w1,w3,w0,w29],[w157,w8,w11,w1,w2],[w16,w8,w3,w0,w29],[w8,w11,w1,w29,w2],[w8,w18,w1,w0,w29],[w8,w10,w1,w3,w29],[w26,w3,w0,w29,w2],[w9,w1,w3,w0,w29],[w16,w1,w3,w0,w29],[w1,w0,w29,w7,w2],[w11,w1,w0,w29,w2],[w1,w13,w0,w29,w2],[w1,w3,w0,w29,w178],[w18,w1,w3,w0,w29],[w18,w1,w0,w29,w2],[w18,w1,w0,w29],[w1,w3,w0,w29,w35],[w10,w1,w3,w0,w29],[w8,w11,w9,w1,w2],[w8,w9,w1,w13,w0],[w8,w10,w9,w1,w3],[w8,w3,w0,w59,w2],[w8,w46,w3,w2,w37],[w8,w0,w7,w2,w37],[w8,w11,w3,w2,w37],[w8,w11,w0,w2,w37],[w8,w11,w2,w37],[w8,w1,w203,w0,w2],[w16,w8,w11,w1,w2],[w16,w8,w1,w13,w0],[w16,w8,w10,w1,w3],[w16,w8,w46,w3,w2],[w16,w8,w0,w7,w2],[w16,w8,w11,w3,w2],[w16,w8,w11,w0,w2],[w16,w8,w11,w2],[w16,w8,w13,w3,w0],[w16,w8,w13,w0],[w16,w8,w10,w3,w0],[w16,w8,w10,w3],[w8,w1,w372,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 456) (nx := s14_x_3) (decHints s14_P 234 [17488234027721428747,5112552259031576614,2519151788738417395,3112819053550881291,3143881409245279599,8010570215932194609,10316474898904479990,2662805623110845174,1484946479129259798,1852439448410603023,13182036863021262806,18140368441858325162,11767772716869868952,12960718677236194831,4970370064301732121,11181715677166832402,5757563019830847926,2264588329249077685,1728977468867475192,9163527614494642022,17447491385374601906,4403097139095223792,1346356352696776495,17370840382120596399,7696897345056636173,18284540879830975734,9581460897869651783,17985864949543117695,18036703262336294413,11606233030885052743,17883789662827634911,4780511047]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_3 : List (List Nat) := [[w8,w143,w1,w3,w2],[w8,w10,w1,w7,w2],[w8,w1,w0,w6,w2],[w8,w1,w3,w15,w2],[w8,w11,w118,w0,w2],[w8,w11,w64,w0,w2],[w8,w21,w1,w0,w2],[w8,w1,w0,w15,w2],[w8,w11,w1,w2,w35],[w8,w11,w10,w1,w2],[w8,w11,w102,w1,w2],[w8,w11,w118,w2],[w8,w11,w64,w1,w2],[w8,w11,w64,w2],[w8,w21,w1,w2],[w8,w11,w1,w2,w95],[w8,w11,w1,w15,w2],[w8,w1,w15,w2],[w1,w3,w171,w0,w2],[w90,w1,w3,w0,w2],[w8,w62,w3,w0,w2],[w1,w13,w171,w0,w2],[w90,w1,w13,w0,w2],[w8,w13,w117,w0,w2],[w8,w62,w13,w0,w2],[w8,w1,w0,w12,w2],[w8,w1,w13,w20,w2],[w8,w10,w1,w13,w2],[w373,w1,w3,w0,w2],[w374,w1,w3,w0,w2],[w8,w1,w3,w156,w2],[w8,w1,w0,w22,w2],[w8,w1,w22,w2],[w8,w18,w1,w20,w2],[w8,w10,w18,w1,w2],[w8,w1,w3,w375,w2],[w8,w72,w1,w2],[w8,w1,w133,w0,w2],[w8,w10,w71,w3,w2],[w8,w10,w49,w3,w2],[w8,w21,w10,w1,w2],[w31,w8,w10,w1,w2],[w376,w1,w0,w2],[w147,w1,w57,w0,w2],[w158,w1,w57,w0,w2],[w1,w57,w13,w3,w0],[w1,w57,w13,w0,w2],[w1,w57,w13,w0],[w1,w57,w3,w0,w178],[w89,w1,w57,w3,w0],[w18,w1,w57,w3,w0],[w18,w1,w57,w0,w2],[w18,w1,w57,w0],[w147,w1,w57,w3,w0],[w147,w1,w57,w0],[w1,w57,w3,w377,w0],[w158,w1,w57,w3,w0],[w158,w1,w57,w0],[w378,w1,w57,w3,w0],[w9,w3,w0,w61,w2],[w30,w9,w13,w3,w0],[w30,w9,w13,w0,w2],[w30,w9,w13,w0],[w89,w30,w9,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_3 : LevelN true s14_T 4 s14_d_4_3 := levelStep_fast (nl := 456) (nx := s14_x_3) (decHints s14_P 290 [8282878062928285483,8859347166400018351,5850225329598228210,3024085989748345423,13287465302749263485,16084519890953054706,7112798860502809568,1372733730302517022,13126604418471293622,3110679958509271538,18406006063034971573,12637241207198433264,10312977022640059077,16082088128725317501,18356416988277699568,175374235658313485,194418879582896171,3128584276086400299,13412487848234498708,18234849544883650434,16090509964333379348,13748065655738726640,12759439589529873474,3147155083398872770,17909279678280890207,17491910081417109289,18117984809079479162,17510396618015726835,1161351955676940124,32935880865192693,5329059179413600117,5421020700498468343,6897112559674587029,17726695658163805682,16111855575093984124,135002564447171841,14996419419185191323,13515322135242734031]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_4 : List (List Nat) := [[w18,w30,w9,w0,w2],[w1,w3,w98,w0,w2],[w30,w1,w3,w12,w2],[w1,w13,w98,w0,w2],[w1,w98,w0,w2],[w30,w1,w13,w12,w2],[w30,w1,w12,w2],[w379,w1,w3,w0,w2],[w30,w204,w3,w0,w2],[w144,w1,w0,w2],[w62,w9,w3,w0,w2],[w9,w1,w3,w104,w2],[w380,w9,w1,w3,w2],[w26,w9,w3,w0,w2],[w381,w9,w1,w0,w2],[w114,w1,w3,w27,w2],[w114,w9,w1,w13,w0],[w9,w1,w27,w7,w2],[w9,w1,w13,w0,w27],[w10,w9,w1,w3,w27],[w24,w3,w0,w27,w2],[w1,w3,w27,w7,w2],[w1,w0,w27,w7,w2],[w1,w27,w7,w2],[w11,w1,w0,w27,w2],[w82,w1,w3,w27,w2],[w1,w13,w0,w27,w2],[w18,w1,w0,w27,w2],[w1,w3,w20,w27,w2],[w10,w1,w3,w27,w2],[w49,w9,w3,w0,w2],[w33,w77,w1,w3,w2],[w33,w9,w1,w13,w0],[w382,w9,w1,w0,w2],[w77,w9,w1,w7,w2],[w77,w9,w1,w13,w0],[w10,w77,w9,w1,w3],[w1,w3,w383,w0,w2],[w384,w1,w3,w0,w2],[w11,w9,w1,w0,w2],[w143,w9,w1,w3,w0],[w9,w1,w0,w7,w35],[w10,w9,w1,w0,w7],[w9,w1,w0,w6,w2],[w9,w1,w0,w6],[w1,w172,w3,w0,w2],[w119,w1,w3,w0,w2],[w64,w9,w3,w0,w2],[w11,w1,w172,w0,w2],[w11,w119,w1,w0,w2],[w11,w9,w118,w0,w2],[w11,w64,w9,w0,w2],[w21,w9,w1,w0,w2],[w21,w9,w1,w0],[w9,w1,w0,w15,w2],[w11,w9,w1,w0,w35],[w11,w10,w9,w1,w0],[w9,w1,w3,w0,w12],[w9,w13,w117,w0,w2],[w62,w9,w13,w0,w2],[w9,w1,w0,w12,w2],[w9,w1,w13,w20,w0],[w10,w9,w1,w13,w0],[w9,w1,w13,w131,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_4 : LevelN true s14_T 4 s14_d_4_4 := levelStep_fast (nl := 456) (nx := s14_x_3) (decHints s14_P 264 [3485819048540836319,17856610850025116127,16110874785220632605,16092206553609664513,134844234706465553,6148081174594284892,14955597919705298383,4620753767583784441,17869006823065874483,653548865508282653,12462511094498540347,10069198499858878943,12662975300820971323,2158380632052646650,2157471281482498082,16091957338166124354,2157239406134425121,2440847772675596162,18137223902726856187,14937351308354507293,4332990310744448842,1377535030438599604,17712854908075486383,2158265673226396445,4268017459386105107,1161764924153901579,13898589564214227259,3432338800387288305,2158967906076138994,12691024031880699763,17559539004303340035,12718362917183660829,13259145837823200003,2158436987021779188,6967415224483262448,16070034412528144699,10157255560630848561,5745743956218326811,1221948616853403836,19067944847326639]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_5 : List (List Nat) := [[w9,w13,w117,w0],[w62,w9,w1,w13,w0],[w62,w9,w13,w0],[w9,w1,w13,w0,w12],[w9,w1,w0,w12],[w83,w9,w1,w13,w0],[w9,w1,w385,w3,w0],[w9,w1,w13,w0],[w9,w1,w3,w0,w156],[w9,w1,w0,w22,w2],[w10,w18,w9,w1,w0],[w72,w9,w1,w0,w2],[w10,w9,w1,w3,w0],[w386,w9,w1,w3,w0],[w9,w1,w133,w0],[w10,w9,w71,w3,w0],[w10,w49,w9,w3,w0],[w21,w10,w9,w1,w0],[w31,w10,w9,w1,w0],[w113,w3,w0,w2,w37],[w387,w1,w3,w0,w2],[w48,w1,w46,w3,w2],[w48,w1,w0,w7,w2],[w48,w1,w7,w2],[w1,w0,w103,w2],[w1,w3,w0,w15,w37],[w1,w3,w0,w97,w2],[w11,w48,w1,w3,w2],[w11,w1,w0,w15,w37],[w1,w0,w15,w37],[w11,w1,w0,w97,w2],[w1,w0,w97,w2],[w11,w48,w1,w0,w2],[w11,w48,w1,w2],[w1,w0,w388,w2],[w134,w48,w1,w0,w2],[w135,w48,w1,w0,w2],[w48,w1,w3,w7,w2],[w48,w82,w1,w3,w2],[w134,w48,w1,w3,w2],[w134,w48,w1,w2],[w48,w1,w3,w389,w2],[w135,w48,w1,w3,w2],[w135,w48,w1,w2],[w48,w1,w390,w3,w2],[w1,w0,w173,w2],[w1,w0,w105,w7,w2],[w11,w1,w0,w105,w2],[w1,w0,w105,w391,w2],[w254,w1,w0,w105,w2],[w1,w392,w3,w0,w2],[w16,w113,w3,w0,w2],[w16,w143,w1,w3,w0],[w1,w0,w68,w2],[w16,w10,w1,w0,w7],[w16,w1,w0,w6],[w63,w1,w3,w0,w2],[w11,w63,w1,w0,w2],[w63,w1,w0,w2],[w16,w21,w1,w0],[w16,w11,w10,w1,w0],[w16,w1,w3,w0,w12],[w1,w13,w115,w0],[w16,w62,w1,w13,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_5 : LevelN true s14_T 4 s14_d_4_5 := levelStep_fast (nl := 456) (nx := s14_x_3) (decHints s14_P 336 [296667563264258527,4916683690170466783,13704980487279858617,17528536674486984179,1953220371341623325,16080380986396639183,6061275344455726353,17302717427912950239,10724112719956672797,15057569006543417375,17823548834066333231,17600642472936684416,18351951886220910441,15776316485779829789,17563809145056914165,7135429146821228377,17776184602515237638,4746512594198293448,5713911369496458045,16437562711379025397,17608875553392004867,9841193665181241335,9462590561079074296,7142585812670239199,2158128466912235366,3702330388693123157,6998505311621318763,5899551904471889590,6340577752603821569,18084333075290305919,13139240365488233259,2159566041266958769,5899437554911608981,12696522170473414714,1944604463787428612,1385791329019108123,16107998672766849503,13353089271363385937,12915408036941726897,4247597964087724036,13318584426361380744,4679720171798339060,5899513177287226639,17632801737416854301,4903872430960010525,13713987785878265675,4]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_6 : List (List Nat) := [[w16,w1,w13,w0,w12],[w16,w1,w0,w12],[w16,w83,w1,w13,w0],[w10,w170,w1,w3,w0],[w16,w33,w10,w3,w0],[w16,w70,w10,w3,w0],[w16,w21,w10,w1,w0],[w16,w31,w10,w1,w0],[w1,w46,w3,w47,w2],[w1,w0,w47,w7,w2],[w11,w1,w3,w47,w2],[w11,w1,w0,w47,w2],[w11,w1,w47,w2],[w1,w13,w0,w47,w2],[w18,w1,w0,w47,w2],[w1,w3,w20,w47,w2],[w10,w1,w3,w47,w2],[w1,w3,w393,w0,w2],[w19,w1,w0,w6,w2],[w267,w1,w3,w0,w2],[w19,w64,w3,w0,w2],[w19,w1,w3,w0,w15],[w11,w267,w1,w0,w2],[w11,w19,w64,w0,w2],[w21,w19,w1,w0,w2],[w11,w19,w1,w0,w95],[w11,w19,w1,w0,w15],[w19,w1,w0,w15,w2],[w19,w1,w0,w15],[w62,w19,w3,w0,w2],[w62,w19,w13,w0,w2],[w19,w1,w0,w12,w2],[w19,w1,w0,w22,w2],[w18,w19,w1,w20,w0],[w26,w19,w3,w0,w2],[w72,w19,w1,w0,w2],[w19,w49,w3,w0,w2],[w1,w3,w258,w0,w2],[w1,w0,w15,w2],[w394,w1,w3,w0,w2],[w24,w1,w0,w7,w2],[w24,w0,w7,w2],[w80,w0,w7,w2],[w1,w0,w6,w35],[w1,w0,w12,w2],[w49,w1,w0,w7,w2],[w21,w10,w1,w0,w2],[w10,w1,w0,w6,w2],[w10,w1,w0,w6],[w42,w1,w0,w6,w2],[w1,w0,w6,w55,w2],[w23,w1,w0,w6,w2],[w86,w1,w0,w6,w2],[w1,w0,w6,w12,w2],[w21,w1,w0,w6,w2],[w197,w1,w3,w0,w2],[w73,w1,w3,w0,w2],[w1,w3,w0,w15,w35],[w10,w1,w3,w0,w15],[w11,w24,w3,w0,w2],[w11,w80,w3,w0,w2],[w1,w118,w0,w15,w2],[w11,w1,w129,w0,w2],[w11,w1,w129,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_6 : LevelN true s14_T 4 s14_d_4_6 := levelStep_fast (nl := 456) (nx := s14_x_3) (decHints s14_P 282 [8006866882675391551,13119512840115295728,1947276848280761524,1504447540020247135,12230441639727725498,2157705009242005983,8170056759990271782,3934845142520690763,8511229791354363379,18041947418063347507,14275832364410189341,7052399291205095924,1422044605031059966,17955683909416394224,13358203792157553937,18402234774072631539,4574357457801881117,6874214804062412420,3971600234783907324,2158475325603706175,4253493575774494551,1287750149549289951,3424738994573240311,10889131914327724793,16581683385842137151,3426895887051303345,15129232376406176569,795767271328964363,16076679818438029503,8205389993828531825,1997097900834927039,12718692364638384607,121631647775584698,9358225067612511056,2518949370172742450,17847575330050703839,2158567034948237341,2158775761090240344,2159337341598155624,4043652299080305555,16069688453180343100,13768349139139344513,9358470258811330368,829189559190756858,9358263850232831803,107393980]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_7 : List (List Nat) := [[w174,w11,w1,w0],[w64,w1,w0,w15,w2],[w11,w197,w1,w0,w2],[w11,w252,w1,w0,w2],[w11,w10,w1,w0,w95],[w73,w11,w1,w0,w2],[w11,w1,w0,w15,w35],[w11,w10,w1,w0,w15],[w119,w1,w0,w15,w2],[w1,w0,w15,w175,w2],[w73,w1,w0,w15,w2],[w198,w1,w0,w15,w2],[w1,w0,w15,w22,w2],[w1,w0,w15,w35],[w10,w1,w0,w15,w2],[w10,w1,w0,w15],[w11,w24,w1,w0,w2],[w11,w24,w0,w2],[w11,w80,w0,w2],[w11,w49,w1,w0,w2],[w1,w3,w0,w160,w2],[w40,w1,w3,w0,w2],[w1,w3,w20,w12,w2],[w10,w1,w3,w12,w2],[w13,w3,w0,w51,w2],[w26,w13,w3,w0,w2],[w1,w117,w0,w12,w2],[w1,w13,w176,w2],[w74,w1,w13,w0,w2],[w74,w1,w13,w2],[w1,w13,w0,w160,w2],[w62,w1,w0,w12,w2],[w40,w1,w13,w0,w2],[w1,w13,w20,w12,w2],[w10,w1,w13,w12,w2],[w40,w1,w0,w12,w2],[w1,w0,w12,w199,w2],[w90,w1,w0,w12,w2],[w132,w1,w0,w12,w2],[w1,w20,w12,w2],[w10,w1,w0,w12,w2],[w10,w1,w12,w2],[w256,w1,w13,w0,w2],[w10,w83,w1,w13,w2],[w13,w0,w51,w2],[w26,w1,w13,w0,w2],[w26,w13,w0,w2],[w49,w1,w13,w0,w2],[w1,w3,w0,w260,w2],[w395,w1,w3,w0,w2],[w96,w1,w0,w22,w2],[w1,w0,w22,w261,w2],[w262,w1,w0,w22,w2],[w130,w1,w0,w22,w2],[w1,w20,w22,w2],[w10,w1,w0,w22,w2],[w10,w1,w22,w2],[w21,w1,w0,w22,w2],[w18,w0,w51,w2],[w26,w18,w1,w0,w2],[w26,w18,w0,w2],[w18,w49,w1,w0,w2],[w18,w3,w0,w51,w2],[w26,w3,w65,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_7 : LevelN true s14_T 4 s14_d_4_7 := levelStep_fast (nl := 456) (nx := s14_x_3) (decHints s14_P 331 [3239889592954172600,4178638826303840479,89183715748879862,5451640267733054303,17379424505163804895,3390634098323085341,656953074203460063,16075913278431102984,2160463242957469297,16107131940468108313,6421561823247434641,10114918865525452853,799152667482877959,10511132734234818191,2159627476666384567,17366110950140016872,10511220699776954386,12186161806669066249,14212219955041767903,4746727065776402867,12876845797900769681,18424993093043953138,13069325031736146205,17491705199129594097,4828985395685049373,13060965697616568144,2157703349793332725,11664129876027367417,16097023896064095219,11664135386189223073,17843789125580233558,4043653837441269762,729010576208027397,10771081847205666293,17679595148561675417,17350948803115137309,16090502803080059421,2159577707528977057,15716989906521808826,11664173269882826975,13796902663450910590,17831724595879062385,16106454655620661200,16102339756640989841,18080296604211305105,16101127192913286941,2159382258395873185,12816992278338597691,173743604]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_8 : List (List Nat) := [[w26,w44,w3,w0,w2],[w396,w26,w3,w0,w2],[w26,w3,w397,w0,w2],[w268,w26,w3,w0,w2],[w26,w398,w3,w0,w2],[w33,w26,w3,w0,w2],[w26,w18,w3,w0,w2],[w24,w3,w65,w0,w2],[w44,w24,w3,w0,w2],[w399,w24,w3,w0,w2],[w24,w3,w400,w0,w2],[w269,w24,w3,w0,w2],[w401,w24,w3,w0,w2],[w33,w24,w3,w0,w2],[w24,w3,w0,w7,w2],[w80,w3,w0,w7,w2],[w10,w101,w1,w3],[w10,w85,w1,w3],[w36,w33,w10,w1,w3],[w36,w10,w1,w71,w3],[w36,w70,w10,w1,w3],[w36,w10,w49,w1,w3],[w36,w21,w10,w1,w3],[w36,w21,w10,w1],[w36,w10,w1,w3,w402],[w36,w31,w10,w1,w3],[w36,w31,w10,w1],[w36,w10,w1,w145,w3],[w36,w10,w1,w3,w65],[w36,w10,w44,w1,w3],[w33,w71,w3,w0,w2],[w33,w21,w1,w0,w2],[w31,w33,w1,w0,w2],[w21,w1,w71,w0,w2],[w31,w1,w71,w0,w2],[w10,w263,w1,w0,w2],[w70,w49,w3,w0,w2],[w70,w21,w1,w0,w2],[w31,w70,w1,w0,w2],[w21,w49,w1,w0,w2],[w31,w49,w1,w0,w2],[w10,w200,w1,w0,w2],[w49,w1,w264,w0,w2],[w200,w49,w1,w0,w2],[w21,w10,w1,w12,w2],[w21,w10,w1,w0,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_8 : LevelN true s14_T 4 s14_d_4_8 := levelStep_fast (nl := 456) (nx := s14_x_3) (decHints s14_P 158 [2158545693133889440,10024441719722670715,2159953067833368049,2157418541700023467,8727402610768863179,16138400727190859967,2157437389245382321,17429278132225040156,9181746681658428445,12402343559922720247,18424753618318770655,16094732717253582713,15122924815383466177,2159956309787352562,2157718864222089565,15122961233584709485,18145529941618073081,6251523275780115741,15122907192227971551,17086084673224957814,17564565726054830559,10096496221379884411,16275760692284481301,13773729476368014834,16131262874184044789,1006151955776402657,6781845674359959519,2158017927984183067,4595343082692615998,6781846895631670777,15123021706738748251,3470056449907760630,16099838636893009691,10240610546208421857,80]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := (((s14_d_4_0 ++ s14_d_4_1) ++ (s14_d_4_2 ++ s14_d_4_3)) ++ ((s14_d_4_4 ++ s14_d_4_5) ++ (s14_d_4_6 ++ (s14_d_4_7 ++ s14_d_4_8))))
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append (LevelN_append (LevelN_append s14_l_4_0 s14_l_4_1) (LevelN_append s14_l_4_2 s14_l_4_3)) (LevelN_append (LevelN_append s14_l_4_4 s14_l_4_5) (LevelN_append s14_l_4_6 (LevelN_append s14_l_4_7 s14_l_4_8))))
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 558 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w1,w3,w0,w146,w2],[w128,w1,w3,w0,w2],[w54,w14,w1,w3,w0,w2],[w8,w54,w1,w3,w0,w2],[w54,w9,w1,w3,w0,w2],[w16,w54,w1,w3,w0,w2],[w54,w1,w3,w20,w0,w2],[w54,w1,w3,w0,w2,w35],[w36,w54,w1,w3,w0,w2],[w10,w54,w1,w3,w0,w2],[w1,w3,w0,w201,w2],[w1,w202,w3,w0,w2],[w93,w1,w3,w20,w0,w2],[w93,w1,w3,w0,w2,w35],[w36,w93,w1,w3,w0,w2],[w10,w93,w1,w3,w0,w2],[w8,w1,w3,w0,w2],[w153,w1,w0,w2],[w69,w1,w3,w0,w2],[w14,w9,w1,w3,w0,w2],[w14,w9,w3,w0,w2],[w16,w14,w1,w3,w0,w2],[w19,w14,w3,w0,w2],[w11,w14,w1,w3,w2],[w11,w14,w1,w2],[w14,w1,w13,w3,w0,w2],[w14,w1,w13,w0,w2],[w89,w14,w1,w3,w0,w2],[w18,w14,w1,w0,w2],[w10,w14,w1,w3,w2],[w16,w3,w0,w17,w2],[w1,w0,w17,w7,w2],[w11,w1,w3,w0,w17,w2],[w11,w1,w0,w17,w2],[w1,w13,w3,w0,w17,w2],[w1,w13,w0,w17,w2],[w89,w1,w3,w0,w17,w2],[w18,w1,w0,w17,w2],[w1,w3,w0,w17,w2,w35],[w10,w1,w3,w0,w17,w2],[w1,w3,w0,w39,w2],[w403,w8,w1,w3,w0,w2],[w8,w1,w404,w3,w0,w2],[w33,w8,w1,w3,w0,w2],[w33,w1,w3,w0,w2],[w8,w1,w3,w0,w2,w109],[w157,w8,w1,w3,w0,w2],[w8,w1,w3,w0,w29,w2],[w1,w3,w0,w29,w2],[w8,w9,w1,w3,w0,w2],[w8,w3,w0,w2,w37],[w16,w8,w1,w3,w0,w2],[w16,w8,w3,w0,w2],[w8,w1,w46,w3,w2],[w8,w1,w0,w7,w2],[w8,w11,w1,w3,w0,w2],[w8,w11,w1,w3,w2],[w8,w11,w1,w0,w2],[w8,w11,w1,w2],[w8,w1,w13,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 558) (nx := s14_x_4) (decHints s14_P 1125 [25898112648400988,7782321324087952160,14060293166788303756,13856450290058863412,3515971331491679943,217070374984166704,4252379100423041484,11740966892783993648,4618089828341502992,3464973468904324816,1138336550991698112,2163891875623402800,14132052067438573491,2171618095989576441,2409701507532894976,11466181751885138098,10178193565675548968,14191458338375070274,175913610366616353,3675519002025925059,1270545170459177504,16154677377134293371,16497215214775709747,9173026409241024502,1234287577953939466,1293372703620791855,4603511033389035841,820201864152883728,17344559198710576196,13195277575662734144,1138605845095878896,1462847715652198586,9159373192853130251,11180255842358792009,3006628505377775711,17464848398652388418,1306340029826883381,1374496289108391345,6563423746005929051,6585865270471711500,8499906028852591135,1149809754108926271,3459199852342598761,852600960253959939,4923929751556430837,17455877474617760671,914781971961569139,9651795410920142092,17801662512151770101,887480757708178391,13776305036591854862,9205910993242126207,17707378756813602590,1230343689255673777,9508294205691072788,12762000385743517023,13505645427393634091,13525993800681111103,13098087371831841314,3873589316259878358,6685020465037016835,8876648038084380914,10367835011416905206,2375115606351503633,2251639241809882719,5593290624253620768,18138697566061659897,2297385084635750371,17986204582143789327,8007973619907268424,6634635430818413489,15563173371404105155,12989348876170034032,17708769190519176127,16282042220758103248,17379667347801041756,13484388290187174916,10365583211821529074,12768533111846689012,18212925444772057342,2412525508734914406,5726028632929399851,16208511154827265778,8046255828759802671,3070689065106079194,2048992334064847601,17625113941544337074,1344590911122919336,11225488279455726479,18038308620052603291,572804942434466402,2387462993599856015,1449805803101352095,5760369193376871435,17320599730247599351,12261880664453369714,16938392937625135650,2460706205190041467,12295127843558062671,1007320853268011681,1007347124393525117,15050782171561050045,2535823518228987822,1301394159552131826,3465151678648541407,7716441989392562099,17848271069886774033,3677105399173673248,3609548314260812546,3112967246594511411,13033662697674842667,12877391686488537010,10219055751683879607,2085583398209844984,15050809988292351919,13694868890890456858,17343229059960354739,17491102302838476596,16085154445760912909,17505737076060106992,485559703547082480,16077906745828307167,2164812530054640]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w8,w1,w13,w0,w2],[w89,w8,w1,w3,w0,w2],[w8,w18,w1,w0,w2],[w8,w1,w3,w20,w2],[w8,w1,w3,w0,w2,w35],[w8,w10,w1,w3,w0,w2],[w8,w10,w1,w3,w2],[w405,w1,w0,w2],[w1,w3,w0,w406],[w1,w57,w3,w0,w2],[w1,w57,w3,w0],[w30,w9,w3,w0,w2],[w30,w1,w13,w3,w0,w2],[w30,w1,w13,w0,w2],[w89,w30,w1,w3,w0,w2],[w18,w30,w1,w0,w2],[w230,w9,w1,w3,w0,w2],[w231,w9,w1,w3,w0,w2],[w114,w9,w1,w3,w0,w2],[w9,w1,w3,w0,w27,w2],[w1,w3,w0,w27,w2],[w33,w9,w1,w3,w0,w2],[w77,w9,w1,w3,w0,w2],[w9,w1,w46,w3,w0,w2],[w9,w1,w0,w7,w2],[w11,w9,w1,w3,w0,w2],[w11,w9,w1,w0,w2],[w9,w1,w13,w3,w0,w2],[w9,w1,w13,w3,w0],[w9,w1,w13,w0,w2],[w9,w1,w13,w0],[w89,w9,w1,w3,w0],[w18,w9,w1,w0,w2],[w9,w1,w3,w20,w0,w2],[w9,w1,w3,w0,w35],[w10,w9,w1,w3,w0,w2],[w10,w9,w1,w3,w0],[w1,w46,w3,w0,w2,w37],[w1,w0,w7,w2,w37],[w11,w1,w3,w0,w2,w37],[w11,w1,w0,w2,w37],[w1,w407,w0,w2],[w1,w3,w106,w2],[w48,w1,w3,w0,w2],[w48,w1,w3,w2],[w9,w1,w3,w0,w2],[w1,w203,w0,w2],[w1,w3,w0,w105,w2],[w16,w1,w46,w3,w0,w2],[w16,w1,w0,w7,w2],[w16,w11,w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 558) (nx := s14_x_4) (decHints s14_P 1021 [3429777880187269205,11461090340145460293,13006295323202509205,8879394012431060466,1004530375872012155,3655258029546991839,8033679543614274427,16699223276512035915,8921885609247599856,17371685150653938683,1272866270911479837,11167784542907789611,10349908470902567153,12902667110189289256,12812592446340080686,2383142434722864919,18198839714299061284,11469415872840278652,11504532183282884083,2172036631941267361,9091362331107197696,4472604678611149281,54076146016195556,1234582302790524403,2157243875014343119,1287802023136321297,1287957071174639092,10456786665471024630,18163544134545898191,795767435162690257,18289024614556961570,2459492203018309612,2440894896354112256,2158387364430679315,2158706646199588178,18063821098932363248,6278544916559665628,16078422561236504789,4525872563062266145,15496095578367850253,8377952102215274704,17869007136801165791,18168048327888993276,12700770732485693981,18384220945133777848,14626479042570530786,16078728021003935247,17343431589981188913,13477906046906534722,3593717600186654651,17510850985467256312,18280076797203832722,5760981269816206109,17384421245402877861,16073982870729466930,17600594233674215489,794216161648595997,1279501377405404831,17884321280781595103,13309043656993398694,12805625693852447942,12978809731063346865,10055363818286079883,2158055580896599536,4290648346462534405,5899709945932017723,5899499507401694707,16075747655606294517,10444057883608734001,16106312587047649039,2440704926510418257,12948468169634956363,4261447250501405496,16088209134922206091,308694180345133649,2158514305017794611,10584773022668939189,2158503319108932063,16085525601550550245,16074224427541934177,10643204245754344241,12925857760334143967,13677316961359303667,6337608532602789363,10034626221046129119,18217962386824753439,17922268474692570092,17817385767795402269,18228899276790809373,3364781978771502148,7052508423982816687,2157527989513166332,18351926736090871014,9170725349745198365,2161501180564532038,16087771692815846229,17375486891345706833,2818674413180946205,1289220501246672699,13123226892158382559,16119541885987406832,2451773441357850961,17777521782002381279,15450526970866789268,17777803257040694033,8205394818878899997,2158467890256485689,132908652535357607,2159618759474483971,2157330190821095639,12625830998439753463,1737810431778383970,2157237288548441590,6782953408609509432,2167326800934486561,6349498232197738978,8205345358689214515,9736210037896388086,2157929966646194367,2159618816607511672,9358400989595557784,2658388364093824508,2355982849123877680,4692549285941290018,10641888542818991940,14039561398125028,16943906907954996272,2158069272968437234,2395425730123989785,2157790488136904722,5429403761859682121,13961471072293456667,15471713957313196849,14419236739728799185,10511149864411066801,3675018186794844616,1324575525651632]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w16,w11,w1,w0,w2],[w16,w1,w13,w3,w0],[w16,w1,w13,w0],[w16,w10,w1,w3,w0],[w1,w3,w0,w47,w2],[w19,w1,w46,w3,w0,w2],[w19,w1,w0,w7,w2],[w11,w19,w1,w3,w0,w2],[w11,w19,w1,w0,w2],[w19,w1,w13,w3,w0,w2],[w19,w1,w13,w0,w2],[w18,w19,w1,w0,w2],[w19,w1,w3,w20,w0,w2],[w10,w19,w1,w3,w0,w2],[w113,w1,w3,w0,w2],[w11,w1,w0,w2],[w143,w1,w3,w0,w2],[w1,w0,w7,w2,w35],[w10,w1,w0,w7,w2],[w1,w0,w6,w2],[w64,w1,w3,w0,w2],[w1,w3,w0,w15,w2],[w11,w1,w3,w0,w2,w35],[w11,w10,w1,w3,w0,w2],[w11,w1,w118,w0,w2],[w11,w64,w1,w0,w2],[w21,w1,w0,w2],[w11,w1,w0,w2,w95],[w11,w1,w0,w15,w2],[w1,w0,w15,w2],[w11,w1,w0,w2,w35],[w11,w10,w1,w0,w2],[w62,w1,w3,w0,w2],[w1,w3,w0,w12,w2],[w1,w13,w3,w20,w0,w2],[w10,w1,w13,w3,w0,w2],[w1,w13,w117,w0,w2],[w62,w1,w13,w0,w2],[w1,w13,w0,w12,w2],[w1,w0,w12,w2],[w83,w1,w13,w0,w2],[w1,w13,w20,w0,w2],[w10,w1,w13,w0,w2],[w204,w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 558) (nx := s14_x_4) (decHints s14_P 1139 [38484135241703296,2046349508122601976,12753569944968907548,7389229272731089487,4842567880455470984,13793763817811550787,5412283641598178381,16499251644750316572,17974979577232987313,1881929295924080611,4873421651673522655,1446012024936243679,11664084036588249567,17601396249044186295,17005258899629760387,3004431582786720223,2160216953013008990,3472515135030026170,12817001522160116191,3106906409382267888,1285415520927080194,7731611062180159967,1949613664144956299,5412748736392459462,3488915271666496032,16070181984594419459,17637442706972477361,16121512253666073373,11664148654303607985,13144307542057950716,229687096475264505,229758678148706955,16109691741982563829,873122478245150641,14177389640239657439,16101569662241480180,18157183241168076705,16074082798723264996,16090406251190685873,16078672082948191425,9157154278091912641,3612734830779061750,16073629009421026719,2163891665542968433,1301291903600165683,16078512515069798047,3536173683062081729,2159829922838606080,12617976824546066777,13457282471236071870,1423625794021142966,14708177712412957457,1386035800773955132,1278672509543884529,17370853476148445727,1923451685540323178,13454151338584772891,3251024152902786906,17713184331732865503,2157701122899297309,8788442479972179849,6683868630402014709,3678315009402467775,16088252178328920064,17388126513186736337,54044044621186333,2158597371509877804,16115882719423886068,12437687347447473,3543207195812506672,8931764773234130737,4385694583818760240,851707283455946800,58652768643756083,1008735287973433823,1384347907688357838,16106667640578973174,16069056639891694049,1382819566101463777,15418670625907576751,2161412119784710367,17295967982722342725,6025566704224040311,2157997763776041439,9223402755030615451,16105137111131717504,16275875489734589105,16073014875839992597,6845612173241877217,7413452132400958967,16082690424048546271,10345884350756550625,18005918469964397297,16126860283323854365,18208580571324450641,8299135611159698205,17428928487614193144,17905782121628958720,3238431386679438877,17428791958784463327,9331987564090386530,1924069689271644177,2159724370797130271,5700983654838296574,1423019963129470488,17365883675350143256,126155915803975453,18095990377101090560,271271629065874205,14926883955886915391,4323711957238669091,14051287750007832576,16104623709192469507,17428824033927969009,14052076907801019146,1797462931080949826,10308168900667245739,17945034039785496057,11309065713135697693,4844007267149749753,14987731023167501385,235324204297428052,7052530423702683657,729006316395503090,17301703869222334943,2161339693581451037,7052519160697511778,270304294519578100,5999976690990722544,2440769513641803679,6930464794277326327,13069973700029645535,213164228473265,16109426397855886837,5997758634822334978,4827992873767198553,4187774128744242996,10790675237938659408,206987474320240117,3480809583428891999,206974280170229813,5977734955437049176,4229724620792717209,16127124159091524611,16109426388852756305,4993009857413118466,12614914544405315614,10528844590769975832,67144516]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w1,w13,w0,w2],[w1,w3,w0,w156,w2],[w1,w0,w22,w2],[w18,w1,w20,w0,w2],[w10,w18,w1,w0,w2],[w3,w0,w51,w2],[w26,w1,w3,w0,w2],[w26,w3,w0,w2],[w72,w1,w0,w2],[w10,w1,w3,w0,w2],[w24,w1,w3,w0,w2],[w24,w3,w0,w2],[w80,w3,w0,w2],[w1,w133,w0,w2],[w101,w1,w3,w0,w2],[w1,w408,w0,w2],[w36,w10,w1,w3],[w33,w10,w1,w3,w0,w2],[w10,w1,w71,w3,w0,w2],[w70,w10,w1,w3,w0,w2],[w10,w49,w1,w3,w0,w2],[w49,w1,w3,w0,w2],[w21,w10,w1,w3,w0,w2],[w21,w10,w1,w0,w2],[w31,w10,w1,w0,w2],[w10,w1,w145,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 558) (nx := s14_x_4) (decHints s14_P 534 [136253629938618848,12966395710676171248,2157939944007267791,1032655641183382,17658457128140014595,3543760130404699922,17731480222667379423,17812635659929167389,10461290269393842477,725888198462267871,17810614114788012739,3312392526826860845,17833430850525650865,13195062316365640858,13814742379505824570,1359993935075814911,11511750466380836344,16302487374036082164,18139299744204135921,2441300827732701485,2516124749813256478,17375695512803159965,1423664881599635793,3310458068485025265,2512799882216136482,16277973494633799189,3313152902762012147,3473366295013154674,17388431085984543712,16942001671125911069,4626229464922017058,4702902905360937441,3365085161917268241,2512870250960068882,16432378248807822585,16077360226853723633,3313561770000251426,16432476352321358802,2160252138862538929,13538557430546423757,15933167866795470329,3409753225903206879,2184071955867508210,2180586657966169856,1235184843437060113,86376813429002564,3459612237793190174,17501308307210579968,3665704894161031981,8299560386669260276,18028718081541944031,15217100037166183213,9215242188034552543,16070019919713086962,3687873745479004482,3310782202910814943,12989189496950476596,17636073339572458522,3311908102935015940,2680450375101276020,3312471052888439151,2158372224440970132,13362007668407000960,883513888048602894,17838572242696553504,16135304506318517021,16086315668020786417,3310334480217929969,207117401709063027,18311071223131418105,17456760314685092319,15273211053557638189,6365734578117540047,16116978026520194552,7779334674948421650,17817048491033182943,16115553779136042029,1979510016303823361,17446851513835975095,49965]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := ((s14_d_5_0 ++ s14_d_5_1) ++ (s14_d_5_2 ++ s14_d_5_3))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append s14_l_5_0 s14_l_5_1) (LevelN_append s14_l_5_2 s14_l_5_3))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 181 = s14_d_5.length := by decide +kernel
def s14_d_6 : List (List Nat) := [[w54,w1,w3,w0,w2],[w93,w1,w3,w0,w2],[w14,w1,w3,w0,w2],[w1,w3,w0,w17,w2],[w8,w1,w3,w0,w2],[w30,w1,w3,w0,w2],[w9,w1,w3,w0,w2],[w1,w3,w0,w2,w37],[w16,w1,w3,w0,w2],[w19,w1,w3,w0,w2],[w1,w46,w3,w0,w2],[w1,w0,w7,w2],[w11,w1,w3,w0,w2],[w11,w1,w0,w2],[w1,w13,w3,w0,w2],[w1,w13,w0,w2],[w89,w1,w3,w0,w2],[w18,w1,w0,w2],[w1,w3,w20,w0,w2],[w1,w3,w0,w2,w35],[w36,w1,w3,w0,w2],[w10,w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 181) (nx := s14_x_5) (decHints s14_P 954 [4503792901104099,10098972786987892800,16357971177802313138,2464065154254883537,3396316797994151090,229716797772673594,1252268014866461155,14046746140776399357,2793391827088118306,3255992725741380108,1157170923265861391,13038142606181267615,1222975873867903713,3603471096218606610,6643079706122859042,2990142002567130447,12729407927677493837,18315895733224700727,17649676548993425280,2395653189432488588,8903881613641840159,4546964147530352671,13935254029840630771,3696927938725377021,17590533624836399666,2413406441662702117,15645335728636699999,17601226345504678384,10660150006859215031,11815210973969484785,3255992754225488417,11466802652124225855,1120226406434207932,13357470628383277557,1107125880190129144,7876272527404654123,4486108663873683229,16443260311948489218,6854636061333594401,4842566203606311981,4921976176639935555,1091858072340275745,6864016089431359729,17590173880422756815,3738825483763708934,2455062374846169650,14924726729006001695,17397207830499361524,8017593646134871078,16221457892795088900,17437761207345975537,1125913661076227,16221455904243856175,4577330553956567026,6264855692091323390,144117262896530673,18014528167374594,14895885577856706800,10315771334951511035,10309636968394141748,3689097938115768087,17412884349810870000,13906410974300970240,1459179996380575,17915041016736414978,4954510511568011040,49258133861101679,3476268958785351936,10360232614141062942,16715425868810624776,18140220503761374271,4850151650310418584,235577101296646388,16361578309257058035,6866335027300375028,16442132285209386569,13041702340341481009,3406080293715836239,17492766923925247217,17435388423255953842,17602986674942451975,3591885690250527030,6121170636929168353,4358391610936455905,15128742611435777340,2613254335447429860,2150344950712175092,3761636210816320740,2585434038319780881,1238827520643625249,2013601529866581232,1433338827973202719,2823617266904790078,4247650053485701455,12624615577112774384,1129184410354336772,15061717480827014934,18064297644062454005,5444759527481421572,9580301291371035316]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 22 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 22) (nx := s14_x_6) (decHints s14_P 28 [12537136858859844397,15794021586182204540,18171813198560436030,485284092993]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 623758066183571624
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,32,128,2048]
def s15_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w1,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 477659324737453216
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (723401728380766730,4,[3,1,4],false) := mkSlice (w := 1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (14757170082422194176,5,[0,2,3],false) := mkSlice (w := 18) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (1085086035472220160,4,[3,0,1],false) := mkSlice (w := 16) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (12297641735351828480,4,[2,1,3],false) := mkSlice (w := 17) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (1085102592571150095,5,[3,1,0,4],false) := mkSlice (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SliceProp true s16_R s16_T (281470681808895,4,[2,3,1,0],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_20 : SliceProp true s16_R s16_T (18446462603027742720,8,[0,1,2,3],false) := mkSlice (w := 16) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_21 : SliceProp true s16_R s16_T (6148914691236517205,4,[3,1,2,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(12249977906276641280,4,[1,2,4],false),(1080880403494997760,4,[1,0,4],false),(18374686483949813760,4,[0,1,2],false),(9838263505978427528,3,[2,3,4],false),(723401728380766730,4,[3,1,4],false),(2459565876494606882,4,[2,3,4],false),(3472328296227680304,3,[0,3,4],false),(3674993371882992384,4,[0,2,4],false),(14757170082422194176,5,[0,2,3],false),(1085086035472220160,4,[3,0,1],false),(3689292520605548544,4,[0,2,3],false),(18374966859414961920,6,[1,0,2,4],false),(6124988953138320640,3,[1,2,4],false),(12297641735351828480,4,[2,1,3],false),(13889313184910721216,3,[0,3,4],false),(12297829382473034410,6,[2,1,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(1085102592571150095,5,[3,1,0,4],false),(3689348814741910323,7,[0,2,3,4],false),(281470681808895,4,[2,3,1,0],false),(18446462603027742720,8,[0,1,2,3],false),(6148914691236517205,4,[3,1,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_21
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(0,1,2)]),(2,[(1,0,2),(1,1,2)]),(3,[]),(4,[(0,0,2)]),(1,[]),(5,[]),(6,[]),(4,[]),(4,[(0,0,1),(0,0,2)]),(0,[(2,0,1)]),(7,[(1,0,1),(0,3,2)]),(8,[]),(5,[(0,1,2)]),(7,[]),(8,[(0,0,2),(1,3,1)]),(8,[(1,0,2)]),(2,[(1,1,2)]),(8,[(2,0,2)]),(9,[(0,0,2)]),(8,[(1,1,2),(0,3,0)]),(10,[(0,0,1)]),(0,[]),(2,[]),(11,[]),(12,[]),(8,[(3,1,2)]),(9,[]),(10,[]),(13,[(1,0,1)]),(14,[]),(8,[(0,0,1)]),(13,[]),(15,[]),(16,[]),(5,[(2,1,2)]),(17,[]),(18,[(0,1,2),(0,2,3)]),(13,[(3,0,1),(3,3,2)]),(13,[(3,0,1)]),(13,[(0,1,2),(1,3,0)]),(18,[]),(13,[(3,1,2)]),(19,[]),(4,[(0,0,1)]),(8,[(2,0,1),(3,3,2)]),(18,[(2,0,1),(0,1,2)]),(4,[(2,0,1)]),(7,[(2,0,1)]),(1,[(3,1,2)]),(18,[(0,0,3),(0,4,1)]),(18,[(0,0,3),(0,0,1)]),(8,[(3,0,1)]),(8,[(2,1,2)]),(16,[(0,0,2)]),(18,[(0,1,2),(3,4,0)]),(8,[(0,0,2)]),(9,[(0,0,1),(0,0,2)]),(2,[(2,1,2)]),(7,[(0,0,2)]),(20,[(0,1,3),(1,4,2)]),(20,[]),(8,[(3,0,2)]),(18,[(0,2,3),(1,4,1)]),(8,[(1,1,2)]),(16,[(0,1,2)]),(18,[(0,0,3),(3,4,2)]),(18,[(0,0,2),(0,1,2)]),(2,[(2,1,2),(2,0,2)]),(20,[(2,1,2),(3,0,3)]),(10,[(2,0,1)]),(18,[(0,2,3),(0,4,0)]),(8,[(0,1,2)]),(7,[(1,0,1)]),(21,[]),(8,[(0,1,2),(3,3,0)]),(20,[(0,0,2),(3,0,3)]),(20,[(0,0,3),(0,0,2)]),(20,[(0,1,3),(0,0,2)]),(8,[(1,0,1)]),(18,[(0,1,2)]),(18,[(0,2,3)]),(20,[(2,1,2),(3,4,3)]),(20,[(0,1,3),(1,0,2)]),(20,[(3,1,3),(1,0,2)]),(20,[(2,0,3),(1,0,2)]),(2,[(1,0,2)]),(20,[(0,0,3),(1,4,2)]),(20,[(2,0,2),(0,4,3)]),(8,[(2,0,1)]),(18,[(2,0,1),(3,4,2)]),(20,[(2,0,2),(3,4,3)]),(18,[(2,0,1),(0,2,3)]),(20,[(0,1,3),(2,0,2)]),(20,[(3,1,3),(2,0,2)]),(20,[(3,2,3),(2,0,2)]),(20,[(2,0,2),(2,0,3)]),(18,[(0,0,1)]),(20,[(0,1,3),(3,0,2)]),(18,[(0,0,2),(0,4,1)]),(18,[(0,0,1),(0,0,2)]),(18,[(0,0,2)]),(20,[(1,1,2),(0,0,3)]),(20,[(2,1,2),(0,0,3)]),(20,[(2,1,2)]),(20,[(0,1,3),(0,0,3)]),(20,[(0,2,3),(0,0,3)]),(20,[(0,0,3),(3,2,3)]),(8,[(1,0,2),(2,3,1)]),(20,[(1,1,2),(2,0,3)]),(20,[(2,1,2),(2,0,3)]),(20,[(2,0,3),(0,1,3)]),(20,[(0,1,3),(3,0,3)]),(20,[(3,0,3),(0,2,3)]),(18,[(0,0,1),(3,4,2)]),(18,[(3,1,2),(0,0,1)]),(18,[(0,0,1),(0,2,3)]),(8,[(1,1,2),(2,3,0)]),(18,[(0,1,2),(1,4,0)]),(18,[(0,2,3),(3,4,0)]),(18,[(0,2,3),(2,4,1)]),(18,[(0,2,3),(0,4,1)]),(20,[(1,1,2),(0,4,3)]),(20,[(1,1,2),(3,0,3)]),(18,[(0,2,3),(3,4,1)]),(9,[(2,0,2)]),(20,[(2,1,2),(1,0,3)]),(18,[(2,0,1)]),(20,[(0,1,3),(0,2,3)]),(20,[(3,1,3),(3,0,3)]),(20,[(3,1,3),(0,2,3)]),(2,[(2,0,2)]),(20,[(1,0,2),(0,4,3)]),(18,[(3,1,2),(3,4,0)]),(20,[(3,0,3),(3,2,3)]),(20,[(0,1,3),(3,2,3)]),(20,[(2,0,3),(3,2,3)]),(20,[(0,1,3)]),(20,[(3,2,3),(3,4,0)]),(18,[(3,1,2)]),(20,[(0,2,3),(3,4,0)]),(20,[(0,0,2),(3,4,3)]),(20,[(3,1,3),(0,0,2)]),(20,[(3,2,3),(0,0,2)]),(20,[(2,0,2)]),(20,[(1,1,2),(1,0,2)]),(20,[(2,1,2),(1,0,2)]),(20,[(3,2,3),(1,0,2)]),(20,[(3,2,3)]),(20,[(2,0,2),(2,4,3)]),(20,[(1,0,3),(2,0,2)]),(20,[(1,1,2),(2,0,2)]),(20,[(2,1,2),(2,0,2)]),(20,[(2,0,2),(0,2,3)]),(20,[(2,0,2),(1,2,3)]),(20,[(3,0,2),(3,4,3)]),(20,[(3,0,2),(0,0,3)]),(20,[(3,1,3),(3,0,2)]),(20,[(0,0,3),(0,4,2)]),(20,[(0,0,3),(2,4,2)]),(0,[(3,0,1)]),(20,[(3,1,3),(0,0,3)]),(20,[(0,0,3)]),(20,[(1,1,2),(1,0,3)]),(20,[(1,0,3),(0,4,2)]),(20,[(1,0,3),(2,4,2)]),(20,[(2,0,3),(1,4,2)]),(20,[(3,0,3),(1,4,2)]),(20,[(1,1,2),(1,2,3)]),(20,[(1,1,2),(3,2,3)]),(20,[(3,1,3),(1,4,2)]),(20,[(2,1,2),(1,2,3)]),(20,[(2,1,2),(3,2,3)]),(20,[(1,1,2)]),(20,[(3,1,3),(3,2,3)]),(20,[(0,2,3),(1,4,0)]),(20,[(1,2,3),(0,4,0)]),(20,[(1,2,3),(2,4,0)]),(20,[(2,2,3),(3,4,0)]),(20,[(3,2,3),(0,4,0)]),(20,[(3,2,3),(2,4,0)]),(20,[(3,2,3),(0,4,1)]),(20,[(3,2,3),(2,4,1)]),(20,[(3,0,3)]),(20,[(0,2,3)]),(20,[(0,0,2)]),(20,[(1,0,2)]),(20,[(3,0,2)]),(20,[(1,0,3)]),(20,[(2,0,3)]),(20,[(3,1,3)]),(20,[(1,2,3)]),(20,[(2,2,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,7,10,11,12,13,14,15,21,23,25,26],[1,2,3,4,6,8,9,16,17,18,19,20,22,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,128,1024,2048,4096,8192,16384,32768,2097152,8388608,33554432,67108864]
def s16_QM : List Nat := [2,4,8,16,64,256,512,65536,131072,262144,524288,1048576,4194304,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 193 193 524287 12 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,536871936]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[5,22,6,8,14,12,36,34,24,33,41,0,7,23,25,27],[4,3,43,1,32,74,61,30,18,54,17,13,10,56,28,81],[101,80,55,62,127,58,44,97,37,88,148,26,144,122,139,64],[104,162,200,71,31,65,60,103,16,19,266,102,120,9,360,79],[89,94,20,29,47,265,269,137,140,204,207,328,63,82,193,208],[209,210,211,72,75,198,203,212,229,197,215,240,283,363,386,67],[92,194,199,202,217,219,244,46,53,267,282,297,302,308,318,322],[110,119,170,173,195,196,201,205,206,213,221,224,227,228,38,249],[250,278,280,305,306,307,311,316,317,320,321,324,326,361,366,377],[382,184,185,15,218,222,225,231,242,243,246,248,251,252,258,276],[279,281,284,301,303,310,323,325,329,330,333,354,357,359,362,364],[372,373,388,69,77,91,93,109,214,216,220,223,226,230,39,234],[235,236,237,247,256,257,259,270,271,285,287,289,290,293,294,300],[309,313,315,319,331,334,335,336,338,348,353,356,358,374,376,379],[380,390,431,441,457,87,95,96,107,138,190,2,35,233,238,239],[241,245,255,260,261,262,263,268,277,288,291,299,327,332,340,341],[342,344,346,350,351,352,365,367,368,369,370]]
def s16_d_3 : List (List Nat) := [[w25,w0,w43,w6],[w52,w0,w43,w6],[w1,w43,w34,w6],[w23,w0,w43,w6],[w52,w0,w32,w6],[w45,w17,w6,w5],[w1,w43,w6,w58],[w1,w34,w6,w5],[w23,w0,w120,w6],[w34,w6,w55,w4],[w23,w34,w6,w4],[w1,w34,w53,w6],[w1,w34,w6,w50],[w1,w409,w6,w50],[w11,w45,w6,w5],[w74,w25,w6,w5],[w25,w34,w6,w5],[w1,w410,w6,w5],[w79,w34,w6,w5],[w121,w1,w34,w6],[w45,w0,w53,w6],[w23,w104,w6,w5],[w154,w0,w6,w5],[w34,w6,w55,w5],[w23,w205,w0,w5],[w23,w34,w6,w5],[w45,w34,w6,w5],[w411,w1,w6,w5],[w21,w45,w6,w5],[w38,w206,w12,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 8 [12735931853770033931,8]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 30 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w69,w1,w3,w122,w5],[w14,w270,w32,w7,w2],[w3,w412,w59,w2,w4],[w207,w3,w0,w61,w4],[w16,w3,w271,w0,w32],[w25,w3,w0,w43,w2],[w136,w25,w3,w0,w2],[w1,w3,w0,w43,w6],[w23,w3,w0,w32,w2],[w137,w1,w3,w0,w6],[w25,w0,w43,w7,w2],[w25,w0,w39,w6,w4],[w136,w25,w0,w7,w2],[w25,w0,w32,w6,w2],[w25,w0,w17,w6,w5],[w1,w0,w43,w6,w4],[w52,w0,w43,w7,w2],[w1,w43,w34,w7,w2],[w1,w0,w43,w6,w7],[w1,w0,w43,w6],[w23,w0,w39,w6,w4],[w52,w0,w32,w7,w2],[w1,w0,w43,w32,w6],[w23,w0,w32,w7,w2],[w23,w0,w32,w6,w2],[w137,w1,w0,w6,w7],[w23,w0,w17,w6,w5],[w208,w1,w0,w6,w5],[w1,w0,w32,w6,w5],[w52,w0,w17,w6,w4],[w52,w0,w17,w6,w5],[w1,w17,w6,w5,w58],[w1,w0,w43,w6,w5],[w137,w1,w0,w6],[w45,w17,w7,w5,w2],[w1,w43,w7,w2,w58],[w1,w34,w7,w5,w2],[w136,w1,w0,w15],[w52,w11,w0,w43,w2],[w52,w11,w0,w32,w2],[w413,w40,w12,w2,w4],[w40,w32,w12,w2,w4],[w40,w32,w12,w2],[w1,w32,w87,w12,w2],[w1,w414,w32,w12,w2],[w415,w3,w0,w32,w2],[w1,w0,w110,w6,w4],[w23,w33,w0,w6,w4],[w8,w11,w1,w6,w5],[w8,w25,w0,w6,w5],[w23,w8,w10,w6,w4],[w90,w1,w0,w6,w5],[w179,w1,w0,w6,w5],[w23,w8,w0,w6,w5],[w8,w81,w1,w6,w5],[w52,w8,w0,w6,w4],[w180,w1,w0,w6,w5],[w52,w8,w0,w6,w5],[w8,w21,w1,w6,w5],[w8,w38,w1,w6,w5],[w1,w0,w181,w7,w5],[w1,w0,w15,w181,w4],[w11,w1,w0,w181,w5],[w272,w1,w13,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 30) (nx := s16_x_3) (decHints s16_P 96 [12732554669777980267,6564993928422093344,12732555255849989679,4542833435835152560,17556139702649328634,4548084981961821153,10019132453370347274,18023233025542393375,3422000077765049714,9039560880362817719,3098721855461886748,9016475857190052018,5545004835056]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w272,w18,w1,w0,w5],[w1,w273,w87,w12,w2],[w30,w41,w87,w12,w2],[w416,w1,w12,w2,w4],[w1,w0,w120,w6,w4],[w1,w0,w120,w6],[w23,w0,w27,w6,w4],[w23,w27,w6,w7,w4],[w23,w9,w0,w6,w4],[w42,w1,w0,w6,w5],[w25,w9,w0,w6,w5],[w1,w34,w6,w2,w4],[w28,w1,w0,w6,w5],[w23,w9,w0,w6,w5],[w75,w23,w9,w0,w6],[w9,w1,w34,w6,w4],[w28,w1,w34,w6,w4],[w1,w34,w6,w4],[w149,w28,w1,w6,w4],[w28,w0,w6,w55,w4],[w23,w28,w0,w6,w4],[w28,w1,w0,w53,w6],[w23,w274,w0,w6,w4],[w40,w9,w0,w6,w4],[w209,w9,w0,w6,w4],[w75,w28,w1,w0,w12],[w75,w40,w9,w0,w12],[w75,w81,w9,w1,w12],[w75,w9,w417,w0,w12],[w75,w9,w1,w418,w12],[w41,w0,w210,w103,w2],[w1,w34,w7,w2,w50],[w28,w1,w0,w6,w50],[w25,w1,w0,w6,w50],[w1,w0,w6,w182,w50],[w42,w1,w0,w6,w50],[w23,w1,w0,w6,w50],[w1,w0,w53,w6,w50],[w419,w1,w0,w6,w50],[w41,w0,w182,w68,w2],[w41,w1,w0,w6,w50],[w123,w1,w0,w6,w50],[w16,w41,w0,w53,w6],[w161,w1,w0,w6,w5],[w19,w25,w0,w6,w5],[w1,w162,w0,w6,w5],[w23,w19,w0,w6,w5],[w275,w1,w0,w12,w5],[w19,w40,w0,w12,w5],[w81,w19,w1,w12,w5],[w38,w19,w1,w12,w5],[w154,w3,w0,w2,w4],[w54,w0,w6,w55,w5],[w74,w1,w3,w6,w5],[w23,w54,w0,w6,w5],[w23,w93,w0,w6,w5],[w1,w3,w34,w6,w5],[w150,w1,w3,w6,w5],[w45,w3,w0,w6,w5],[w138,w3,w0,w6,w5],[w11,w1,w6,w5,w58],[w11,w45,w7,w5,w2],[w45,w3,w0,w53,w2],[w99,w1,w0,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 30) (nx := s16_x_3) (decHints s16_P 64 [13492515163836484379,12733088692343781553,1953167303726462936,9655171260232103983,4998449893484277531,795079607145171723,996654446387919935,1085350974319828491]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w23,w99,w0,w6,w4],[w25,w24,w0,w6,w4],[w25,w1,w0,w6,w56],[w74,w25,w6,w2,w4],[w25,w0,w6,w139,w2],[w25,w0,w6,w55,w5],[w23,w25,w0,w6,w5],[w211,w1,w0,w6,w5],[w276,w1,w0,w6,w5],[w25,w28,w0,w6,w5],[w91,w25,w0,w6,w5],[w25,w34,w7,w5,w2],[w23,w177,w0,w6,w4],[w23,w79,w0,w6,w5],[w1,w277,w0,w6,w5],[w79,w28,w0,w6,w5],[w79,w34,w7,w5,w2],[w107,w1,w0,w6,w4],[w24,w41,w0,w6,w4],[w278,w1,w0,w6,w4],[w42,w24,w0,w6,w4],[w23,w24,w0,w6,w4],[w40,w24,w0,w6,w4],[w107,w24,w0,w6,w4],[w278,w24,w0,w6,w4],[w24,w0,w53,w6,w4],[w123,w24,w0,w6,w4],[w1,w0,w6,w87,w56],[w420,w1,w0,w6,w4],[w42,w1,w0,w6,w56],[w23,w1,w0,w6,w56],[w41,w1,w0,w6,w56],[w421,w1,w0,w6,w4],[w1,w0,w53,w6,w56],[w123,w1,w0,w6,w56],[w107,w1,w0,w6,w56],[w422,w1,w0,w6,w56],[w124,w1,w0,w6,w4],[w38,w1,w0,w53,w6],[w10,w40,w1,w6,w4],[w154,w0,w7,w2,w4],[w74,w1,w6,w7,w5],[w23,w1,w0,w6,w5],[w1,w34,w6,w7,w5],[w212,w1,w0,w6,w5],[w121,w28,w1,w0,w6],[w150,w1,w6,w7,w5],[w1,w0,w6,w213,w5],[w1,w0,w6,w214,w5],[w52,w1,w0,w53,w6],[w215,w1,w0,w6,w5],[w45,w0,w6,w7,w5],[w138,w0,w6,w7,w5],[w1,w0,w53,w6,w58],[w121,w38,w1,w0,w6],[w279,w1,w0,w6,w5],[w23,w42,w0,w6,w5],[w99,w1,w104,w6,w4],[w42,w1,w104,w6,w5],[w280,w1,w0,w6,w5],[w154,w0,w6,w2,w4],[w42,w0,w6,w55,w5],[w41,w0,w6,w55,w5],[w74,w1,w6,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 30) (nx := s16_x_3) (decHints s16_P 61 [5905631250591597044,1977633424011121141,4612884142961475611,2256853303432425499,1082203050266726215,9212101004361458687,15820004132369926925]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w74,w1,w6,w5],[w1,w0,w6,w139,w5],[w1,w0,w6,w423,w139],[w28,w0,w6,w55,w5],[w424,w1,w0,w6],[w1,w0,w160,w6,w5],[w281,w1,w0,w6,w5],[w1,w0,w6,w282,w5],[w23,w86,w0,w6,w5],[w23,w205,w0,w2,w4],[w23,w41,w0,w6,w5],[w23,w283,w0,w6,w4],[w23,w111,w0,w6,w5],[w23,w28,w0,w6,w5],[w23,w91,w0,w6,w5],[w23,w425,w0,w6,w4],[w1,w284,w0,w6,w5],[w40,w1,w0,w6,w5],[w81,w1,w53,w12,w2],[w81,w1,w6,w12,w5],[w1,w0,w6,w87,w5],[w163,w1,w0,w6,w5],[w38,w1,w6,w12,w5],[w1,w34,w6,w5,w2],[w76,w1,w0,w6,w5],[w28,w1,w34,w6,w5],[w1,w0,w34,w6,w5],[w1,w34,w6,w5],[w149,w28,w1,w6,w5],[w205,w1,w0,w6,w5],[w150,w1,w6,w5],[w426,w1,w0,w6,w5],[w1,w0,w183,w6,w5],[w1,w0,w6,w427,w5],[w428,w1,w0,w6,w5],[w45,w1,w0,w6,w5],[w45,w0,w6,w5],[w138,w0,w6,w5],[w21,w1,w6,w5,w58],[w429,w1,w0,w6,w5],[w124,w1,w0,w6,w5],[w1,w430,w7,w2,w216],[w148,w1,w34,w7,w5],[w31,w1,w34,w5,w2],[w76,w1,w34,w7,w5],[w45,w34,w7,w5,w2],[w1,w34,w53,w7,w2],[w121,w1,w34,w7,w2],[w149,w76,w1,w7,w5],[w217,w45,w0,w7,w5],[w45,w0,w53,w7,w2],[w209,w1,w0,w6,w5],[w76,w1,w0,w15,w5],[w11,w45,w0,w218,w2],[w11,w217,w45,w0,w5],[w99,w1,w0,w12,w5],[w40,w41,w219,w12,w2],[w40,w283,w0,w12,w4],[w1,w0,w12,w285,w5],[w1,w431,w12,w2,w4],[w1,w432,w12,w2,w4],[w51,w87,w12,w2,w4],[w163,w51,w12,w2,w4],[w286,w1,w87,w12,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 30) (nx := s16_x_3) (decHints s16_P 87 [1084237057549395957,10589531723270242482,4990186613550481333,53858887938075988,6910765631760178827,18307004477799861241,15850405744101129605,13416095342723641413,18320637849062602936,10055268570032764272,1005116338863143471,152145]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w1,w433,w12,w2,w4],[w1,w34,w12,w5,w2],[w76,w1,w0,w12,w5],[w38,w1,w112,w12,w5],[w1,w112,w12,w5],[w38,w1,w53,w12,w2],[w1,w0,w434,w12,w5],[w1,w13,w0,w435,w5],[w1,w13,w20,w34,w5],[w38,w13,w0,w206,w5],[w76,w1,w20,w22,w4],[w76,w1,w0,w22,w5],[w207,w3,w0,w51,w5],[w26,w3,w122,w5,w2],[w26,w207,w3,w0,w5],[w1,w34,w78,w5,w2],[w1,w13,w20,w122,w5],[w10,w96,w1,w6,w4],[w28,w1,w436,w0,w5],[w76,w437,w1,w0,w5],[w45,w3,w0,w218,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 30) (nx := s16_x_3) (decHints s16_P 20 [13749694579739528075,11959258994570215120,22481]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := ((s16_d_4_0 ++ s16_d_4_1) ++ (s16_d_4_2 ++ (s16_d_4_3 ++ s16_d_4_4)))
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append s16_l_4_0 s16_l_4_1) (LevelN_append s16_l_4_2 (LevelN_append s16_l_4_3 s16_l_4_4)))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 277 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w102,w1,w3,w5,w2,w58],[w1,w3,w0,w438,w5,w2],[w45,w3,w65,w0,w5,w2],[w1,w3,w439,w0,w5,w2],[w1,w3,w440,w0,w5,w2],[w1,w3,w0,w220,w5,w2],[w1,w3,w88,w20,w0,w5],[w10,w1,w3,w88,w0,w5],[w1,w3,w88,w164,w0,w5],[w1,w3,w88,w0,w5,w58],[w165,w1,w3,w88,w0,w5],[w38,w1,w3,w88,w0,w5],[w1,w3,w0,w441,w5,w2],[w69,w1,w442,w3,w0,w5],[w69,w1,w3,w0,w5,w140],[w443,w69,w1,w3,w0,w5],[w92,w69,w1,w3,w0,w5],[w14,w3,w32,w7,w2],[w14,w32,w7,w2],[w287,w3,w0,w59,w2,w4],[w41,w60,w0,w2,w4],[w111,w60,w0,w2,w4],[w1,w444,w60,w0,w2,w4],[w445,w1,w60,w0,w2,w4],[w41,w108,w0,w2,w4],[w111,w108,w0,w2,w4],[w3,w0,w446,w5,w2],[w447,w1,w3,w0,w5,w2],[w1,w448,w3,w0,w5,w2],[w14,w1,w3,w122,w5,w2],[w287,w3,w0,w61,w2,w4],[w16,w288,w3,w0,w32,w2],[w25,w3,w0,w39,w2,w4],[w25,w3,w0,w32,w2],[w25,w3,w0,w17,w5,w2],[w1,w3,w0,w43,w7,w2],[w1,w3,w0,w39,w6,w4],[w136,w1,w3,w0,w7,w2],[w1,w3,w0,w32,w6,w2],[w23,w3,w0,w17,w2,w4],[w1,w3,w0,w17,w6,w5],[w137,w1,w3,w0,w7,w2],[w25,w0,w39,w7,w2,w4],[w25,w0,w32,w7,w2],[w25,w0,w17,w6,w2,w4],[w25,w0,w17,w7,w5,w2],[w1,w0,w43,w7,w2,w4],[w1,w0,w43,w7,w2],[w1,w0,w39,w6,w7,w4],[w1,w0,w39,w6,w4],[w1,w0,w270,w32,w7,w2],[w1,w0,w43,w32,w7,w2],[w136,w1,w0,w7,w2],[w1,w0,w32,w6,w7,w2],[w1,w0,w32,w6,w2],[w31,w1,w0,w32,w2],[w23,w0,w17,w7,w2,w4],[w208,w1,w0,w7,w2,w4],[w1,w0,w17,w6,w7,w5],[w23,w0,w17,w6,w2,w4],[w208,w1,w0,w6,w2,w4],[w1,w0,w32,w6,w2,w4],[w1,w0,w17,w6,w5,w4],[w1,w0,w17,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 277) (nx := s16_x_4) (decHints s16_P 428 [4991537651643011765,6075702300734894421,2319903305227092299,3633040071167451699,2441913133177710258,7740389181239276322,12819690612369963023,12804775613658738870,12950303810457313763,17429128135195894195,12950612979534156045,13964744024569534643,1564360752373150641,3599850015886629678,4188103131872207857,11670711363645282706,9010605677250475823,2013516920973240065,17857453337313802635,3390228620449759411,2536618384302998296,9292811810242259742,1090441469665475359,10083835676497794046,1034573763900993974,13123220326189233439,2237023432639301045,855947859432960183,4611698113174796059,2308974421297328304,3389816072178699127,17874560136008742582,6593543323888847857,16193887676788345611,16713574128276992450,7742234986210704703,16193025672557071115,795759586401003697,7713271714397757211,7749317730388089646,5656246314386262798,6877546755572625648,5161962107002990601,13780808285394878335,6863480617782894336,11741077742785921205,13836447885408898827,13555753448841408701,47664050352]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w52,w0,w17,w7,w5,w2],[w1,w17,w7,w5,w2,w58],[w1,w0,w43,w7,w5,w2],[w137,w1,w0,w7,w2],[w1,w0,w220,w15,w2,w4],[w1,w0,w15,w32,w2,w4],[w1,w0,w15,w32,w2],[w11,w1,w0,w43,w2,w4],[w11,w1,w0,w43,w2],[w11,w1,w0,w43,w32,w2],[w136,w11,w1,w0,w2],[w52,w11,w0,w17,w5,w2],[w11,w1,w0,w43,w5,w2],[w137,w11,w1,w0,w2],[w1,w0,w39,w12,w4],[w1,w0,w32,w12,w2,w4],[w1,w0,w32,w12,w2],[w40,w17,w12,w2,w4],[w1,w32,w12,w2,w4],[w1,w32,w12,w2],[w1,w17,w87,w12,w2,w4],[w94,w3,w0,w32,w2],[w18,w94,w0,w32,w2],[w1,w0,w22,w32,w2,w4],[w1,w0,w22,w32,w2],[w18,w1,w449,w0,w32,w2],[w52,w3,w0,w43,w2],[w1,w3,w0,w43,w450,w2],[w1,w3,w0,w43,w34,w2],[w1,w3,w271,w0,w32,w2],[w1,w3,w0,w181,w32,w2],[w3,w0,w289,w5,w2],[w1,w3,w0,w43,w2,w140],[w1,w3,w0,w451,w5,w2],[w290,w3,w0,w17,w5,w2],[w1,w452,w3,w0,w5,w2],[w45,w3,w0,w17,w5,w2],[w1,w3,w0,w43,w2,w58],[w124,w3,w0,w17,w5,w2],[w1,w0,w110,w7,w2,w4],[w33,w1,w0,w6,w4],[w11,w1,w0,w110,w2,w4],[w1,w13,w0,w110,w2,w4],[w18,w1,w0,w110,w2,w4],[w1,w13,w0,w29,w5,w4],[w1,w13,w0,w29,w5],[w75,w18,w1,w0,w29],[w1,w13,w3,w0,w29,w5],[w8,w1,w3,w0,w6,w5],[w8,w25,w0,w6,w2,w4],[w8,w25,w0,w7,w5,w2],[w8,w10,w1,w6,w4],[w23,w8,w0,w7,w2,w4],[w8,w1,w0,w6,w7,w5],[w90,w1,w0,w6,w2,w4],[w179,w1,w0,w6,w2,w4],[w23,w8,w0,w6,w2,w4],[w8,w81,w1,w6,w2,w4],[w8,w1,w0,w6,w5,w4],[w8,w1,w0,w6,w5],[w180,w1,w0,w7,w5,w2],[w52,w8,w0,w7,w5,w2],[w8,w38,w1,w7,w5,w2],[w179,w1,w0,w15,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 277) (nx := s16_x_4) (decHints s16_P 428 [5698443926876567728,17662936356446261746,13068143751228182481,2355577833047584965,3098721883088286754,2025531432229346076,12736397132365415247,2043444494379106501,2033648876457673615,12807986590482927499,14461778704330768832,10359956657420153569,411430382482802003,795767149839450850,2429887405779829387,13308332756684671771,12803929113075234993,801643079461679328,12803929615001776674,13970741235937321136,16076558683968943043,2706432624111499296,2368641733827365726,10350329333267357880,1234667061919298070,2480254200655426081,2025527034009250763,6565153289608653675,1851292117548261723,7723144753434456459,13310302711490254769,1707173982114263320,10026404250466850033,13770731134747197307,9296469034503225348,12778269416391120897,306248836929418163,3582433133557272593,12731680602057432859,6143031249188532225,17416675122701230044,17307052356742159282,1953305428228005861,10304711413741213375,5754671170754490376,2373397760092127156,7998796481779793759,17703725992652034546,1076605787369593684]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w31,w8,w1,w15,w2,w4],[w8,w10,w1,w15,w4],[w8,w1,w15,w2,w4,w453],[w180,w11,w1,w0,w5,w2],[w52,w8,w11,w0,w5,w2],[w8,w11,w1,w5,w2,w58],[w8,w1,w13,w20,w5,w4],[w8,w1,w13,w20,w5],[w1,w13,w0,w221,w5,w2],[w18,w1,w0,w221,w5,w2],[w8,w1,w13,w3,w20,w5],[w8,w1,w3,w122,w5,w2],[w1,w291,w0,w5],[w41,w98,w0,w2,w4],[w1,w273,w12,w2,w4],[w30,w41,w12,w2,w4],[w30,w1,w87,w12,w2,w4],[w163,w30,w1,w12,w2,w4],[w144,w41,w0,w2,w4],[w28,w3,w0,w289,w5,w2],[w1,w454,w3,w0,w5,w2],[w30,w292,w3,w0,w5,w2],[w455,w1,w3,w0,w5,w2],[w1,w0,w120,w7,w2,w4],[w1,w0,w120,w7,w2],[w1,w0,w27,w6,w4],[w25,w27,w7,w2,w4],[w1,w27,w6,w7,w4],[w11,w1,w0,w120,w2,w4],[w11,w1,w0,w120,w2],[w33,w9,w1,w0,w6,w4],[w1,w456,w7,w2,w4],[w9,w1,w3,w0,w6,w5],[w9,w3,w0,w6,w55,w4],[w23,w9,w3,w0,w6,w4],[w23,w9,w0,w7,w2,w4],[w42,w9,w1,w0,w6,w4],[w23,w42,w0,w7,w2,w4],[w42,w1,w104,w7,w2,w4],[w42,w1,w0,w6,w2,w4],[w42,w1,w0,w7,w5,w2],[w25,w9,w1,w0,w6,w4],[w25,w9,w0,w6,w2,w4],[w25,w9,w0,w6,w4],[w25,w9,w0,w7,w5,w2],[w79,w9,w0,w6,w4],[w9,w1,w0,w6,w7,w5],[w9,w0,w6,w7,w55,w4],[w23,w9,w0,w6,w7,w4],[w28,w1,w0,w6,w2,w4],[w23,w9,w0,w6,w2,w4],[w9,w1,w0,w6,w5,w4],[w9,w1,w0,w6,w5],[w75,w9,w1,w0,w6],[w28,w9,w1,w0,w6,w4],[w28,w1,w0,w6,w4],[w274,w1,w0,w6,w4],[w9,w0,w6,w55,w4],[w23,w9,w1,w0,w6,w4],[w23,w9,w0,w6,w4],[w9,w41,w1,w0,w6,w4],[w9,w1,w0,w6,w12,w4],[w81,w9,w1,w0,w6,w4],[w9,w1,w0,w53,w6,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 277) (nx := s16_x_4) (decHints s16_P 447 [17295018856119845618,6558850463841705872,1241622341791853326,266011518522436395,16116395806217527040,16149435338963885344,1264257081927643569,8007964105913528802,3521577555274501843,859546453967680035,13815059515614032395,17920422274569516728,12806180504480072461,6565715591026154485,818347873444502283,121599052792924955,12689766112310264862,13456645674169735937,12803928223981449697,13259124016321441969,3322396423202595248,12690118027368930076,4973193621997099776,16933739174548147018,359561210374899658,3389878148195362813,12732309671554085582,815928622986604977,12803931652719754799,6905426362556182705,17312962914963091637,14632067143680622621,5963004485881775218,793847054621563663,816753455319208672,12880505700078258944,5764801085466395328,1288024274387382277,1287989889770162944,8291653696578515377,13672725027784536247,1946729751012487344,12732011356627883291,8002346490469766896,16193271951157559476,16190515430152844400,8060300805928893424,17325825070703788741,662274384015854452,442125143893]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w123,w9,w1,w0,w6,w4],[w9,w1,w0,w6,w4],[w28,w1,w0,w15,w2,w4],[w42,w1,w0,w12,w2,w4],[w28,w1,w0,w12,w2,w4],[w40,w9,w0,w12,w2,w4],[w81,w9,w1,w12,w2,w4],[w75,w9,w1,w0,w12,w4],[w75,w9,w1,w0,w12],[w28,w1,w13,w20,w0,w4],[w28,w1,w0,w22,w2,w4],[w41,w0,w103,w2,w4],[w1,w0,w210,w103,w2,w4],[w1,w0,w210,w7,w2,w125],[w41,w0,w97,w2,w4],[w1,w3,w0,w457,w2,w125],[w1,w3,w0,w34,w2,w50],[w28,w1,w0,w7,w2,w50],[w11,w28,w1,w0,w2,w50],[w1,w3,w0,w6,w50],[w25,w1,w0,w7,w2,w50],[w1,w0,w6,w7,w50],[w1,w0,w6,w50],[w1,w0,w182,w7,w2,w50],[w1,w3,w0,w458,w2,w50],[w25,w1,w0,w68,w2,w4],[w42,w1,w0,w68,w2,w4],[w23,w1,w0,w68,w2,w4],[w41,w1,w0,w68,w2,w4],[w41,w0,w68,w2,w4],[w111,w0,w68,w2,w4],[w1,w0,w182,w68,w2,w4],[w459,w1,w0,w68,w2,w4],[w16,w25,w1,w0,w6,w4],[w1,w0,w6,w460,w4],[w1,w0,w6,w50,w4],[w16,w42,w1,w0,w6,w4],[w16,w23,w1,w0,w6,w4],[w16,w41,w1,w0,w6,w4],[w16,w41,w0,w6,w4],[w16,w111,w0,w6,w4],[w16,w1,w0,w53,w6,w4],[w16,w123,w1,w0,w6,w4],[w63,w41,w1,w0,w2,w4],[w63,w41,w0,w2,w4],[w63,w111,w0,w2,w4],[w19,w1,w3,w0,w6,w5],[w161,w1,w0,w6,w2,w4],[w161,w1,w0,w7,w5,w2],[w19,w25,w0,w6,w2,w4],[w19,w25,w0,w7,w5,w2],[w23,w19,w0,w7,w2,w4],[w19,w1,w0,w6,w7,w5],[w1,w162,w0,w6,w2,w4],[w23,w19,w0,w6,w2,w4],[w19,w1,w0,w6,w5,w4],[w19,w1,w0,w6,w5],[w1,w162,w0,w15,w2,w4],[w75,w19,w1,w0,w15],[w275,w1,w0,w12,w2,w4],[w1,w162,w0,w12,w2,w4],[w19,w40,w0,w12,w2,w4],[w81,w19,w1,w12,w2,w4],[w19,w1,w0,w12,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 277) (nx := s16_x_4) (decHints s16_P 361 [50321829705499735,793109224856023216,3419623765216013451,1094095602865778865,2161322152667690863,3386707675708670177,3653197415708901553,15994801473521760435,2173189900211314059,17001847718249439795,12986394093376564209,5599104652022140349,16432469399470972891,2157752931915135985,18148110052813114178,15851327024473047051,318529463391822303,15819978956872551275,16193763078481387999,18354281871693626801,485781239696982553,12700110458042785344,12943182443468340669,2159114576776265149,3189286770742592578,13672322331734749247,15784269763925029096,845563867066731275,17776847869636893451,12902244219505386013,2443398685725236875,4738288950272207119,13015214491806749781,11481095282720534318,18018642577859512052,16160063307253990806,49809323065692337,5707454976011890443,19140591362359747,2931873182507805252,16955109017814258,2383]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w19,w1,w0,w12,w5],[w38,w19,w1,w13,w0,w5],[w1,w162,w0,w22,w2,w4],[w91,w25,w3,w0,w5,w2],[w24,w1,w3,w0,w6,w4],[w24,w3,w0,w6,w4],[w1,w3,w0,w6,w56],[w42,w3,w0,w55,w2,w4],[w42,w1,w3,w0,w6,w5],[w1,w3,w0,w6,w139,w2],[w1,w3,w0,w6,w55,w5],[w23,w86,w3,w0,w2,w4],[w23,w1,w3,w0,w6,w5],[w86,w1,w3,w0,w6,w5],[w28,w1,w3,w0,w6,w5],[w1,w3,w0,w6,w5,w126],[w52,w1,w3,w0,w6,w5],[w91,w1,w3,w0,w6,w5],[w1,w3,w0,w6,w5,w58],[w38,w1,w3,w0,w6,w5],[w1,w3,w34,w7,w5,w2],[w212,w1,w3,w0,w5,w2],[w150,w1,w3,w7,w5,w2],[w1,w3,w0,w213,w5,w2],[w1,w3,w0,w214,w5,w2],[w52,w1,w3,w0,w53,w2],[w215,w1,w3,w0,w5,w2],[w45,w3,w0,w7,w5,w2],[w138,w3,w0,w7,w5,w2],[w1,w3,w0,w53,w2,w58],[w25,w1,w0,w7,w2,w461],[w99,w1,w0,w6,w2,w4],[w99,w1,w0,w6,w4],[w99,w1,w0,w7,w5,w2],[w25,w24,w0,w7,w2,w4],[w25,w1,w0,w6,w35,w4],[w25,w1,w0,w7,w2,w56],[w10,w25,w1,w0,w6,w4],[w25,w0,w6,w55,w2,w4],[w23,w25,w0,w6,w2,w4],[w25,w1,w0,w6,w5,w2],[w25,w1,w0,w6,w5],[w211,w1,w0,w7,w5,w2],[w276,w1,w0,w7,w5,w2],[w25,w28,w0,w7,w5,w2],[w91,w25,w0,w7,w5,w2],[w1,w177,w0,w6,w4],[w23,w79,w0,w6,w2,w4],[w79,w1,w0,w6,w5],[w1,w277,w0,w7,w5,w2],[w79,w28,w0,w7,w5,w2],[w107,w1,w0,w7,w2,w4],[w24,w41,w0,w7,w2,w4],[w81,w24,w1,w7,w2,w4],[w24,w1,w0,w6,w7,w4],[w24,w1,w0,w6,w4],[w40,w24,w0,w7,w2,w4],[w107,w24,w0,w7,w2,w4],[w81,w24,w7,w2,w4],[w24,w0,w6,w7,w4],[w24,w0,w6,w4],[w1,w0,w6,w7,w56],[w42,w1,w0,w6,w35,w4],[w23,w1,w0,w6,w35,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 277) (nx := s16_x_4) (decHints s16_P 399 [13619762617681379396,12731878796018364476,11886038539849106511,4957279311188674348,14649282472978694208,13027576991799329995,6247372585953279788,13089418010023736735,9447983911177298941,11191561572138960212,6072352732137673812,6112788012527174981,7635769900522624084,3194558680931797429,3132801890571776200,8704982509237849868,6867826207605877575,4569821284727553615,7717764270769813236,18397053939144945759,9727264905564771356,139809568460750933,1584528132553047035,142074810710028751,14875262381522251564,1963779921184594418,6530209525615326987,18089830779768331269,18059165266884665099,2160495869917334473,3582008710918016021,4540111226817289715,4391203168997978548,6697051447554522527,3750215293819019019,13172900480727244571,1945556908140413360,1953283634838044699,1977348799382962187,2157423023165126415,3220403905301397,16100640313742319684,17430068668887661393,18253615973451635689,706885870585171788]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w41,w1,w0,w6,w35,w4],[w116,w1,w0,w6,w4],[w1,w0,w53,w6,w35,w4],[w123,w1,w0,w6,w35,w4],[w1,w0,w6,w56,w4],[w1,w0,w6,w56],[w107,w1,w0,w7,w2,w56],[w1,w0,w87,w7,w2,w56],[w38,w1,w0,w6,w4],[w10,w42,w1,w0,w6,w4],[w23,w10,w1,w0,w6,w4],[w10,w41,w1,w0,w6,w4],[w10,w1,w6,w12,w4],[w10,w1,w0,w53,w6,w4],[w123,w10,w1,w0,w6,w4],[w42,w0,w7,w55,w2,w4],[w42,w1,w0,w6,w7,w5],[w74,w1,w6,w7,w2,w4],[w1,w0,w6,w7,w139,w2],[w1,w0,w6,w7,w55,w5],[w23,w86,w0,w7,w2,w4],[w23,w1,w0,w6,w7,w5],[w23,w1,w0,w6,w2,w4],[w23,w1,w0,w7,w5,w2],[w86,w1,w0,w6,w7,w5],[w1,w0,w6,w12,w7,w5],[w28,w1,w0,w6,w7,w5],[w1,w0,w6,w7,w5,w126],[w52,w1,w0,w6,w7,w5],[w91,w1,w0,w6,w7,w5],[w1,w0,w6,w7,w5,w58],[w38,w1,w0,w6,w7,w5],[w121,w1,w0,w6,w5],[w23,w42,w0,w6,w2,w4],[w42,w1,w104,w6,w2,w4],[w99,w42,w1,w0,w6,w4],[w211,w1,w0,w6,w2,w4],[w280,w1,w0,w6,w2,w4],[w42,w0,w6,w55,w2,w4],[w42,w1,w0,w6,w5,w2],[w42,w1,w0,w6,w5,w4],[w42,w1,w0,w6,w5],[w75,w42,w1,w0,w6,w2],[w293,w42,w1,w0,w6,w4],[w41,w0,w6,w55,w2,w4],[w74,w1,w6,w2,w4],[w1,w0,w6,w139,w2,w4],[w1,w0,w6,w139,w2],[w1,w0,w6,w55,w5,w4],[w1,w0,w6,w55,w5],[w1,w0,w160,w6,w2,w4],[w281,w1,w0,w6,w2,w4],[w1,w0,w6,w282,w2,w4],[w23,w86,w0,w6,w2,w4],[w23,w41,w0,w6,w2,w4],[w23,w111,w0,w6,w2,w4],[w23,w1,w0,w12,w2,w4],[w23,w1,w0,w6,w5,w2],[w23,w1,w0,w6,w5,w4],[w23,w1,w0,w6,w5],[w75,w23,w1,w0,w6,w2],[w293,w23,w1,w0,w6,w4],[w1,w284,w0,w6,w2,w4],[w86,w1,w0,w6,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 277) (nx := s16_x_4) (decHints s16_P 430 [18072722232439336987,950209993011863356,15200804363408735476,18147803775156690420,3408448665744104143,307196811293820925,12731407440281128734,12717916876320063408,13735709414866285791,1953154895340837617,5116571518920814592,1047933255443214772,6144065688640881668,12744102768323703423,12735176132449558336,6144321110624264022,8835812812472344539,4944709352648843508,14939849506840411972,14916871278120920827,18360988743692049660,3971600173356153852,12670022678496721311,15876671606959755186,12613188356044354175,18157165644309912579,5043837503641448927,17651659704014676092,7710717541638369759,6194346634265713397,6125448225681723140,14827168297128424879,17676662669718850381,359455940356803542,6753346030160153740,13164215988041773535,12732100416466972854,13549961347587044432,8021110306612669291,13044709237508742644,17343941655066391293,54237497686625109,1737809678785622027,18424420368362025519,17615459728528594973,15500818729160439837,12114117529079512943,18195070104333319615,14480555290292049949,2158727811712121199,18267127545461587848,795742057446833477,12997377504499974069,2161307668514205872,10511213346094723064,12881729925621228272,421393744]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w86,w1,w0,w6,w5],[w40,w1,w0,w6,w2,w4],[w81,w1,w6,w12,w2,w4],[w1,w0,w53,w12,w2,w4],[w123,w1,w0,w12,w2,w4],[w1,w0,w6,w87,w2,w4],[w163,w1,w0,w6,w2,w4],[w1,w0,w6,w12,w5,w4],[w1,w0,w6,w12,w5],[w28,w1,w0,w6,w5,w2],[w28,w1,w0,w6,w5],[w1,w0,w6,w5,w126],[w52,w1,w0,w6,w5],[w91,w1,w0,w6,w5],[w1,w0,w6,w5,w58],[w38,w1,w0,w6,w5],[w462,w1,w0,w7,w2,w216],[w148,w28,w1,w0,w7,w5],[w31,w28,w1,w0,w5,w2],[w28,w1,w34,w7,w5,w2],[w1,w0,w34,w7,w5,w2],[w1,w34,w7,w5,w2],[w149,w28,w1,w7,w5,w2],[w212,w1,w0,w7,w5,w2],[w76,w28,w1,w0,w7,w5],[w28,w1,w0,w53,w7,w2],[w121,w28,w1,w0,w7,w2],[w150,w1,w7,w5,w2],[w1,w0,w213,w7,w5,w2],[w1,w0,w183,w7,w5,w2],[w1,w0,w214,w7,w5,w2],[w52,w1,w0,w53,w7,w2],[w215,w1,w0,w7,w5,w2],[w45,w1,w0,w7,w5,w2],[w45,w0,w7,w5,w2],[w138,w0,w7,w5,w2],[w1,w0,w53,w7,w2,w58],[w124,w1,w0,w7,w5,w2],[w38,w1,w0,w53,w7,w2],[w121,w38,w1,w0,w7,w2],[w209,w1,w0,w7,w5,w2],[w279,w1,w0,w7,w5,w2],[w1,w0,w294,w15,w2,w4],[w463,w1,w0,w15,w2,w4],[w464,w1,w0,w15,w2,w4],[w31,w119,w1,w0,w2,w4],[w10,w119,w1,w0,w15,w4],[w1,w465,w0,w15,w2,w4],[w151,w1,w0,w15,w2,w4],[w41,w1,w0,w15,w35,w4],[w10,w41,w1,w0,w15,w4],[w10,w1,w0,w218,w15,w4],[w28,w1,w0,w15,w5,w2],[w11,w107,w1,w0,w2,w4],[w11,w24,w41,w0,w2,w4],[w11,w107,w24,w0,w2,w4],[w11,w107,w1,w0,w2,w56],[w11,w1,w0,w34,w5,w2],[w11,w76,w28,w1,w0,w5],[w11,w1,w0,w183,w5,w2],[w11,w1,w295,w5,w2],[w11,w45,w1,w0,w5,w2],[w11,w45,w0,w5,w2],[w11,w138,w0,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 277) (nx := s16_x_4) (decHints s16_P 417 [5818598699223223051,13887273720986974709,16082626188206096960,17565043359097332369,4991047843346139421,1975142847360393044,2159224491870854640,795730543292405081,16429144303817888223,18110042639181143809,10059104161638512109,16116445662378929291,15644929304068750225,795986074040016640,18089807543667755915,17344143159903063035,792827177513716512,17657311844153106672,16071957266113956381,13113121048173195681,12731886932012363952,49748227426820351,12943872360389325327,2157418496586133744,11664041903427292152,18089828354438856628,18086464495332794847,11664146792201256880,13376217606793785352,2157909217485607951,2157455664429596793,1084138117431607466,2157237384524733947,17705252023685996506,16081501867076466973,17602522212836569425,17617812490634091361,16121230786742421789,12817193929204432033,13095611799218757105,6159501186649693695,14768503153542166095,828926973355089675,18360922921792032576,5557221066931514620,11664123052499750796,12916195273624565950,4259834294936385717,10055229677807960059,17345190705914509071,2157426596259785245,12405153740891533115,10110594680211599839,17448086190566372271,12697041530756663106,6174961762505574577,1034610023532641567,4674470722709247244,4577895948297029044,16072937412312615091,14464093848901892017,2033645392477865392]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w11,w124,w1,w0,w5,w2],[w1,w466,w3,w0,w5,w2],[w82,w1,w3,w34,w5,w2],[w467,w1,w3,w0,w5,w2],[w99,w1,w0,w12,w2,w4],[w468,w1,w0,w12,w2,w4],[w469,w1,w0,w12,w2,w4],[w40,w41,w0,w12,w2,w4],[w111,w40,w0,w12,w2,w4],[w40,w1,w20,w12,w2,w4],[w10,w40,w1,w12,w2,w4],[w40,w1,w219,w12,w2,w4],[w81,w40,w1,w12,w2,w4],[w31,w40,w1,w0,w2,w4],[w40,w1,w0,w12,w5,w2],[w75,w40,w1,w0,w12,w2],[w1,w0,w12,w242,w4],[w1,w0,w12,w296,w2,w4],[w1,w0,w12,w296,w2],[w1,w0,w12,w285,w2,w4],[w1,w0,w12,w470,w2,w4],[w90,w1,w20,w12,w2,w4],[w90,w1,w219,w12,w2,w4],[w90,w1,w0,w12,w5,w2],[w75,w90,w1,w0,w12,w2],[w1,w471,w0,w12,w2,w4],[w132,w41,w0,w12,w2,w4],[w81,w132,w1,w12,w2,w4],[w51,w12,w2,w4],[w41,w1,w20,w12,w2,w4],[w286,w1,w12,w2,w4],[w1,w20,w87,w12,w2,w4],[w163,w1,w20,w12,w2,w4],[w38,w1,w12,w2,w4],[w10,w41,w1,w12,w2,w4],[w10,w1,w87,w12,w2,w4],[w151,w1,w0,w12,w2,w4],[w28,w1,w0,w12,w5,w2],[w38,w1,w12,w5,w2],[w1,w0,w53,w12,w5,w2],[w472,w1,w0,w12,w5,w2],[w13,w0,w51,w5,w4],[w13,w0,w51,w5],[w28,w1,w13,w20,w0,w5],[w1,w13,w0,w34,w5,w2],[w38,w1,w13,w112,w0,w5],[w473,w1,w0,w22,w2,w4],[w474,w1,w0,w22,w2,w4],[w96,w41,w0,w22,w2,w4],[w111,w96,w0,w22,w2,w4],[w1,w475,w0,w22,w2,w4],[w130,w41,w0,w22,w2,w4],[w41,w1,w20,w22,w2,w4],[w10,w41,w1,w22,w2,w4],[w28,w1,w0,w22,w5,w2],[w18,w1,w0,w34,w5,w2],[w38,w18,w1,w112,w0,w5],[w92,w3,w0,w51,w5,w2],[w26,w3,w0,w110,w2,w4],[w26,w92,w3,w0,w5,w2],[w28,w1,w0,w78,w5,w2],[w1,w3,w20,w34,w5,w2],[w1,w3,w20,w122,w5,w2],[w24,w3,w0,w110,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 277) (nx := s16_x_4) (decHints s16_P 268 [12155742521853288283,17477047049466428448,2459826468799294237,1964199377451743407,2159562932321383428,16292653602861417513,14182036925582520497,13556434877292462515,2615759512947854107,16076482652598662939,892854009388281009,13851977319536336372,2157752941291510571,16086312175654530539,16077292401956358176,16087116382781493441,11686755129857274049,476844902056378,8193213321494180379,13308334544131375583,17295019596875542776,16115269645068422173,4616102177318876865,8943569551897313759,1233437001848455365,2167040712869024224,2158316165470952972,16337668819572682892,13969912809276700848,6107408500020918408,14708188768154793040,15861100335071011295,2161659509930581772,15122853609105571853,131131462243031792]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w21,w1,w0,w110,w2,w4],[w31,w1,w0,w110,w2,w4],[w31,w1,w0,w222,w2],[w31,w1,w0,w222,w2,w4],[w10,w151,w1,w22,w2,w4],[w10,w151,w1,w0,w6,w4],[w10,w1,w22,w6,w4],[w31,w10,w96,w1,w2,w4],[w10,w1,w3,w34,w5,w2],[w10,w1,w3,w122,w5,w2],[w76,w1,w3,w0,w34,w5],[w45,w3,w0,w34,w5,w2],[w28,w1,w476,w0,w5,w2],[w149,w76,w1,w3,w0,w5],[w477,w76,w1,w3,w0,w5],[w165,w76,w28,w1,w3,w0],[w28,w1,w478,w3,w0,w2],[w1,w3,w0,w479,w5,w2],[w1,w3,w0,w480,w5,w2],[w93,w45,w3,w0,w5,w2],[w45,w3,w481,w0,w5,w2],[w482,w45,w3,w0,w5,w2],[w217,w45,w3,w0,w5],[w11,w45,w3,w0,w5,w2],[w1,w297,w3,w112,w0,w5],[w124,w1,w3,w112,w0,w5],[w38,w3,w0,w206,w5,w2],[w483,w38,w3,w0,w5,w2],[w1,w484,w3,w112,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 277) (nx := s16_x_4) (decHints s16_P 86 [13164222585097335999,12745382317898774705,5116566038350162760,2180535926739399792,13592390801082670848,2157553232033395387,10100320426949915098,13029440989661745631,13380725218085641715,13236606156097630905,17632506635252576952,239840285]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ s16_d_5_3)) ++ ((s16_d_5_4 ++ s16_d_5_5) ++ (s16_d_5_6 ++ (s16_d_5_7 ++ s16_d_5_8))))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 s16_l_5_1) (LevelN_append s16_l_5_2 s16_l_5_3)) (LevelN_append (LevelN_append s16_l_5_4 s16_l_5_5) (LevelN_append s16_l_5_6 (LevelN_append s16_l_5_7 s16_l_5_8))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 541 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w265,w1,w3,w0,w2,w4],[w102,w10,w1,w3,w2,w4],[w102,w1,w3,w0,w5,w2],[w1,w3,w485,w0,w5,w2],[w1,w3,w65,w0,w5,w2,w58],[w38,w1,w3,w65,w0,w5,w2],[w1,w3,w0,w220,w2,w4],[w1,w3,w0,w185,w5,w2],[w1,w3,w0,w486,w2,w4],[w1,w3,w88,w20,w0,w2,w4],[w10,w1,w3,w88,w0,w2,w4],[w1,w3,w88,w0,w5,w2],[w1,w3,w88,w0,w5],[w44,w1,w3,w0,w2,w50],[w26,w44,w3,w0,w2,w4],[w44,w1,w3,w20,w0,w5,w2],[w44,w24,w3,w0,w2,w4],[w44,w1,w3,w0,w2,w56],[w44,w1,w3,w0,w2,w141],[w10,w44,w1,w3,w0,w5,w2],[w1,w3,w487,w0,w5,w2],[w44,w1,w3,w164,w0,w5,w2],[w44,w1,w3,w0,w5,w2,w58],[w165,w44,w1,w3,w0,w5,w2],[w38,w44,w1,w3,w0,w5,w2],[w9,w1,w127,w0,w2,w4],[w1,w193,w0,w2,w4],[w1,w127,w0,w5,w2],[w69,w9,w1,w3,w0,w4],[w69,w1,w3,w0,w5],[w488,w3,w0,w2,w4],[w14,w3,w17,w7,w2,w4],[w14,w17,w7,w2,w4],[w14,w3,w0,w32,w2],[w3,w0,w59,w2,w4],[w298,w1,w0,w7,w2,w4],[w298,w1,w0,w2,w4],[w1,w100,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 923 [3682380678975666851,3679755595260082099,10630803228394621201,16227407561876009401,8875235298990380469,5860789867059943553,15196620778907218719,12890717987472217432,4553684689475687863,2891277929649875802,11722193909016242478,8680878626782227159,2268613251210287899,5855035429685133818,6147630373299096661,5821054386191412091,3035911210260966949,8337203201576761978,2572601829094832008,3414774322400753723,6329312071636166439,6149762151781767185,13042639682323661140,5645210555440782267,12770822820260458817,12736994537441903891,12967476704641790147,864991630400288815,13452465029429399723,6129765990722417330,3702867312142166627,10517229743788595894,1670695071170575155,3688915012016686395,17488245574688025371,1230676857215588976,3110715312803393968,3694448219075449979,13021234395755197283,6075567369987744583,877731025801791448,14259812300231085141,17297557863962443856,5768074536806430082,585282893324087365,12946563288123248143,4229079451241440048,12732716147726627379,8115662458525188275,424748922930586999,2184773976693881630,10832658899779206740,7139948135472916923,16145771905572286891,72404024770104241,17365105273751671729,2202879388327998495,3004464043181106659,2514715700107798091,5413362101322407974,154845644744434866,2544076831357888030,2819054575014773539,3620333232234443315,3617289069032714803,12869919062747985439,16768840452108553004,2531922610820329744,16844010829413224483,11604000531108867635,2316018330758441591,5413359902307535701,136429465623356002,16285828149204622880,16581731228739321441,2531080054107225605,16170854399188552499,4262191031475]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w1,w60,w0,w2,w4],[w1,w108,w0,w2,w4],[w489,w1,w3,w0,w5,w2],[w14,w28,w3,w0,w5,w2],[w91,w14,w3,w0,w5,w2],[w14,w1,w3,w0,w5,w2,w140],[w92,w14,w1,w3,w0,w5,w2],[w3,w0,w61,w2,w4],[w16,w3,w0,w32,w2],[w25,w3,w0,w17,w2,w4],[w1,w3,w0,w39,w7,w2,w4],[w1,w3,w0,w32,w7,w2],[w1,w3,w0,w17,w6,w2,w4],[w1,w3,w0,w17,w7,w5,w2],[w25,w0,w17,w7,w2,w4],[w1,w0,w39,w7,w2,w4],[w1,w0,w32,w7,w2],[w1,w0,w17,w6,w7,w2,w4],[w1,w0,w17,w6,w2,w4],[w31,w1,w0,w17,w2,w4],[w1,w0,w17,w7,w5,w2],[w1,w0,w15,w17,w2,w4],[w11,w1,w0,w39,w2,w4],[w11,w1,w0,w32,w2],[w11,w1,w0,w17,w5,w2],[w1,w0,w17,w12,w2,w4],[w1,w17,w12,w2,w4],[w1,w13,w0,w39,w4],[w1,w13,w0,w32,w2],[w94,w3,w0,w17,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 934 [9570158337307195,15560564732333851138,16077692341920082432,4890942515158974174,10804632184018647870,568760067676391236,1465151681664902174,16157643650253193472,1228984680359593139,4256659465772411707,16085515439278099259,13093569076129217600,6603110145236399027,12760304927529581329,1851508373600473778,5853544773695108165,5036165610534362943,1302123240168247796,3544667773155283233,1341529431488540977,11066436318827581969,356517897476552882,1374595391211774226,2526843444395088718,1090634111681458727,6872564436526307572,17399447918794482331,2477528649491936548,16324186531094394546,7721054540789101106,2664362662845160226,16203828773836419727,11797533727854457864,1247218642716675359,5256350668122510348,9630305164137151,3699973687388873267,4320842718179292175,17727121835969164303,3702153178188555096,17343965210292192034,414062150631305035,2536214829511609695,3617273574226801203,3678089742368581811,3437082210747540979,10373468619080249520,17604324682695227064,11911782152844348280,17777385516798605164,12857507555805495318,13970201368901398016,5575175640544309430,13080985428185251904,688905538845586768,2163617569284613808,17775782496134488171,12889420148151185216,47557956840914949,6146287606201845168,18425833218775774644,688770844335299467,2491631827446531248,154286340379385346,2250712104539464258,2318837218860466210,3900155073655087651,11599022898054050614,7936290459918619077,18257085514641517503,14248878192667511311,25647211523342528,12751297687501665712,4637521220692457999,153601645553404676,1957406682155852320,1287785419611107370,2162498837058493936,11809007641695220194,3539254133869683234,13672676680721638511,12731688288910446065,15633650269395739136,1946084033622602722,2422418406926848432,16075566189242343198,2945665545958175568,1329167887303338854,1234660247241626283]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w18,w1,w3,w0,w32,w2],[w18,w94,w0,w17,w2,w4],[w1,w0,w22,w17,w2,w4],[w18,w1,w0,w32,w2],[w10,w1,w3,w0,w39,w4],[w10,w1,w3,w0,w32,w2],[w1,w3,w0,w43,w2],[w288,w1,w3,w0,w32,w2],[w179,w1,w3,w0,w32,w2],[w1,w3,w0,w43,w32,w2],[w136,w1,w3,w0,w2],[w52,w3,w0,w17,w5,w2],[w1,w3,w0,w17,w5,w2,w140],[w92,w1,w3,w0,w17,w5,w2],[w1,w3,w0,w17,w5,w2,w58],[w38,w1,w3,w0,w17,w5,w2],[w1,w3,w0,w43,w5,w2],[w137,w1,w3,w0,w2],[w8,w25,w3,w0,w2,w4],[w33,w1,w0,w7,w2,w4],[w33,w11,w1,w0,w2,w4],[w33,w1,w13,w0,w2,w4],[w33,w18,w1,w0,w2,w4],[w33,w1,w3,w0,w5,w2],[w8,w24,w3,w0,w2,w4],[w8,w1,w253,w0,w2,w4],[w8,w1,w3,w105,w2,w4],[w8,w1,w3,w0,w2,w490],[w1,w13,w0,w29,w2,w4],[w18,w1,w3,w0,w29,w2,w4],[w18,w1,w0,w29,w2,w4],[w1,w3,w0,w29,w5,w2],[w8,w3,w106,w2,w4],[w8,w1,w195,w0,w2,w4],[w8,w1,w3,w0,w2,w50],[w8,w1,w3,w0,w6,w2,w4],[w8,w1,w3,w0,w7,w5,w2],[w8,w25,w0,w7,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 1011 [1959653317067512098,14645186716893688683,2788408933242052898,8247987240820678946,17429276981776613922,12803763427932991296,2626847635220934145,1969884435082920962,7734634534645275477,16099184523735363531,1336181655759927840,5827412800294691090,43127114353933492,3473271176438030370,11066242669226438963,17776190080394244891,2177413152158978566,16227334846938297227,5718249987593083060,8572520226444018418,8888954440118270732,1959799390706709217,14691056380781142907,7719778556396457762,12860990966257654651,10030430678790386489,13382361878165658419,1825380581455794456,13238245803113000766,13238246559047989689,12797855861797534137,10033485269683613209,3394578045040376289,13769281829448063166,12770820736118890014,17409541843690657205,1584124767816854281,17489644837841018357,12802311744038301993,5416442198736367890,8880561576571775867,6076676391713181999,769835262564933499,1851286990996077435,1277638982697589659,904085046772505521,8329332166325812367,3078548147499901495,3462770256738726169,17677107076102402843,1953207859453067805,3581217637622875120,1953218780550470451,1272119636949938179,1226018192788533563,1187445143491424257,266075171011509009,1244493300506825136,4256184477832428411,10067956528260841953,3690844013124596793,1239447104425997227,1765711527493505299,16221969023264314795,11025806102814622514,1963852095254692147,12876559556260467883,9299998436982186247,16103317558540107793,6611630604111321680,8337026112662999989,1007206387433474682,11893437594727592402,9331987842778796289,1230526517311942674,4926982856712415,2158707737605782296,8863392033286648067,3684410624692698043,16581748820942231954,6801757716562972707,1307300912918278400,2450428036468355464,12347534283989057809,554702219032138004,4199452987452208097,14655490476343565106,4257401679496147382,3690271592309281521,3702921392030856055,1987479087134913280,5306959]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w8,w10,w1,w7,w2,w4],[w8,w1,w0,w6,w7,w2,w4],[w8,w1,w0,w6,w2,w4],[w31,w8,w1,w0,w2,w4],[w8,w1,w0,w7,w5,w2],[w8,w1,w0,w15,w2,w4],[w8,w11,w10,w1,w2,w4],[w8,w11,w1,w0,w5,w2],[w8,w1,w0,w12,w2,w4],[w8,w1,w13,w20,w2,w4],[w8,w10,w1,w13,w2,w4],[w8,w1,w13,w0,w5,w2],[w491,w1,w3,w0,w2,w4],[w8,w299,w1,w3,w2,w4],[w8,w1,w3,w0,w2,w300],[w8,w94,w3,w0,w2,w4],[w8,w18,w1,w3,w20,w2,w4],[w8,w18,w1,w3,w0,w5,w2],[w8,w18,w169,w0,w2,w4],[w8,w18,w94,w0,w2,w4],[w8,w1,w0,w22,w2,w4],[w8,w18,w1,w20,w2,w4],[w8,w10,w18,w1,w2,w4],[w8,w18,w1,w0,w5,w2],[w8,w1,w3,w20,w5,w2],[w8,w196,w1,w0,w2,w4],[w8,w1,w3,w0,w2,w56],[w8,w21,w10,w1,w2,w4],[w31,w8,w10,w1,w2,w4],[w8,w10,w1,w3,w5,w2],[w180,w1,w3,w0,w5,w2],[w1,w3,w0,w221,w5,w2],[w8,w3,w0,w5,w2,w126],[w52,w8,w3,w0,w5,w2],[w8,w1,w3,w0,w5,w2,w140],[w8,w92,w1,w3,w0,w5,w2],[w8,w1,w3,w0,w5,w2,w58],[w8,w38,w1,w3,w0,w5,w2],[w1,w291,w0,w2,w4],[w1,w184,w0,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 1009 [2464387308605031219,12696521468656222720,8593742450378555137,6970610105921313644,49551068213527282,289338801660424372,49746671359094788,877959900501244864,17294308767437045534,1016484324071722873,5886279481559089584,12817274561430049013,6627992246803584005,6583036631126639680,17296249213528572735,15141102269355061414,14109301562280047690,220105799666536691,823951962972418784,3703687476866646050,17301422510245085236,4611743950657692483,12419526927281309019,16164251596325404763,98798571350918577,728222090804611840,12691719635314257988,1360116774315491761,2571979264816823343,1160854481032781857,1164330179261046001,1288066961523161883,5977420270924796849,1285481592993682491,2166296366023948424,17366252828880802107,1272119629354832129,1229618744509807267,9833346554655793408,8593153830563088785,16215128371616026900,13221080280300654594,7037807880383935018,3739039634401176491,4995710545260854068,2435167254335386545,3223646301610357010,537906631476044034,12748759349184051985,12682668375276219139,1104818988664506113,121597306356112137,9804635748008198576,1234005134601618353,13294925459898244624,16220623427107688451,17488237876109198418,95402440774943206,1229506952457073121,1241604818557479723,1490974120389222144,17677668160537392199,12804877705424207952,8875235298355777859,2603557445729005072,1016408003647111204,12817274355195069424,632222972386113,30117939613009588,12876074495423414704,4256216112774744082,6069580281644191761,12102211132990651205,18252872941416713019,6573983713917090565,13238244276262604891,6078552259463329715,8888715954326695764,13236389914660891678,2167838606907257111,12682201495206206224,4268140578354182919,4268223819903875963,6031371786778270555,202445470631155125,1418962738431048575,4258068446704021855,11718966450993012555,17659429006185166706,1505682104880915958,384246405334458223]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w1,w100,w0,w7,w2,w4],[w1,w98,w0,w2,w4],[w30,w1,w12,w2,w4],[w144,w1,w0,w2,w4],[w1,w492,w3,w0,w5,w2],[w30,w28,w3,w0,w5,w2],[w30,w1,w3,w0,w5,w2,w140],[w92,w30,w1,w3,w0,w5,w2],[w9,w1,w3,w0,w294,w2,w4],[w26,w9,w3,w0,w2,w4],[w9,w1,w255,w0,w2,w4],[w1,w3,w27,w7,w2,w4],[w1,w0,w27,w7,w2,w4],[w1,w27,w7,w2,w4],[w11,w1,w0,w27,w2,w4],[w82,w1,w3,w27,w2,w4],[w1,w3,w0,w120,w2],[w33,w9,w1,w0,w7,w2,w4],[w33,w11,w9,w1,w0,w2,w4],[w77,w1,w3,w7,w2,w4],[w77,w1,w7,w2,w4],[w42,w1,w3,w0,w2,w4],[w25,w9,w3,w0,w2,w4],[w9,w1,w3,w0,w6,w2,w4],[w9,w1,w3,w0,w6,w4],[w9,w1,w3,w0,w7,w5,w2],[w42,w9,w1,w0,w7,w2,w4],[w42,w1,w0,w7,w2,w4],[w493,w1,w0,w7,w2,w4],[w25,w9,w1,w0,w7,w2,w4],[w25,w9,w0,w7,w2,w4],[w79,w9,w0,w7,w2,w4],[w9,w1,w0,w6,w7,w2,w4],[w9,w1,w0,w6,w7,w4],[w9,w1,w0,w6,w2,w4],[w9,w1,w0,w6,w4],[w148,w9,w1,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 1009 [5417868986625206183,6102452289369941603,8526841623241909,4479567799846569442,2166761875573975594,2318840073673380320,3215339374714265390,11524127696463454238,11621335721140370957,2382968329953649185,207483493416898849,11173745154442518814,17409537028253551025,2166989237967044412,1781377825086999435,5545427873402566065,6980321540205516239,12351740640908506194,4073105346891279252,7147548379165930393,12898838417272580915,3919029648975902586,16150805594905074355,12329636428656619953,3583206834812092443,13596856221569122739,1953167018616863393,3891162984263912203,3472753717033507638,12855026471864048432,1969510482484096241,3472469590724636699,795784407068569776,1991069370917519363,800245501516626446,12731676965288483595,12732160340176269489,11579628870483774208,231432080136865703,15356696052923118003,12912664673993316559,47854250786238641,1999062441157204763,8870838860860481307,13092447574952713163,11309412789141274135,17774131486486364934,2182871457185609229,712516978891186656,12369904608248482622,13162801986106210167,13455268853659121338,13224687394708917758,12355532855934949690,16946107663285689259,50796620684746975,301521567645006251,9129974314445700784,8722094906296465387,859038826717432185,18352330530097723648,3236729139654488130,4257401038317114603,13164967337906904897,12803478588162486448,16936743023950331757,16072198270841809771,4810512815729062752,12733551963449372791,14893600528246470446,8394341028625170097,8322403830984652464,12733563212161840240,826387489587797489,18356307459362794547,12910902034071584546,3509160845150729008,12835455484969054387,12686090308240666814,17343134254494590846,12610293253278498,2843795229673200395,3182931646324060543,18353152745497489920,4824305088965897031,12701535427248259307,795860811261152000,8205289140910423280,16941981050194625539,193421689255984896,17905511677233966,2157426443346345739,19686423920881527,12042045623789206539,13888382028662633647,17306212068078059698,2158001303532336925,229660500953575448,805149275460777024,1156311808]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w31,w9,w1,w0,w2,w4],[w9,w1,w0,w7,w5,w2],[w9,w1,w0,w15,w2,w4],[w11,w9,w1,w0,w5,w2],[w494,w1,w3,w0,w2,w4],[w9,w1,w0,w12,w2,w4],[w9,w1,w13,w20,w0,w4],[w9,w1,w0,w22,w2,w4],[w9,w1,w0,w78,w2,w4],[w92,w9,w1,w3,w0,w5,w2],[w38,w9,w1,w3,w0,w5,w2],[w1,w3,w106,w7,w2,w4],[w48,w1,w3,w7,w2,w4],[w1,w3,w0,w103,w2,w4],[w1,w3,w0,w7,w2,w125],[w1,w106,w7,w2,w4],[w48,w1,w7,w2,w4],[w1,w0,w103,w7,w2,w4],[w1,w0,w103,w2,w4],[w1,w0,w7,w2,w125],[w1,w0,w97,w2,w4],[w11,w1,w106,w2,w4],[w11,w48,w1,w2,w4],[w11,w1,w0,w2,w125],[w1,w0,w495,w2,w4],[w1,w3,w106,w301,w2,w4],[w1,w106,w301,w2,w4],[w496,w1,w106,w2,w4],[w134,w48,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 886 [3670692373847572151,3172418563344478276,306252145898818389,17344860108366065675,845814714362189056,17351512044565756683,3072613849378848871,4612182738970205986,4642720972150031396,313945023367471134,11746739519960564160,13453160984506772087,4908364149433023419,1953286744124883120,50599273886065163,153760244578582562,16155239065346760494,12472870358896614898,1272299815674446354,301478392056849455,196047322401997615,13267028478907244612,2442078834502147157,16962301169692456004,4747650892620360567,14201289999005954611,1490999036597975827,2765741076313595707,7396782412815026473,9818520854548718630,3722827919567467700,2965952590361764514,17620411274202719267,3666568275595871757,2464070279282988951,4774439210431687218,9832107480512669362,2967349094994655159,12856409298886143529,6321287750650184230,12912438070680436325,306251260705841956,2531643116214150320,3617008899736154786,14271326695251391026,8301260288141299563,3908512255581500018,6761948625739359910,485780445557163701,3603779317998498352,11665206133884138275,2159199249435404834,2540034589693144024,2171618079143043875,7775497673355822563,2530499967802849295,2832253450504250430,4747535226838594162,7053273506496242238,5036746376229306942,16304968227370443326,16299620233472269877,11395322998429704770,2495590480574116325,10549152308091086242,2766940967365452946,13008720523915109412,2531936015883024820,2766093236667822595,4612218938040780262,2171911661682566144,6800965724830704614,6788580807401415652,4081122]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w135,w48,w1,w3,w2,w4],[w135,w48,w1,w2,w4],[w497,w1,w3,w0,w2,w125],[w498,w1,w3,w0,w2,w125],[w194,w1,w0,w2,w4],[w28,w1,w3,w0,w2,w50],[w1,w3,w0,w7,w2,w50],[w1,w0,w7,w2,w50],[w11,w1,w0,w2,w50],[w499,w1,w3,w0,w2,w50],[w500,w1,w3,w0,w2,w50],[w1,w3,w0,w68,w2,w4],[w16,w1,w3,w0,w6,w4],[w1,w0,w68,w7,w2,w4],[w1,w0,w68,w2,w4],[w16,w25,w1,w0,w7,w2,w4],[w16,w1,w0,w6,w7,w4],[w16,w1,w0,w6,w4],[w63,w1,w0,w2,w4],[w1,w13,w0,w47,w2,w4],[w18,w1,w0,w47,w2,w4],[w10,w1,w3,w47,w2,w4],[w1,w3,w0,w47,w5,w2],[w161,w1,w3,w0,w2,w4],[w19,w25,w3,w0,w2,w4],[w19,w1,w3,w0,w6,w2,w4],[w19,w1,w3,w0,w7,w5,w2],[w161,w1,w0,w7,w2,w4],[w19,w25,w0,w7,w2,w4],[w19,w1,w0,w6,w7,w2,w4],[w19,w1,w0,w6,w2,w4],[w31,w19,w1,w0,w2,w4],[w19,w1,w0,w7,w5,w2],[w19,w1,w0,w15,w2,w4],[w11,w19,w1,w0,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 1037 [11199124630749680162,2616067063229243291,3612768865281534756,1006193943123084288,158244129358357446,2158114493490790464,4766693125592939273,8893241030104721842,11182439949372766642,4920824119790514227,4486118621954711130,5385658721791984357,1268635966610415088,2157947558741336491,5599579697542009145,12890432443904602539,5208727381518637901,2163231621035570312,17312969179874562527,4630902992736561437,5157148267626053124,990719043463741444,16437584365864898629,2181348878248910321,3146628191945114080,13296952699780194052,3107006229753421639,5169486594120045892,12978814156307693611,15799923514951093693,525355977072182491,8761657043259863780,8380834162809748347,16130561560820074311,13671116494402700433,987655287303323725,15842442060383354544,8206867656559230987,17127264208558077731,14492018157996170753,2161043783175897099,11533597557881822185,16100443932324006468,288259092265152673,6526243070495126592,16934275529815986655,15789065347015290880,15792467969084658143,138962760017578971,4187769173973414640,10511201547747328004,7646532405240479239,15842407975519117067,16077292392845270795,4766138943638715041,136414494825334596,14564065206050357250,16495029513305825759,2882833735313792513,1306363448812185640,4256204792491247633,1729683661110331136,10444278617748871192,10991316406696491861,1745198805197140923,1241612614031761665,13020671455888954368,8591312929040730135,13237969892431010343,12949733642449959867,4263415862573296419,4878443697588967715,12935386976585487479,1419677668211981046,7684955328260014276,2480170081384393506,1953989052107530803,14117438098156991372,7722298911884452408,8578208812274790879,2158545693536465375,2162930351304543019,5815043223916082955,13236606018163252725,12816963524083466304,4903975201873627896,14219746847580504171,12817319307365494792,12686452525111309653,13814147215416819717,12611681902861238341,5377863113217982472,2603655293642719810,17532306925176243234,136247375007365917,6557317734787275550,79710329789356]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w19,w1,w0,w12,w2,w4],[w19,w1,w13,w0,w5],[w19,w1,w0,w22,w2,w4],[w10,w19,w1,w3,w0,w5],[w92,w19,w1,w3,w0,w5,w2],[w38,w19,w1,w3,w0,w5,w2],[w99,w1,w3,w0,w2,w4],[w10,w25,w1,w3,w0,w2,w4],[w25,w1,w3,w0,w5,w2],[w3,w0,w51,w7,w2,w4],[w26,w3,w0,w7,w2,w4],[w24,w1,w3,w0,w7,w2,w4],[w24,w3,w0,w7,w2,w4],[w80,w3,w0,w7,w2,w4],[w1,w3,w0,w6,w35,w4],[w1,w3,w0,w7,w2,w56],[w1,w3,w0,w7,w2,w141],[w10,w1,w3,w0,w6,w4],[w42,w1,w3,w0,w6,w2,w4],[w1,w3,w0,w6,w55,w2,w4],[w23,w1,w3,w0,w6,w2,w4],[w23,w1,w3,w0,w2,w4],[w86,w1,w3,w0,w6,w2,w4],[w1,w3,w0,w6,w5,w2],[w1,w3,w0,w6,w5],[w28,w1,w3,w0,w7,w5,w2],[w1,w3,w0,w7,w5,w2,w126],[w52,w1,w3,w0,w7,w5,w2],[w91,w1,w3,w0,w7,w5,w2],[w1,w3,w0,w7,w5,w2,w58],[w38,w1,w3,w0,w7,w5,w2],[w1,w3,w0,w53,w5,w2],[w42,w25,w1,w0,w7,w2,w4],[w501,w25,w1,w0,w7,w2,w4],[w99,w1,w0,w7,w2,w4],[w25,w1,w0,w7,w2,w35,w4],[w10,w25,w1,w0,w7,w2,w4],[w25,w1,w0,w6,w2,w4],[w25,w1,w0,w7,w5,w2],[w1,w177,w0,w7,w2,w4],[w79,w1,w0,w6,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 1071 [12817000112943399650,2170975942057140268,16068845824606384607,2026040122847268785,1170396114866178048,6777936183203009201,4615136019074531627,4912334210905195563,2158721499121205728,2613218374360236092,55170203016823874,1346595085671315588,4273963326097133569,12948143628105265429,8269135680940257559,10685255719242348441,7740416430800874411,13165062333588548523,4280234023567074227,12773357787590914271,6148460792153027255,4272823078996758331,2766711259172566331,2644178140546344486,1162652811191002699,7341712142277233409,2182871457229203398,8619891768505206726,12689803115658420666,13597640242659306298,4918847421161675596,12690665139363267379,1101275823205204401,2965934970670068407,2788408922265035582,7753961981647030338,16088478408660268100,5134174219902666433,3404871725038728308,13597568474807587917,16430260519160593228,8943572832983141554,3843737287639992392,4950270068855694942,1969513720732468811,9780543249343082496,16148502798998286363,8378977397814112693,4299684329576531015,16072053004923038699,5095619857026619585,2158820841049734191,18066128076882277564,18283967645216656413,12301435849348471837,13527611203453985418,12370136992245148343,8367190565151550267,7724460740012911431,17382508852012827103,6162196722751587577,2188120864485364869,13497362869423265028,3166272629741184443,13970091406055639119,945192704968236541,14219277089826263519,6756900297342997853,15122810805719260245,5024710643632168707,2158728011382125653,2157989175876095085,17857299211230429692,6144340962453818653,2158983015415763636,5856179325977439149,870533792261807605,15933169035027599839,16081207607381279007,4995694115155084241,12703843052183162699,1005900436008418071,1005845698260952471,16536071169724646807,13165904833641503556,13041613036876332734,7742368798260798070,16625255000795689847,17357400091314818545,5243001265908817437,17527479723762535622,12728683404636999197,3967092603910036230,3679164282613195231,17776911364003669040,17838509986068499997,9162821791895122580,12817009372664111859,7934767369445754194,2187308918443728759,13815884631220700352,3323080665981656575,16005218809919370175,1005342716340396511,16550198639706723655,3693808635499460401,13992322847166106470,18311056361781245266,12702051416564034539,4661422491523088560,801183207432850240,17343556717879626684,8627783228218608437,365594277131]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w79,w1,w0,w7,w5,w2],[w0,w51,w7,w2,w4],[w26,w0,w7,w2,w4],[w302,w1,w0,w7,w2,w4],[w302,w1,w0,w2,w4],[w24,w1,w0,w7,w2,w4],[w24,w0,w7,w2,w4],[w80,w0,w7,w2,w4],[w1,w0,w6,w7,w35,w4],[w1,w0,w6,w35,w4],[w1,w0,w7,w2,w56],[w1,w0,w303,w7,w2,w4],[w1,w0,w303,w2,w4],[w1,w0,w7,w2,w141],[w10,w1,w0,w6,w7,w4],[w10,w1,w0,w6,w4],[w42,w1,w0,w6,w7,w2,w4],[w1,w0,w6,w7,w55,w2,w4],[w23,w1,w0,w6,w7,w2,w4],[w23,w1,w0,w7,w2,w4],[w86,w1,w0,w6,w7,w2,w4],[w1,w0,w6,w12,w7,w2,w4],[w1,w0,w6,w7,w5,w2],[w1,w0,w6,w7,w5],[w42,w1,w0,w6,w2,w4],[w1,w0,w6,w55,w2,w4],[w23,w1,w0,w6,w2,w4],[w86,w1,w0,w6,w2,w4],[w1,w0,w6,w12,w2,w4],[w1,w0,w6,w5,w2],[w1,w0,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 982 [6627991700193460309,5829259581010932191,6176036758463045461,7146757295381016757,2531906050058118694,4468103766538924595,4469231627207061990,12269603233367858763,3329931804180719206,3765542216150697542,16475368809778800158,13129370045218233953,2766098012990278448,3678089804971831775,17528857590025543427,16082411664883015453,16181184904927508209,12806532955535093809,1084152678481920177,3459609162143776951,2157451949010525680,13190792005468308703,2531906049347174401,4613343129068839715,484153913638776836,12805107988443693120,58298238941130929,15200846866456790534,1967258631643875072,18383117401406174416,644541415736663819,15060845295045571039,206987480229000404,4624621587289792258,4612917668834631424,4637330045665145568,4919548955152539396,206900539877622848,13813023854592787526,2175856778360669441,7256994885895759462,12701282025948555894,7396715862190719460,8527194857963114,6801674166864330756,4973187979561419776,8576824460540117019,1953275938283192752,1949214329691813564,31655901902412557,206886579066176223,15853479639800216522,17645332235757011152,490614041426649133,18352642376112451762,13250116907549266221,8390447041342397680,2599385482838083435,16091693459618334580,3314014697335683297,9057972169538121569,6186665124477607415,15783951054203539419,15815757726322913455,16995319653342843615,17777135853885239775,1977155422848586029,13263909435131695839,17297427916411248117,16519731560694438685,17306858666287911636,4696675049771003670,12546454140814234335,3313262700370195173,3310393313752965057,1086175676414673057,17678085795410354911,8155440731827540525,12682334928440012272,2157472570514731184,820268613853437726,17401639726610850527,17428708516561902109,17880099674977742335,16118996568662577709,824772193727593506,15145025763749781310,17346673941282824715,12733667223555269165,17345336936330475190,816571346516439597,795768439388167947,5706955679624995551,7646536537958189835,17668429845420177156,16071951936629677862,16094443888764974642,3312171986378946209,16068894012713656195,3665828039628798722,16370018615505923579,806408973191219979,17522931452333907723,12835453234589928971,16070019882245602240,3665692048131928386,6848766604222848809,3310673786518642181,3310175705864466640,12971498611505118276,523226064574347121,3311237078078472927,11830376478680222594,17294953313465006859,18089029006262410,887095809757336272,18172832788581589727,16124063123075175469,13876766864478960962,15190732661107908365,1362]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w502,w1,w0,w7,w2,w4],[w1,w0,w7,w2,w216],[w148,w1,w0,w7,w5],[w31,w1,w0,w5,w2],[w28,w1,w0,w7,w5,w2],[w1,w0,w7,w5,w2,w126],[w52,w1,w0,w7,w5,w2],[w91,w1,w0,w7,w5,w2],[w1,w0,w7,w5,w2,w58],[w38,w1,w0,w7,w5,w2],[w1,w0,w53,w7,w5,w2],[w121,w1,w0,w7,w5,w2],[w119,w1,w0,w15,w2,w4],[w198,w1,w0,w15,w2,w4],[w31,w1,w0,w15,w2,w4],[w1,w0,w15,w35,w4],[w10,w1,w0,w15,w4],[w1,w0,w15,w5,w2],[w11,w0,w51,w2,w4],[w26,w11,w0,w2,w4],[w11,w24,w1,w0,w2,w4],[w11,w24,w0,w2,w4],[w11,w80,w0,w2,w4],[w11,w1,w0,w2,w56],[w11,w1,w0,w2,w141],[w11,w28,w1,w0,w5,w2],[w11,w1,w0,w5,w2,w126],[w52,w11,w1,w0,w5,w2],[w11,w91,w1,w0,w5,w2],[w11,w1,w0,w5,w2,w58],[w11,w38,w1,w0,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 855 [13222206079475168836,13740483241884940094,16070039869398720078,306337480451338578,5782692566439101742,3310679118195273040,16509639078098701093,3831984803092358471,5783816009425877771,3311362743965055829,527730212114456405,13094307035749424624,13190475345844055541,6575006957237668747,6597155028389854203,1360004821567070043,2679073617993805307,13812792613079831263,12707751606338237877,13920059456136895237,15361198545894039307,6076970526052275637,12753038755292577716,6072360123092563295,1079556986300005007,12709966681861256511,13816272761612479999,12707850853638061503,13091981000654583125,16554917629687169264,16225889764349689777,17345825830156295947,12926140150277074998,1292610256432906165,13070255337713414144,5476645625035566591,13641197958983890245,5500373968398185909,76289197760072448,17898113567793733883,17314933214601544237,3311756935306133021,8133290147222577061,16571969193602375513,6627924617679167413,16571843978478149467,18112475908680265208,2513003224969536223,2354738488605417041,15433259520341761838,17739103776732881986,4774381376527025186,4909522221529285212,16078604127815398507,4372269881887048050,4964706213788393276,6349868778829148267,14011507124067124293,12556563802344245953,4570601985849704928,8277494019108560644,2179901637842145523,348762838961877728,2066057489814774814,2260314630404462308,2514730566568781378,3595594560660448742,6800968373521335902,4918850205004375008,6153937934944187235,14084776882453209884,4913431034242941754,4913931602078392115,16299620233376707651,568590329393832514,6605755458314691614,5052533358280442340,2181402886769376838,16775925235848893509,8277340411162734064,9202874896893347322,6605844262628853752,6560845039056685963,12397946932464720908,6558842008039611227,6079115488117289183,16072461707203985220,17713859493026778226,18212464595916586851,6582871413762010310,890405685065676095,13092064563636755212,14797421393038749173,2043416171051293787,80803041106839679,16658235987056346432,18070054438377283500,5452733295009728557,76372150482977248,17705251432146465039,13856173832507496493,4915210]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w188,w1,w3,w0,w5,w2],[w1,w3,w503,w0,w5,w2],[w82,w28,w1,w3,w0,w5,w2],[w52,w82,w1,w3,w0,w5,w2],[w40,w1,w0,w12,w2,w4],[w1,w0,w12,w199,w2,w4],[w90,w1,w0,w12,w2,w4],[w132,w1,w0,w12,w2,w4],[w1,w20,w12,w2,w4],[w10,w1,w12,w2,w4],[w31,w1,w0,w12,w2,w4],[w1,w0,w12,w5,w2],[w13,w0,w51,w2,w4],[w26,w1,w13,w0,w2,w4],[w26,w13,w0,w2,w4],[w1,w13,w20,w0,w5],[w28,w1,w13,w0,w5,w2],[w38,w1,w13,w0,w5,w2],[w1,w3,w0,w304,w2,w4],[w96,w1,w3,w0,w2,w4],[w18,w3,w0,w51,w2,w4],[w26,w18,w1,w3,w0,w2,w4],[w26,w18,w3,w0,w2,w4],[w18,w28,w1,w3,w0,w5,w2],[w38,w18,w1,w3,w0,w5,w2],[w259,w18,w1,w0,w2,w4],[w18,w1,w0,w304,w2,w4],[w18,w96,w1,w0,w2,w4],[w96,w1,w0,w22,w2,w4],[w130,w1,w0,w22,w2,w4],[w1,w20,w22,w2,w4],[w10,w1,w22,w2,w4],[w1,w0,w22,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 971 [554702206189781989,22522077013954696,382856894745130325,3311646560266485829,10089051484545594664,13582639963279207925,5151887259524137393,17565101237070212596,2457594434153510957,3314281948921338651,16116181784647098248,3313948798462327682,10583450525771161380,836580687260361248,803523862537681947,2967293949869396703,795777947656229599,5273139301731978267,2428044461846838299,10583207787900314034,3312559012871205303,2606671635274719897,1955171998529470987,2462223108311986658,13164229049808849675,2306081800539078832,4614897889204404959,4918140596848353028,11736103831055758816,4612812030775058128,17429106499715727872,1953357370866281005,13812737569252982795,5345192234021216000,2457628407586618139,14105749138688025311,12805632059771040979,15277466794251387974,3310145773865383252,7651036017501080568,2026039566129691403,4899924790689530948,11736376211724431360,360362930409234185,1721176798934474941,16073802413393188834,8980462300467952290,14218903646617373243,1419444227006993339,4286365889948811579,4318172493467619708,76594711720419516,17298609688447811918,1161648328681765421,3246462292532699871,3116491220709560324,12682224696298081732,3310222199103356930,1184691977666444250,1237101294621113147,16081099833289908959,1241751108895579298,3310145911959647291,1093281726308675818,3098495166737211137,8753514109800198624,10728828474714900153,12367417271817829193,13452964748590752887,4948078597341952955,2738296415315664299,10668457668339966617,7721054470622282242,4231826359589081570,12338376169682614963,6919237102774383539,2164295504179097724,17854836815393439868,14147288233104703633,1117442829636098264,1306456308727640497,12989526264654901640,12975375549933412929,4717159155766084678,17620384405010167476,4879443794160473408,4789316402320522052,12989433256600646280,17502144870142069203,4733758965640722989,3111408668135136324,2030632776877139101,3333158168199094101,4909561614208119519,2270365835771921376,856842831707259336,16437580107125912606,1000955859568373237,2066057644433597470,384457717727973860]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w228,w18,w1,w0,w2,w4],[w18,w0,w51,w2,w4],[w26,w18,w1,w0,w2,w4],[w26,w18,w0,w2,w4],[w18,w28,w1,w0,w5,w2],[w38,w18,w1,w0,w5,w2],[w3,w0,w51,w78,w2,w4],[w0,w51,w78,w2,w4],[w72,w0,w51,w2,w4],[w3,w0,w51,w5,w2],[w26,w1,w3,w0,w5,w2],[w26,w3,w0,w78,w2,w4],[w26,w0,w78,w2,w4],[w26,w72,w0,w2,w4],[w268,w26,w3,w0,w2,w4],[w33,w26,w3,w0,w2,w4],[w26,w3,w0,w5,w2],[w1,w0,w78,w5,w2],[w85,w1,w3,w0,w4],[w28,w1,w3,w20,w0,w5,w2],[w92,w1,w3,w20,w0,w5,w2],[w269,w24,w3,w0,w2,w4],[w33,w24,w3,w0,w2,w4],[w107,w1,w3,w0,w2,w56],[w504,w1,w3,w0,w2,w56],[w38,w1,w3,w0,w2,w56],[w505,w1,w3,w0,w2,w141],[w506,w1,w3,w0,w2,w141],[w33,w21,w1,w0,w2,w4],[w31,w33,w1,w0,w2,w4],[w10,w1,w3,w0,w222,w2],[w31,w70,w1,w0,w2,w4],[w10,w151,w1,w3,w0,w2,w4],[w31,w10,w1,w507,w0,w2,w4],[w31,w10,w151,w1,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 831 [4262802668831142983,4485589902930808661,4674572732562805728,279542110767412921,8349991545602122014,6030751012996843330,106960744842236149,17559835367525507329,12686921629995842448,17328811267032060403,4976479022781308561,15227479010237985093,1226026601959992088,1346876709064798523,1420116372912573201,16071573416095953841,3098523822915060352,2182871457152048736,2450865540101695030,7146755232095646896,2182906665170264158,3342200917679039456,17348395308461219426,17369287218409792781,16213769127601486381,8899421024702962104,1418980334036003739,1225029760757469200,2182871446489805131,2188751500620136934,4468103766549096931,12961428334895325667,3905529846098190820,2254979237231569763,2281971642104953529,5425618411949902521,12817300825550074591,13093002060401718707,16069703240770454963,1156495875226071936,2185055381956414977,5783754142396560095,5967338020728079406,137432220068676446,12987926003478291230,13237346900046662468,12948155752310844921,13239636085603773939,1131211906592232121,6679647123647004895,9805368946991386052,14632499139644144305,3679804497631329812,3536183523900832435,5169204464734765105,16229584479101366704,1267532359056429746,300398746415475579,2183318125804550939,12804924586790831147,195027296689597255,7148980336364571422,1383532193265162369,13133819995634078513,12818453196049769652,121608301483217988,1953486863356506139,16263749186980261902,12731705833456409344,3692391780484193025,1975710363226847641,11212691148252569451,3536224228480246651,12686195154838688561,6155130992205692934,1058689241708213,1006196845961338987,12807043005320398680,6344993188704682422,12712259235857416927,28575409]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_12 : List (List Nat) := [[w31,w10,w1,w22,w2,w4],[w31,w10,w1,w0,w6,w4],[w10,w28,w1,w3,w0,w5,w2],[w10,w92,w1,w3,w0,w5,w2],[w28,w1,w3,w508,w0,w5,w2],[w28,w1,w3,w0,w34,w5,w2],[w1,w3,w0,w34,w5,w2],[w149,w28,w1,w3,w0,w5,w2],[w76,w28,w1,w3,w0,w5],[w28,w1,w3,w164,w0,w2],[w165,w28,w1,w3,w0,w2],[w150,w1,w3,w0,w5,w2],[w1,w3,w0,w183,w5,w2],[w52,w1,w3,w164,w0,w2],[w1,w3,w0,w295,w5,w2],[w292,w1,w3,w0,w5,w2],[w509,w1,w3,w0,w5,w2],[w290,w1,w3,w0,w5,w2],[w1,w3,w0,w122,w5,w2],[w3,w0,w510,w5,w2],[w305,w1,w3,w0,w5,w2],[w305,w3,w0,w5,w2],[w1,w0,w511,w5,w2],[w45,w1,w3,w0,w5,w2],[w45,w3,w0,w5,w2],[w138,w3,w0,w5,w2],[w512,w1,w3,w0,w5,w2],[w1,w513,w0,w5,w2],[w38,w1,w297,w3,w0,w5,w2],[w38,w124,w1,w3,w0,w5,w2],[w124,w1,w3,w0,w5,w2],[w38,w1,w3,w514,w0,w5,w2],[w38,w1,w3,w112,w0,w5,w2],[w38,w1,w3,w112,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_12 : LevelN true s16_T 6 s16_d_6_12 := levelStep_fast (nl := 541) (nx := s16_x_5) (decHints s16_P 786 [12971988565198904132,12741159235585498945,5887338791642884865,13956685268263296773,8948072035224777147,481914903231011584,12683633742039751424,15253984066463079169,703370211922095608,421916364445745375,8650835081544680764,556113537467696507,12993693146335134431,16081099982311729943,7281749612343508162,16095053597380071647,3313086779685205330,10028950821197337656,12889156291399482235,1178536958257540606,3102605182824120543,16103467854205824497,13479690902908944066,3142153112342600603,3312326894648265851,1852018617455967164,13507104064251440027,8869752790093475319,8897732636881303473,13094136419733321137,12671712848435001525,3103737891942953661,16094557809757879054,13092723560226664658,12686997852863455925,13245613243591885490,3110599051708804597,3310562513563786001,12818006798689820645,5404621579335295669,3124191008818867080,13093566496413666123,17489080315168535218,16086318772748257293,3311747464204194688,12760870043795084503,280658802063683591,9811958482624238303,10183169502955132315,4976745530109809963,6148742262710076389,16513340092910883087,4341773521896267525,13238247265809021832,18041232450297746355,16506243855040985900,6147729128328270322,336694648386845563,16230415964494241600,567870321190631345,1172435637408424222,6573857428990950145,554986979664616251,2163332789006519134,1006475216508640123,16162238220220817208,5899851831357152850,12877169035159929902,1153229070152258882,17562272403454176043,4263206480240393107,16658237103181540235,15194928737253272363,13601679270940111797,16108106128589764787,3312629382059523281,16261983182867106807,17349100378164950461,16335647793095575597,1226198731944832529,3098647552068365072,3106922876070387755,13902698172885622814,16085476561672602341,13462067820170516946,1225308037646206903,8879816563259638960,1742319535374678907,6319604362492197691,15195071672771903988,13019917186593598972,17850811930329820663,12879081132814990209,339089394137825972,307243]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := (((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ (s16_d_6_3 ++ (s16_d_6_4 ++ s16_d_6_5))) ++ ((s16_d_6_6 ++ (s16_d_6_7 ++ s16_d_6_8)) ++ ((s16_d_6_9 ++ s16_d_6_10) ++ (s16_d_6_11 ++ s16_d_6_12))))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append s16_l_6_3 (LevelN_append s16_l_6_4 s16_l_6_5))) (LevelN_append (LevelN_append s16_l_6_6 (LevelN_append s16_l_6_7 s16_l_6_8)) (LevelN_append (LevelN_append s16_l_6_9 s16_l_6_10) (LevelN_append s16_l_6_11 s16_l_6_12))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 452 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w1,w3,w223,w0,w2,w4],[w102,w1,w3,w0,w2,w4],[w1,w3,w131,w0,w2,w4],[w10,w1,w3,w65,w0,w2,w4],[w1,w3,w65,w0,w5,w2],[w1,w3,w0,w185,w2,w4],[w1,w3,w187,w0,w2,w4],[w1,w3,w88,w0,w2,w4],[w44,w14,w1,w3,w0,w2,w4],[w8,w44,w1,w3,w0,w2,w4],[w44,w9,w1,w3,w0,w2,w4],[w16,w44,w1,w3,w0,w2,w4],[w44,w1,w3,w20,w0,w2,w4],[w44,w1,w3,w0,w2,w35,w4],[w36,w44,w1,w3,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 932 [3349125516406400233,11051394194002049642,13095154145347266153,11033344434387182939,11070947027270085033,13498786959039078201,8589462914372819893,17646619510257383879,13734458902178817427,1690473734373613991,11067089342833244391,1382943003888039253,8839637639220237029,10635588204083443659,4831612306463982345,3688557020341646307,1383927854873536047,16545685256197706035,4563641957271622852,1537182493403207001,11670443051286103429,2966286808579920353,8607010496754624810,4100289517966555514,9404205356119339803,6329059114524955938,2191399694681368350,12076287669841289826,7559053893278603174,6608394003331704934,2463031274628259429,3058477951980546346,16656407290785200506,6158520904578967080,12822056205681384373,8535136873627054821,2479681477297797674,3004652060348408370,12903826313432218259,13378949014991230259,2842631437234086810,2843806094745838250,10535426628478802346,12831506468618512025,4229417958669196074,8829994749083728674,2389918512726026872,1914357163961231496,6537418697083594615,3366750344235815445,8582357488667988242,10600545166311234193,11066140320958075161,3076559465140628259,11149110692465418907,3636220413120422619,17909362384441602930,10512325254457306498,4211844438652040083,6141981026360767354,3551122674295060511,9399418726601399139,4959787773521459320,5528477614113624371,14633060992363928081,1536103640346989361,4148790764813563768,6139271829656139578,7148957758840975157,16378799420247578753,4583534866]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w10,w44,w1,w3,w0,w2,w4],[w44,w1,w3,w0,w5,w2],[w8,w14,w3,w0,w2,w4],[w14,w1,w3,w127,w0,w2,w4],[w14,w1,w127,w0,w2,w4],[w1,w127,w0,w2,w4],[w153,w14,w1,w0,w2,w4],[w114,w1,w3,w0,w2,w4],[w69,w1,w3,w0,w2,w4],[w14,w3,w0,w17,w2,w4],[w14,w9,w1,w3,w0,w2,w4],[w14,w9,w3,w0,w2,w4],[w19,w14,w3,w0,w2,w4],[w14,w1,w3,w0,w7,w2,w4],[w14,w1,w0,w7,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 883 [12355346446459893531,1272122548041788313,12805478957849103155,15327082943722605409,12960441307665544000,4491308245971972412,4563644736178836861,14122742341467381342,4256940940087071461,2185587108773516001,1450039226802503039,10512452223522685425,10657238779907212185,7053960693948638873,8583407220427743278,6152023083971955750,5417942925295412043,677389205388672611,6917639776488435729,6946345296461588022,3342622977289446758,4468668272689210115,16662757758720155211,8583389214680691553,5791741166344436346,2172824943398453038,7255944550491890662,7189546032815138358,3684824323100920678,4468105205454615115,7383219921889588070,13167236366687463082,1154019221775457844,1153203384952860673,31712243372080832,461221490526167159,3724489745515774175,12898660347953767227,4785494980512563,7410688531493650655,18266845279808783969,17969900442293895589,7737008579116361224,12869915553374005534,4508263644075038356,6992314510808813387,3644516092109947747,9814356633977446379,2961538115781783864,12365026621471992497,3356059797209946545,1373936100957723025,216225593979573009,217017771833399696,11030159916975960491,16157084890793769657,1166970510136901681,4148096800507572227,16081949917820391759,4049749347166006336,9291092888530488,2175289456341232050,7455333576964944128,6198719050683164279,4122588402969097397,461280734845645577,1226305136077196062,16588551850877891760,6946345468299257074,16624464312561657190,14294956604287626801,16479762074984001132,15873]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w11,w14,w1,w0,w2,w4],[w14,w1,w13,w0,w2,w4],[w18,w14,w1,w3,w0,w2,w4],[w18,w14,w1,w0,w2,w4],[w14,w1,w3,w20,w2,w4],[w10,w14,w1,w3,w2,w4],[w14,w1,w3,w0,w5,w2],[w16,w3,w0,w17,w2,w4],[w1,w3,w0,w17,w7,w2,w4],[w1,w0,w17,w7,w2,w4],[w11,w1,w0,w17,w2,w4],[w1,w13,w0,w17,w2,w4],[w18,w1,w3,w0,w17,w2,w4],[w18,w1,w0,w17,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 983 [174732318291750086,4495549325970112544,2759410682878256740,3617036133736657638,11267450354148967142,3071490183385579682,17316431691438424098,1297355551119959053,1004930736699947778,3225154301926048484,8534602862797324492,1925740423837414404,709802624033357921,2497817122945278155,2394529315746220160,14700345161348547072,517361851078328609,1419767509323669252,17294361127069549489,373244718559072608,76842673448738565,17382520725616394513,6989610673781139469,9684593553536575030,4115842996777510534,1225047688790879792,72090993416882944,7371839551007890960,6919218339999063558,1385758142970758785,3797651649610133808,17874206383458451679,72075252810599243,4613110432788644304,3166030722725122380,4298105304358846720,5256739872350213041,17645122100816450481,544732205231851277,1298356106927407376,4321513230722863633,2443537186859915673,672459054997639697,17575606524069359929,3324748540109870349,2955195551590778102,2856027779305056553,12856404910570709671,8766858224073927460,1090507022591948585,7715200465635759604,7210178301191107599,3633264904963317603,2536409648910770994,3040883451164833314,3684000773743191863,2689551850786065907,1104779044459579123,103328864217117876,8260223911356063563,2477650368951280290,3906348476524274406,16303631942441645622,5919188897319423473,17631728822898336349,6782858783465941261,16330653281781610895,12689738441626411537,2173129929111048737,13904057163261890783,10084240822961955106,10923805421343979041,2598466601835709001,8802851080790482990,12835841827118131826,17586313037731293990,13768086875356341659,2814843185795156746,17776850581946898209,1234286606862520640,14628502346131382561,1004603055781518512,16223462383979454277,4]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w10,w1,w3,w0,w17,w2,w4],[w1,w3,w0,w39,w2,w4],[w1,w3,w0,w32,w2],[w1,w3,w0,w17,w5,w2],[w515,w8,w1,w3,w0,w2,w4],[w33,w8,w1,w3,w0,w2,w4],[w33,w1,w3,w0,w2,w4],[w157,w8,w1,w3,w0,w2,w4],[w1,w3,w0,w29,w2,w4],[w8,w30,w3,w0,w2,w4],[w8,w9,w1,w3,w0,w2,w4],[w8,w3,w0,w2,w37,w4],[w16,w8,w1,w3,w0,w2,w4],[w16,w8,w3,w0,w2,w4],[w8,w1,w3,w0,w7,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 937 [17775710065744517427,9913436043208757844,7135444104495457923,17523807086447891302,4072250285424514746,1440108667515506163,4508471089580490385,11690765049086827506,1306385776207045233,9444474239067527969,17553687809025457857,3406988447273535501,3356837293688208158,10364456838146986383,3224341703757455144,11184691734480296847,2175178146126737651,2159723428114397617,13766403429046214913,1287761560773673223,17298841707095126209,3448618088565584157,1736188329703710238,3699412062416509713,17994619067068756514,4229481635284923216,12336241317437420459,3495656305920260915,11217115453906950944,1433177374986595483,4265757548415202099,8195050488457311035,17053780699810740139,12946702055311653868,12335377182060905274,3922383989548202675,14635312290583228187,17013246662242716443,17518654082274563951,11250306406254580456,17370904592300085041,3691459945980451085,1433036637548546097,16398565992639435059,8334442191268335857,11461953497337918371,5827561136381230065,14547633414661711866,12104126842906817342,10633464889514140127,12890150516582195343,16595360665421028916,6801757716562972707,9477894415273537792,3573934728129241960,2346720324670929032,12364973844913859249,1373936059969378737,4115780133403701777,3684476010510882041,3004532689640366898,10565328796829257951,10451079026273542958,2216642277411403838,3560590359656182057,1286253891996041103,3076848287192435441,4157855117473231257,12334956058645281195,17510872843388426937,27866091430634448,4228881150042005553,12322747100538966955,224621201621466287,13795704647450896,4225333094325945091,10924222115908907895,3842049057932089203,4123422529931060782,7712428802842681,3581244385226595275,11191710816932060955,347628051355]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w8,w1,w0,w7,w2,w4],[w8,w11,w1,w0,w2,w4],[w8,w1,w13,w0,w2,w4],[w8,w1,w3,w0,w2,w178,w4],[w8,w18,w1,w3,w0,w2,w4],[w8,w18,w1,w0,w2,w4],[w8,w1,w3,w20,w2,w4],[w8,w1,w3,w0,w2,w35,w4],[w8,w10,w1,w3,w0,w2,w4],[w8,w10,w1,w3,w2,w4],[w8,w1,w3,w0,w5,w2],[w1,w184,w0,w2,w4],[w1,w57,w3,w0,w2,w4],[w30,w9,w3,w0,w2,w4],[w30,w1,w3,w0,w7,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 1042 [5708936187983312486,3834692896040170295,11681760616660755253,14931178143961253347,8019212813102101344,13021231498998689800,10439144965165092337,2460767094308053511,9875816959389689587,11257242199742698323,5413381588566187043,2320237138486389186,16084189300076716835,12724068148332161168,13385184222185590260,1738159912211065283,13094210965472932792,3009139173966446419,12842894016022438400,11284905497879228963,77193454770988559,1904943416070571423,1308990175106825087,3995105441068265864,10511720410386873137,1252266550892822673,1234693412473934614,12326873009701736689,4251529114713015159,2498032656289614762,12349139956715718859,1270892482593921483,1124663828716564918,13596895186662396854,11298295691745018380,8337869098850951115,12758979252792308939,17563967334064919283,13118810845932293984,11514300442412404499,6988655239768571064,72356790318534603,5692864728644916145,1086563095891987215,16394095379792093430,16357605555836261222,11461982092668298082,11028740119588758775,8041473948642946867,4266147007017470747,9938338146645381939,3702886004151650361,1385201281277178166,7160827937126203681,12181657624147325233,9938321852901432431,3688926684787607609,3689770924128110640,4547228919312615833,446027453591597345,17517609413860406835,12905965649727062916,16105755999711233,12914098539800539963,1945717286576012083,122497697731772767,12898594188898316315,5749708427273386803,1161852823361335743,6175625860246862767,6617744644292064571,8571403901296393003,4256944130367390081,17562243128815915009,10876262373644112172,5980621232185603375,4595062615663901343,79779518407745284,8825498217583071263,3337274414178049527,1918850856138988959,10837938987816415511,1277645369417527705,3004482735149424646,476081276708425951,13770197559651447777,3607705361954397843,16269550460167454993,11178235614921359393,1169162472797048306,12278913164311406142,5428350910302959206,2644186003558261218,2644178140550816358,11212638165210768971,75]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w30,w1,w0,w7,w2,w4],[w11,w30,w1,w0,w2,w4],[w30,w1,w13,w0,w2,w4],[w18,w30,w1,w3,w0,w2,w4],[w18,w30,w1,w0,w2,w4],[w30,w1,w3,w0,w5,w2],[w516,w9,w1,w3,w0,w2,w4],[w114,w9,w1,w3,w0,w2,w4],[w1,w3,w0,w27,w2,w4],[w33,w9,w1,w3,w0,w2,w4],[w77,w1,w3,w0,w2,w4],[w9,w1,w3,w0,w7,w2,w4],[w9,w1,w0,w7,w2,w4],[w11,w9,w1,w0,w2,w4],[w82,w9,w1,w3,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 961 [7361401123899335526,7257082778633004550,12912438070680445742,16162962104526250788,16344115166813742259,16584050301177324129,7257082778633004611,16581731228739330606,16302170981733121541,2455168242298268321,1299255670590296658,2652344074892079842,8349988177542259006,1340148073081611417,1007040186018037858,12260894366681408067,16303890423306813954,2450523501704978692,4715850911718711826,16146003977173032177,1006189688763654691,2384700056711074371,1234300280931427601,1358132091670368513,5898015314991394322,1230240334816265233,1197421042572153311,10745009010051520207,11181894579619614476,13497814960089375265,2383188952370782778,12331448080075462513,6695481632657314133,16947865578687771105,4545032919768191455,12802381242761976639,5411834948412846362,1382942503387340337,10628938779996656432,14923577947239551761,573076394222787832,13596846530863657377,1959368277455805617,12317654185085047219,16265800164006126047,3536077683782869813,80942608378735411,12336224824188383659,1725071282590980785,8532747245956129249,7523378756881639271,7053564367391647337,2879518657323688734,16578566196089983462,16967289238066576913,1985227277044702327,8580219219933328907,3194508035744692139,10547407972001035100,14250007302271580587,6695547435409486645,10284008178319041259,3190798934653193912,18072836387231903744,18144765361402629898,3692053442814536501,1084051141559382031,16951214595298766896,14051498224883334387,1095152077108042802,193487613099187696,14894182078004796912,4270521936051890,6638970353628241058,17592287337177308194,14282115480859879197,15141774190962538993,2322962155299785948,3229869429835833379,4949400796875916099,12930803283466177997,2450228416122936058,12068015516043905155,2478724754149346806,3616993248757437740,480]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_6 : List (List Nat) := [[w9,w1,w13,w0,w2,w4],[w18,w9,w1,w3,w0,w2,w4],[w18,w9,w1,w0,w2,w4],[w9,w1,w3,w20,w0,w2,w4],[w10,w9,w1,w3,w0,w2,w4],[w9,w1,w3,w0,w5,w2],[w1,w3,w0,w7,w2,w37,w4],[w1,w0,w7,w2,w37,w4],[w11,w1,w0,w2,w37,w4],[w517,w1,w0,w2,w4],[w1,w3,w106,w0,w2,w4],[w1,w3,w106,w2,w4],[w48,w1,w3,w0,w2,w4],[w48,w1,w3,w2,w4],[w1,w3,w0,w2,w125]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_6 : LevelN true s16_T 7 s16_d_7_6 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 886 [1229511453365119112,5878901694506540847,2386927989408534865,8205378347494162049,9638313604876885037,9899157183598069087,8176450110253752126,1484377093765167770,11212814641899255940,766024354204620932,9296240336781319345,5226529081061491336,1880000055949046827,4877376368057517102,1159826724132455880,1877422158201827089,16230552910475383121,6809900991244148354,11440015212769553684,6980442422414349974,4173133956833692442,9358267485872730883,9610545468089418528,9838782847806309150,7163418968164731011,16933635891439180049,700799778556486575,3558126354766173320,9836160657982085880,10209619621380128771,17370666411635065224,9303224872363692406,1434417053690945921,4806471853124044788,9452777098860134879,2605659090485538094,3045069081442180382,7721054815918912122,8643030161008043554,2996960962682767492,4775708662278072217,3684829955691109668,3684827610042540835,3328760673566592499,16083258218884751158,2158068938500356225,8319048404711633816,18017711738940381,3831298703760421684,3036602777655780691,6785941533891371562,2174799774725972515,2747808758467273187,4486220876479586083,2473311953086373666,8111510106577970645,2200546210060139038,11486406015725765093,7665664549874866578,9358311145052202855,7890833635866173283,6812144459475730054,7376479160042763878,11483778725748042166,7055251715023014290,4115711892896453087,2199059398401343110,12263968724633741750,17536605291976012659,3452347468609706509,3614281496673595936,14639428045304136159,6489110041083459048,2158149039405569000,6489108617492553561,16080579926174546355,2159105683092309408,3004532637933892280,10511183496780157407,37506038664]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_7 : List (List Nat) := [[w1,w195,w0,w2,w4],[w1,w3,w0,w105,w2,w4],[w1,w3,w518,w0,w2,w4],[w1,w3,w0,w2,w50],[w16,w1,w3,w0,w7,w2,w4],[w16,w1,w0,w7,w2,w4],[w16,w11,w1,w0,w2,w4],[w1,w3,w0,w47,w2,w4],[w257,w1,w3,w0,w2,w4],[w19,w1,w3,w0,w7,w2,w4],[w19,w1,w0,w7,w2,w4],[w11,w19,w1,w0,w2,w4],[w19,w1,w13,w0,w2,w4],[w18,w19,w1,w3,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_7 : LevelN true s16_T 7 s16_d_7_7 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 911 [8206999436324307431,16692442105054879518,3732134159278481025,10658904519908848432,4612586189517353448,16749063642312385584,9800680987430234947,17346471240298698904,7392208118281169421,4505397528219160419,12008415708395222195,16738547980986214006,13167236366696224915,2107425409332559492,12186162145857232656,5517437004670046897,2158397692073316831,13328717489530595561,5148927490618275979,9760572004559922295,6144073218488382583,17367110730636101,3664763798924474795,2511686647917261890,13669700612233491675,27867053558708665,16068971524908147460,5764681410331669153,233221671034553669,16357141686861558531,5512192311288430337,6493610133464236868,138960678712647152,5161652132337942592,3765086485222171684,4558861482588381734,2612655414853574133,16304191942110102084,6048989549767769921,10605576780016468803,3684844095695393630,2416777077197009826,11068918363657985995,14088250172691575523,17843507171153359678,11592154508857145869,11990666291186100503,13143199737377626522,2586756129387625323,6930587594839294480,8262453991656456222,8255826145780594471,2720959354926962583,11664159354522864725,3617202224407679645,2157829719207621122,12640367871523522794,3630800920862992583,2310121256704504435,2531932771479528755,3684845146101374771,3106909673767510787,10109206733915402719,6565680293979327595,3036035418799601856,2764689766647473022,2676583099108041251,17718038501089552511,9549874760409800583,2157825252558807688,2676583109406892682,16728653939966243039,2893600318763777570,9801818439160031262,3069610964118696159,9521904365227111034,9555401920445068344,14639692171367852584,9376527584643416578,3109885248618803848,558770]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_8 : List (List Nat) := [[w18,w19,w1,w0,w2,w4],[w10,w19,w1,w3,w0,w2,w4],[w19,w1,w3,w0,w5,w2],[w25,w1,w3,w0,w2,w4],[w1,w3,w20,w0,w7,w2,w4],[w1,w3,w0,w7,w2,w35,w4],[w36,w1,w3,w0,w7,w2,w4],[w10,w1,w3,w0,w7,w2,w4],[w1,w3,w0,w6,w2,w4],[w1,w3,w0,w7,w5,w2],[w25,w1,w0,w7,w2,w4],[w79,w1,w0,w7,w2,w4],[w1,w20,w0,w7,w2,w4],[w1,w0,w7,w2,w35,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_8 : LevelN true s16_T 7 s16_d_7_8 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 986 [4630018320256573810,9404724513922003423,11664060425695310955,17389050251154821417,1362365353170114573,9331703630549385746,4149763797622035262,16098961438998043027,13382025040250807473,11664098065521018889,7497916459032535866,16733268694321541171,1238080543647075825,1277366365526774097,9333377879325610241,4821129869740016353,4646340375900714927,9849232509972116523,16081947114476843054,11767477147656752049,7723949034123717523,13498799576163519160,17510824603343477685,11664088504542605910,6808536075320376925,13969935557667533747,3585392392005688912,7468836129595989494,7378803045177992871,6198717143641797088,16478820597584127157,4265946903078977537,4774462246501490163,2181543512930370015,4950709958970997322,4733758473446507723,8681332907031577055,7357557203033946762,7229761176194044996,7684961100410544994,5432842423248907366,7234503069469819359,7369660598669567588,12988914264344671814,12251884967866401313,7397874255021122628,16076447466076001563,7377969614755151793,7233991240473227744,5407988075700617652,17324272954267147083,3529346421656510437,15861111372279169503,16088022198087762399,8606504120194298273,16648170075872261996,8464362866976126657,13969955644470904839,13066481224952508486,2158908801994308443,12893889495036060941,16074161860243685439,2158299402905448913,14217958010181156685,6148756361409615044,15122811869070710092,15122894326835830533,16139808089358161239,3996714152043761873,15122933025363240630,17775880481144518136,2158187338766069021,16086523466894701474,8991223701665952929,8207191424479600115,16567931543855419871,2825836841375266673,2548579794135752755,2535472932767343411,16100902060763332179,7054077505365242081,16275836854687720294,16275778610661637731,7306358534698835444,12961463495700538955,2157333121316291044,7934762225434211261,2157280314647256560,7369088880636649358,9947871447142499936,16160232806526361072,5426116755149070497,17294948743994809163,4994497810224089613,0]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_9 : List (List Nat) := [[w36,w1,w0,w7,w2,w4],[w10,w1,w0,w7,w2,w4],[w1,w0,w6,w7,w2,w4],[w1,w0,w6,w2,w4],[w148,w1,w0,w7,w2,w4],[w31,w1,w0,w2,w4],[w1,w0,w7,w5,w2],[w1,w0,w15,w2,w4],[w11,w1,w20,w0,w2,w4],[w11,w1,w0,w2,w35,w4],[w36,w11,w1,w0,w2,w4],[w11,w10,w1,w0,w2,w4],[w11,w1,w0,w5,w2],[w188,w1,w3,w0,w2,w4],[w1,w3,w232,w0,w2,w4],[w82,w1,w3,w0,w5,w2],[w1,w0,w12,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_9 : LevelN true s16_T 7 s16_d_7_9 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 942 [14852294216706831974,7306336018870690271,16385893587966882998,4613008619311875689,5693676103812820996,535936097954307639,22606620725896810,1962674294958797574,14834173029319427,16068949437602358845,5408029309134639073,16070144222591720267,17428705097360470513,2159253859297336819,17542047275309787101,16513325399503994967,14386403807797835265,18311055585193164918,8079024408467894757,6337091717412910382,607780273078727135,18154537516122370527,11664041744437071645,2157274065364786678,49009562751863519,5969370867686240735,17428699587969995477,17308512062384821599,15494459303173292077,16145455194529167218,16501264313079570033,8102508993856959601,4499910904069293422,4563536335999563583,136597955657576193,7998926408278795550,16275822055238178545,6930464794277326321,14245412288616399583,206892916306920916,6558049585093090825,18370710160797069791,206974280167456541,16068898304958682451,5364314716392147970,8355305279380463092,355834896689671668,12295424026645369567,1237911688664007199,17756675059509830132,12971567612428738077,3900449287509003076,16599764873067441654,16593060611388499458,16430332327529299973,4946206541250309621,4846794810480423924,3765630593606619871,3797583479929233218,7351570314822050918,6084695130313285190,7341394361013622084,15356821929778897510,7053623475771434341,7223322878490960996,8102156052241638430,15294294979195949876,7999470782802747139,16070644763635888694,9580054021306387616,7364708971056415494,4899986764940469828,5495733516260131916,17851988628486767812,3312981227307135124,12817038153367084977,4903877793459396359,3056306399155906000,5996604707068078393,3631658823291616085,8295192792564704102,3310960697073891783,41476808925898225,752634625060451987,7559018678767482746,6608281999879178314,16502003800255911355,9508600682609202452,157051308175873109,16077289802911024469,306344977019285794,4912866326615491557,17340259959936406864,2512799882216136524,2157239004240686581,514218544370466187,15839368509045006080,8728784219660033531,53406621830688445]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_10 : List (List Nat) := [[w1,w13,w20,w0,w2,w4],[w10,w1,w13,w0,w2,w4],[w1,w13,w0,w5,w2],[w519,w1,w3,w0,w2,w4],[w1,w3,w520,w0,w2,w4],[w299,w1,w3,w0,w2,w4],[w1,w3,w0,w2,w300],[w94,w1,w3,w0,w2,w4],[w1,w3,w0,w22,w2,w4],[w1,w152,w3,w0,w2,w4],[w18,w1,w3,w20,w0,w2,w4],[w10,w18,w1,w3,w0,w2,w4],[w18,w1,w3,w0,w5,w2],[w18,w1,w169,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_10 : LevelN true s16_T 7 s16_d_7_10 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 882 [802448883576826900,1153516490168476383,9286174514843034608,739382451289271056,20023064632772362,9231964463253974144,281483832670048256,16781025672513423406,765682314291130114,9286149760952334110,72079383481091335,1346989764848915871,15564445269355412740,2162545893176423555,16076283934710776808,5496835959476133666,9566819063599604447,3312401021768763468,3349022776885438690,9982657500892173850,4500604238716819850,13972169714664870401,4504133021605529461,7142261934747181543,16692208184720249320,9982941645601470308,16518787112179029336,504563213257424513,9982941639429384106,8573286052746584,16653838529342856961,9359956145395431171,16509775576001799998,5902071183159598705,16690876281294403614,2757400558607682068,6608394003497425194,2160242102472101493,4748832863139664547,16520018450825770103,16086887671815631985,8206999195979694642,11863017198995123828,6302602373340021479,5208494615933371111,2185465571560871258,16365625743196460646,7455615058495086161,6608394003499477098,4820644305460145781,7460286702647853797,4630903998424523943,120775050330473574,3310219590750101250,11864460147099107923,13008795718289213191,9836412787256503618,8604871089294706696,11850949124922811083,9526180860709570698,5425914254949893224,15582525408818278724,6137984952638408835,6148633229999297813,5009555689945388372,1599586130348479205,4995975594171597099,12695230395614315861,1434261441224040194,1302920329312039287,89598245324641521,9332198478747398418,136536138966230434]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_11 : List (List Nat) := [[w18,w94,w1,w0,w2,w4],[w18,w1,w0,w22,w2,w4],[w1,w0,w22,w2,w4],[w18,w1,w152,w0,w2,w4],[w18,w1,w20,w0,w2,w4],[w10,w18,w1,w0,w2,w4],[w18,w1,w0,w5,w2],[w3,w20,w0,w51,w2,w4],[w3,w0,w51,w2,w4],[w26,w1,w3,w0,w2,w4],[w26,w3,w20,w0,w2,w4],[w26,w3,w0,w2,w4],[w1,w3,w20,w0,w78,w2,w4],[w1,w20,w0,w78,w2,w4],[w1,w0,w78,w2,w4],[w72,w1,w20,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_11 : LevelN true s16_T 7 s16_d_7_11 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 847 [8371756500149301623,11818646721048888398,13456495883569103233,1458695761642468339,8607636118873236801,8464362080314875508,5346581177032181111,16462752191745180737,5108670241389682259,12911240182165864933,16088255477031558980,17327449205231581873,17676878323873272621,4559146128633013363,4892957857511845367,4908488386751723327,2180270071198118932,16547496636095885797,4691292744459828805,306425577494062192,5393179869042258655,16069198470997607467,17298327350967992898,9307553399599694308,2886227163944615966,5352369844235666408,16717394875951549088,12683549485945522177,4615682601531752732,17298330752747322756,9307566731178181108,4991419120221171328,4991469441626616543,1459974507271849160,9602482558145036587,3311944724547798318,2176899450284680820,1095190677186154752,16594469856194463341,4512272749782578,3310759382215679841,16078328055094744609,11592029810694419250,16810646264597593759,16112499866864324087,7653646814899740576,3716476760278776120,4018112171798155507,17538739017783119667,12912894299552822249,2027428507581375284,5463132717027896817,15056487257750703947,7053513392914055903,16097665945377335651,3311971380397828930,208887741231261396,6800547911355905638,7148969915430978528,7154879568451420895,1359942218721444319,5993710618310311011,7858582663785038559,5971721380365557856,16096817120956861184,7125651959481513538,12817313153334142054,9562643970319081956,136427986997241478,16096823030065620576,7795284430368435266,6801761819169261162,3908563608386166368,2185093577601836899,3274650218119264887,7053514776023881191,5422408994161849964,7163048734528791732,3343328313781076703,16593060611655231072,67125253]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_12 : List (List Nat) := [[w10,w1,w3,w20,w0,w4],[w1,w3,w20,w0,w35,w4],[w1,w3,w20,w0,w5,w2],[w24,w1,w3,w0,w2,w4],[w24,w3,w0,w2,w4],[w80,w3,w0,w2,w4],[w196,w1,w0,w2,w4],[w1,w3,w0,w2,w56],[w101,w1,w3,w0,w2,w4],[w1,w521,w0,w2,w4],[w1,w3,w0,w2,w141],[w36,w10,w1,w3,w0,w4],[w33,w10,w1,w3,w0,w2,w4],[w70,w10,w1,w3,w0,w2,w4],[w49,w1,w3,w0,w2,w4],[w21,w10,w1,w0,w2,w4],[w31,w10,w1,w3,w0,w2,w4],[w31,w10,w1,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_12 : LevelN true s16_T 7 s16_d_7_12 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 859 [16179335286004515299,13395427359875014193,9792547656613528036,12991552216449016638,7502542137322774148,1153275484065767016,16071731745925553921,3310628343270936658,16070255526454407477,18019141428724050,3312639986815156916,18161804239507417314,13259696814651607048,1266533428831002244,12744933158148456129,2238627737863568144,6809792896287387957,16082691480426843633,9457891220297479105,12915902278493451326,5971513889596170034,1004839374457606165,16275811269872890123,17594231033049571143,796556776654244621,16275828862038741992,17481605858815303464,1949482061604068109,8609227135183123432,2184782451263413882,99625940738265576,3105041586338252529,3311480661944164161,9823159214833303665,9852619598824910878,3921007135918516411,12744968342520359225,7364342233156533042,12987965839698179048,16732621107650158404,8583387998353497715,2198292799586531962,7148962065657266661,2158971017545773544,16746655964687622028,5431878490443238211,16071245609305867446,16159446795668062802,16365625724000307265,7371097688583192161,3535679413947503414,217211680131324723,17415433309111655939,16148502758001005869,17006436699809383345,1416977963151373107,5408246182750403087,153125726990521055,12804634322060310192,3536224228337715641,535939414124204849,3907215827605823495,13740213841813178649,3544353810400127802,16158545179713403568,3544876817105092657,8087621605607354416,5197962127410545620,17311067120513970237,2162928488374388013,6862927006334824671,4612220041222701057,1991791703134060612,17301497435148967731,481914904040381338,1945629823119408448,16148502798998286421,1130352474894773,3310622239302066237,17357767898540404774,1949243965462038061,17667040799611547661,17573134052323358432,16072517398601850908,15599280]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_13 : List (List Nat) := [[w10,w1,w3,w0,w5,w2],[w28,w1,w3,w0,w5,w2],[w1,w3,w0,w5,w2,w126],[w52,w1,w3,w0,w5,w2],[w91,w1,w3,w0,w5,w2],[w1,w3,w0,w5,w2,w140],[w92,w1,w3,w0,w5,w2],[w1,w3,w164,w0,w5,w2],[w1,w3,w0,w5,w2,w58],[w165,w1,w3,w0,w5,w2],[w38,w1,w3,w0,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_13 : LevelN true s16_T 7 s16_d_7_13 := levelStep_fast (nl := 452) (nx := s16_x_6) (decHints s16_P 670 [5786070264917882608,18160915323818996992,13975030317916556208,12778451505853239297,18019600217335826,3098545290536239796,12745953288931803136,8883584990712094535,15490053277672156656,13127416430675518175,1418980757299769567,3103381401569103675,2159706004251599118,16109707888813072157,3312634688433533218,8882274900520145394,8923370232085242591,7866475929450795743,12543282601335841133,16072309328456048475,1518924813055670802,16081809109441230097,9348084328214240866,3117254908151602097,7124460426136081077,1737178554845684415,16074386362307687096,2166990844751753233,2158982525573312811,18091768273522843453,16072831473189331501,4472605155109548146,1229890475638658325,6409433078256029968,17641126798363375585,13237693468963008557,8875235298986406578,1287863406591324897,12989193560860391153,5484910655577448274,16335933722003158357,6013113842502120514,6162537653296518174,3311242244923938069,1135176848649835863,18059189443370098268,4720299604559231868,3120524783575047668,16103512358342513861,1005803989133182034,16069124970088717207,608794122733422194,17488247435875261953,3310233974281537325,3133166157041778839,70931761925749547,2297382400461037611,3101747801679204863,17490418405674254382,16080965460277573421,2269864746006023282,16334560120636780017,193660467337833280,14029469303980602032,3134711134007976639,15505313043885097147,14123377385272574016,13477030731199491588,12817345591314772191,16336772593498861042,8033019535246990849,17330659608938098173,6320001829924706349,4048155523104325903,2238559904395985631,12738981778590503674,12816963283423769271,17370260814880169741,1222642304510124333,4818696767446987487,3106923747914985477,64764]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := (((s16_d_7_0 ++ (s16_d_7_1 ++ s16_d_7_2)) ++ ((s16_d_7_3 ++ s16_d_7_4) ++ (s16_d_7_5 ++ s16_d_7_6))) ++ ((s16_d_7_7 ++ (s16_d_7_8 ++ s16_d_7_9)) ++ ((s16_d_7_10 ++ s16_d_7_11) ++ (s16_d_7_12 ++ s16_d_7_13))))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append (LevelN_append s16_l_7_0 (LevelN_append s16_l_7_1 s16_l_7_2)) (LevelN_append (LevelN_append s16_l_7_3 s16_l_7_4) (LevelN_append s16_l_7_5 s16_l_7_6))) (LevelN_append (LevelN_append s16_l_7_7 (LevelN_append s16_l_7_8 s16_l_7_9)) (LevelN_append (LevelN_append s16_l_7_10 s16_l_7_11) (LevelN_append s16_l_7_12 s16_l_7_13))))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 208 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := [[w1,w3,w65,w0,w2,w4],[w44,w1,w3,w0,w2,w4],[w14,w1,w3,w0,w2,w4],[w1,w3,w0,w17,w2,w4],[w8,w1,w3,w0,w2,w4],[w30,w1,w3,w0,w2,w4],[w9,w1,w3,w0,w2,w4],[w1,w3,w0,w2,w37,w4],[w16,w1,w3,w0,w2,w4],[w19,w1,w3,w0,w2,w4],[w1,w3,w0,w7,w2,w4],[w1,w0,w7,w2,w4],[w11,w1,w0,w2,w4],[w82,w1,w3,w0,w2,w4],[w1,w13,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelN true s16_T 8 s16_d_8_0 := levelStep_fast (nl := 208) (nx := s16_x_7) (decHints s16_P 946 [8838783341737710058,3429934355020674538,10779814968556493206,3340051554301098427,2267415704521039391,9040827231465600890,12293325426645514103,16211184018899186682,17431874957631641945,2246825760268304323,17807134096773815893,11145705168956553153,17791453313430058649,14732950843074235253,11052382773122282489,17825238499136305503,11961348848537090421,13109978858006810572,1510524418894119311,17825048746080399456,11038110001883558097,16203887628256448398,17472182706794315560,16080580108369207624,11184565641172327088,16828149965517426163,13518042004074466801,17992165262054365627,4223380250512435981,16572507317115247607,12906504456598400899,4144149056034943451,502583463822399007,8014469524136195151,16112821671577790193,2137232418388311792,11238943132629791518,10511923519621509587,11072696288124967454,10953281619524949855,9123079944605907865,11218712063026110303,1091784203734865438,1005036286845186587,12744988387879294651,9348080817605254651,18020891254343752840,5112449651993157917,12784995423718678111,17992436161684682459,9915254677528260501,17748506459453102472,10317566868634688598,17786340924845921016,17938654107227097320,9914963707887539928,18356427894203217385,11072567244819657225,12744951319190141353,16801233947248369292,16085084846840953330,14631625178054433968,11077653977399566815,9833614148048022920,934647152548284586,17909611459606645145,17945121551437257485,17878895286310686504,1006883947971336973,16720017417619043547,3099014046137199427,10924077466756255216,5735774144312220313,16112676307234904472,2204651241096517552,6481298060613752050,12744951317999021960,1005317807490959415,1007038756960657275,6914145450923305083,8617535761106671356,16543120490822520727,8839012091288837793,5726884011287673514,8613687471940556028,17687812201552246663,2808241618831926756,11481632853460319791,12123502747233227760,4545816952672317354,15489851581444388184,6168234116097894135,17503947985363662911,16072769547457915436,15149993636004166847,15897629695717863909,10914225607090762469,8839022330494187415,13508392402799786103,3922462884556536759,2208838216463803696,2207297342324147718,3436526826175393871,5546923926302095503,16107226261389767402,18162884046609250129,2240]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := [[w1,w3,w0,w2,w178,w4],[w18,w1,w3,w0,w2,w4],[w18,w1,w0,w2,w4],[w1,w3,w20,w0,w2,w4],[w1,w3,w0,w2,w35,w4],[w36,w1,w3,w0,w2,w4],[w10,w1,w3,w0,w2,w4],[w1,w3,w0,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelN true s16_T 8 s16_d_8_1 := levelStep_fast (nl := 208) (nx := s16_x_7) (decHints s16_P 521 [2159228087826448874,16895994959494616981,17806812822902385270,12295361023752464252,13508471759834674152,8851013591903692731,12297588369546770298,8825553713570232183,3443276309193252778,12296984919877810305,12463618129058541223,8670977941298978696,1941473036330033631,10328820660779869943,17908405420969388273,17907174113888153524,4035137283540627237,2261866888135946072,3889930527542802751,17741635175183903951,14962704757099301096,3971605792418615165,8029756193719150442,13169386970939772780,8053983183246849204,9682540992207828575,5432667539329549951,17386258463200048735,8205328180780794323,17608944287557595015,4638642693779618573,8694331746355251871,10354021020916456952,1004350034495309439,13512118274824399099,6555157014375021448,12288204448596461736,10068003380137451400,7201523283438341624,7154866037943338547,12987966508616842575,10336288010613612356,6847756166828352694,17569438287408265486,6349503176385378333,7346918041753544439,4466457848828722428,17838517263276309055,2159632228731699083,17568928298025548931,18419591037563687113,2159625932596247589,14441636422877972727,2255267665294430159,9358199778971681533,12114112908892839415,11096393721501486991,9358282375329603404,17908228896967226571,18339185276937797383,12648406766197930013,60342]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := (s16_d_8_0 ++ s16_d_8_1)
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := (LevelN_append s16_l_8_0 s16_l_8_1)
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 23 = s16_d_8.length := rfl
def s16_d_9 : List (List Nat) := [[w1,w3,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 23) (nx := s16_x_8) (decHints s16_P 37 [2279939888145969658,13272024503932658174,4594791889040810475,13123297974471823277,13654883267209458155,132002214635]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def s17_T : Nat := 1799461795856435400
def s17_R : List Nat := [0,1,2,3,4,5]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,22,30),(4,5,21),(5,4,36)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (18374966859414961920,10,[0,5,1,2,4],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(18374966859414961920,10,[0,5,1,2,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[3,6,21,22,29,36,46,53,54,60],[1,2,4,5,13,25,30,56,61,62])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,2097152,4194304,536870912,68719476736,70368744177664,9007199254740992,18014398509481984,1152921504606846976]
def s17_QM : List Nat := [2,4,16,32,8192,33554432,1073741824,72057594037927936,2305843009213693952,4611686018427387904]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 10 10 1024 (ofL [1127000493261825,1074791425]) (ofL [1152921504606846975,1099511627775]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_10 : List (List Nat) := [[w1,w3,w0,w2,w4,w522]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_10 : LevelN true s17_T 10 s17_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [217056]) s17_cfg (LevelN_nil true s17_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 11 := lowSearch s17_B s17_l_10 (by decide +kernel)

def T_raw : Nat := 16647282277853116215
def wit : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_one_not (T := T_raw) (Tp := s17_T) (V := 12) (p0 := 0) (p1 := 3) (by decide +kernel) (by decide +kernel) s17_B (by change LowN true s17_R s17_T 11; exact s17_L) h hlt

end PEqualNP.Outside.V_meta_128500__k12

theorem PEqualNP.Outside.V_meta_128500__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16647282277853116215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16647282277853116215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128500__k12.upper, PEqualNP.Outside.V_meta_128500__k12.lower⟩
