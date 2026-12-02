import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130426__k12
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 17506321826814554866
def w2 : Nat := 17216961135462248174
def w3 : Nat := 17361641481138401520
def w4 : Nat := 723401728380766730
def w5 : Nat := 12297829382473034410
def w6 : Nat := 16204198715729174752
def w7 : Nat := 15914838024376868060
def w8 : Nat := 2459565876494606882
def w9 : Nat := 11574427654092267680
def w10 : Nat := 5787213827046133840
def w11 : Nat := 12288259087233755784
def w12 : Nat := 18374966859414961920
def w13 : Nat := 18432388630850633676
def w14 : Nat := 67555025218437360
def w15 : Nat := 18442521884633399280
def w16 : Nat := 12731870419501494448
def w17 : Nat := 16927600444109941482
def w18 : Nat := 4919131752989213764
def w19 : Nat := 13889313184910721216
def w20 : Nat := 3472328296227680304
def w21 : Nat := 57421771435671756
def w22 : Nat := 281251638476748
def w23 : Nat := 71776119077928960
def w24 : Nat := 723399520767576072
def w25 : Nat := 1085099281151364108
def w26 : Nat := 18446462603027742720
def w27 : Nat := 18446687779573189836
def w28 : Nat := 361699760383788036
def w29 : Nat := 17216923606038006988
def w30 : Nat := 18422817605466914560
def w31 : Nat := 17361652519204354810
def w32 : Nat := 18374967589559402410
def w33 : Nat := 12297791853048793224
def w34 : Nat := 6148895926524396612
def w35 : Nat := 18446742978492890880
def w36 : Nat := 225176545447116
def w37 : Nat := 14771750482783227084
def w38 : Nat := 47851476196393130
def w39 : Nat := 12297641735351828480
def w40 : Nat := 187647121205930
def w41 : Nat := 3689292520605548544
def w42 : Nat := 5497853135693827148
def w43 : Nat := 9838263505978427528
def w44 : Nat := 6124988953138320640
def w45 : Nat := 14974415764596969420
def w46 : Nat := 18446744072114708720
def w47 : Nat := 12682048523978387440
def w48 : Nat := 11596945995831746800
def w49 : Nat := 1594842880
def w50 : Nat := 6849798013453295360
def w51 : Nat := 17361640450346250240
def w52 : Nat := 1085102532188962560
def w53 : Nat := 18446742978240245760
def w54 : Nat := 4294901760
def w55 : Nat := 71776995251257548
def w56 : Nat := 12249977906561858304
def w57 : Nat := 6148914690950186052
def w58 : Nat := 18374966859431673600
def w59 : Nat := 6129211141929059340
def w60 : Nat := 4294967040
def w61 : Nat := 6845575888801652480
def w62 : Nat := 1085102528146640640
def w63 : Nat := 3689348595698578176
def w64 : Nat := 5764695485306654720
def w65 : Nat := 18446744069414584320
def w66 : Nat := 5836472699329462476
def w67 : Nat := 18379189047635266572
def w68 : Nat := 6849798077558836236
def w69 : Nat := 15982393049595305420
def w70 : Nat := 18446744071709690060
def w71 : Nat := 9857404096456984780
def w72 : Nat := 18446556061516125440
def w73 : Nat := 18446733012573921520
def w74 : Nat := 12321567108377804800
def w75 : Nat := 18446744007690199280
def w76 : Nat := 17076784458133990652
def w77 : Nat := 18446744070690458636
def w78 : Nat := 5479838462302243852
def w79 : Nat := 6849798076282961920
def w80 : Nat := 18229723555195321596
def w81 : Nat := 18446742976898048000
def w82 : Nat := 11596944966634438400
def w83 : Nat := 17294086455919964160
def w84 : Nat := 18446744069427953868
def w85 : Nat := 18446744072850558156
def w86 : Nat := 11596945996100186352
def w87 : Nat := 12966905611088339184
def w88 : Nat := 12176793295623334140
def w89 : Nat := 18446744072249714940
def w90 : Nat := 17351508227355635916
def w91 : Nat := 17365863669405892812
def w92 : Nat := 1085102592520621068
def w93 : Nat := 71777214291247308
def w94 : Nat := 12317532931495078640
def w95 : Nat := 18446744069430313200
def w96 : Nat := 18446744005005803760
def w97 : Nat := 17365862574997893120
def w98 : Nat := 12321755120402473200
def w99 : Nat := 17361641477096079360
def w100 : Nat := 18374966855136706560
def w101 : Nat := 17221746064038555340
def w102 : Nat := 6196766167416198400
def w103 : Nat := 17365863670213570560
def w104 : Nat := 4279238400
def w105 : Nat := 17294086455935692800
def w106 : Nat := 1080880403495980800
def w107 : Nat := 6849798077709047040
def w108 : Nat := 6849799108501198080
def w109 : Nat := 11596945996000504560
def w110 : Nat := 18446726485818470400
def w111 : Nat := 12307399677997530060
def w112 : Nat := 6196671613442654208
def w113 : Nat := 5822117256742326476
def w114 : Nat := 18374966858559310848
def w115 : Nat := 11574427654361755824
def w116 : Nat := 18379189048490917644
def w117 : Nat := 11601168185176142076
def w118 : Nat := 12614493563452702476
def w119 : Nat := 6917353102774127820
def w120 : Nat := 18216212550151634124
def w121 : Nat := 12320347724212513530
def w122 : Nat := 12252792698994076170
def w123 : Nat := 12249977906276641280
def w124 : Nat := 12252792698423511048
def w125 : Nat := 6126396349211755524
def w126 : Nat := 5832250510525092080
def w127 : Nat := 6196765072216249600
def w128 : Nat := 6917352007879581440
def w129 : Nat := 6872316011595390720
def w130 : Nat := 1152657553365078000
def w131 : Nat := 18379188984066604800
def w132 : Nat := 12297828652160163840
def w133 : Nat := 6126396328022201600
def w134 : Nat := 18446744073456906240
def w135 : Nat := 18446744073692839680
def w136 : Nat := 6872316419611057920
def w137 : Nat := 6872317106805825280
def w138 : Nat := 17361641477348724720
def w139 : Nat := 4042321920
def w140 : Nat := 252645120
def w141 : Nat := 3689348813882916864
def w142 : Nat := 18446742974197923840
def w143 : Nat := 5836471604384583680
def w144 : Nat := 12610271374108307200
def w145 : Nat := 18446744072837188608
def w146 : Nat := 17307597460963651632
def w147 : Nat := 12610271374376746752
def w148 : Nat := 5787213826776645696
def w149 : Nat := 12659530246073912460
def w150 : Nat := 17294086455923109936
def w151 : Nat := 12659529495044140800
def w152 : Nat := 17721934948970067440
def w153 : Nat := 4294923520
def w154 : Nat := 18446556057221201920
def w155 : Nat := 18446744070840669440
def w156 : Nat := 18446744073390583036
def w157 : Nat := 18446639555680379120
def w158 : Nat := 3689348814422941744
def w159 : Nat := 18446727516610621680
def w160 : Nat := 16127354874224233676
def w161 : Nat := 18158790778715962368
def w162 : Nat := 18446744069414636748
def w163 : Nat := 11596945995291721920
def w164 : Nat := 1080880403494997760
def w165 : Nat := 3435973836
def w166 : Nat := 14973571339666640844
def w167 : Nat := 18446744069666246400
def w168 : Nat := 3689345503322124336
def w169 : Nat := 4294963440
def w170 : Nat := 18446744073456906480
def w171 : Nat := 14757394382794312704
def w172 : Nat := 70932776479359228
def w173 : Nat := 17221708680643202252
def w174 : Nat := 4900141572265397452
def w175 : Nat := 4539697694678990592
def w176 : Nat := 18392699782951862016
def w177 : Nat := 18446744072648442048
def w178 : Nat := 4557430618215890688
def w179 : Nat := 18446744069431099644
def w180 : Nat := 6704836252929907980
def w181 : Nat := 18378344610675883788
def w182 : Nat := 18446744069616700428
def w183 : Nat := 3732415143318664140
def w184 : Nat := 6849787018337015040
def w185 : Nat := 12321755119997454540
def w186 : Nat := 6124988952853103616
def w187 : Nat := 17361641480329937088
def w188 : Nat := 6849798077844053260
def w189 : Nat := 18374966859428331468
def w190 : Nat := 18379172491392184320
def w191 : Nat := 13892690936171643084
def w192 : Nat := 14974412466062085324
def w193 : Nat := 13889326430589865164
def w194 : Nat := 71777214293606640
def w195 : Nat := 18446742974450568960
def w196 : Nat := 18442505391958978800
def w197 : Nat := 72056494543077120
def w198 : Nat := 14699974363705298124
def w199 : Nat := 4899992038683985100
def w200 : Nat := 12321754025354570240
def w201 : Nat := 71777214277877760
def w202 : Nat := 13889313236450328780
def w203 : Nat := 4278255360
def w204 : Nat := 1085102592318504960
def w205 : Nat := 11596944965039595520
def w206 : Nat := 12321755117702348800
def w207 : Nat := 1085103623110656000
def w208 : Nat := 17361641481391046640
def w209 : Nat := 17361641477096079600
def w210 : Nat := 71776943711649984
def w211 : Nat := 71777214290460864
def w212 : Nat := 6052930259571987456
def w213 : Nat := 18446739679958006784
def w214 : Nat := 12321473641299487486
def w215 : Nat := 6126114870225294596
def w216 : Nat := 11574427654365950192
def w217 : Nat := 6148914690945729536
def w218 : Nat := 1084258154755919628
def w219 : Nat := 11578931322440163504
def w220 : Nat := 6148914691152302160
def w221 : Nat := 6148914691230946560
def w222 : Nat := 18446462598749552640
def w223 : Nat := 1152640029898506240
def w224 : Nat := 6147507294877799760
def w225 : Nat := 12658122850304700330
def w226 : Nat := 17365598692207165440
def w227 : Nat := 12321754755499010730
def w228 : Nat := 17348130476094714048
def w229 : Nat := 18374967735588290508
def w230 : Nat := 18446744072837188812
def w231 : Nat := 14770906264011328764
def w232 : Nat := 17361376567555522560
def w233 : Nat := 17364755143450165452
def w234 : Nat := 18442520853841248000
def w235 : Nat := 1081144286285725440
def w236 : Nat := 67818908009165040
def w237 : Nat := 71776119933566976
def w238 : Nat := 18433233064387412172
def w239 : Nat := 18433233067810016460
def w240 : Nat := 4543906625191097088
def w241 : Nat := 3674993371882992384
def w242 : Nat := 3746769490960921344
def w243 : Nat := 1085086035472220160
def w244 : Nat := 3675837796813320960
def w245 : Nat := 67554870599614668
def w246 : Nat := 18379189044211928076
def w247 : Nat := 17294086455935692848
def w248 : Nat := 4042322160
def w249 : Nat := 1152657617735912652
def w250 : Nat := 18374966859163299840
def w251 : Nat := 12321755120570116846
def w252 : Nat := 11529390970881748992
def w253 : Nat := 6845575888533212928
def w254 : Nat := 18398892597512044356
def w255 : Nat := 5832250510256652528
def w256 : Nat := 6193951374430192884
def w257 : Nat := 11529390970613309440
def w258 : Nat := 922126094231669964
def w259 : Nat := 1148435428713435120
def w260 : Nat := 14703351238792891404
def w261 : Nat := 18446744072853703932
def w262 : Nat := 12297829381900372104
def w263 : Nat := 18379188983210757120
def w264 : Nat := 5832250510253506752
def w265 : Nat := 6196766167144350924
def w266 : Nat := 67555026023756016
def w267 : Nat := 11596945995830698208
def w268 : Nat := 3743392834060812528
def w269 : Nat := 4294963200
def w270 : Nat := 6849781520778874880
def w271 : Nat := 18446744069629283532
def w272 : Nat := 18446744073441177600
def w273 : Nat := 4279234560
def w274 : Nat := 6126390830464061440
def w275 : Nat := 4043304960
def w276 : Nat := 18379189044211875840
def w277 : Nat := 18446744072837975052
def w278 : Nat := 3689348813886062640
def w279 : Nat := 67553998705524480
def w280 : Nat := 11574427997689651440
def w281 : Nat := 6148914326164296960
def w282 : Nat := 12321755120570903290
def w283 : Nat := 12297829382304604320
def w284 : Nat := 6148914326080081920
def w285 : Nat := 18446744072277895850
def w286 : Nat := 12659530225188581290
def w287 : Nat := 5787213483448750080
def w288 : Nat := 12320347380615129770
def w289 : Nat := 11574426966897500160
def w290 : Nat := 12297829382461893120
def w291 : Nat := 18422818335611355050
def w292 : Nat := 11574427654097510640
def w293 : Nat := 5787213827130348880
def w294 : Nat := 67555025219420400
def w295 : Nat := 12297829382557249450
def w296 : Nat := 18374966859415944960
def w297 : Nat := 6124988953143891200
def w298 : Nat := 12297829382478604970
def w299 : Nat := 17361641274979971264
def w300 : Nat := 280375465148160
def w301 : Nat := 18446674533894045888
def w302 : Nat := 18446686903399861248
def w303 : Nat := 14699973487531969536
def w304 : Nat := 5782710158698238016
def w305 : Nat := 12649678472152395660
def w306 : Nat := 18446518678120772352
def w307 : Nat := 14757451334060670924
def w308 : Nat := 18446462603027808000
def w309 : Nat := 264913582878960
def w310 : Nat := 18429010879589711808
def w311 : Nat := 4557361348983324672
def w312 : Nat := 868082074056920076
def w313 : Nat := 3746713415867891712
def w314 : Nat := 14771525306237779968
def w315 : Nat := 18432387754677305088
def w316 : Nat := 3675217672255110912
def w317 : Nat := 18446744072850505728
def w318 : Nat := 14757170082422194176
def w319 : Nat := 12321717518132545740
def w320 : Nat := 18389322083230547712
def w321 : Nat := 14700029562624999168
def w322 : Nat := 18446479095702163200
def w323 : Nat := 18229670572478745804
def w324 : Nat := 12321744061030441200
def w325 : Nat := 71777149870080240
def w326 : Nat := 17294102948594384640
def w327 : Nat := 18432332555757604044
def w328 : Nat := 18374686483949813760
def w329 : Nat := 18374966855136771840
def w330 : Nat := 6148914690882814016
def w331 : Nat := 4543075445939912460
def w332 : Nat := 13907046108447621312
def w333 : Nat := 6076574518398440532
def w334 : Nat := 12587190073825341102
def w335 : Nat := 17510262536618963712
def w336 : Nat := 18388477864458649392
def w337 : Nat := 18446744069417730096
def w338 : Nat := 14916149568230969088
def w339 : Nat := 18446744072887521024
def w340 : Nat := 18446744070223048752
def w341 : Nat := 3526372316402430192
def w342 : Nat := 14771749606609898496
def w343 : Nat := 6144129543616877892
def w344 : Nat := 1098596834357477376
def w345 : Nat := 12659248767391674286
def w346 : Nat := 18446744069667032844
def w347 : Nat := 1084522862180368332
def w348 : Nat := 12659524727630441130
def w349 : Nat := 17348147020308742092
def w350 : Nat := 18432388630598185152
def w351 : Nat := 4291624908
def w352 : Nat := 18432388626559074252
def w353 : Nat := 12316969972951591662
def w354 : Nat := 18389322301414886400
def w355 : Nat := 18446744072651587824
def w356 : Nat := 13902824189954408688
def w357 : Nat := 14771750701624246512
def w358 : Nat := 3674993375322256128
def w359 : Nat := 1152654100211371212
def w360 : Nat := 18379132960513182732
def w361 : Nat := 12321755047556786926
def w362 : Nat := 18446687775294947532
def w363 : Nat := 6124989245196096836
def w364 : Nat := 71777214277877964
def w365 : Nat := 18374966855136758784
def w366 : Nat := 17294100526232829132
def w367 : Nat := 67779377130163452
def w368 : Nat := 4281597696
def w369 : Nat := 17294086455114645504
def w370 : Nat := 67555025215291584
def w371 : Nat := 12659530246646574766
def w372 : Nat := 17294086455970296576
def w373 : Nat := 4026593280
def w374 : Nat := 18446463633819894000
def w375 : Nat := 15728880
def w376 : Nat := 70932570320928972
def w377 : Nat := 12321755099096394490
def w378 : Nat := 18433233055780962252
def w379 : Nat := 5764700982864794880
def w380 : Nat := 18216215848686518220
def w381 : Nat := 17361641477111808240
def w382 : Nat := 18446742978492887040
def w383 : Nat := 67553994426286080
def w384 : Nat := 18446744069667229440
def w385 : Nat := 17361641481122672640
def w386 : Nat := 16711680
def w387 : Nat := 18446743854666219468
def w388 : Nat := 14757395259823292364
def w389 : Nat := 18446744073709486080
def w390 : Nat := 3458817291183992832
def w391 : Nat := 13511005043687472
def w392 : Nat := 808464432
def w393 : Nat := 18446744073706209228
def w394 : Nat := 18446744070270235392
def w395 : Nat := 855651072
def w396 : Nat := 17361588498421825728
def w397 : Nat := 18374910784321932288
def w398 : Nat := 4294954188
def w399 : Nat := 17361429550272098352
def w400 : Nat := 18374742559042843392
def w401 : Nat := 13527593556008217258
def w402 : Nat := 17361641477904543792
def w403 : Nat := 18374966855992357632
def w404 : Nat := 3688504376926679856
def w405 : Nat := 6148909172203540560
def w406 : Nat := 18374950366740541440
def w407 : Nat := 3689348814691381296
def w408 : Nat := 17361377598347673840
def w409 : Nat := 18446744069414649600
def w410 : Nat := 3689348814738567936
def w411 : Nat := 14757395259826621644

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[1,0,3,2]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w3],[w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [801]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w0,w6],[w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w2,w3],[w8,w0,w3],[w9,w0,w3],[w10,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 772379121664133816
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,32,128,512,2048]
def s3_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s3_d_3 : List (List Nat) := [[w11,w3,w12,w13],[w14,w5,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w5,w3,w12,w13],[w5,w0,w3,w12,w15],[w14,w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 9 [13173409090]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 3 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 3) (nx := s3_x_4) (decHints s3_P 11 [10751085182327264]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w5,w16],[w17,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w5,w2,w3],[w18,w5,w3],[w5,w19,w3],[w20,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 283168147373949934
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64,128,256,512]
def s5_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [1504]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 201539158568338124
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,64,128,512]
def s6_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [2784]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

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
def s7_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 776882790012029640
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0,2]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,2]]
def s8_d_3 : List (List Nat) := [[w21,w5,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 48414434739880108
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128]
def s9_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 211109453807616750
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64,128,512]
def s10_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 17213583384201326306
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s11_QM : List Nat := [1,4,8,16,256,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 3091586179857352
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SliceProp true s12_R s12_T (281470681808895,4,[3,1,0,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SliceProp true s12_R s12_T (47851476196393130,3,[1,4,2],false) := mkSlice (w := 1) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SliceProp true s12_R s12_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SliceProp true s12_R s12_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SliceProp true s12_R s12_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(12297829382473034410,5,[1,3,2,4],false),(3689348814741910323,5,[0,3,2,4],false),(71777214294589695,5,[0,1,2,4],false),(2459565876494606882,4,[3,2,4],false),(723401728380766730,4,[1,3,4],false),(217020518514230019,4,[0,3,4],false),(6148914691236517205,4,[2,3,1,4],false),(14757395258967641292,4,[0,2,3,4],false),(281470681808895,4,[3,1,0,2],false),(47851476196393130,3,[1,4,2],false),(93823560602965,3,[2,3,1],false),(57421771435671756,3,[0,2,4],false),(16557098929935,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_13
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(1,1,3),(0,4,0)]),(4,[(3,1,2)]),(0,[(1,1,3)]),(5,[(1,0,2)]),(3,[(2,1,3)]),(0,[(1,2,3)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,17,19],[0,1,2,4,5,10,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,256,512,2048,4096,8192,16384,32768,131072,524288]
def s12_QM : List Nat := [1,2,4,16,32,1024,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 20 20 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,4,1,8,6,3,0,7,9,11,5,12,16,19,20,13],[14,21,22,23,24,17,25,26,27,28,29,31,32,15,10,30],[18,33]]
def s12_d_4 : List (List Nat) := [[w22,w23,w5,w0,w3],[w24,w25,w0,w12,w26],[w24,w25,w12,w26,w27],[w28,w25,w12,w26,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [23467]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 4 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w5,w29,w3,w12,w26],[w5,w0,w3,w12,w30,w26],[w5,w0,w31,w12,w26],[w5,w0,w3,w12,w32,w26],[w23,w5,w0,w3,w13,w26],[w22,w5,w0,w3,w12,w26],[w33,w0,w3,w12,w26],[w25,w5,w0,w12,w26],[w33,w3,w12,w26,w27],[w34,w3,w12,w26,w27],[w25,w5,w12,w26,w27],[w5,w3,w12,w26,w27,w35],[w36,w5,w3,w12,w26,w35],[w5,w37,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 4) (nx := s12_x_4) (decHints s12_P 69 [11071952873321623831,12769775423767708592,3679886971740893894,8867881365583014673,10714965390894777483,51]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 14 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w38,w5,w0,w3,w12,w26],[w39,w5,w0,w3,w12,w26],[w40,w5,w0,w3,w12,w26],[w5,w0,w3,w12,w13,w26],[w5,w0,w3,w12,w26,w27],[w5,w3,w12,w26,w27],[w36,w5,w3,w12,w26],[w41,w5,w0,w3,w12,w26],[w5,w0,w3,w12,w26,w35],[w23,w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 14) (nx := s12_x_5) (decHints s12_P 296 [8342674676174098469,6420252293364064792,6244909391044243495,1740397860737931115,6226973854078668839,1805423873901090699,368736759826432257,4078941867308564533,2390482400977159099,3473084760228642849,3187886648608326,1808222845851474708,12973535397133098681,12738515225991137348,1274553741666880384,1755309316156298270,5983971381588537634,2852233402695827712,3126953002244246567,514102329768563382,16539052598792252472,1504512105485488]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 10 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 10) (nx := s12_x_6) (decHints s12_P 32 [12856408810077954336,844900265084708391,4422147013794763]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 9847876639221526432
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,7,8,9,10,11,13,15,17,19,21,23,27,31],[0,1,2,3,4,6,12,14,16,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,128,256,512,1024,2048,8192,32768,131072,524288,2097152,8388608,134217728,2147483648]
def s13_QM : List Nat := [1,2,4,8,16,64,4096,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_6 : List (List Nat) := [[w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [126944]) s13_cfg (LevelN_nil true s13_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 12299327269497732348
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,19,21,23,25,27,29,31],[0,1,8,9,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s14_QM : List Nat := [1,2,256,512,1048576,4194304,16777216,67108864,268435456,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2528]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 12379458371278646220
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,64,128,256,512,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,32,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9838941251817894128
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,16,17),(1,21,23),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,6,7,12,13,14,15,17,19,23,27,31],[0,1,2,3,8,9,10,11,16,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,131072,524288,8388608,134217728,2147483648]
def s16_QM : List Nat := [1,2,4,8,256,512,1024,2048,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [3040]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 12298392341016521388
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s17_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12320910682756000508
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s18_QM : List Nat := [1,2,256,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12306273760625339080
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s19_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12297904449911451376
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (281470681808895,4,[2,3,0,1],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(281470681808895,4,[2,3,0,1],false),(14355442858917939,3,[0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,6,7,9,10,11,13,14,15,17,19,21,23,25,27,29,31],[0,1,2,3,8,12,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s20_QM : List Nat := [1,2,4,8,256,4096,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 6 6 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[4,0,1,2,3,5]]
def s20_d_5 : List (List Nat) := [[w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 12 [276037841425]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 10014469530089851642
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s21_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 9870352142957185274
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s22_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 9838952289883847418
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,0,4),(3,17,25),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(71777214294589695,4,[0,1,2,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,23,27,31],[0,2,8,10,16,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,8388608,134217728,2147483648]
def s23_QM : List Nat := [1,4,256,1024,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,4]]
def s23_d_4 : List (List Nat) := [[w8,w5,w3,w12,w26],[w41,w5,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 11 [36362281558320]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 9847948107477348512
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[5,7,12,13,14,15,17,19,21,23,27,31],[0,1,2,3,4,6,8,9,10,11,16,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [32,128,4096,8192,16384,32768,131072,524288,2097152,8388608,134217728,2147483648]
def s24_QM : List Nat := [1,2,4,8,16,64,256,512,1024,2048,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1504]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 12681204150587666428
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768]
def s25_QM : List Nat := [1,2,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 12 4 16 18764998447377 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [1504]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 13599952493558414524
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,32,128]
def s26_QM : List Nat := [1,2,64]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 7 5 3 8 4681 32767 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[1,0,2,3]]
def s26_d_1 : List (List Nat) := [[w42,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_1 : LevelN true s26_T 1 s26_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 0) rfl rfl (by decide +kernel)
def s26_x_1 := toC16 s26_d_1
theorem s26_n_1 : 1 = s26_d_1.length := rfl
def s26_d_2 : List (List Nat) := [[w43,w0,w3],[w18,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 1) (nx := s26_x_1) (decHints s26_P 1 [0]) s26_cfg s26_l_1 s26_n_1 rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 2 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 2) (nx := s26_x_2) (decHints s26_P 4 [12801]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 10011654737372416752
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,9,11,15],[0,1,2,3,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,512,2048,32768]
def s27_QM : List Nat := [1,2,4,8,256,1024,4096,8192,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [1504]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 48042808399539886
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s28_B s22_B s22_L (by decide +kernel)
def s28_Z : List SliceD := [(14757395258967641292,4,[4,3,2,0],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,7,9,10,11,13,15,17,19,21,23],[0,4,6,8,12,14,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,128,512,1024,2048,8192,32768,131072,524288,2097152,8388608]
def s28_QM : List Nat := [1,16,64,256,4096,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 9838394794538762224
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s29_B s18_B s18_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,19,23,27,31],[0,1,2,3,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,8388608,134217728,2147483648]
def s29_QM : List Nat := [1,2,4,8,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 9867537350239750384
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,64,128,2048,32768]
def s30_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 787579002338282222
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s31_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 12465028069888666876
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s32_QM : List Nat := [1,2,256,512,4096,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_3 : List (List Nat) := [[w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def stop_T : Nat := 11601167966132023500
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,2,10),(4,2,18),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,8,[2,4,5,1,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,7,[2,0,4,1,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1431655765,6,[2,4,1,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,6,[0,4,1,5,3],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,6,[2,0,1,5,3],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12297829382473034410,6,[2,5,1,4,3],false) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,6,[2,0,5,1,3],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,0,4,5,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (264913582878960,5,[0,1,5,3],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4042322160,5,[0,4,1,3],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (93823560602965,5,[2,1,5,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1229782938247303441,5,[2,4,5,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (65535,5,[2,0,1,3],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (5787213827046133840,5,[4,1,5,3],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (88304527626320,4,[1,5,3],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1347440720,4,[4,1,3],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (21845,4,[2,1,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (61680,4,[0,1,3],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757395258967641292,5,[3,4,5,0,2],true) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18446744069414584320,5,[0,2,1,4,3],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (281470681743360,4,[0,2,1,3],false) := mkSlice (w := 32) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,4,3],false) := mkSlice (w := 36) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,2,4,3],false) := mkSlice (w := 32) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3435973836,4,[3,4,0,2],true) := mkSlice (w := 2) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (3689292520605548544,4,[2,0,5,3],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3472328296227680304,4,[0,4,3,5],false) := mkSlice (w := 4) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,1,4,3],false) := mkSlice (w := 33) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (2863311530,4,[2,1,3,4],false) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (6148820867675914240,4,[2,5,1,3],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (47851476196393130,4,[1,4,2,5],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (23925738098196565,4,[1,4,2,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (723401728380766730,4,[5,1,4,3],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (14757170082422194176,4,[2,0,5,3],false) := mkSlice (w := 18) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (361700864190383365,4,[5,1,4,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (2459565876494606882,4,[2,4,5,3],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (264913582817280,3,[0,1,3],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3472328295419215872,3,[0,4,3],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (187647121162240,3,[2,1,3],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (43690,3,[2,1,3],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (11141290,3,[2,1,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (5570645,3,[2,1,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (2814792717434890,3,[5,1,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (1407396358717445,3,[5,1,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (2459565875921944576,3,[2,4,3],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (1229764173535182848,3,[2,5,3],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (1157442765409226768,3,[4,3,5],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,8,[2,4,5,1,3],false),(4294967295,7,[2,0,4,1,3],false),(1431655765,6,[2,4,1,3],false),(17361641481138401520,6,[0,4,1,5,3],false),(281470681808895,6,[2,0,1,5,3],false),(12297829382473034410,6,[2,5,1,4,3],false),(18446462603027742720,6,[2,0,5,1,3],false),(3689348814741910323,6,[2,0,4,5,3],false),(264913582878960,5,[0,1,5,3],false),(4042322160,5,[0,4,1,3],false),(93823560602965,5,[2,1,5,3],false),(1229782938247303441,5,[2,4,5,3],false),(65535,5,[2,0,1,3],false),(5787213827046133840,5,[4,1,5,3],false),(88304527626320,4,[1,5,3],false),(1347440720,4,[4,1,3],false),(21845,4,[2,1,3],false),(61680,4,[0,1,3],false),(14757395258967641292,5,[3,4,5,0,2],true),(18446744069414584320,5,[0,2,1,4,3],false),(281470681743360,4,[0,2,1,3],false),(17361641477096079360,4,[0,1,4,3],false),(3689348813882916864,4,[0,2,4,3],false),(3435973836,4,[3,4,0,2],true),(3689292520605548544,4,[2,0,5,3],false),(3472328296227680304,4,[0,4,3,5],false),(12297829379609722880,4,[2,1,4,3],false),(2863311530,4,[2,1,3,4],false),(6148820867675914240,4,[2,5,1,3],false),(47851476196393130,4,[1,4,2,5],false),(23925738098196565,4,[1,4,2,5],false),(723401728380766730,4,[5,1,4,3],false),(14757170082422194176,4,[2,0,5,3],false),(361700864190383365,4,[5,1,4,3],false),(2459565876494606882,4,[2,4,5,3],false),(264913582817280,3,[0,1,3],false),(3472328295419215872,3,[0,4,3],false),(187647121162240,3,[2,1,3],false),(43690,3,[2,1,3],false),(11141290,3,[2,1,4],false),(5570645,3,[2,1,4],false),(2814792717434890,3,[5,1,4],false),(1407396358717445,3,[5,1,4],false),(2459565875921944576,3,[2,4,3],false),(1229764173535182848,3,[2,5,3],false),(1157442765409226768,3,[4,3,5],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(0,[(2,0,4)]),(32,[(3,1,3),(0,4,0)]),(0,[(1,1,4)]),(1,[(1,2,4)]),(2,[(1,1,3)]),(45,[(1,0,1)]),(6,[(0,0,4),(2,5,1)]),(0,[(1,2,3)]),(0,[(1,2,3),(2,0,4)]),(14,[(1,0,1)]),(0,[(1,1,4),(1,2,3)]),(0,[(1,1,4),(1,2,3),(2,0,4)]),(0,[(2,2,3),(1,1,4),(2,0,4)]),(34,[(1,1,3)]),(21,[(3,0,3)]),(0,[(1,1,4),(2,5,2)]),(14,[(3,1,2)]),(5,[(1,3,4)]),(0,[(1,1,4),(2,0,4)]),(43,[(1,1,2)]),(0,[(1,1,4),(0,0,4)]),(2,[(1,1,3),(2,0,3)]),(6,[(3,1,4),(3,5,0)]),(0,[(1,3,4)]),(6,[(2,0,1)]),(18,[(3,3,4)]),(32,[(2,0,1)]),(32,[(2,0,1),(0,0,3)]),(15,[(1,0,2)]),(32,[(3,1,3),(3,4,0)]),(0,[(1,2,3),(1,3,4)]),(32,[(3,1,3)]),(6,[(3,1,4)]),(0,[(1,3,4),(2,1,4)]),(0,[(1,3,4),(1,1,4)]),(1,[(3,1,4),(3,5,3)]),(2,[(2,2,3),(1,1,3)]),(11,[(2,1,3)]),(0,[(2,1,4)]),(17,[(3,0,2)]),(0,[(1,1,4),(2,5,0)]),(5,[(1,3,4),(2,5,0)]),(14,[(0,1,2)]),(1,[(2,3,4)]),(6,[(0,0,4)]),(0,[(1,1,4),(0,5,0)]),(1,[(1,2,4),(0,5,0)]),(16,[(0,0,2)]),(14,[(1,1,2)]),(0,[(1,1,3)]),(0,[(1,3,4),(1,2,3),(1,1,4)]),(0,[(2,1,4),(1,2,3)]),(0,[(2,1,4),(1,2,3),(1,3,4)]),(0,[(0,0,4)]),(0,[(1,3,4),(1,5,2)]),(18,[(0,0,3)]),(0,[(1,2,3),(2,5,4)]),(32,[(0,0,3)]),(26,[(0,0,3)]),(6,[(3,1,4),(1,0,2)]),(32,[(3,1,3),(1,0,2)]),(15,[(2,0,2)]),(6,[(2,0,2)]),(6,[(2,0,2),(3,1,4)]),(37,[(0,0,2)]),(0,[(2,0,3)]),(22,[(2,2,3)]),(0,[(1,1,3),(2,5,4)]),(36,[(1,1,2)]),(0,[(3,3,4)]),(6,[(2,0,4)]),(18,[(0,3,4)]),(20,[(1,2,3)]),(2,[(1,2,3)]),(32,[(1,0,2)]),(32,[(1,2,3),(2,4,1)]),(32,[(1,2,3)]),(32,[(2,0,3),(1,4,1)]),(32,[(2,0,3)]),(6,[(1,0,2)]),(32,[(1,0,3)]),(6,[(1,2,4)]),(6,[(3,2,4)]),(11,[(3,2,3)]),(36,[(0,0,2)]),(32,[(0,1,3)]),(0,[(1,2,3),(0,0,4)]),(0,[(2,0,4),(1,5,3)]),(0,[(3,3,4),(1,5,1)]),(0,[(3,3,4),(1,1,3)]),(0,[(1,2,3),(3,5,4)]),(20,[(2,2,3),(0,0,3)]),(20,[(2,2,3)]),(6,[(2,0,4),(1,5,1)]),(6,[(1,2,4),(2,5,1)]),(32,[(2,0,2)]),(2,[(2,2,3)]),(32,[(3,2,3)]),(0,[(1,2,3),(0,5,4)]),(18,[(0,3,4),(3,5,0)]),(32,[(0,0,1),(3,4,3)]),(0,[(1,2,3),(3,5,0)]),(32,[(0,0,1)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,0,4),(1,1,4),(1,2,3)]),(0,[(0,0,4),(1,5,1)]),(0,[(2,0,4),(1,5,2)]),(6,[(2,0,4),(1,5,2)]),(6,[(1,0,4)]),(41,[(3,0,2)]),(0,[(3,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,12,13,15,20,21,22,28,31,34,35,45,48,49],[0,4,5,8,10,11,14,16,17,18,19,30,32,37,44,60])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,4096,8192,32768,1048576,2097152,4194304,268435456,2147483648,17179869184,34359738368,35184372088832,281474976710656,562949953421312]
def stop_QM : List Nat := [1,16,32,256,1024,2048,16384,65536,131072,262144,524288,1073741824,4294967296,137438953472,17592186044416,1152921504606846976]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 157 157 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[8,14,10,3,29,4,9,17,12,2,37,24,6,7,41,16],[11,18,1,26,5,13,20,32,15,22,39,19,44,31,0,21],[25,23,77,28,65,35,78,50,75,36,38,48,74,34,83,43],[49,124,116,63,62,27,47,68,30,72,103,70,60,59,67,51],[90,71,92,61,125,157,52,82,56,69,45,84,57,64,89,160],[162,42,263,165,166,127,159,164,172,40,139,158,161,163,123,101],[53,167,185,195,120,54,76,108,647,182,192,200,33,114,179,79],[128,66,168,175,176,181,187,191,194,196,199,201,206,207,213,215],[112,255,265,274,345,97,119,87,173,174,177,178,180,183,189,197],[209,210,214,219,241,253,284,85,335,444,582,102,606,55,169,170],[171,186,188,190,193,203,208,211,223,224,225,226,230,239,243,244],[245,246,247,248,254,264,266,270,275,276,279,281,286,326,338,344],[351,356,368,394,481,483,595,46,202,204,93,205,104,212,216,218],[221,227,235,236,240,249,267,268,271,272,273,280,285,140,299,300],[321,324,325,327,328,334,337,341,347,348,349,353,355,359,361,364],[365,373,374,381,393,395,396,397,404,405,427,437,454,455,464,466],[470,498,508,589,646,648,663,708,132,152,91]]
def stop_d_3 : List (List Nat) := [[w44,w45,w35,w46],[w47,w0,w35,w46],[w48,w45,w35,w46],[w49,w50,w0,w51],[w52,w44,w0,w53],[w49,w44,w45,w35],[w49,w50,w45,w35],[w54,w55,w56,w3],[w55,w57,w3,w58],[w59,w0,w3,w35],[w60,w61,w0,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [42283884445]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 11 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w62,w63,w64,w0,w65],[w66,w3,w12,w13,w26],[w66,w0,w3,w12,w35],[w10,w0,w3,w67,w35],[w68,w69,w3,w12,w26],[w48,w0,w3,w35,w70],[w68,w71,w3,w12,w26],[w68,w0,w3,w12,w72],[w0,w3,w12,w72,w73],[w68,w74,w0,w3,w12],[w62,w44,w0,w35,w46],[w44,w68,w0,w3,w35],[w44,w48,w45,w35,w65],[w44,w0,w3,w35,w75],[w0,w76,w3,w35,w46],[w68,w0,w3,w12,w26],[w48,w0,w3,w35,w77],[w78,w79,w0,w3,w35],[w48,w0,w80,w35,w46],[w50,w0,w3,w35,w46],[w62,w48,w0,w35,w46],[w48,w0,w3,w81,w35],[w49,w48,w0,w3,w35],[w82,w48,w0,w3,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 25 [9587594126773044239,18162696943087259612,5452485871417932444,644282]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w68,w3,w12,w13,w26],[w48,w0,w83,w26,w84],[w48,w0,w3,w35,w84],[w21,w68,w3,w12,w26],[w21,w48,w83,w26,w85],[w68,w0,w3,w35,w65],[w68,w48,w0,w3,w35],[w68,w86,w0,w12,w26],[w68,w0,w3,w12,w35],[w68,w0,w3,w35],[w23,w68,w0,w3,w12],[w48,w0,w83,w35,w85],[w48,w87,w0,w3,w35],[w60,w48,w0,w83,w26],[w50,w0,w83,w35,w65],[w60,w48,w0,w83,w35],[w48,w45,w12,w35,w65],[w49,w50,w0,w3,w35],[w63,w50,w0,w3,w65],[w50,w0,w51,w65],[w60,w63,w48,w0,w3],[w48,w47,w0,w35,w65],[w48,w45,w35,w65],[w48,w0,w3,w35,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 23 [2280141792038649564,2151660539161465780,18220470205810806831]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w88,w0,w3,w35,w89],[w44,w90,w3,w26,w85],[w44,w3,w91,w13,w26],[w92,w86,w0,w12,w26],[w93,w86,w0,w12,w26],[w44,w0,w3,w67,w35],[w44,w0,w3,w91,w35],[w60,w94,w0,w3,w35],[w62,w44,w0,w35,w95],[w44,w0,w3,w35,w96],[w60,w44,w0,w3,w97],[w98,w0,w51,w35,w65],[w44,w0,w99,w53,w35],[w44,w0,w100,w53,w35],[w60,w44,w101,w3,w12],[w102,w0,w51,w35,w65],[w44,w0,w103,w35,w65],[w50,w45,w12,w35,w65],[w104,w62,w44,w0,w35],[w60,w44,w0,w105,w35],[w60,w106,w44,w0,w35],[w60,w44,w101,w3],[w62,w63,w50,w0,w65],[w107,w0,w51,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 23 [17379290566856560863,6980471245367846413,15546929325804927454,230930905]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w108,w0,w51,w35,w65],[w44,w50,w45,w35,w65],[w49,w62,w44,w0,w35],[w50,w45,w35,w65],[w49,w62,w50,w0,w35],[w60,w109,w0,w3,w35],[w64,w0,w3,w110,w84],[w21,w23,w56,w3,w85],[w56,w111,w3,w26,w85],[w21,w112,w56,w3,w85],[w64,w90,w3,w26,w85],[w113,w83,w3,w26,w85],[w21,w64,w3,w110,w85],[w55,w56,w3,w26,w65],[w54,w56,w3,w12,w27],[w54,w55,w57,w3,w12],[w57,w3,w12,w58,w27],[w55,w5,w3,w58,w85],[w5,w3,w114,w58,w27],[w115,w0,w12,w67,w26],[w14,w93,w115,w0,w26],[w115,w0,w12,w116,w26],[w117,w0,w3,w12,w26],[w118,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 33 [1861428828759347697,16130800799757562321,16122215147617888336,2288387298306158976,16116165909664154104,688779664]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w23,w93,w56,w0,w3],[w119,w3,w120,w12,w26],[w121,w0,w3,w67,w35],[w122,w0,w3,w67,w35],[w9,w0,w3,w67,w35],[w59,w0,w3,w12,w26],[w123,w0,w3,w67,w35],[w124,w0,w3,w67,w35],[w86,w0,w12,w67,w26],[w125,w0,w3,w67,w35],[w104,w5,w0,w83,w35],[w104,w5,w0,w83,w110],[w60,w5,w0,w83,w53],[w60,w126,w0,w83,w35],[w60,w127,w0,w83,w3],[w60,w128,w0,w83,w3],[w60,w129,w0,w83,w3],[w62,w121,w0,w35,w95],[w121,w0,w3,w35,w96],[w130,w5,w0,w35,w95],[w60,w14,w127,w0,w3],[w104,w5,w0,w51,w131],[w60,w14,w129,w0,w3],[w60,w9,w0,w12,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 7 [7131971805402619004]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w61,w0,w53,w35,w65],[w129,w0,w12,w53,w65],[w60,w123,w0,w12,w53],[w60,w132,w0,w12,w53],[w62,w63,w133,w0,w65],[w61,w0,w35,w65,w134],[w129,w0,w12,w65,w134],[w129,w0,w51,w65,w135],[w136,w0,w51,w35,w65],[w137,w0,w51,w35,w65],[w104,w62,w133,w0,w35],[w5,w0,w138,w12,w35],[w139,w60,w61,w0,w35],[w139,w60,w129,w0,w12],[w140,w60,w61,w0,w35],[w140,w60,w129,w0,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 8 [11340901491370796591]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2)) ++ (stop_d_4_3 ++ (stop_d_4_4 ++ stop_d_4_5)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2)) (LevelN_append stop_l_4_3 (LevelN_append stop_l_4_4 stop_l_4_5)))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 136 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w64,w3,w12,w13,w26,w85],[w64,w0,w3,w13,w35,w65],[w64,w0,w3,w12,w35,w85],[w64,w0,w3,w35,w85],[w141,w64,w0,w3,w35],[w62,w64,w0,w12,w35,w65],[w60,w64,w0,w3,w12,w35],[w63,w64,w0,w3,w35,w65],[w64,w0,w51,w35,w65],[w62,w64,w0,w35,w65],[w64,w0,w3,w142,w35],[w60,w64,w0,w3,w35],[w143,w0,w3,w12,w65],[w144,w3,w12,w13,w26,w85],[w66,w0,w3,w12,w26,w85],[w66,w0,w3,w12,w26],[w144,w0,w3,w12,w35,w85],[w143,w0,w3,w12,w35,w65],[w60,w144,w0,w3,w12,w35],[w10,w0,w3,w35,w145],[w23,w10,w3,w12,w13,w85],[w10,w0,w146,w35,w65],[w10,w0,w3,w12,w35,w84],[w10,w0,w3,w35,w84]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 140 [12381081184224665359,16995173954092080910,3521811322557435552,1223238636446408650,2007429925360958204,1016774593524857505,13672261043916511803,12754127143167916815,13666930611547208893,1125250073151652330,11672220462102936011,13767225819698048813,1130960557012286909,15945730117062441748,4300088461386072516,18022311336775519772,5408449439258561088,7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w21,w10,w3,w12,w35,w85],[w21,w23,w10,w3,w12,w85],[w93,w10,w0,w3,w35,w65],[w147,w0,w3,w12,w26,w85],[w93,w148,w0,w3,w12,w26],[w149,w0,w3,w114,w12,w26],[w10,w0,w83,w3,w35,w85],[w10,w0,w3,w12,w67,w26],[w14,w10,w0,w3,w35,w85],[w10,w0,w150,w12,w26,w85],[w60,w10,w0,w83,w3,w35],[w60,w14,w10,w0,w3,w35],[w10,w0,w12,w53,w35,w65],[w63,w151,w0,w3,w12,w65],[w151,w0,w51,w12,w65],[w60,w151,w0,w3,w12],[w62,w63,w10,w0,w12,w65],[w60,w63,w10,w0,w3,w12],[w10,w0,w51,w35,w65,w135],[w48,w69,w3,w12,w26,w85],[w48,w0,w69,w3,w35,w65],[w48,w0,w3,w12,w26,w70],[w71,w48,w3,w12,w26,w85],[w71,w48,w0,w3,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 84 [15829091946820858479,6988952023347223341,4674527481337858797,14902870392785313193,12254837663688498705,14544887278514027293,13879422370691275224,1365630626614976756,5905272184745565404,13903473319278088751,59]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w44,w0,w3,w12,w35,w70],[w44,w0,w3,w35,w70],[w44,w71,w3,w12,w35,w85],[w44,w71,w3,w35,w85],[w44,w0,w3,w152,w35,w85],[w60,w44,w0,w3,w152,w35],[w153,w48,w0,w3,w12,w26],[w0,w3,w12,w72,w46],[w48,w0,w80,w12,w72,w65],[w48,w0,w3,w12,w72,w85],[w141,w48,w0,w3,w12,w72],[w48,w0,w3,w12,w154,w72],[w153,w48,w0,w3,w12,w72],[w48,w74,w0,w3,w12,w85],[w48,w0,w3,w35,w65,w155],[w44,w0,w3,w35,w46],[w44,w48,w0,w80,w35,w65],[w44,w68,w0,w3,w12,w26],[w44,w48,w0,w3,w35,w85],[w141,w44,w48,w0,w3,w35],[w44,w50,w0,w3,w35,w65],[w62,w44,w48,w0,w35,w65],[w44,w48,w0,w3,w142,w35],[w60,w44,w48,w0,w3,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 111 [16869539859639581980,14608900543825953968,2279069673388121249,3183004579792542929,4960913695014792443,2279681181511303665,1295101336035733752,12239160008936243531,13449489270819764682,2288376369676666020,14175580378388788217,1400412476538012927,12258036529083045423,157]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w0,w76,w3,w12,w26,w46],[w48,w0,w3,w12,w26,w156],[w48,w0,w76,w3,w35,w65],[w48,w0,w3,w12,w26,w77],[w78,w79,w0,w3,w12,w26],[w78,w48,w0,w3,w35,w65],[w0,w3,w12,w26,w157,w46],[w48,w0,w3,w35,w65,w46],[w48,w0,w80,w12,w26,w46],[w158,w48,w0,w3,w12,w26],[w48,w0,w12,w26,w159,w46],[w48,w0,w3,w26,w35,w46],[w48,w0,w3,w35,w46],[w48,w0,w160,w3,w12,w26],[w79,w48,w0,w3,w35],[w48,w0,w161,w26,w65],[w48,w0,w80,w12,w35,w65],[w48,w0,w80,w35,w65],[w20,w48,w12,w26,w27,w65],[w36,w20,w48,w12,w26,w65],[w20,w48,w0,w35,w65],[w48,w3,w12,w13,w26,w85],[w48,w0,w3,w13,w35,w65],[w48,w0,w3,w12,w26,w84]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 116 [13073911037603842860,2293736420646175763,12902765600566475485,5562221015452083443,6267475362792881979,17514282982501837371,432151207777942403,14101632299482346303,14866165860431507709,12813782941158391759,1013889639263358387,15856644169078528063,15869296694398927313,12965234079019645755,17563409287795745781,155618]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w21,w48,w3,w12,w26,w85],[w21,w48,w0,w83,w26,w65],[w21,w48,w0,w3,w35,w65],[w48,w0,w3,w12,w26,w162],[w68,w0,w3,w12,w26,w65],[w48,w0,w3,w35,w65,w85],[w163,w0,w3,w12,w26,w85],[w68,w48,w0,w3,w12,w26],[w68,w0,w3,w12,w26,w85],[w68,w0,w3,w12,w26],[w48,w0,w83,w12,w26,w85],[w164,w48,w0,w12,w26,w85],[w48,w0,w3,w12,w35,w85],[w48,w0,w3,w35,w85],[w23,w48,w0,w3,w12,w85],[w165,w48,w0,w3,w35,w65],[w48,w87,w0,w3,w12,w26],[w141,w48,w0,w3,w12,w35],[w141,w48,w0,w3,w35],[w48,w0,w120,w12,w26,w65],[w48,w0,w12,w110,w65],[w48,w0,w83,w26,w35,w65],[w48,w0,w83,w35,w65],[w48,w0,w166,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 115 [1257346725735608543,10059859846770089787,15128452192223344239,8572810560490127324,14078123852332784860,15885037889375733501,3448690727230230319,8060515280448961199,17132554600436321736,15118899762796892657,1094648968803751674,13024357130026553843,2146736812743049684,14842733919982112020,14966508499022725035,15916846644264382285,35803]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w48,w166,w12,w26,w65],[w48,w0,w12,w26,w167],[w168,w48,w0,w12,w26,w65],[w169,w48,w0,w12,w26],[w48,w0,w12,w35,w65,w170],[w60,w48,w0,w3,w12,w26],[w50,w0,w3,w12,w35,w65],[w62,w48,w0,w12,w35,w65],[w48,w0,w3,w35,w65,w135],[w48,w0,w3,w12,w142,w35],[w60,w48,w0,w3,w12,w35],[w50,w48,w0,w3,w35,w65],[w50,w0,w3,w35,w65],[w48,w171,w0,w3,w35,w65],[w63,w48,w0,w3,w35,w65],[w48,w0,w51,w35,w65],[w62,w48,w0,w35,w65],[w48,w0,w3,w142,w35],[w60,w48,w0,w3,w35,w65],[w60,w48,w0,w3,w35],[w88,w0,w3,w12,w72,w65],[w172,w44,w0,w3,w72,w65],[w44,w173,w3,w12,w35,w65],[w44,w173,w3,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 166 [10077801512875907899,5587801156413494491,14776588825563045073,17371586564319838962,4544405594991210768,3192827779852013822,2453929973586301937,14933881234542092107,2077480011472639165,18285475489337302075,14788432747593486323,2147587817125163071,1904983186914204881,15122456288628390670,13020768441056873692,14829524751580250580,14826763792842281743,14829461571088888061,11610715030362062045,2897535555084817]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w174,w44,w3,w12,w35,w65],[w174,w44,w3,w35,w65],[w44,w74,w3,w12,w13,w85],[w44,w0,w51,w35,w65,w155],[w62,w44,w0,w35,w65,w155],[w175,w44,w3,w26,w27,w65],[w44,w0,w3,w176,w65],[w44,w0,w3,w35,w177],[w178,w44,w0,w3,w65],[w44,w88,w0,w3,w35,w65],[w88,w0,w3,w12,w26,w89],[w88,w0,w3,w12,w35,w65],[w88,w0,w3,w35,w65],[w172,w44,w0,w3,w35,w65],[w172,w44,w0,w3,w26,w179],[w180,w0,w3,w12,w35,w65],[w180,w0,w3,w35,w65],[w44,w0,w3,w181,w35,w65],[w44,w0,w3,w12,w35,w182],[w44,w0,w3,w35,w182],[w44,w0,w3,w35,w145],[w183,w44,w3,w13,w26,w65],[w44,w3,w13,w15,w26,w85],[w164,w44,w3,w13,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 135 [13020207523181148706,16505123841320500644,11868305616222691857,13962198753634564894,13991026709323533217,12808769164059849153,717402834542379459,2142887814116811026,2399195677390060829,16269748163996361233,13410662036389085456,14139911166530490820,17706740983632996929,38780180]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w23,w44,w3,w12,w13,w85],[w165,w44,w3,w13,w35,w65],[w44,w0,w90,w3,w26,w65],[w44,w0,w83,w3,w26,w84],[w14,w44,w0,w3,w26,w84],[w44,w0,w3,w12,w35,w84],[w44,w0,w3,w35,w84],[w21,w44,w83,w3,w26,w85],[w21,w14,w44,w3,w26,w85],[w21,w44,w3,w12,w35,w85],[w21,w23,w44,w3,w12,w85],[w184,w0,w3,w12,w27,w65],[w44,w0,w3,w131,w27,w65],[w36,w44,w37,w3,w12,w65],[w185,w0,w3,w12,w35,w65],[w185,w0,w3,w35,w65],[w93,w44,w0,w3,w35,w65],[w86,w0,w3,w12,w26,w85],[w86,w0,w12,w26,w85],[w92,w186,w0,w3,w12,w26],[w93,w186,w0,w3,w12,w26],[w185,w0,w187,w3,w12,w26],[w185,w0,w3,w114,w12,w26],[w44,w0,w83,w3,w35,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 74 [1509211460932231391,2063316736492555823,8282488758486549690,2742115873557896988,1054451698887174684,12284727607902895293,14370858716041362719,11916396717558911709,8959341347764772747,123445901886]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w44,w0,w3,w15,w35,w85],[w44,w0,w3,w12,w67,w26],[w14,w44,w0,w3,w35,w85],[w44,w0,w3,w91,w12,w26],[w164,w44,w0,w3,w35,w85],[w188,w0,w3,w12,w26,w85],[w44,w0,w3,w189,w35,w65],[w14,w141,w44,w0,w3,w35],[w184,w0,w83,w12,w26,w65],[w44,w0,w12,w190,w26,w65],[w44,w0,w83,w131,w26,w65],[w60,w44,w0,w83,w3,w26],[w62,w44,w0,w83,w35,w65],[w60,w44,w0,w83,w3,w35],[w60,w44,w0,w3,w15,w35],[w44,w0,w3,w35,w95],[w169,w14,w44,w0,w12,w26],[w14,w44,w0,w35,w65,w170],[w60,w14,w44,w0,w3,w26],[w44,w0,w3,w131,w35,w65],[w14,w62,w44,w0,w35,w65],[w14,w44,w0,w3,w142,w35],[w60,w14,w44,w0,w3,w35],[w44,w166,w3,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 76 [14335607863284986143,15892026592242424348,15272163234183617564,11377212034339319692,15752927093507879183,12301787216303420347,15226576105253276747,1446110309324125681,9006067931296808206]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w44,w191,w3,w35,w65],[w44,w0,w3,w35,w167],[w44,w0,w3,w97,w35,w65],[w60,w164,w44,w0,w3,w35],[w184,w0,w3,w12,w35,w65],[w184,w0,w3,w35,w65],[w44,w192,w3,w12,w35,w65],[w44,w192,w3,w35,w65],[w44,w193,w3,w12,w35,w65],[w44,w193,w3,w35,w65],[w98,w0,w3,w12,w35,w65],[w98,w0,w3,w35,w65],[w194,w44,w0,w3,w35,w65],[w44,w0,w51,w35,w65,w170],[w44,w0,w3,w53,w35,w65],[w44,w0,w12,w53,w35,w65],[w44,w0,w53,w35,w65],[w44,w0,w12,w195,w35,w65],[w44,w0,w195,w35,w65],[w44,w0,w196,w35,w65],[w197,w44,w0,w3,w65],[w44,w37,w3,w12,w35,w65],[w44,w198,w3,w12,w35,w65],[w44,w37,w3,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 194 [14969878384781410785,12662452251627951121,10136692707648703521,1270792025594251210,11719687625620736802,1236883833454600721,12872612307532036642,11248481284631706543,1887283817043589578,1784017697082653466,16882290367982800369,17373139811550498320,17431910294311573005,2137756328505554445,2097166537017921180,5409169823477338602,5410153622001560139,13020214120250747410,164]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w44,w198,w3,w35,w65],[w44,w101,w3,w12,w35,w65],[w199,w44,w3,w12,w35,w65],[w60,w44,w200,w0,w3,w12],[w63,w200,w0,w3,w12,w65],[w200,w0,w51,w12,w65],[w60,w200,w0,w3,w12],[w62,w63,w44,w0,w12,w65],[w60,w63,w44,w0,w3,w12],[w44,w0,w51,w35,w65,w135],[w201,w44,w0,w51,w35,w65],[w44,w45,w3,w12,w35,w65],[w44,w202,w3,w12,w35,w65],[w62,w50,w0,w12,w35,w65],[w62,w44,w45,w12,w35,w65],[w62,w44,w202,w12,w35,w65],[w62,w44,w0,w131,w35,w65],[w62,w44,w0,w35,w65,w135],[w203,w62,w44,w0,w35,w65],[w60,w62,w44,w0,w12],[w60,w44,w0,w3,w58,w35],[w44,w101,w3,w35,w65],[w199,w44,w3,w35,w65],[w63,w44,w200,w0,w3,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 136 [11868305607901192721,12865805521498169106,8970075598048315332,13449938455711689233,1290799995498383332,16118258943895519503,1229223622545636560,17370121235089772767,15076662805110320397,11362107831312439025,13242773993961885564,8943041649331073252,1711947834867786257,13961298807029123886,5425467633767947281,14576817308204470556,1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w44,w200,w0,w51,w65],[w60,w44,w200,w0,w3],[w60,w200,w0,w3],[w62,w63,w44,w0,w3,w65],[w62,w63,w44,w0,w65],[w60,w63,w44,w0,w3],[w62,w44,w0,w51,w65],[w204,w44,w0,w51,w35,w65],[w205,w0,w51,w35,w65],[w44,w206,w0,w51,w35,w65],[w44,w0,w51,w35,w65,w134],[w207,w44,w0,w51,w35,w65],[w44,w45,w3,w35,w65],[w44,w202,w3,w35,w65],[w62,w44,w50,w0,w35,w65],[w62,w50,w0,w35,w65],[w62,w44,w45,w35,w65],[w62,w44,w202,w35,w65],[w60,w44,w0,w3,w208,w35],[w60,w44,w0,w209,w3,w35],[w127,w0,w37,w3,w12,w65],[w127,w37,w3,w12,w65],[w127,w198,w3,w12,w65],[w44,w198,w37,w3,w12,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 225 [1241859836539548044,5449888514424947003,11658302816690170524,4488690222933596829,5448698718328760778,14933720435359816830,11598632966571488177,2057173137071283324,11249037815706319900,11249038096727743644,16252415802588467279,4273368428779386817,287334527814688991,14829528788286299153,6777348149749199338,2022581262605163067,2030586603206940609,1728343339161096510,2039875410805461307,1170879888570245084,15980636033239609809,16252943436097576145,15548608311614771648,1016056226092292033,11361066380879871516,13449070257904071866,674580]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w44,w0,w105,w58,w26,w65],[w210,w5,w37,w3,w12,w65],[w211,w5,w0,w3,w35,w65],[w115,w0,w12,w26,w177],[w55,w5,w3,w12,w26,w177],[w211,w5,w0,w3,w35,w177],[w212,w0,w3,w213,w65],[w172,w214,w0,w3,w35,w65],[w172,w5,w0,w3,w35,w179],[w5,w0,w3,w12,w35,w179],[w172,w214,w0,w3,w26,w179],[w215,w0,w3,w181,w35,w65],[w5,w3,w12,w181,w35,w85],[w5,w3,w181,w35,w85],[w216,w0,w12,w26,w145],[w217,w0,w3,w35,w145],[w5,w3,w13,w35,w145],[w55,w5,w3,w12,w26,w145],[w218,w219,w0,w12,w26,w65],[w57,w12,w13,w26,w170],[w220,w3,w12,w13,w26,w85],[w221,w3,w12,w13,w26,w85],[w5,w3,w12,w13,w222,w85],[w223,w5,w3,w12,w13,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 96 [15793239590587808651,5524855910224968621,4689289248657681467,14969878384782069985,5485011025608244391,5495707987994232059,13525466688346959021,15834580199032471499,3317831109201681741,18095159203738680203,42518073590115579]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w224,w3,w12,w13,w26,w85],[w121,w3,w12,w13,w26,w85],[w5,w3,w12,w67,w13,w26],[w225,w3,w12,w13,w26,w85],[w5,w90,w3,w12,w26,w85],[w5,w3,w226,w12,w13,w85],[w5,w3,w91,w12,w13,w26],[w23,w227,w3,w12,w13,w85],[w121,w0,w3,w13,w35,w65],[w5,w0,w3,w13,w35,w95],[w5,w0,w228,w131,w26,w65],[w221,w0,w3,w13,w35,w65],[w5,w37,w3,w12,w229,w65],[w23,w5,w3,w12,w13,w230],[w14,w5,w0,w83,w26,w84],[w5,w0,w83,w3,w35,w84],[w64,w0,w83,w3,w26,w84],[w5,w0,w83,w3,w110,w84],[w5,w231,w3,w12,w26,w84],[w14,w5,w0,w3,w35,w84],[w14,w121,w0,w3,w26,w84],[w14,w5,w231,w3,w26,w84],[w93,w5,w0,w3,w35,w84],[w21,w57,w3,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 39 [7060468077929354031,1004800515486921457,14384465298684840855,12809394149447596529,13600786972149037903,12]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w21,w56,w3,w12,w26,w85],[w21,w56,w3,w26,w85],[w21,w23,w57,w3,w12,w85],[w21,w93,w57,w3,w12,w26],[w21,w223,w5,w3,w12,w85],[w21,w14,w5,w83,w26,w85],[w21,w23,w5,w83,w3,w85],[w5,w83,w90,w3,w26,w85],[w21,w64,w83,w3,w26,w85],[w21,w5,w83,w3,w110,w85],[w21,w223,w5,w83,w3,w85],[w21,w5,w83,w232,w26,w85],[w21,w5,w3,w12,w67,w26],[w21,w14,w23,w5,w3,w85],[w21,w14,w121,w3,w26,w85],[w21,w14,w5,w3,w67,w26],[w5,w3,w233,w12,w26,w85],[w21,w5,w3,w234,w26,w85],[w21,w235,w5,w3,w26,w85],[w21,w236,w5,w12,w26,w85],[w21,w23,w227,w3,w12,w85],[w21,w237,w5,w3,w12,w85],[w64,w0,w90,w3,w26,w65],[w113,w0,w83,w3,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 34 [16000712047098551164,16080117804721765165,17402154485958964096,18209661572405344269,6877826210805743424,2878001419956646345,2463]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w21,w64,w0,w3,w110,w65],[w14,w5,w0,w3,w238,w26],[w21,w14,w5,w3,w239,w26],[w240,w5,w3,w12,w27,w65],[w241,w5,w3,w131,w27,w65],[w55,w241,w123,w3,w26,w65],[w242,w5,w37,w3,w12,w65],[w56,w3,w12,w26,w27,w65],[w55,w57,w3,w12,w26,w65],[w54,w57,w3,w12,w27],[w54,w55,w5,w3,w12,w85],[w54,w5,w3,w114,w12,w27],[w5,w3,w12,w58,w27,w85],[w5,w0,w83,w131,w27,w65],[w55,w243,w5,w0,w83,w65],[w55,w5,w0,w3,w131,w65],[w133,w0,w3,w131,w27,w65],[w244,w5,w3,w131,w27,w65],[w245,w5,w0,w3,w131,w65],[w55,w5,w0,w3,w58,w65],[w57,w3,w12,w229,w26,w65],[w5,w0,w3,w12,w246,w26],[w5,w37,w3,w12,w162],[w5,w0,w247,w12,w26,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 52 [18067293109264709535,9286192693627531021,13021453860601330874,14825202909281175236,18061544777647605750,14220079296863008599,5461717723262192478,42167]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w36,w56,w3,w12,w26,w65],[w93,w56,w0,w3,w26,w65],[w115,w0,w12,w26,w170],[w56,w0,w12,w26,w170],[w54,w56,w0,w3,w12,w26],[w57,w0,w12,w35,w170],[w57,w0,w3,w12,w58,w26],[w248,w249,w5,w0,w12,w26],[w249,w5,w0,w3,w35,w65],[w5,w0,w83,w35,w85,w170],[w248,w5,w0,w83,w35,w85],[w248,w93,w5,w0,w83,w26],[w5,w0,w12,w67,w26,w170],[w248,w5,w0,w12,w67,w26],[w5,w0,w3,w67,w35,w65],[w248,w14,w93,w5,w0,w26],[w220,w0,w3,w12,w35,w85],[w5,w0,w3,w250,w35,w85],[w194,w5,w0,w3,w35,w85],[w5,w0,w114,w35,w170],[w248,w93,w5,w0,w3,w35],[w248,w93,w5,w0,w12,w35],[w221,w0,w3,w12,w35,w85],[w221,w0,w3,w35,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 104 [13671485577885497530,14104634957809503939,10065466795826855354,9170167750092127115,18139298164115185315,18139290612468887547,13078290500447615890,13009685186596259005,2242422850932419131,13387284126642191278,18068718849512108523,13527604619591325453,13362426026769904820,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w93,w251,w0,w3,w35,w65],[w5,w0,w3,w114,w58,w26],[w5,w0,w105,w12,w26,w85],[w92,w57,w115,w0,w12,w26],[w252,w0,w3,w12,w26,w85],[w253,w0,w3,w12,w26,w85],[w14,w115,w0,w12,w26,w85],[w92,w115,w0,w12,w26],[w93,w115,w0,w3,w12,w26],[w93,w57,w0,w3,w254,w26],[w93,w57,w56,w0,w3,w26],[w255,w0,w3,w12,w26,w85],[w112,w56,w0,w3,w12,w85],[w92,w56,w0,w3,w12,w26],[w23,w56,w0,w3,w12,w85],[w93,w56,w0,w3,w12,w26],[w249,w57,w0,w3,w12,w26],[w93,w57,w0,w83,w3,w26],[w256,w0,w3,w12,w26,w85],[w57,w0,w3,w12,w67,w26],[w14,w93,w57,w0,w3,w26],[w57,w0,w3,w12,w116,w26],[w23,w93,w57,w0,w3,w12],[w64,w3,w120,w12,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 61 [2886237659174795450,9190484604443746187,13671504461751364088,16135367282564905677,8133461065674179728,1007881303265094133,8993422369227754280,11958235187407003467,15600231674774208473,13600531060598898102,208202244007412]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w64,w0,w3,w12,w110,w85],[w64,w0,w83,w3,w35,w85],[w257,w3,w120,w12,w26,w85],[w223,w5,w3,w120,w12,w85],[w258,w223,w5,w3,w12,w85],[w258,w5,w83,w3,w35,w85],[w14,w5,w0,w83,w35,w85],[w259,w5,w0,w12,w26,w85],[w5,w0,w83,w234,w26,w85],[w5,w0,w83,w131,w26,w85],[w5,w0,w3,w97,w12,w85],[w224,w0,w3,w12,w35,w85],[w121,w0,w3,w12,w67,w26],[w14,w121,w0,w3,w35,w85],[w121,w0,w3,w12,w35,w85],[w121,w0,w3,w35,w85],[w14,w5,w260,w3,w35,w85],[w5,w0,w3,w12,w67,w26],[w122,w0,w3,w12,w26,w261],[w122,w0,w3,w12,w67,w26],[w14,w5,w0,w3,w67,w35],[w262,w0,w3,w12,w67,w26],[w9,w0,w3,w12,w67,w26],[w123,w0,w3,w12,w67,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 40 [13629861902453525468,13887270671558562319,11983979994441261297,18085346304272233263,17748404785185951282,16073380043076468765,807268865]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w124,w0,w3,w12,w67,w26],[w125,w0,w3,w12,w67,w26],[w5,w0,w3,w12,w67,w35],[w5,w0,w3,w67,w35],[w23,w5,w0,w3,w12,w67],[w225,w0,w3,w12,w35,w85],[w5,w0,w3,w91,w12,w35],[w5,w0,w3,w12,w263,w26],[w5,w0,w3,w263,w131,w26],[w264,w0,w3,w12,w26,w85],[w265,w0,w187,w3,w12,w26],[w5,w0,w3,w114,w116,w26],[w266,w92,w5,w0,w12,w26],[w86,w0,w114,w12,w26,w85],[w266,w9,w0,w12,w26,w85],[w267,w0,w3,w12,w26,w85],[w14,w268,w5,w0,w3,w35],[w268,w5,w0,w3,w12,w35],[w14,w141,w121,w0,w3,w35],[w141,w121,w0,w3,w35],[w64,w0,w3,w120,w35,w65],[w243,w64,w0,w12,w110,w65],[w269,w64,w0,w3,w12,w110],[w270,w0,w83,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 54 [17726695143499891167,2238321960798859293,12891226286923455988,2048413531403953883,15876871887858293835,14968223233471225739,18204409485345861577,15839667596794219339,215604444]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w64,w0,w12,w190,w26,w65],[w64,w0,w83,w131,w26,w65],[w60,w64,w0,w83,w3,w26],[w62,w64,w0,w83,w35,w65],[w60,w64,w0,w83,w3,w35],[w5,w0,w83,w3,w35,w271],[w5,w0,w12,w110,w95],[w5,w0,w83,w26,w35,w95],[w5,w0,w83,w35,w95],[w60,w14,w5,w0,w83,w26],[w5,w0,w83,w131,w35,w65],[w60,w14,w5,w0,w83,w35],[w5,w0,w83,w131,w110,w65],[w5,w0,w51,w35,w65,w272],[w273,w5,w0,w83,w12,w26],[w274,w0,w12,w190,w26,w65],[w273,w5,w0,w12,w190,w26],[w104,w5,w0,w83,w12,w26],[w133,w0,w83,w131,w26,w65],[w104,w5,w0,w83,w131,w26],[w104,w5,w0,w83,w26],[w60,w5,w0,w83,w35,w170],[w5,w0,w83,w53,w35,w65],[w248,w60,w5,w0,w83,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 64 [17402747955511926699,1439493890135441168,18116170265451904812,17322848638837071867,12950803817990933617,15823694149101096445,12799079643605758367,13952111465220479485,8597101711208382334,10]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w60,w123,w0,w83,w3,w35],[w62,w63,w5,w0,w83,w65],[w60,w63,w5,w0,w83,w3],[w5,w0,w83,w35,w65,w134],[w139,w60,w5,w0,w83,w35],[w140,w60,w5,w0,w83,w35],[w60,w257,w0,w83,w3,w35],[w60,w9,w0,w83,w3,w35],[w275,w5,w0,w3,w97,w12],[w60,w224,w0,w3,w12,w35],[w121,w0,w231,w3,w35,w65],[w121,w0,w3,w35,w95],[w121,w0,w3,w12,w239,w26],[w121,w0,w3,w276,w35],[w121,w0,w12,w190,w26,w65],[w169,w14,w121,w0,w12,w26],[w60,w14,w121,w0,w3,w26],[w121,w0,w3,w131,w35,w65],[w14,w62,w121,w0,w35,w65],[w14,w121,w0,w3,w142,w35],[w60,w14,w121,w0,w3,w35],[w62,w121,w0,w12,w35,w65],[w60,w121,w0,w3,w12,w35],[w63,w121,w0,w3,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 78 [1102266840096159738,9199293807995886714,8633433447892634107,12277369194737519500,14101667290323827612,18166742426255144127,12665161340742580410,2160841550594951162,13911491778362544042,40111]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w121,w0,w51,w35,w65],[w62,w121,w0,w35,w65],[w121,w0,w3,w142,w35],[w60,w121,w0,w3,w35],[w5,w0,w231,w3,w35,w95],[w5,w260,w3,w12,w239,w26],[w5,w260,w0,w3,w276,w35],[w14,w5,w0,w3,w35,w277],[w278,w122,w0,w3,w12,w26],[w5,w0,w12,w190,w26,w95],[w273,w14,w5,w0,w12,w26],[w5,w0,w3,w131,w35,w95],[w14,w62,w5,w0,w35,w95],[w104,w14,w5,w0,w3,w35],[w5,w0,w51,w35,w65,w95],[w62,w5,w0,w12,w35,w95],[w194,w5,w0,w3,w35,w95],[w104,w5,w0,w3,w12,w35],[w279,w14,w5,w0,w3,w35],[w5,w0,w3,w12,w35,w96],[w60,w14,w123,w0,w3,w35],[w133,w0,w3,w131,w35,w65],[w63,w5,w0,w3,w131,w65],[w5,w0,w51,w131,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 90 [2238626509830689713,2104009042843267583,3407901089561779997,12293888128404484035,18383584400542191100,15819846722131750385,8213096766875353018,8693952445269889019,3017305420537509727,4256941491032994737,139425645]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w104,w5,w0,w3,w131,w35],[w60,w14,w63,w5,w0,w3],[w14,w130,w5,w0,w35,w65],[w14,w5,w0,w3,w35,w96],[w60,w14,w122,w0,w3,w35],[w60,w14,w9,w0,w3,w35],[w60,w225,w0,w3,w12,w35],[w275,w5,w0,w3,w12,w35],[w60,w5,w0,w3,w97,w12],[w60,w220,w0,w3,w12,w35],[w248,w5,w0,w12,w53,w35],[w280,w0,w12,w35,w65,w170],[w194,w281,w0,w3,w35,w65],[w194,w5,w0,w51,w35,w65],[w60,w5,w0,w3,w250,w35],[w194,w282,w0,w3,w35,w65],[w60,w194,w5,w0,w3,w35],[w60,w5,w0,w3,w12,w53],[w9,w0,w12,w53,w35,w65],[w220,w0,w12,w53,w35,w65],[w203,w5,w0,w12,w53,w35],[w5,w0,w250,w53,w35,w65],[w194,w5,w0,w53,w35,w65],[w60,w5,w0,w12,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 60 [17640212285051314088,15561270256234855385,4260870866054129575,16101770195126362490,8913096999656355089,2211126383377844858,129736879]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w283,w0,w12,w53,w35,w65],[w123,w0,w12,w53,w35,w65],[w132,w0,w12,w53,w35,w65],[w284,w0,w12,w53,w35,w65],[w5,w0,w12,w53,w35,w285],[w139,w5,w0,w12,w53,w35],[w63,w5,w0,w12,w195,w65],[w5,w0,w12,w195,w35,w135],[w60,w5,w0,w12,w195],[w60,w5,w37,w3,w12],[w60,w5,w0,w105,w12,w26],[w280,w0,w3,w35,w65,w135],[w62,w63,w286,w0,w12,w65],[w62,w63,w5,w0,w131,w65],[w63,w221,w0,w3,w35,w65],[w9,w0,w12,w35,w65,w134],[w9,w0,w51,w35,w65,w135],[w287,w0,w51,w35,w65,w135],[w288,w0,w51,w35,w65],[w289,w0,w12,w35,w65,w134],[w123,w0,w12,w35,w65,w134],[w123,w0,w51,w35,w65,w135],[w289,w0,w51,w35,w65,w135],[w290,w0,w51,w35,w65,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 75 [1876587826421349290,8627661561587804074,13190563353345518109,724881634114893732,16112793130800025420,2097264964906383889,17798352374060003643,16116888958806384625,4258429836559515232]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w221,w0,w51,w35,w65,w135],[w221,w0,w51,w35,w65],[w62,w133,w0,w12,w35,w65],[w104,w62,w5,w0,w12,w35],[w62,w133,w0,w131,w35,w65],[w62,w133,w0,w35,w65],[w104,w62,w5,w0,w131,w35],[w62,w221,w0,w12,w35,w65],[w62,w221,w0,w35,w65],[w60,w62,w123,w0,w12],[w60,w62,w5,w0,w12,w291],[w60,w62,w44,w5,w0,w12],[w60,w221,w0,w3,w12,w35],[w292,w0,w3,w35,w65],[w60,w221,w0,w3,w35],[w139,w5,w0,w208,w12,w35],[w139,w60,w9,w0,w12,w35],[w139,w5,w0,w12,w58,w35],[w139,w60,w123,w0,w12,w35],[w60,w293,w0,w3,w12,w35],[w60,w294,w5,w0,w3,w35],[w60,w295,w0,w3,w12,w35],[w60,w5,w0,w3,w296,w35],[w140,w5,w0,w209,w12,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 120 [10884630137598619963,8146749127094414508,17374308818419644191,648271030232420623,5724629219880850223,4264535339884944888,15763231069362778577,16848460749076087249,17359346701064329408,14468026075447041040,18069491479755236420,13527065894914374448,12654160901806146740,16073942966768368322,9976794693600440865,134149511292839]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w140,w60,w9,w0,w12,w35],[w140,w60,w123,w0,w12,w35],[w60,w297,w0,w3,w12,w35],[w60,w5,w0,w105,w12,w35],[w60,w106,w5,w0,w12,w35],[w60,w298,w0,w3,w12,w35],[w60,w298,w0,w3,w35],[w5,w37,w3,w12,w230],[w23,w5,w37,w299,w12,w65],[w23,w5,w3,w12,w229,w230]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 136) (nx := stop_x_4) (decHints stop_P 39 [17866942864187850367,17833813693049651434,5442806430393397104,5436600787367409422,795796879757255863]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ ((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ stop_d_5_12)))) ++ (((stop_d_5_13 ++ (stop_d_5_14 ++ stop_d_5_15)) ++ ((stop_d_5_16 ++ stop_d_5_17) ++ (stop_d_5_18 ++ stop_d_5_19))) ++ ((stop_d_5_20 ++ (stop_d_5_21 ++ stop_d_5_22)) ++ ((stop_d_5_23 ++ stop_d_5_24) ++ (stop_d_5_25 ++ stop_d_5_26)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 stop_l_5_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_13 (LevelN_append stop_l_5_14 stop_l_5_15)) (LevelN_append (LevelN_append stop_l_5_16 stop_l_5_17) (LevelN_append stop_l_5_18 stop_l_5_19))) (LevelN_append (LevelN_append stop_l_5_20 (LevelN_append stop_l_5_21 stop_l_5_22)) (LevelN_append (LevelN_append stop_l_5_23 stop_l_5_24) (LevelN_append stop_l_5_25 stop_l_5_26)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 634 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w64,w0,w3,w12,w13,w26,w65],[w64,w0,w3,w12,w26,w27,w65],[w64,w0,w3,w12,w26,w85],[w141,w64,w0,w3,w12,w26],[w64,w0,w3,w12,w26,w35,w65],[w64,w0,w3,w12,w35,w65],[w64,w0,w3,w26,w35,w65],[w64,w0,w3,w35,w65],[w300,w64,w0,w3,w26,w65],[w23,w64,w0,w3,w12,w65],[w144,w0,w3,w12,w13,w26,w65],[w144,w0,w3,w12,w26,w85],[w144,w0,w3,w12,w35,w65],[w10,w0,w3,w12,w301,w65],[w10,w0,w3,w12,w26,w177],[w10,w0,w3,w12,w302,w65],[w10,w0,w3,w12,w26,w145],[w10,w303,w3,w12,w26,w27,w65],[w10,w303,w0,w3,w35,w65],[w304,w0,w3,w12,w13,w26,w65],[w305,w0,w3,w12,w13,w26,w65],[w10,w3,w12,w13,w26,w65,w85],[w10,w3,w12,w13,w26,w85],[w165,w10,w3,w12,w13,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 329 [1048125883931492111,3287893709898496559,13671420074758495195,13464303755438439864,1923813283145646031,212845744561576724,4256941028795171343,3457634534787032351,1949971716588048802,11619745651182411722,15254271664256122017,12759746997349589496,12667534696873140467,12790772359048766495,3457657211655364371,10165939014045268646,16228426700315825172,4817197704106249536,17129649787616736367,17131428305109473010,1789073785713841393,13641193213333536335,18108887376353014047,8074491242513545279,14823798676989360955,10788191742878182836,13093166663438388329,5239293509281834437,12414618477236866124,5607232347872446783,4588114431447254044,17271801274016318537,5599680346703180224,1100842102802848077,6582967492274929078,6987781289638055917,219]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w10,w0,w3,w12,w13,w35,w65],[w23,w10,w0,w3,w12,w13,w65],[w10,w0,w146,w12,w26,w65],[w10,w0,w3,w12,w26,w84],[w21,w10,w3,w12,w26,w85],[w21,w10,w0,w3,w12,w35,w65],[w21,w10,w0,w3,w35,w65],[w21,w23,w10,w0,w3,w12,w65],[w10,w0,w3,w12,w306,w65],[w241,w10,w3,w12,w26,w27,w65],[w36,w241,w10,w3,w12,w26,w65],[w55,w10,w0,w3,w12,w26,w65],[w10,w0,w3,w12,w229,w26,w65],[w10,w0,w3,w12,w26,w162],[w10,w0,w3,w12,w35,w65,w85],[w93,w10,w0,w3,w12,w26,w65],[w148,w0,w3,w12,w26,w85],[w149,w0,w3,w12,w26,w85],[w10,w0,w83,w3,w12,w26,w85],[w14,w10,w0,w3,w12,w26,w85],[w10,w0,w3,w12,w35,w85],[w23,w10,w0,w3,w12,w85],[w10,w0,w3,w114,w12,w26,w85],[w93,w10,w0,w3,w12,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 283 [14938180603483340847,17420966540822819779,13767375810383788805,6893942243615937973,6982195419803208385,6583115157545006518,11814566689299697453,8304421126766795804,4738284491427082767,26805114706281613,2036784456907014592,2169780704902855454,12410517672461714447,2021633310025784395,1151601747071841807,12365478232831209472,6625068511182979312,12284061984081549659,12881310518588255404,16108052655788205557,3269879332779636912,14611699522392104667,13028272422055165364,12460649673916480957,14246591907067381359,6584536131687579349,17469240809428053836,5738746674442673190,11813450697959141085,17111406912286179191,18035592329757255454,5468213614356507686,15424647950447119179,17901642885730397566,248909682]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w10,w0,w3,w12,w189,w26,w65],[w165,w10,w0,w3,w12,w35,w65],[w141,w10,w0,w3,w12,w35],[w10,w0,w3,w120,w12,w26,w65],[w10,w0,w3,w12,w110,w65],[w10,w0,w83,w3,w35,w65],[w10,w0,w231,w3,w12,w26,w65],[w10,w0,w3,w12,w26,w95],[w14,w10,w0,w3,w35,w65],[w10,w0,w12,w35,w65,w170],[w248,w10,w0,w12,w35,w65],[w63,w10,w0,w3,w12,w26,w65],[w10,w0,w51,w12,w26,w65],[w60,w10,w0,w3,w12,w26],[w287,w0,w3,w12,w35,w65],[w151,w0,w3,w12,w35,w65],[w10,w171,w0,w3,w12,w35,w65],[w63,w10,w0,w3,w12,w35,w65],[w10,w0,w51,w12,w35,w65],[w62,w10,w0,w12,w35,w65],[w10,w0,w3,w35,w65,w135],[w203,w10,w0,w3,w35,w65],[w10,w0,w3,w12,w142,w35],[w60,w10,w0,w3,w12,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 412 [1112893581846424475,3457634539263569533,15524417809227431873,3895433751215950718,571143800761881601,4684008487400768196,4556237389676208525,4573124202018505851,14823799227699912956,1257547485449211588,8336409483323953467,8071496399486386446,18086985660549427959,18045932122594059279,2206772233166155926,8072607566578965243,13924070308883728910,8575636461661651218,13208060195802411067,17503218480056939700,14131759980768446336,1918550188332400337,4819169227019629729,17137304954761658765,2093637466932175341,16425138976741727505,18363216496757326351,13168770801933828033,1025556223849185811,17144390398394765073,1097739146490863675,2238416226903654640,1088776065214681589,8074706123416749552,14163165801985297228,12411497534541494986,8379874506597877504,13972201767364217675,18157496648224519354,1102958398350036987,507359707641089648,8438212620762]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w60,w10,w0,w3,w12,w35],[w10,w0,w307,w3,w12,w26,w65],[w10,w0,w3,w12,w308,w65],[w48,w0,w69,w3,w12,w26,w65],[w44,w69,w3,w12,w26,w85],[w44,w0,w69,w3,w12,w35,w65],[w44,w0,w69,w3,w35,w65],[w23,w44,w0,w69,w3,w12,w65],[w71,w48,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w70],[w44,w71,w3,w12,w26,w85],[w44,w71,w0,w3,w12,w35,w65],[w44,w71,w0,w3,w35,w65],[w23,w44,w71,w0,w3,w12,w65],[w44,w0,w3,w152,w12,w26,w85],[w44,w0,w3,w152,w35,w65],[w48,w0,w3,w12,w26,w72,w65],[w48,w0,w3,w12,w72,w65],[w48,w74,w0,w3,w12,w65],[w48,w0,w3,w12,w26,w65,w155],[w44,w0,w76,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w46],[w44,w48,w0,w80,w12,w26,w65],[w44,w48,w0,w3,w12,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 384 [12162182894980885997,15695061760903213615,16069109285149147385,1114360528815519424,13020013152702002368,4075618606794932,3171645489811928263,6558358941702573995,12090359305834761051,14394766941622676092,17442175396472800289,4270574603824402180,13536268707516518203,11867702501550829843,1007055664906224826,15632780159894032133,13731377350431530971,831859006220318133,11623685770594650894,10041720566848010426,13093577302431436299,13996374736477234424,1091265632833323463,18342916030052712898,12759740398152129568,1511551733863320611,11592762092561936842,13411188257062693743,17382502667271155620,6193488610741772577,12865679925364592925,3228414793582713364,12735176833015881643,3024363731039140272,4922282603258522763,2446051888220316356,11212575063510589201,16222515282372733986,11063955929279623872,13453864762881060235,15842304692623080600,5587801155064953483,13308923028962118444,17994619037536986040,13433960566943437108,17081582416339269816,3439]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w141,w44,w48,w0,w3,w12,w26],[w44,w48,w0,w12,w26,w159,w65],[w44,w48,w0,w3,w26,w35,w65],[w44,w48,w0,w3,w35,w65],[w48,w0,w76,w3,w12,w26,w65],[w78,w48,w0,w3,w12,w26,w65],[w48,w0,w3,w12,w26,w157,w65],[w48,w0,w3,w12,w26,w65,w46],[w48,w0,w3,w12,w26,w46],[w79,w48,w0,w3,w12,w26],[w48,w0,w80,w12,w26,w65],[w20,w48,w0,w12,w26,w65],[w48,w0,w3,w12,w13,w26,w65],[w21,w48,w0,w3,w12,w26,w65],[w48,w0,w3,w12,w26,w27,w65],[w36,w48,w0,w3,w12,w26,w65],[w48,w0,w3,w12,w26,w65,w85],[w48,w0,w3,w12,w26,w85],[w165,w48,w0,w3,w12,w26,w65],[w141,w48,w0,w3,w12,w26],[w48,w0,w83,w12,w26,w65],[w164,w48,w0,w12,w26,w65],[w48,w0,w12,w26,w159,w65],[w309,w48,w0,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 371 [16644283072773806413,2241257480002318797,2077490012454261682,10176814160051237809,12902596903944905025,17796186289020843971,14173877842130647883,9168175442610051580,6777342260920580768,18280532735889746732,14823845424484023821,8789584871897828850,10055371986531232556,10028493884346047403,18283966632633817870,3237540512997891597,11093413410556247867,3390633059776969055,11365636169462984411,17560324111702609337,1007314088993456069,12326030970970758110,6340429120025610228,4948237300406511601,4268038248532225229,11519147766685628287,12614006072428180410,14605959450064825132,10951170154600271346,12379600067109582415,3228386031543901996,13454707011840180703,134995338458045944,16091394402435405811,13429645088469665281,13312022343182319037,12374200501642491128,13619412806783348524,11086646067496943037,14735739342626217179,5384539048211438077,13195432508765711404,13309350346549279423,13453654259962236744,4677750251353275059,12349184628658713003,3175404675677240235,17868789969249106618,2142219921869626332,3177775180602347179,3182939689827674900,56540]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w48,w0,w12,w26,w65,w170],[w248,w48,w0,w12,w26,w65],[w48,w0,w3,w12,w26,w35,w65],[w48,w0,w3,w12,w35,w65],[w48,w0,w3,w26,w35,w65],[w48,w0,w3,w35,w65],[w300,w48,w0,w3,w26,w65],[w23,w48,w0,w3,w12,w65],[w48,w0,w3,w12,w26,w65,w135],[w74,w0,w3,w12,w72,w65],[w153,w44,w0,w3,w12,w26],[w0,w3,w12,w72,w65,w155],[w44,w0,w3,w80,w12,w72,w65],[w44,w0,w3,w12,w13,w72,w65],[w44,w0,w3,w12,w72,w85],[w141,w44,w0,w3,w12,w72],[w44,w0,w3,w12,w154,w72],[w153,w44,w0,w3,w12,w72],[w44,w0,w173,w3,w12,w26,w65],[w44,w173,w3,w12,w26,w65],[w174,w44,w3,w12,w26,w65],[w44,w74,w0,w3,w12,w27,w65],[w44,w74,w0,w3,w12,w35,w65],[w44,w74,w0,w3,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 453 [12383645169857825689,1926050303423057741,15819891891393768411,10077802083298020315,5696526990207237083,2161078263616818392,17441671370925753505,17560578930106937629,13582703591257259789,18113261377658126147,3527358299329608456,1422241495986860431,14829541866088275746,15076663750224104897,9083184015960379164,1304030496008757051,11473784395448573755,17382548703838705144,15911817677966127463,9160354571840790012,2440735330329938427,1418980581474122516,17807760474807071503,12772805662645125661,17560909185728320435,13399248184310633505,3209935199564549215,16290094944262139819,16234247727403961664,13310587548349637808,10055213381867071668,14415895417815366221,2201043105852787624,12478024014527892397,16112530339015077259,14131181937647110433,17920017224726263751,15548880824833969013,12748231470891973330,837927747224001240,14974382881865968907,5420639400741876924,5669324168763387211,5557032145732275451,15050901359252283019,18019177320559462585,11190087902066347136,5409406796284694908,12851906309170078639,12763776538103584181,6567059824915389940,14133089606726263436,8943622273555450642,1302351860501456047,12762010273488089666,42164]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w300,w44,w74,w0,w3,w65],[w44,w74,w0,w173,w3,w12,w65],[w44,w74,w173,w3,w12,w65],[w174,w44,w74,w3,w12,w65],[w44,w74,w0,w3,w12,w13,w65],[w44,w74,w0,w3,w12,w85],[w141,w44,w74,w0,w3,w12],[w44,w0,w3,w35,w65,w155],[w44,w0,w3,w310,w26,w65],[w175,w44,w0,w3,w26,w65],[w44,w0,w3,w12,w301,w65],[w311,w44,w0,w3,w12,w65],[w44,w0,w3,w12,w26,w177],[w44,w19,w3,w12,w26,w27,w65],[w44,w19,w0,w3,w35,w65],[w44,w88,w0,w3,w12,w26,w65],[w88,w0,w3,w12,w26,w65],[w44,w0,w3,w161,w26,w65],[w172,w44,w0,w3,w12,w26,w65],[w172,w44,w0,w3,w26,w65],[w44,w0,w3,w80,w12,w35,w65],[w44,w0,w3,w80,w35,w65],[w180,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w181,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 386 [5449954862622909474,1018115489429378225,2644216266246725933,1203073851364398257,2513604515058355745,12159474761789068465,12157665882304089739,12889057903084895503,18074276627272478948,11262178636929584069,16479879678542765994,17307861119254985888,18165866964683854621,6569674628257075146,4263868001980001371,5022705713819729036,17600846189988461708,6561231163914658589,4263868001980001371,3323853072291904652,13092563428503052091,6582904257380043541,10789036167813340811,18060615242256791737,3331330790224175901,14103246296217530849,4836296707439533553,16268040969000367034,18064432626739037105,3593758955312091677,2158291519989725622,12326030558662220659,12761285853384400859,12953419829832534714,1999965173971403082,12329221766606535345,18066961466843402667,17360734219926610461,11753815866181809239,1264689507024367841,1279331471136797151,13914946172957571854,1879322159772975383,1034486770418023453,16130674899229039531,2158826335342894129,227]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w44,w0,w3,w12,w26,w182],[w312,w44,w0,w3,w12,w35,w65],[w312,w44,w0,w3,w35,w65],[w20,w44,w3,w12,w26,w27,w65],[w36,w20,w44,w3,w12,w26,w65],[w20,w44,w0,w3,w35,w65],[w44,w0,w3,w12,w302,w65],[w313,w44,w0,w3,w12,w65],[w44,w0,w3,w12,w26,w145],[w44,w303,w3,w13,w26,w65],[w44,w303,w3,w12,w26,w27,w65],[w44,w303,w0,w3,w35,w65],[w44,w3,w12,w13,w26,w65,w85],[w44,w3,w12,w13,w26,w85],[w165,w44,w3,w12,w13,w26,w65],[w44,w0,w3,w13,w15,w26,w65],[w164,w44,w0,w3,w13,w26,w65],[w44,w0,w3,w12,w13,w35,w65],[w44,w0,w3,w13,w35,w65],[w23,w44,w0,w3,w12,w13,w65],[w44,w0,w3,w12,w26,w84],[w21,w44,w3,w12,w26,w85],[w21,w44,w0,w83,w3,w26,w65],[w21,w14,w44,w0,w3,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 338 [10787723694527196075,296659176958835385,4747671354381295377,2157803724800471519,1783673096374587859,14720878516371067164,1228951205130126305,14447402984232721564,14465812352802175815,12246382177115486152,13672220916082359057,12949111701614918715,18157171476886865333,4819426930019326148,13020288444676514317,4749245599071122872,6576481386890639963,12746790316331975771,14565135767911642559,4738977640324415937,12656323437584782364,14105187041797256261,5583422599762866097,14043836556731546004,17528536950467862007,12663414880512727914,10330046938754828231,12614119851722405298,14394705346833348552,17357378674256704577,13653924802773875779,13923744370358451324,5415799312322512839,15546514834479401898,6583082939246423875,2159950569498446731,13450917140962074516,16119996253318869717,16090532631633700338,17420427690172611649,14131725532214636501,59705651451898652]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w21,w44,w0,w3,w12,w35,w65],[w21,w44,w0,w3,w35,w65],[w21,w23,w44,w0,w3,w12,w65],[w44,w0,w3,w12,w306,w65],[w44,w0,w314,w3,w12,w65],[w241,w44,w3,w12,w26,w27,w65],[w36,w241,w44,w3,w12,w26,w65],[w241,w44,w0,w3,w35,w65],[w44,w0,w3,w12,w315,w26,w65],[w44,w0,w3,w315,w26,w65],[w316,w44,w0,w3,w26,w65],[w44,w0,w3,w12,w26,w317],[w44,w318,w0,w3,w12,w35,w65],[w44,w318,w0,w3,w35,w65],[w44,w319,w0,w3,w12,w26,w65],[w243,w44,w0,w3,w12,w27,w65],[w23,w44,w0,w3,w12,w27,w65],[w55,w44,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w229,w26,w65],[w44,w0,w3,w12,w26,w162],[w36,w23,w44,w0,w3,w12,w65],[w44,w0,w3,w12,w320,w26,w65],[w44,w0,w3,w320,w26,w65],[w44,w321,w0,w3,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 295 [2088443300833939679,4270574569513763901,11656637211461434129,1100228831960842719,16268043855038735602,17420426702024198592,14102131567518595651,12987250460921579720,18108888941272518591,955409229610558652,4910128394372690210,5425231698204890236,4322256137304125668,2383573819044330364,8956276154081944274,1306275080426365138,2454825828508295745,2864819860855689867,10092040177421629380,12837445532192477714,14576827155775990980,13471867726041226027,6583062136905030540,13093565013741480898,14684210651702081720,2027336958589844136,13410631870137809218,11867584054864581140,15150743643003560523,322470288928]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w41,w44,w0,w3,w12,w35,w65],[w41,w44,w0,w3,w35,w65],[w185,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w35,w65,w85],[w44,w0,w3,w35,w65,w85],[w93,w44,w0,w3,w12,w26,w65],[w186,w0,w3,w12,w26,w85],[w185,w0,w3,w12,w26,w85],[w44,w0,w83,w3,w12,w26,w85],[w44,w0,w3,w12,w15,w26,w85],[w14,w44,w0,w3,w12,w26,w85],[w164,w44,w0,w3,w12,w26,w85],[w44,w0,w187,w3,w12,w26,w85],[w92,w44,w0,w3,w12,w26,w85],[w44,w0,w3,w12,w35,w85],[w44,w0,w3,w35,w85],[w23,w44,w0,w3,w12,w85],[w44,w0,w3,w114,w12,w26,w85],[w93,w44,w0,w3,w12,w26,w85],[w44,w0,w3,w12,w189,w26,w65],[w165,w44,w0,w3,w12,w35,w65],[w165,w44,w0,w3,w35,w65],[w14,w141,w44,w0,w3,w12,w26],[w141,w44,w0,w3,w12,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 390 [2358235430373147147,2644206859835720258,13020207534338871627,5552528481424452772,18029349608075907295,4951902751201838365,12450957332274434527,134842648682450122,12270775870752601266,12810990284386357727,8970127346737331620,12307240553770379980,5047966360211848220,7286246853567286107,8943739029761249759,8982364102614297901,134842506848209834,13030276878982289587,18061627466860273144,16094594522298420186,4746691747024194625,2161254891750423283,13437715978642624468,12736015895332527608,13407491320225734136,14462342131196229576,2025622554318010311,13626903447301769807,18428654748138503292,12089843652763824106,14590745391554799562,18261996842558076657,13901060259928046775,14686768125346304455,11594448803713240268,18059935653944874954,13519540742847003344,13021240640417735860,17855220546218602392,13788751558642064194,14019507525857165121,14572260418391419457,14551388579313076424,12811134613982104395,18282729519571911108,13813876787283753832,3335979850112417716,13154766004659469819,20211812303]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w141,w44,w0,w3,w35],[w23,w141,w44,w0,w3,w12],[w44,w0,w3,w120,w12,w26,w65],[w44,w0,w3,w12,w110,w65],[w223,w44,w0,w3,w12,w65],[w243,w44,w0,w83,w12,w26,w65],[w44,w0,w83,w3,w26,w35,w65],[w44,w0,w83,w3,w35,w65],[w44,w0,w3,w15,w35,w65],[w44,w0,w231,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w95],[w14,w44,w0,w12,w26,w159,w65],[w14,w44,w0,w12,w26,w65,w170],[w14,w44,w0,w3,w26,w35,w65],[w14,w44,w0,w3,w35,w65],[w14,w44,w0,w3,w26,w65,w135],[w44,w0,w166,w3,w12,w26,w65],[w44,w166,w3,w12,w26,w65],[w44,w191,w3,w12,w26,w65],[w44,w0,w3,w12,w322,w65],[w44,w0,w3,w226,w12,w65],[w44,w0,w3,w12,w26,w167],[w164,w44,w0,w3,w35,w65],[w44,w0,w3,w323,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 395 [13623332514172763211,14755125866832645316,13965605131489367217,5465679379715396351,8943617508560935950,14770763874304793724,14174158761966112331,5024256450680833535,1295333278126746492,1459724264713359940,12830993675458427948,955574617538100047,7052438093879709986,2904570807926005237,4937667004052180108,1285764159703749773,1241673802673407940,17361292722451466827,4256220442803676701,12759736859596110609,16077034920979731379,15793151360536066913,12883385851736656859,2160244188030154936,16581683781318736486,2261334003852822722,17924647856786359217,14173877287748586360,17561381409142322108,2818676940815144733,13670622241408381407,5845103545277971608,1502983859826109355,5023126270399246815,7778083453692667313,13670611231367408401,2381582711659371194,3295154684173790123,2160242083413237972,5385663802096986977,4747211758546631345,5124524359734792717,1689376586844806161,16231286163130269601,16139769741051628528,8169585]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w44,w0,w3,w234,w26,w65],[w235,w44,w0,w3,w26,w65],[w44,w0,w232,w3,w35,w65],[w44,w324,w0,w3,w12,w26,w65],[w324,w0,w3,w12,w26,w65],[w168,w44,w0,w3,w12,w26,w65],[w325,w44,w0,w3,w12,w26,w65],[w169,w44,w0,w3,w12,w26],[w184,w0,w3,w12,w26,w65],[w44,w0,w192,w3,w12,w26,w65],[w44,w192,w3,w12,w26,w65],[w44,w193,w3,w12,w26,w65],[w44,w0,w3,w12,w131,w26,w65],[w44,w0,w3,w131,w26,w65],[w44,w0,w326,w3,w26,w65],[w243,w44,w0,w3,w12,w35,w65],[w243,w44,w0,w3,w35,w65],[w98,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w35,w65,w170],[w44,w0,w3,w35,w65,w170],[w194,w44,w0,w3,w12,w26,w65],[w44,w0,w12,w35,w65,w170],[w44,w0,w35,w65,w170],[w248,w44,w0,w3,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 476 [16289850030530765329,4882959867221592848,2643977616491684050,5449949818210292298,12759740847129084434,14535855747259737268,16914877818187027395,10057060312111893936,15819979717285629823,13455261105266560683,2002607992925670680,3043345091899625916,7052597030402521819,8205518574294543029,8996834923842232105,8205518574285138859,12370031044776288043,15828845762356325666,12880046644130687167,11685357485711063290,12333867066600897266,13464392950847888299,13413034341743968813,10889138452345967181,2605208314635034100,15285963832441348801,16076763008402440744,1246130069812883057,11215287644827466274,12383644691216436139,16911486830906149709,584889570290089392,8205348552911346449,11798018281760038847,16258304829160288532,584889200836430496,17996685157219439004,14720879143167272989,1240774660343077537,1737818503507548812,18130538802251489675,5412953763175538618,1507096318910898458,14600980761573739278,11608815612241162729,1549765645227969611,5412387538493255329,4269026594817362507,13603751168248097297,14173296508171170259,172]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w248,w44,w0,w12,w35,w65],[w248,w44,w0,w35,w65],[w44,w0,w3,w12,w327,w26,w65],[w44,w0,w12,w196,w26,w65],[w236,w44,w0,w12,w26,w65],[w44,w0,w3,w328,w35,w65],[w63,w44,w0,w3,w12,w26,w65],[w44,w0,w51,w12,w26,w65],[w62,w44,w0,w12,w26,w65],[w23,w44,w0,w3,w12,w35,w65],[w23,w44,w0,w3,w35,w65],[w54,w44,w0,w3,w12,w35,w65],[w60,w44,w0,w3,w12,w26],[w44,w200,w0,w3,w12,w35,w65],[w200,w0,w3,w12,w35,w65],[w44,w171,w0,w3,w12,w35,w65],[w63,w44,w0,w3,w12,w35,w65],[w44,w0,w51,w12,w35,w65],[w62,w44,w0,w3,w12,w35,w65],[w62,w44,w0,w12,w35,w65],[w44,w0,w3,w35,w65,w135],[w203,w44,w0,w3,w35,w65],[w44,w0,w3,w12,w142,w35],[w60,w44,w0,w3,w12,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 460 [12262822030639756010,11593602150564666619,8655351045532941086,16846359882350507242,16918981240928773297,13413034341722530992,12816025329413780045,13970883209442599460,1765937862349038023,12870157172042971938,3178568905497725732,14395687780174971105,13586299646391364626,13108487295665650572,13960169817425111741,17924848861128150455,10099967662297366408,1354441929214884898,13412301654698639890,2606672297002605508,10037149778176527265,15616430396216041230,1150139707470880996,16080819905037340577,5413673248453688961,2365548831596122591,18143810855228654020,2160534719144139037,13530472109275603241,14134481723059674612,9005864568987570103,13744946419242996191,2962800947917013939,3331393222380125243,13155541434180020924,5409350629157576179,4789843843643642335,1665752676957549855,16091918447991124913,17426993157385354129,14394000158532254523,2094592177412491201,1133814161977807327,12803628882730220481,12320717890427044068,16932383538929590267,5415806953896681393,12759854747398906340,4903939762274219187,13813079887792291770,14397923229028055983,2818674825776058289,5475246074706530043,13020694093700791054,70875253104578804]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w60,w44,w0,w3,w12,w35],[w54,w44,w0,w3,w35,w65],[w44,w200,w0,w3,w35,w65],[w200,w0,w3,w35,w65],[w44,w171,w0,w3,w35,w65],[w63,w44,w0,w3,w35,w65],[w44,w0,w51,w3,w35,w65],[w44,w0,w51,w35,w65],[w62,w44,w0,w3,w35,w65],[w62,w44,w0,w35,w65],[w44,w0,w3,w142,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 448 [13603714340324277372,17926805992413265855,14394000915344132381,2160146585642321857,1133929768898650038,3038417515718643953,12896938384089586724,2169543951415124244,16220995522077702731,2461813096262526129,12847398788219920156,8956003734462931188,16479763238645121355,1793078520788073410,10127500577524026658,1999895426899856156,2158556567152184158,17420502956468620154,10127500589876240160,14563597879114142011,2057173185115921575,14132792730683481134,14173076257940682952,13975170766418353324,10095975569313440223,17422353138137730076,16112769082874173981,4260723262125460129,1243589371852496699,4259415941422283835,5452252837629951100,2158279476655999169,14104090737790368552,16072849549457212343,16085657589319978401,2052581406884999217,8970075466757839931,17562859594269359132,14681930359310580253,16138351403529390283,12817099479345864993,1418881457923932433,572266249062402842,13581749388489924081,2287753920548217311,16076656398709151937,1810382115852645297,18142383720715308924,8943055540092779771,5697930877982547068,2157726474059235804,2124605132396829850,18193694276062055612,16098679550999788572,15114613336907757089,13964756226856698305,14173330266882098364,13968135021912175084,2164051147]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w60,w44,w0,w3,w35,w65],[w60,w44,w0,w3,w35],[w44,w0,w307,w3,w12,w26,w65],[w300,w23,w44,w0,w3,w65],[w44,w0,w37,w3,w12,w26,w65],[w44,w37,w3,w12,w26,w65],[w44,w198,w3,w12,w26,w65],[w23,w127,w0,w3,w12,w65],[w23,w44,w0,w37,w3,w12,w65],[w23,w44,w37,w3,w12,w65],[w23,w44,w198,w0,w3,w12,w65],[w23,w44,w198,w3,w12,w65],[w44,w0,w3,w12,w308,w65],[w44,w0,w3,w12,w222,w65],[w44,w0,w3,w12,w58,w26,w65],[w44,w0,w3,w58,w26,w65],[w44,w0,w3,w329,w26,w65],[w175,w5,w3,w12,w26,w27,w65],[w210,w5,w0,w3,w12,w65],[w5,w0,w3,w12,w176,w65],[w5,w0,w3,w176,w65],[w5,w3,w12,w13,w26,w65,w177],[w5,w0,w3,w12,w35,w65,w177],[w211,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 400 [11605391181363851940,2160193505464105889,11658070945117916018,14757238990860700874,14538440157306866763,18061600404782480551,18022466494126656285,9375919245917314931,2051985547427176380,2057226439760813180,14684207362664473055,11237116323807214011,17631957171298681058,10313984359648086840,12838565343673389587,6582896727523725604,2468221961376625841,16076762888143483359,5414648966927166385,16089976885570822673,12817141509621414321,5457228667125915434,11659361060431995154,3341437491493358411,5410153707869043391,10035377365393816459,976235177475028219,10025595011941577291,15151429984395862226,13020694372925836832,15615302118642125640,16222279982557924132,10037153634506552496,5443489327155844274,12840289212843574449,12804212984639349235,9635385411679203,9502791146367333346,2356201008985584096,2162257833761169470,16143998285865557515,12982205279537667717,18094887964978690992,1130930224808803483]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w330,w0,w3,w12,w26,w177],[w5,w3,w12,w13,w26,w177],[w5,w3,w12,w26,w27,w177],[w5,w0,w3,w12,w35,w177],[w23,w5,w0,w3,w12,w177],[w211,w5,w0,w3,w12,w26,w177],[w331,w5,w3,w12,w13,w26,w65],[w55,w5,w19,w3,w12,w26,w65],[w178,w5,w0,w3,w12,w65],[w5,w332,w0,w3,w12,w65],[w333,w0,w3,w12,w35,w65],[w172,w5,w3,w12,w26,w85],[w172,w5,w3,w26,w85],[w5,w0,w3,w161,w35,w65],[w212,w0,w3,w161,w26,w65],[w5,w0,w3,w161,w213,w65],[w172,w214,w0,w3,w12,w26,w65],[w172,w5,w0,w3,w12,w26,w179],[w5,w0,w3,w12,w26,w179],[w172,w5,w0,w3,w12,w35,w65],[w172,w5,w0,w3,w35,w65],[w172,w214,w0,w3,w26,w65],[w172,w5,w0,w3,w26,w179],[w334,w0,w3,w12,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 414 [13308350063685880908,13093008333872358835,12951702582957499835,13093008312632586443,13742280945022592435,8480472384199111358,13508097913290865243,13486920908852475659,3593656629234174887,826141406319915188,12732718175402801931,805051365985074096,13520852243606333195,10068773886888044475,3187189668449011291,16190692715034058224,816028890818458544,4295373269697772302,12803737799359544220,4683867255240634369,14627828739616280973,7362026166987785984,8207365219922897771,2189292242214250443,7741365870473425383,10178382548260779494,8074021779486214977,9199528829724452608,5600997683508198068,17586011195188190705,12684330123806194717,13309206383971823628,13670871609361742525,7383020330670751159,14944750524739324891,16075630696693458545,1264689893264374321,1041952053754071819,14631769334942334993,13669215493824433008,7843912589287866858,7740313841249150572,799622090721400007,8070644050170874624,11593472]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w215,w0,w3,w12,w181,w26,w65],[w5,w3,w12,w181,w26,w85],[w5,w0,w3,w12,w181,w35,w65],[w5,w0,w3,w181,w35,w65],[w5,w0,w3,w335,w35,w65],[w5,w0,w3,w12,w35,w182],[w312,w5,w3,w12,w35,w85],[w5,w0,w3,w336,w35,w65],[w5,w0,w3,w12,w26,w337],[w5,w338,w3,w13,w26,w65],[w5,w338,w3,w12,w26,w27,w65],[w5,w0,w3,w12,w26,w339],[w5,w0,w338,w3,w35,w65],[w5,w0,w3,w12,w35,w65,w340],[w21,w20,w5,w3,w35,w65],[w55,w20,w5,w3,w12,w26,w65],[w20,w5,w3,w12,w229,w26,w65],[w20,w5,w0,w12,w35,w65,w170],[w341,w5,w3,w12,w26,w27,w65],[w341,w5,w0,w3,w35,w65],[w5,w0,w83,w3,w302,w65],[w14,w5,w0,w3,w302,w65],[w5,w0,w3,w35,w65,w145],[w217,w0,w3,w12,w26,w145]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 350 [2190092706041159484,8845596857169029931,2158400913148077255,10199560176491565468,8845596819031326897,1202715454645252103,512859608831627265,1153116010798121136,49825597759807246,16645427371016986123,12402343559916581040,8988254402158309607,10176802679604300574,795953832085146571,13527605276845263819,10021622721948335292,6655400830101646187,16999697008541068139,13310033263134993260,13741621611029906638,5607513762975607739,12732217879580161245,18023066284915477312,12735248166651214656,4679768552618636211,12948991450308885451,9516047763426689200,12988575619793001659,2034462697272882144,12732718550138698717,12683759560234916928,17031562330087212483,841236394778412091,13496087093263981835,13477879210761390989,13523373703394233099,5480523452672359179,6577713697124027212,4954171683036836955,13461483293396557755,203]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w5,w3,w12,w13,w26,w145],[w5,w3,w12,w26,w27,w145],[w5,w0,w3,w12,w35,w145],[w5,w0,w3,w35,w145],[w23,w5,w0,w3,w12,w145],[w183,w5,w3,w12,w13,w26,w65],[w183,w5,w3,w12,w26,w65],[w5,w303,w3,w13,w35,w65],[w5,w303,w83,w3,w26,w27,w65],[w14,w5,w303,w3,w26,w27,w65],[w23,w5,w303,w3,w12,w27,w65],[w55,w5,w303,w3,w12,w26,w65],[w5,w303,w3,w120,w26,w65],[w242,w5,w0,w3,w12,w65],[w5,w303,w37,w3,w12,w26,w65],[w23,w5,w0,w342,w3,w12,w65],[w5,w0,w342,w3,w12,w65],[w23,w5,w303,w37,w3,w12,w65],[w219,w0,w3,w12,w13,w26,w65],[w218,w343,w0,w3,w12,w26,w65],[w23,w343,w0,w3,w12,w13,w65],[w219,w0,w3,w12,w26,w65],[w343,w0,w3,w12,w35,w65],[w23,w343,w0,w3,w12,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 293 [6648918398636242011,854590948945636188,1034602761010852020,16071955891720227771,15927907776654917313,15037718919521616100,4470909076301876045,5457149646474030152,15284334493947378619,13524817465862340429,13527606982093168459,12731881530767099104,4661422339679894459,16107199640378428884,12996152243140276801,15038904451403082565,12732715050593475917,2165066067283599548,14630889429846981627,6655207458089581323,1039221404116740971,15038660497532390251,4679154116512648781,6042913518448784843,14647055961094476869,12735264676371518923,17493512432201259915,16099396062226938909,11181361225893593025,17685881117497638043,4878589423279363853,12948991094749806804,5389624901177617596,12307153754603703210]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w57,w3,w12,w13,w26,w65],[w5,w3,w12,w13,w26,w85,w170],[w5,w12,w13,w26,w85,w170],[w248,w5,w3,w12,w13,w26,w85],[w23,w5,w3,w12,w13,w65,w85],[w5,w3,w12,w13,w26,w85,w135],[w203,w5,w3,w12,w13,w26,w85],[w5,w83,w3,w12,w13,w26,w85],[w5,w3,w12,w13,w15,w26,w85],[w14,w5,w3,w12,w13,w26,w85],[w164,w5,w3,w12,w13,w26,w85],[w23,w5,w3,w12,w13,w85],[w165,w5,w3,w12,w13,w35,w65],[w165,w23,w5,w3,w12,w13,w65],[w223,w5,w0,w3,w12,w13,w65],[w5,w0,w83,w3,w13,w35,w65],[w224,w0,w3,w12,w13,w26,w65],[w121,w0,w3,w12,w13,w26,w65],[w5,w0,w3,w12,w13,w26,w95],[w14,w5,w0,w3,w13,w35,w65],[w225,w0,w3,w12,w13,w26,w65],[w5,w0,w90,w3,w12,w26,w65],[w5,w0,w3,w226,w12,w13,w65],[w5,w0,w3,w12,w13,w26,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 181 [15842356473476957108,5023121958297922363,7740504046815669006,2158829185748945772,15802897358106868509,4395161112324523716,17004298127780290283,13238250593092332558,16088745689125664702,12037546550458091120,4403953856890502011,5556875372954344269,6709789170105056604,16099009008807914342,17706132692549789649,2159118481936325917,12853519408579391421,2742128463544450236,9289997869269170095,16087644067713560760,12974867276254868689,14959651042733966777,17738671280738868725,16069037799774350621,16112660363572092625,2158846598056233169,484342271490081437]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w344,w5,w0,w3,w12,w13,w65],[w243,w5,w0,w228,w12,w26,w65],[w5,w0,w228,w12,w26,w65,w170],[w345,w0,w3,w12,w13,w26,w65],[w5,w0,w3,w12,w13,w26,w346],[w347,w5,w0,w3,w12,w26,w65],[w348,w0,w3,w12,w13,w26,w65],[w5,w0,w3,w131,w13,w26,w65],[w5,w0,w326,w3,w13,w26,w65],[w5,w0,w349,w3,w12,w26,w65],[w220,w0,w3,w12,w13,w26,w65],[w5,w0,w3,w12,w350,w26,w65],[w5,w0,w12,w13,w35,w65,w170],[w23,w5,w0,w12,w13,w65,w170],[w248,w5,w0,w12,w13,w35,w65],[w248,w23,w5,w0,w12,w13,w65],[w5,w0,w12,w13,w196,w26,w65],[w236,w5,w0,w12,w13,w26,w65],[w5,w0,w3,w13,w35,w65,w135],[w203,w5,w0,w3,w13,w35,w65],[w351,w5,w0,w3,w12,w35,w65],[w227,w0,w3,w12,w13,w26,w65],[w23,w227,w0,w3,w12,w13,w65],[w23,w5,w37,w3,w12,w13,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 113 [2016801153696842251,13456404700522936505,13169487849305366777,4598702356499897132,5997022084019355115,13238810224663440283,13513553364824202321,13387996992340287393,4795130843655633828,16275908683491078367,13526767759692074480,13455501941677998320,15122878703720934331,94542076]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w23,w5,w198,w3,w12,w13,w65],[w23,w5,w0,w3,w12,w229,w65],[w23,w5,w0,w3,w13,w65,w135],[w203,w23,w5,w0,w3,w13,w65],[w221,w0,w3,w12,w13,w26,w65],[w5,w0,w3,w12,w13,w222,w65],[w5,w0,w3,w12,w352,w26,w65],[w353,w0,w3,w12,w35,w65],[w353,w0,w3,w35,w65],[w23,w353,w0,w3,w12,w65],[w5,w0,w146,w3,w35,w65],[w5,w0,w3,w12,w35,w65,w84],[w5,w0,w3,w35,w65,w84],[w5,w0,w83,w3,w12,w26,w84],[w5,w0,w83,w3,w26,w84],[w14,w5,w0,w3,w12,w26,w84],[w14,w5,w0,w3,w26,w84],[w5,w0,w3,w12,w35,w84],[w5,w0,w3,w35,w84],[w23,w5,w0,w3,w12,w84],[w93,w5,w0,w3,w12,w26,w84],[w21,w57,w3,w12,w26,w65],[w21,w5,w3,w12,w35,w65,w85],[w21,w5,w3,w35,w65,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 347 [1988606287417576203,16959312989595678018,4403949454262924495,12732253520141761403,12948986973202199472,18179413990525569859,832395946980228619,12948658945104404658,863753229971465440,12836449769413846078,4254559878540862387,16190545243849702212,4269677088601780231,13529090064320826123,13459782344861552571,13477949575221977264,13523195926097365947,845475014129790139,11168662692116020104,12415894184690236171,7812703344461217551,12397859391774444175,7113402485884800172,16275913366845780214,12546464579466427080,6967267405623749740,14559605654760506566,5623786600547868577,13459255837181484536,16121685728634319024,12442350777875008481,840972164013954554,13527595356941695854,16983268515168914348,4412863369992777904,13538347539130789000,16554307221861545397,17000039340092746816,16952901525518478366,11284975862928031668,2074802680966630415,16275951074664975260,13597409677568684220,992]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w21,w23,w5,w3,w12,w65,w85],[w5,w3,w12,w354,w26,w85],[w21,w57,w3,w12,w26,w85],[w21,w5,w83,w3,w12,w26,w85],[w21,w5,w83,w3,w26,w85],[w21,w14,w5,w3,w12,w26,w85],[w21,w14,w5,w3,w26,w85],[w21,w5,w232,w3,w12,w26,w85],[w21,w5,w3,w328,w12,w26,w85],[w21,w5,w3,w12,w35,w85],[w21,w23,w5,w3,w12,w26,w85],[w21,w23,w5,w3,w12,w85],[w21,w5,w3,w114,w12,w26,w85],[w21,w93,w5,w3,w12,w26,w85],[w21,w223,w5,w0,w3,w12,w65],[w21,w14,w5,w0,w83,w26,w65],[w21,w5,w0,w83,w3,w35,w65],[w21,w23,w5,w0,w83,w3,w65],[w5,w0,w83,w90,w3,w26,w65],[w21,w64,w0,w83,w3,w26,w65],[w21,w5,w0,w83,w3,w110,w65],[w21,w223,w5,w0,w83,w3,w65],[w21,w5,w0,w83,w232,w26,w65],[w21,w5,w231,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 238 [18112330203412040586,7416562630918925147,18116849950889048955,6618984523942800171,1021732370301807451,17031307494095184351,13826577585647938540,13389728821210455542,2157431212626473685,1034771412315757599,16136677590259003871,6659978113008911857,16104623712899625439,17777311737035737329,17784666678807731997,6982205260390182685,18379118739871614406,14251588158541749356,17428697320228048581,17711734783525985790,826141199542452269,12317848828249836491,810916281607457547,3245700926363352331,14684962114872478555,15037716866067856379,18311059792069518067,6587494872011502047,13166199508379306797,13485126450041696991,7853937516231913656,13885177216031121172,6642859976129724666,3471699180946136563,3311819043630342623,815202049001119568,12429686416328815071,30256489565843935]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w21,w14,w5,w0,w3,w35,w65],[w21,w14,w23,w5,w0,w3,w65],[w21,w14,w121,w0,w3,w26,w65],[w21,w14,w5,w231,w3,w26,w65],[w21,w14,w5,w0,w3,w276,w26],[w5,w0,w3,w233,w12,w26,w65],[w21,w5,w0,w3,w234,w26,w65],[w21,w235,w5,w0,w3,w26,w65],[w21,w236,w5,w0,w12,w26,w65],[w21,w5,w37,w3,w12,w26,w65],[w23,w55,w5,w0,w3,w12,w65],[w21,w23,w227,w0,w3,w12,w65],[w21,w23,w5,w37,w3,w12,w65],[w5,w0,w3,w12,w26,w355],[w5,w356,w3,w12,w26,w27,w65],[w36,w5,w356,w3,w12,w26,w65],[w5,w356,w0,w12,w26,w65,w170],[w5,w0,w3,w12,w306,w65,w170],[w5,w0,w12,w306,w65,w170],[w248,w5,w0,w12,w306,w65],[w5,w0,w3,w306,w65,w135],[w203,w5,w0,w3,w306,w65],[w243,w241,w5,w3,w12,w27,w65],[w23,w241,w5,w3,w12,w27,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 150 [1114889256659300363,12618517436739662274,16275937713807548331,8083387398398856906,17428855047077097951,5760630639862788286,4435116133365812146,206915494199239707,10037482244043615409,13741820297247539020,13025191560444886707,14680428237666962363,7802714769898278075,14325877981855021883,12949759634276007942,14965609750199252675,13902539616256902854,5099979718257295590,16104922818183349469,84629762]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w55,w241,w5,w3,w12,w26,w65],[w241,w5,w3,w12,w229,w26,w65],[w36,w23,w241,w5,w3,w12,w65],[w240,w5,w0,w3,w12,w26,w65],[w241,w5,w0,w3,w131,w26,w65],[w5,w0,w357,w3,w12,w26,w65],[w23,w242,w5,w0,w3,w12,w65],[w23,w241,w5,w37,w3,w12,w65],[w23,w241,w5,w198,w3,w12,w65],[w358,w5,w0,w3,w12,w26,w65],[w57,w3,w12,w26,w27,w65],[w55,w5,w3,w12,w26,w65,w85],[w5,w3,w114,w12,w26,w27,w65],[w54,w5,w3,w12,w27,w85],[w165,w55,w5,w3,w12,w26,w65],[w359,w5,w0,w3,w12,w26,w65],[w243,w5,w0,w83,w12,w27,w65],[w55,w5,w0,w83,w3,w26,w65],[w121,w0,w3,w12,w26,w27,w65],[w5,w0,w3,w12,w360,w26,w65],[w5,w0,w3,w12,w26,w27,w95],[w14,w55,w5,w0,w3,w26,w65],[w5,w0,w3,w12,w131,w27,w65],[w5,w0,w3,w131,w27,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 150 [3678257119796322059,16093569300275428123,15946892997040191746,16121625872711746271,14613813217595538178,13672282766467850154,17777041113450525883,2182938892061888557,15000919397441077983,6609859483423899871,1237918632833436459,5450682982499839112,17782311868562389806,9779491480763625517,17858196756171000715,3310624094732165421,13470967144013307697,9014835560447139676,1359840806234755807,16743351390527930373,8155446976723365360,560840]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w55,w243,w5,w0,w3,w12,w65],[w55,w5,w0,w12,w26,w65,w170],[w248,w55,w5,w0,w12,w26,w65],[w55,w361,w0,w3,w12,w26,w65],[w55,w5,w37,w3,w12,w26,w65],[w54,w55,w5,w0,w3,w12,w65],[w221,w0,w3,w12,w26,w27,w65],[w5,w0,w3,w12,w26,w362,w65],[w5,w0,w3,w12,w58,w27,w65],[w363,w0,w3,w12,w229,w26,w65],[w5,w3,w12,w229,w26,w65,w85],[w364,w5,w0,w3,w12,w26,w65],[w5,w0,w83,w3,w12,w26,w162],[w14,w5,w0,w3,w12,w26,w162],[w23,w5,w0,w3,w12,w162],[w5,w0,w3,w365,w12,w26,w162],[w364,w5,w0,w3,w12,w26,w162],[w36,w57,w3,w12,w26,w65],[w36,w5,w3,w114,w12,w26,w65],[w5,w0,w366,w3,w12,w26,w65],[w367,w5,w0,w3,w12,w26,w65],[w36,w5,w37,w3,w12,w65],[w368,w5,w0,w3,w12,w26],[w60,w41,w5,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 196 [11003159064676791253,10056813399330458624,11800926097276121097,13263909918942079940,14533871727068503896,1360064329905684307,14245943042637818625,11207133725069598539,9347420797376054076,3310359841875735823,9849704397857652129,12747619851397962523,15834988305227415986,13093289808771604315,5457185368767644373,1030122873991941051,6654547616169964248,10304329934397837139,2308247722203593913,5440568830780244879,13262677310260241591,9563529842071702400,5442612293838942648,2007283470]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w56,w0,w3,w12,w26,w65,w85],[w93,w57,w0,w3,w12,w26,w65],[w115,w0,w3,w12,w26,w65],[w56,w0,w3,w12,w26,w65],[w57,w0,w3,w12,w26,w170],[w57,w0,w12,w26,w170],[w57,w0,w3,w12,w35,w65],[w23,w57,w0,w3,w12,w65],[w57,w0,w3,w12,w26,w135],[w54,w57,w0,w3,w12,w26],[w249,w5,w0,w3,w12,w26,w65],[w5,w0,w83,w12,w26,w85,w170],[w248,w5,w0,w83,w12,w26,w85],[w5,w0,w83,w3,w35,w65,w85],[w93,w5,w0,w83,w3,w26,w65],[w5,w0,w3,w12,w67,w26,w65],[w14,w5,w0,w12,w26,w85,w170],[w248,w14,w5,w0,w12,w26,w85],[w14,w5,w0,w3,w35,w65,w85],[w14,w93,w5,w0,w3,w26,w65],[w220,w0,w3,w12,w26,w85],[w5,w0,w187,w12,w26,w170],[w5,w0,w3,w12,w35,w85,w170],[w5,w0,w3,w250,w12,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 410 [1359876980882069820,7773544965218212766,11212797431127936107,17022215551090117700,15793047316070182060,14610730238772174606,11212604137064480180,15072980617144751076,10016619067416228911,2513003406850843899,18282571309856438449,15819979850712346925,13527664548317682667,15801964703261682651,5421168173675830203,5404933024107325915,926574993147149243,13020168978783005452,13020132737326297579,15784196727963266555,4878538434765589723,4948553586898258132,12949008689282282699,18139129505056537788,5461682499248999243,5457030880167244846,13496086642284604588,14162497343768447819,13541002181729628352,10442639017360714683,13165909248950187193,11045977684168258740,13672278807104146508,5425676664082185916,16081013532145736667,13169308958657999906,7074575309048313294,15568379650705554427,3312154393237647560,3311478039748287106,14649209229657956178,16109989367544029919,10028244564607629858,13369915350140711113,841085574305411278,3979804532300037051,6619037040935886668,3312853487475189339,7547391637013247954,7739293795005917110,12449984998915460140,18209196588754125754,18312444482479153709,13741246317555610157,60714614967]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w194,w5,w0,w3,w12,w26,w85],[w5,w0,w12,w35,w85,w170],[w5,w0,w114,w12,w26,w170],[w248,w5,w0,w3,w12,w35,w85],[w248,w93,w5,w0,w3,w12,w26],[w248,w5,w0,w12,w35,w85],[w248,w93,w5,w0,w12,w26],[w5,w0,w3,w12,w35,w85,w135],[w5,w0,w3,w35,w85,w135],[w203,w5,w0,w3,w12,w35,w85],[w203,w5,w0,w3,w35,w85],[w5,w0,w3,w114,w35,w65],[w93,w5,w0,w3,w12,w35,w65],[w93,w5,w0,w3,w35,w65],[w23,w93,w5,w0,w3,w12,w65],[w221,w0,w3,w12,w26,w85],[w5,w0,w3,w12,w222,w85],[w203,w93,w5,w0,w3,w12,w26],[w54,w5,w0,w3,w114,w12,w26],[w93,w251,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w58,w26,w85],[w5,w0,w3,w329,w12,w26,w85],[w57,w115,w0,w3,w12,w26,w85],[w115,w0,w3,w12,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 381 [3314283973138889099,13527595854605335538,14497012137935633338,18124943114477802233,13516131426268012475,13813077442126657839,13240221988564287688,12736403753423257534,229115956788513727,13887899995904719803,1382024574113118892,3312435870997279542,15568376252186419138,16770203988106333296,9286346716430973873,16721294429528681405,13727216855520410491,14703895593181167288,14674713248991747146,5457160761722538939,9833402176162631355,13459793022477581067,13527608618457173499,14613067538460556208,9848452141587082169,13527349472753557179,13799275192252233867,4662595112672285771,4308760923879552011,5457166186325401531,17344009488326921147,3313540069607649216,12948043250446947411,1133512632190235987,1138226694844296380,3313448723988332796,5529218731068865299,17987012764448299340,13527604036332368685,16102352511239408500,7740577805558002641,1945887055979885279,10058988997835459388,16073679082846626527,10046135914380945202,13392451277513501547,17638557731364462493,10439303916593058605,6272948808983959955,14612829350582279148,16123781620363539652,5525023037210674320]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w57,w0,w3,w12,w254,w26,w85],[w57,w56,w0,w3,w12,w26,w85],[w56,w0,w3,w12,w26,w85],[w57,w0,w83,w3,w12,w26,w85],[w14,w57,w0,w3,w12,w26,w85],[w92,w57,w0,w3,w12,w26],[w23,w57,w0,w3,w12,w85],[w93,w57,w0,w3,w12,w26],[w64,w0,w83,w3,w12,w26,w85],[w5,w83,w3,w120,w12,w26,w85],[w258,w5,w83,w3,w12,w26,w85],[w14,w5,w0,w83,w12,w26,w85],[w5,w0,w83,w3,w12,w110,w85],[w223,w5,w0,w83,w3,w12,w85],[w223,w5,w0,w3,w12,w85],[w5,w0,w369,w3,w12,w26,w85],[w249,w5,w0,w3,w12,w26,w85],[w5,w0,w83,w12,w15,w26,w85],[w5,w0,w83,w232,w12,w26,w85],[w243,w5,w0,w83,w12,w26,w85],[w5,w0,w83,w3,w12,w35,w85],[w5,w0,w83,w3,w35,w85],[w23,w5,w0,w83,w3,w12,w85],[w5,w0,w83,w3,w114,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 272 [13310788797142848559,17522928740797762454,3312734936549422127,1454085989542365956,4824157399887594233,18157368135255187245,3311131846920500271,4824554627489083188,13344974435068903647,6065775559323862454,6587512211063660541,7920902854657892203,13392538772738491103,13672288840153029533,3665889978161675700,13164564535662561532,13023478748946415302,13021229522436672196,13495964263142701772,17359413914904804268,13672287915411103636,18244890725256050358,4818837505173544852,7714417607208912564,4818603986022956895,16081725546219118491,4818821012437923313,13858385067078069759,3310342357064794069,10335036530989653781,15488405835256492491,373229548416531846,9273167265416696543,2159330562497279160,3133251452897713997,4818705553486239755,18334399571242110933,16128888758413791005,18095212662918295030,10340212778537543949,4755311784953974267,18233701591334424799,18126740494566481675,13823608700025009937,7333746894633290660,64971]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w93,w5,w0,w83,w3,w26,w85],[w224,w0,w3,w12,w26,w85],[w5,w0,w3,w12,w15,w35,w85],[w14,w121,w0,w3,w12,w26,w85],[w121,w0,w3,w12,w26,w85],[w14,w5,w231,w3,w12,w26,w85],[w14,w5,w260,w3,w12,w26,w85],[w370,w5,w0,w3,w12,w26,w85],[w14,w5,w0,w3,w12,w26,w261],[w14,w5,w0,w3,w12,w67,w26],[w5,w0,w3,w12,w67,w26,w85],[w5,w0,w3,w12,w67,w26],[w14,w164,w5,w0,w12,w26,w85],[w14,w5,w0,w3,w12,w35,w85],[w14,w5,w0,w3,w35,w85],[w14,w23,w5,w0,w3,w12,w85],[w14,w5,w0,w3,w114,w26,w85],[w14,w93,w5,w0,w3,w26,w85],[w225,w0,w3,w12,w26,w85],[w5,w0,w3,w226,w12,w85],[w5,w0,w3,w91,w12,w26],[w164,w5,w0,w3,w12,w35,w85],[w5,w0,w3,w12,w234,w26,w85],[w235,w5,w0,w3,w12,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 216 [2206128010698907484,17754814611164945228,17893609585059005741,17965667654062536512,11064116105581674269,3314013476603530123,13174765772371524277,804872854357335910,1657134307965998840,7711901960779034092,2751128421217990607,3904047858276909791,3314176395188238191,17428786650588307286,7124533489868191673,3311362746274936536,17826056338255060149,12273117920046190353,3312064035136754399,16072904584763214805,3886922614554677602,16632329354494791967,17970171458450312097,7410047250030780177,13312000141480123499,16097655679245247693,17756494566080805474,14823149621707844893,7473636608636222900,17849504709422600671,5971769858010687021,11115148586536271031,6137828733877346187,2160145291963054091,255]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w348,w0,w3,w12,w26,w85],[w5,w0,w3,w12,w131,w26,w85],[w5,w0,w3,w131,w26,w85],[w5,w0,w326,w3,w12,w26,w85],[w5,w0,w326,w3,w26,w85],[w123,w0,w187,w3,w12,w26,w85],[w93,w5,w0,w187,w3,w12,w26],[w371,w0,w3,w12,w26,w85],[w5,w0,w3,w12,w116,w26,w85],[w5,w0,w372,w3,w12,w26,w85],[w92,w5,w0,w3,w114,w12,w26],[w5,w0,w12,w196,w26,w85],[w236,w5,w0,w12,w26,w85],[w227,w0,w3,w12,w26,w85],[w23,w227,w0,w3,w12,w85],[w23,w5,w0,w3,w114,w12,w85],[w23,w93,w5,w0,w3,w12,w85],[w186,w0,w3,w114,w12,w26,w85],[w266,w5,w0,w3,w12,w26,w85],[w237,w5,w0,w3,w114,w12,w85],[w237,w5,w0,w3,w12,w85],[w93,w5,w0,w3,w114,w12,w26],[w93,w251,w0,w3,w12,w26,w85],[w251,w0,w3,w12,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 267 [6696121177998089113,17710080876676181350,13574657467447928109,7519998434832397926,7124561367300124150,3128785375037471677,13144559873285643517,16111905973916916669,7411600199529660002,13375055086577170223,7375876901095454909,12877421098102921197,7749447489868920534,8277359928227355691,15837778000758589680,16599396373824910954,13496061816260201969,13301791310185946989,9784214053738755252,13207787206438086780,3313754183554517924,14645013621425014800,18211223045959629515,14039916515977406253,17489334118063777735,7860802203872845590,10138168870285593355,13496061815499000590,10734251105394346871,8977075740760304491,13373637498946423676,8982368686540572856,170]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w5,w0,w150,w3,w12,w26,w85],[w5,w0,w3,w12,w189,w35,w65],[w23,w5,w0,w3,w12,w189,w65],[w165,w5,w0,w83,w3,w35,w65],[w165,w14,w5,w0,w3,w35,w65],[w141,w5,w0,w83,w3,w35],[w14,w268,w5,w0,w3,w12,w26],[w268,w5,w0,w3,w12,w26],[w14,w141,w121,w0,w3,w12,w26],[w141,w121,w0,w3,w12,w26],[w14,w141,w5,w0,w3,w12,w35],[w14,w141,w5,w0,w3,w35],[w64,w0,w3,w120,w12,w26,w65],[w64,w0,w3,w12,w26,w110,w65],[w64,w0,w3,w12,w110,w65],[w223,w64,w0,w3,w12,w65],[w243,w64,w0,w83,w12,w26,w65],[w64,w0,w83,w3,w26,w35,w65],[w64,w0,w83,w3,w35,w65],[w223,w5,w0,w3,w120,w12,w65],[w5,w0,w83,w3,w120,w35,w65],[w23,w5,w0,w3,w120,w12,w65],[w5,w0,w83,w3,w12,w26,w271],[w258,w223,w5,w0,w3,w12,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 239 [4763682311344945337,13524515279932703419,13822365282057458171,2267301827048358127,13257768819636617150,7740376239642096855,8049302209612857014,3312920126653914998,18229332274523659127,13287639802305868511,3314568578800153791,8277612228932331351,9798437558882795464,16102616049977991032,16088474835953834544,17492769951855590466,5241540477264373549,17654918964311990060,13435046018811034508,18108887346992595663,4675150989024260831,16081263322113249677,18068005060770397298,4257222097313441581,2125482700028698539,4818642761038033934,17563973280711004094,4909348963351201837,18249739571170398943,13478019533007766027,5971504325535630047,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w258,w5,w0,w83,w3,w35,w65],[w5,w0,w83,w12,w26,w95],[w14,w5,w0,w12,w110,w65],[w14,w5,w0,w83,w26,w35,w65],[w14,w5,w0,w83,w35,w65],[w243,w5,w0,w83,w12,w110,w65],[w269,w5,w0,w83,w3,w12,w26],[w269,w5,w0,w83,w3,w12,w110],[w5,w0,w12,w15,w110,w65],[w5,w0,w12,w110,w65,w170],[w248,w5,w0,w12,w110,w65],[w5,w0,w3,w110,w65,w135],[w203,w5,w0,w3,w110,w65],[w5,w0,w3,w35,w65,w272],[w373,w5,w0,w3,w35,w65],[w259,w5,w0,w12,w26,w65],[w5,w0,w83,w234,w26,w65],[w5,w0,w83,w232,w35,w65],[w5,w0,w83,w12,w190,w26,w65],[w5,w0,w12,w190,w26,w65],[w5,w0,w83,w12,w131,w26,w65],[w5,w0,w83,w131,w26,w65],[w243,w5,w0,w83,w12,w35,w65],[w5,w0,w83,w35,w65,w170]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 350 [17343941729811881748,14898682994363213101,14088068432825337454,3311415524525368002,15051273242138114904,16441564959424361159,16082492790548549073,13632130049638200450,15124490505551740851,9055894082378501965,13313988993132102367,15812947035322169304,4680437382122654839,8574919072875966687,17294138893361909983,17946703438204110738,1436656167436710032,12720373226950180652,14969436808541304703,12732933583894788810,12415816642142438512,13466316439657345975,827458210322168699,13186745585958576059,8912878453107964747,13508331009822521156,17586182049711241908,3310921071066498349,12770820852220430165,17800285051984510931,3310998798743874384,14424460842770607032,16097562510120898685,9021483744838315394,16658246292859718959,3310182207561326507,6976903309146928741,9008915789793275382,2283799660282514735,18157229499688546305,31588066897616752]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w203,w5,w0,w83,w26,w170],[w248,w5,w0,w83,w35,w65],[w60,w5,w0,w83,w3,w12,w26],[w62,w5,w0,w83,w12,w35,w65],[w60,w5,w0,w83,w3,w12,w35],[w60,w5,w0,w83,w3,w26],[w281,w0,w83,w3,w35,w65],[w5,w171,w0,w83,w3,w35,w65],[w63,w5,w0,w83,w3,w35,w65],[w5,w0,w83,w51,w35,w65],[w62,w5,w0,w83,w35,w65],[w5,w0,w83,w3,w142,w35],[w60,w5,w0,w83,w3,w35,w65],[w60,w5,w0,w83,w3,w35],[w5,w0,w3,w97,w12,w65],[w5,w0,w83,w3,w308,w65],[w224,w0,w3,w12,w35,w65],[w60,w5,w0,w3,w12,w15,w35],[w121,w0,w231,w3,w12,w26,w65],[w121,w0,w3,w12,w26,w374,w65],[w121,w0,w3,w12,w26,w95],[w121,w0,w3,w12,w276,w26],[w14,w121,w0,w12,w26,w159,w65],[w14,w121,w0,w12,w26,w65,w170]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 347 [7420765932220087163,13814624111508024428,18150063932092121203,10583309569272259295,8654658572226442420,5904732546116405711,3310760955687746545,5509251236641234777,9183648459540624583,16668094474444636087,795748705353913410,5833204546288286717,9209873474150928123,3310352571699343371,4268147947771514729,3319117537806104095,4290010628925063903,8336394850850108687,5832603454595337744,575731973479140107,18162730653031800432,863532206527609852,8435046937424035083,17851067844872589559,13546261931322452269,13814645153217457655,8354602680902561279,18428647279540605663,15767028581152787280,77903763789117303,13219522807467349008,8635984300773228547,16693718418931020260,1099513899076551873,31529251966889460,17927530355996094695,15819926689692510509,13670873214941631199,10055179726164908216,11086696431064316475,3314596218166944479,11736279073888730154,14388116]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w14,w121,w0,w3,w26,w35,w65],[w14,w121,w0,w3,w35,w65],[w14,w121,w0,w3,w26,w65,w135],[w121,w0,w3,w12,w26,w35,w65],[w121,w0,w3,w12,w35,w65],[w121,w0,w3,w26,w35,w65],[w121,w0,w3,w35,w65],[w300,w121,w0,w3,w26,w65],[w23,w121,w0,w3,w12,w65],[w5,w0,w231,w3,w12,w26,w95],[w14,w5,w0,w231,w3,w35,w65],[w23,w5,w0,w231,w3,w12,w65],[w5,w260,w0,w3,w12,w276,w26],[w14,w5,w0,w3,w12,w26,w277],[w14,w5,w260,w0,w3,w35,w65],[w5,w0,w3,w12,w26,w374,w95],[w14,w5,w0,w12,w26,w95,w170],[w14,w5,w0,w3,w35,w65,w95],[w14,w278,w5,w0,w3,w12,w26],[w14,w5,w0,w12,w26,w159,w95],[w14,w5,w0,w3,w26,w35,w95],[w14,w5,w0,w3,w35,w95],[w5,w0,w3,w12,w35,w65,w95],[w5,w0,w3,w35,w65,w95]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 294 [11736376963998937585,4760089272557744405,18031283066075590932,4263270573783255597,13218873756819370299,11109809234210598387,15786271949030828729,4909153271808277387,18137453600853316063,1273016959024315156,4675222594914337956,2290663220164239898,18085507917567434526,15281032341231891553,4272309167141622296,3310726207893355281,3314590798996765898,3310492199566654343,12320210307113942250,18203858456073515743,14564581967611642593,3310623874012112574,14661141833088699385,16080997436313537456,16094764417181856690,12889085577460249778,14280022911884144115,13813401729451800754,16963752674360538747,12889138503648918125,3313025787111858087,16072849108052982282,17429976711878899074,8769316870775716705,845480161468658399,8915492251805715383,8913432606964167867,50323831614]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w164,w5,w0,w12,w26,w95],[w5,w0,w12,w26,w159,w95],[w309,w5,w0,w12,w26,w95],[w5,w0,w3,w12,w26,w35,w95],[w5,w0,w3,w12,w35,w95],[w23,w5,w0,w3,w12,w95],[w194,w5,w0,w3,w12,w26,w95],[w375,w5,w0,w3,w35,w65],[w14,w5,w0,w3,w12,w239,w26],[w14,w5,w0,w3,w276,w35],[w14,w5,w0,w12,w26,w167],[w14,w5,w0,w12,w190,w26,w65],[w169,w14,w5,w0,w12,w26],[w14,w5,w0,w12,w35,w65,w170],[w60,w14,w5,w0,w3,w12,w26],[w5,w0,w3,w12,w131,w35,w65],[w14,w62,w5,w0,w12,w35,w65],[w14,w5,w0,w3,w35,w65,w135],[w14,w5,w0,w3,w12,w142,w35],[w60,w14,w5,w0,w3,w12,w35],[w60,w14,w5,w0,w3,w26],[w14,w5,w0,w3,w131,w35,w65],[w5,w0,w3,w131,w35,w65],[w14,w281,w0,w3,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 356 [7353265547592778470,17034479583429917659,7761786212315631095,3174042022882053134,9430409920181780268,4299363651042217460,16085558197892131342,3314565473969094353,13527884052567898968,9129605194317762171,13599668264348826446,16072270019940824959,12731935325651955122,13430287669967672699,7751155515487894395,15493190957829108447,4268282329954239414,13814940546574299871,17830797029465519999,892750679065819949,17342018759099198310,16072898138079652653,14543558898927538,10066003101012574123,9346298220210184671,2845514776751234973,16106344633049819023,12889022488984735410,13496061859091911804,14042025708788322424,3312392196379053952,3311484625458749419,14296479847813340956,8635543407351226228,16072923515937352861,1768557789051823778,2471538509429277755,13245804674938888704,3389078824832979120,17907807509259554317,4256548744027724845,12266535604731295956,1044056029787131451]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w14,w5,w171,w0,w3,w35,w65],[w14,w63,w5,w0,w3,w35,w65],[w14,w5,w0,w51,w35,w65],[w14,w62,w5,w0,w35,w65],[w14,w5,w0,w3,w142,w35],[w60,w14,w5,w0,w3,w35,w65],[w60,w14,w5,w0,w3,w35],[w14,w5,w0,w3,w308,w65],[w225,w0,w3,w12,w35,w65],[w5,w166,w3,w12,w35,w65],[w5,w191,w3,w12,w35,w65],[w5,w0,w3,w12,w35,w167],[w5,w0,w3,w97,w12,w35,w65],[w60,w164,w5,w0,w3,w12,w35],[w376,w5,w0,w3,w12,w26,w65],[w325,w377,w0,w3,w12,w26,w65],[w348,w0,w3,w12,w35,w65],[w5,w192,w3,w12,w35,w65],[w5,w193,w3,w12,w35,w65],[w133,w0,w3,w12,w131,w26,w65],[w104,w5,w0,w3,w12,w131,w26],[w104,w5,w0,w3,w12,w26],[w133,w0,w3,w131,w26,w65],[w5,w0,w3,w131,w378,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 434 [11736099941759275535,4281847883918749180,49737180463161147,17563140783605824320,15479916589506870061,3310282262990802950,3108396315046266,1014351016473768671,11736183231440448893,12732538150710017992,18124752612180852656,9011270573745993723,8680613220937203063,3312246716118523835,836594182736706202,5511645598609755915,18069250640860385503,17858984262632308210,4268089173623008301,8623395786505800820,17600504128532910412,504468031504834368,1013311134903504496,35110379487436276,5008337473568971,12684139908487397601,1153221331559411712,266846847480099854,8205350490804256880,14712688580232328215,3313737690446048759,15865606507267329212,13236296168938959327,4675299512348298422,16607637030584973,9654262101345624,14640201694338478306,14636282452017610766,2159686088711611592,6341080372178105063,13799837657578802821,15815388290265918970,7963172321663434170,14318841740734612191,13670234380533763680,10583432933450772152,3078976615489212001,9430497634930258594,2489684389377288895,17023555874912582363,12281213]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w244,w5,w0,w3,w131,w26,w65],[w104,w5,w0,w3,w131,w26],[w5,w0,w326,w3,w35,w65],[w379,w0,w326,w3,w26,w65],[w5,w0,w326,w3,w380,w26,w65],[w243,w63,w5,w0,w3,w12,w65],[w243,w5,w0,w51,w12,w65],[w220,w0,w3,w12,w35,w65],[w248,w5,w0,w12,w35,w170],[w248,w194,w5,w0,w12,w26],[w281,w0,w3,w12,w35,w65,w170],[w5,w0,w51,w12,w35,w65,w170],[w5,w0,w3,w250,w35,w65],[w194,w5,w0,w3,w12,w35,w65],[w194,w5,w0,w3,w35,w65],[w60,w5,w0,w3,w12,w35,w170],[w5,w0,w3,w12,w53,w35,w65],[w5,w0,w381,w12,w26,w170],[w203,w194,w5,w0,w3,w26],[w194,w282,w0,w3,w12,w26,w65],[w220,w0,w12,w35,w65,w170],[w5,w0,w12,w26,w53,w65],[w281,w0,w12,w35,w65,w170],[w63,w5,w0,w12,w35,w65,w170]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 385 [13749144496774014333,14617390110028314219,7030927198797594862,39761512390385438,13296121474416577346,2642393770258628611,15289081584344518074,2165023315955069119,1351362243449592603,1157428298801417004,15145029468273318100,3310399715182620679,1191126766567494124,4259853021546129934,8866597451666828784,233833939841639948,18018343276934380208,16089949676542954797,9240133164410212818,1013311096517245883,568067014782097620,3310399715182621710,13812964327230022717,797573729597995891,16706997774309851147,3310446798477197584,3312241258598889458,16108437760804371293,16086063983608331970,10878395281987990994,7662693903466975,15194893702413547279,13240218718768917942,13190023813913076935,16635131521564327352,13029722462372969584,34815065468283416,506886816443403191,508761320637702561,16896300120563317687,1058259187159146000,1052922575263431419]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w203,w5,w0,w12,w35,w170],[w5,w0,w250,w35,w65,w170],[w194,w5,w0,w12,w35,w65,w170],[w194,w5,w0,w35,w65,w170],[w60,w5,w0,w12,w35,w170],[w5,w0,w12,w53,w35,w65,w170],[w5,w0,w12,w53,w35,w65],[w140,w5,w0,w12,w35,w65],[w5,w0,w12,w382,w65,w170],[w248,w60,w5,w0,w3,w12,w35],[w248,w54,w5,w0,w12,w35],[w139,w5,w0,w12,w35,w65],[w5,w0,w12,w195,w35,w65],[w248,w281,w0,w12,w35,w65],[w248,w63,w5,w0,w12,w35,w65],[w248,w5,w0,w12,w35,w135],[w248,w60,w5,w0,w12,w35],[w248,w5,w0,w12,w58,w26],[w5,w0,w12,w196,w35,w65],[w197,w5,w0,w3,w12,w65],[w280,w0,w3,w12,w26,w65],[w23,w281,w0,w3,w12,w65],[w23,w63,w5,w0,w3,w12,w65],[w287,w0,w51,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 458 [18139297732751903674,10356532825269858794,11592753199584099256,13526280537064413722,12799354030090073871,1270476613778645387,13474789468543630080,14680053682731465591,16918931688875867065,13513222878903643329,13527631503117848507,17296306227846707738,17346664598960319789,5196585173824568365,17357682192330097119,14539606544283668368,17357063376816018169,16121603467362099056,18138546271940227810,11592670546275388717,13186675746824854042,557039054636563323,506953731031481200,18063023342238808859,704380596624247085,14324290843093696605,2242409691180658694,13190827509943155622,15528938628422738395,16086345480165376753,8914722505156885888,18040907699443953678,5425706848843131586,11293765501000335290,12661594249838163868,13545592634368466718,13527414405741013243,6754163994484551543,9928689831551748224,10019964321924171640,16167111235273798027,9358272091193202608,641496813802889224,12181665795808986448,11237622500833972283,14108011477173405899,2417460008372979907,2171035950260555148,13914918130459691979,3237504412656872466,13718209910465596204,3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w5,w0,w51,w12,w26,w65,w134],[w23,w5,w0,w51,w12,w65],[w5,w0,w51,w12,w26,w65,w135],[w5,w0,w51,w26,w65,w135],[w203,w5,w0,w51,w26,w65],[w227,w0,w3,w12,w35,w65],[w5,w37,w3,w12,w35,w65],[w5,w198,w3,w12,w35,w65],[w60,w23,w5,w0,w3,w12],[w227,w0,w3,w35,w65],[w5,w198,w3,w35,w65],[w221,w0,w3,w12,w26,w35,w65],[w221,w0,w3,w26,w35,w65],[w203,w54,w5,w0,w3,w12,w35],[w203,w54,w5,w0,w3,w35],[w60,w5,w0,w3,w12,w58,w26],[w280,w0,w3,w12,w35,w65],[w281,w0,w3,w35,w65,w135],[w203,w281,w0,w3,w35,w65],[w62,w63,w5,w0,w3,w12,w65],[w62,w63,w5,w0,w12,w65],[w63,w5,w0,w3,w35,w65,w135],[w203,w63,w5,w0,w3,w35,w65],[w60,w63,w5,w0,w3,w12,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 424 [56146626436710287,12948195350848486174,16138915239130083504,10352780549930360416,2236894476182621695,13235088372952385402,2306442136674550707,14131306362786862126,14116627040298983559,13801545911532424075,16198040548304210731,2802047713551078786,16191227888161136642,12891647941603876997,5408409442897857456,9766176935744956555,14673260535819737883,2365201510303954891,14448049844150984734,13972427043934047879,2170931705165374091,12686218730290590176,12881018965671304704,11870022697248048317,1092954906195338420,17634630237117199538,9348262146884742186,11279348054588040376,7812800559706798984,16347938328949847359,957227283536525431,14101809341924436162,16347804117700049096,13022407772779103160,12736103103263804996,3439337997611278832,5425495325126471908,4556512132840273060,915289412505153461,10583329510602513484,849804420391415990,1989637110947832543,13885935416204331803,13376218503999243460,13511431255679351984,13513545735931293880,14450301452339099659,32096441]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w60,w63,w5,w0,w3,w12],[w5,w0,w3,w12,w35,w65,w134],[w62,w5,w0,w51,w12,w65],[w5,w0,w51,w3,w35,w65,w135],[w287,w0,w51,w12,w35,w65],[w383,w5,w0,w51,w35,w65],[w5,w0,w51,w12,w35,w65,w134],[w5,w0,w12,w35,w65,w134],[w5,w0,w51,w12,w35,w65,w135],[w5,w0,w51,w35,w65,w135],[w203,w5,w0,w51,w35,w65],[w286,w0,w3,w12,w35,w65],[w5,w45,w3,w12,w35,w65],[w5,w202,w3,w12,w35,w65],[w62,w286,w0,w12,w35,w65],[w62,w5,w45,w12,w35,w65],[w62,w5,w202,w12,w35,w65],[w62,w5,w0,w12,w131,w35,w65],[w62,w5,w0,w131,w35,w65],[w5,w0,w12,w35,w65,w384],[w62,w5,w0,w12,w35,w65,w135],[w62,w5,w0,w35,w65,w135],[w203,w62,w5,w0,w12,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 459 [13308332516398905355,849785602843308465,16135254942477770524,16122025614108572321,10583250950714947266,1954008084883651448,1014348958085132315,8984875581271162683,4602166422244585952,4290958731005723583,13271827661496786747,12250055847398265283,17298110587912326971,795780404926681088,4255909399467197360,1093802787318715313,8688252078012374522,17431779589972802363,4285065157558385296,13476757707658083259,4290920122328211387,18366487692817184699,4273685096113512353,8133341695244951355,8138069909130932474,12731871738052278815,7058182639835614835,17802579179225538363,4723502919528276307,8072421110496285124,17357154513159458590,12685456052278233373,12819215345582607548,11033239511287024764,32616669026365919,16145416820760182795,17406963548492428210,17122173342378105856,12745270989632204807,13339082520630332928,8985216719551926479,16214941138139799628,4470692008314871280,4310776929069199367,17798365562675994097,17857004463111049005,1941860264113660364,8564407090901879677,14374661511154988800,8915378807265731028,15830165573959400192,5525018639115820529,11669345015849447451,16081785554916263852,12425625674828739135,14956981156266559232,1226]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w203,w62,w5,w0,w35,w65],[w60,w62,w5,w0,w12],[w221,w0,w3,w12,w35,w65],[w203,w5,w0,w3,w35,w135],[w60,w5,w0,w3,w12,w35,w135],[w221,w0,w3,w35,w65,w135],[w221,w0,w3,w35,w65],[w5,w0,w385,w3,w35,w65],[w60,w5,w0,w3,w35,w135],[w203,w60,w5,w0,w3,w12,w35],[w5,w0,w381,w3,w35,w65],[w203,w60,w5,w0,w3,w35],[w139,w60,w5,w0,w3,w12,w35],[w139,w60,w5,w0,w12,w35],[w60,w5,w0,w3,w208,w12,w35],[w140,w60,w5,w0,w3,w12,w35],[w140,w60,w5,w0,w12,w35],[w60,w5,w0,w209,w3,w12,w35],[w60,w5,w0,w3,w12,w58,w35],[w386,w60,w5,w0,w3,w12,w35],[w386,w60,w5,w0,w3,w35],[w23,w5,w0,w307,w3,w12,w65],[w300,w221,w0,w3,w26,w65],[w5,w198,w37,w3,w12,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 469 [16693848808079760759,12404024152513696691,14645227102656769143,5497897633511321164,8414069134349092039,16108262666527263820,17294912790702456562,4878747547860666909,16275800430838759636,13458157783722762480,16481973681495423811,12974938694912555952,5608350720623098315,13526838197966540475,18107866060103011419,13495963976029875372,14263709242115226619,13815847090892028618,1099458076977968315,14132363747606170946,5457161304902253772,1092952006830369851,12984686671185194482,4299933987385427131,13023209132427239340,12270954652475571396,13816515305157706924,8338256413612228784,13526715110910110750,13527595892723067019,13478038504474540986,9645502982280366623,17830283417703987982,9834656160841153377,13527591219649526647,12145005058323168011,14213251145732377290,279147586512194490,3390853507118398117,13115572536708312572,3395334804159396795,14124378853763488940,6736179642249526776,13315459506763269087,3311222009223835836,12308405934209612653,3312695969173902047,16072920166338116301,8618936036797361667,13458932217597920223,1881933311550735553,1431864572310183820,13598832465447650497,13311382265164185520,9763998274585443828,5442806429629767005,12860626443413272334,341071551200446876,4452820813235511072,36095916758875640]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w23,w5,w37,w3,w12,w387,w65],[w23,w55,w5,w37,w3,w12,w65],[w23,w5,w0,w3,w12,w230],[w23,w5,w198,w3,w12,w229,w65],[w23,w5,w198,w3,w12,w230],[w23,w221,w0,w3,w12,w65],[w23,w5,w0,w388,w3,w12,w65],[w292,w0,w3,w12,w26,w65],[w203,w5,w0,w3,w12,w58,w26],[w297,w0,w3,w12,w58,w26,w65],[w5,w0,w105,w12,w58,w26,w65],[w5,w0,w105,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 634) (nx := stop_x_5) (decHints stop_P 133 [13510888208743370507,4464141351223246283,5436096197765949505,16734582496619639994,9661311512702851313,5407428439485398286,1431994852838782734,3081812632705467350,13514089603303361355,3232418278043065243,13672280640487480140,7545971030934551235,2159674108188310568,9092191160175346139,8589173648016544449,511163461676]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ stop_d_6_6) ++ (stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9)))) ++ (((stop_d_6_10 ++ stop_d_6_11) ++ (stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14))) ++ ((stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17)) ++ (stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20))))) ++ ((((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ (stop_d_6_24 ++ stop_d_6_25))) ++ ((stop_d_6_26 ++ stop_d_6_27) ++ (stop_d_6_28 ++ (stop_d_6_29 ++ stop_d_6_30)))) ++ (((stop_d_6_31 ++ stop_d_6_32) ++ (stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35))) ++ ((stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38)) ++ (stop_d_6_39 ++ (stop_d_6_40 ++ stop_d_6_41))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 stop_l_6_6) (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_10 stop_l_6_11) (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14))) (LevelN_append (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17)) (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 (LevelN_append stop_l_6_24 stop_l_6_25))) (LevelN_append (LevelN_append stop_l_6_26 stop_l_6_27) (LevelN_append stop_l_6_28 (LevelN_append stop_l_6_29 stop_l_6_30)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_31 stop_l_6_32) (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35))) (LevelN_append (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38)) (LevelN_append stop_l_6_39 (LevelN_append stop_l_6_40 stop_l_6_41))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 982 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w64,w0,w3,w12,w26,w65],[w144,w0,w3,w12,w26,w65],[w10,w19,w0,w3,w12,w26,w65],[w20,w10,w0,w3,w12,w26,w65],[w10,w303,w0,w3,w12,w26,w65],[w10,w0,w3,w12,w13,w26,w65],[w21,w10,w0,w3,w12,w26,w65],[w241,w10,w0,w3,w12,w26,w65],[w10,w0,w3,w12,w26,w27,w65],[w36,w10,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 450 [16841977963888983707,4817179530969658055,10066100135754793713,1923506724204191707,17414166159215549355,1738191677802487570,12793351845686655263,16840015545939323581,2167622260818307760,13540829764670970843,1435998337536957117,6583043557122939678,6573948367275733699,17751942748659800836,410871762358199894,12953418711995475376,2163349350677590841,13453029835398682217,3658712903902236213,16553467212065366787,12701758174011962432,6597779732217921781,6576866883494825804,5674788147137761115,18018721081040846620,18066676687013124962,1028426393852816372,14271649878638982671,11814548985745714226,10376557488925232687,13094984156200913996,6654928481840380341,10401908798908641887,13372794473392589915,13098085163183332165,14246494412713181413,17423088974632501477,3810314234192698230,4854599971396498115,12989988507673726980,18113755051061435205,1225806073473811470,8062833161756391856,16144971521201647624,17582321226350604336,13454989284921946354,6599732441077647797,10787736562691540404,14120385725786625465,1112489556335134128,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w10,w0,w3,w12,w26,w65,w85],[w10,w0,w3,w12,w26,w85],[w165,w10,w0,w3,w12,w26,w65],[w141,w10,w0,w3,w12,w26],[w10,w0,w83,w3,w12,w26,w65],[w14,w10,w0,w3,w12,w26,w65],[w10,w0,w12,w26,w65,w170],[w248,w10,w0,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 393 [11366445387144092635,12383680285472672923,4509714662199156582,9435994949235936150,11402916672056347799,15842356563139823991,15830707603905403787,10077802365886389131,6587655738247459935,17704564245795291622,1051409510011637618,14288909411433803583,8059464130542622564,11217469173828732106,11482880761067690923,13055818429451224496,6563422983073404349,4510096581069608375,16815275368901416239,17704184905249979824,6801761136363133792,14534412823022597963,16912207044557392307,6655242952735389105,16165090595423153983,316149398981142161,13899175773972989535,3772658345890658738,11053568472713912334,285351588064838571,14900836643758918,10511435252406070118,1132027303713942302,6845504629028657438,2202791937720258055,16614844712405799395,12383680559947212293,1923278572058545115,18152969874276268432,4969441716896073584,6199047]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w10,w0,w3,w12,w26,w35,w65],[w10,w0,w3,w12,w35,w65],[w300,w10,w0,w3,w12,w26,w65],[w23,w10,w0,w3,w12,w65],[w10,w0,w3,w12,w26,w65,w135],[w203,w10,w0,w3,w12,w26,w65],[w44,w0,w69,w3,w12,w26,w65],[w44,w71,w0,w3,w12,w26,w65],[w44,w0,w3,w152,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 454 [12686922802890207490,14605643751626572025,69154887368114625,16069112715495579483,3315775707496331728,8074806348232015991,10178364754260956319,17597518182992704799,4257053717241610629,4568614022717651712,17081572908917432139,17592457713719149303,12742640133819576421,16160313448830234371,7635695385325861745,11202106897845841935,3484450751954791339,4684473108583943683,508352522902116383,1288043791341023236,4746897469236846622,5439661656340102703,10059154218440678919,13454984140310519515,6599126741564635833,3906475312391412556,65667891599964155,6601058432374839047,8412892755320851692,10020109773425860831,13334711323150855899,1050686126156106136,1007035800915929527,1052520268642884494,13393951080652745772,16209513659808006872,11004749248846773339,8969472583613254539,17359606047898712223,11172036062507425293,3196336770490518798,10546229814245592892,13372794499967716187,13092667303227929285,17422561209906411701,10352539327427981069,13092749965753235900,13014166914055980474,4336028819122756282,9156866820501805746,276]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w44,w48,w0,w3,w12,w26,w65],[w48,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w72,w65],[w44,w0,w3,w12,w72,w65],[w44,w74,w0,w3,w12,w26,w65],[w44,w74,w0,w3,w12,w65],[w44,w0,w3,w12,w26,w65,w155],[w44,w19,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 492 [1007039267657722779,11217092950834977758,8642860251667070875,3218373603946430363,13996110855928519515,10065279053998924491,14919848098281789740,4290676093644720735,16081293494024271439,12325959792403333377,3467192529138264892,14195872966922580268,13195453640298331570,4303179888651137738,18231098898743540209,13807804366037295047,17426672923480601290,18281537914739076071,644208226160304413,13110454732453450207,15788598974827573211,2205402302034676635,3295559173799614706,14682526204452128186,15315488525108587682,13894672186523834560,13463996736165101784,2159681130065483960,7490306075395734001,13380633866378517403,2440717964299869689,3261400123091108561,10030112274231471548,14034390971851071405,16200764106262553291,12505242365503081793,7070080462238113709,3006630605467327405,16100964543722271119,3076682152821270561,11185881691426988993,2511356984564169115,17454529710067360954,5414648558917723210,11202694081674189723,2161202113414804123,17443024111356007154,2251834039488261946,16087633105274424096,12840289801966113073,1491021416904914104,13030242725334683275,2440856100355439033,11002550741840279984,15616666675038620507,11831483641923943098,12477419115436084122,14245665972685486521,13899712374559322818,6582946668440040882,8295062915206290932,17921434264985033563,6605473992689816349,15052642052919212891,4268202013055234756]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w44,w0,w3,w80,w12,w26,w65],[w312,w44,w0,w3,w12,w26,w65],[w20,w44,w0,w3,w12,w26,w65],[w44,w303,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w13,w26,w65],[w21,w44,w0,w3,w12,w26,w65],[w241,w44,w0,w3,w12,w26,w65],[w44,w318,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w27,w65],[w36,w44,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 484 [11201009433354152875,18067370641562770347,6562063375249691421,1070586411061304235,16365505639896275803,12323007462283127723,17391487632916224690,4746562403738657821,13452504672803075507,13094538834305837813,6605561953620032253,13670037512883613019,1264087803788703157,6583044033863232667,13310708432203072436,14034823626373344408,11165465515675792818,14101549814299312607,11185986253187456503,6576481803262342204,13572481876015950606,11259525896458682847,13372794493005171547,1034655790704275269,4634730804230992820,2440720493397544734,12318571190717455858,2158226679623902299,12334456630155377717,5899534484575726380,15336040395806996422,15400493832348679204,6569726746665148658,5731775634921500175,13510567184624367033,4676341381064742325,15777716681404534107,5899465901053632175,17625747797646569934,14133902785082209504,13310683308821454331,5022716131131057304,13814723408704697435,18105711815307295555,2462662028350904756,16093083244230783579,17632316169044239969,13092212999805109789,11685259794171513621,11681769819843003130,11753827000288787611,6567851765026650543,3191921596439183586,10141135202876599467,6583108296666531263,6570078511639907661,16094506465567122075,17921434510827044705,11469873697420696440,6598932295108973100,6583037465787572671,104110061957987498]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w41,w44,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w65,w85],[w44,w0,w3,w12,w26,w85],[w165,w44,w0,w3,w12,w26,w65],[w141,w44,w0,w3,w12,w26],[w44,w0,w83,w3,w12,w26,w65],[w44,w0,w3,w12,w15,w26,w65],[w14,w44,w0,w3,w12,w26,w65],[w164,w44,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 478 [3153253779706192539,3971597017299423915,1811776506982954018,1302870863261114913,10026334554214022987,10058992875074608910,13310873281477851531,11879281800934530552,11004749697181399450,9736213640758086027,13013354230857539066,12869239042723412152,13393950677699107368,10031762807888278968,16116325784674431199,2159671948599669537,13242197476612410295,5899534337111865285,10083816463644604362,11565771570517275103,16108121427919142012,2159409508915126913,9358295436478938184,12157672219148335286,6605473993763556251,6602916662433766188,15706503505373009330,12921354391521037209,10352015356569672613,3268415502539463336,11960924766689123245,15285744884956176031,8960997068329841850,5430070510226209883,13244440806141451259,14969049803923113149,12955084384815150263,13807803422319752137,4925803425019742906,3078969854364745135,1809868999297465284,16081416680858237113,15849171901731549841,14482085128491563844,6605473588589752635,3362863725566615355,2215511234274245297,1057111962843982625,13453454621000458075,10511273078853254186,14608184891004864695,12393749906080379586,2158007700305918644,13339093175763676313,14607904488835463995,2160238780567171299,2158836907617935321,729004432050531321,18283129159086681003,13018687824343018013,16090428072002290938,13455261729097101441,73989484877]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w44,w0,w232,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w159,w65],[w309,w44,w0,w3,w12,w26,w65],[w243,w44,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w65,w170],[w44,w0,w12,w26,w65,w170],[w248,w44,w0,w3,w12,w26,w65],[w248,w44,w0,w12,w26,w65],[w44,w0,w3,w328,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 491 [17447721353688591515,4260988313501649437,10531282758912025055,13020203574228718155,10951270718236647203,11217229840420536235,11105307927062223787,8983025347980538300,16333195445798939611,13453397486480505520,12365102396097035258,12880747506289335211,12766601181479572921,16713188146236463802,13452863517556288546,11716978355016483114,2157833048998912479,801066454393937898,2500024575726856882,12363185347796000578,2161088063196504747,2161088672745827113,13454700541008212555,11047644323594812088,11217230458247680395,15761108680136698763,12392583855752321204,1052348811390325215,16075512966502988203,2160244255875995825,16798017229129691803,13369813559933831952,15339181959393491128,10020114143726149556,16116889790544849835,13310823137220930481,11032335507082754746,10077749314796100491,13669229212753172827,13672287168754199336,14487670542173076920,3232226191914941874,10059557068686969819,1844429305499857129,15819979509799312267,15819979234921405323,16768221827893532857,5619101009186436272,16828712982858693453,12588088370583807152,1267962210267276474,2157826900928183451,13969931514388044795,13565487568746574352,13969924779878129442,546]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w44,w0,w3,w12,w26,w35,w65],[w44,w0,w3,w12,w35,w65],[w44,w0,w3,w26,w35,w65],[w44,w0,w3,w35,w65],[w300,w44,w0,w3,w12,w26,w65],[w300,w44,w0,w3,w26,w65],[w23,w44,w0,w3,w12,w26,w65],[w23,w44,w0,w3,w12,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 519 [2571345192115761455,14682789749932694542,14105801092996230139,12801796337659934663,16121809467216214979,6637738273815573697,14968993479821042858,12989712441769381665,10059279031282301903,12541949478516526012,789172526591023604,2157259045607624916,6553792666784505788,7286244006584103567,10326281018037195231,13673455945387875830,18130352464036568575,16085709926176869311,17014022920116063121,16139560758779263932,13668951791413098417,18427819472579403007,16139719069312228637,13101498313305998289,7273614868967226543,17477779718715285647,13912117029830189642,3154995602222341927,8981499032803329983,13960058928942793914,13529248806608097067,13601641342602111508,14683068238184524740,10806624386145828008,17294349841970503565,15122808237623058717,3593815934753438920,16115038320565951995,16126454709996997073,14698843801546258801,16121968355236893151,17920350463528402385,14757428593040538397,14523842845234680287,3323082278003001788,15047689830205703604,13899271988004490128,3071801382147998151,5425231890112825540,14466064214648931468,12740925001154238657,9364140619771645092,10141134577542839057,1241668904742428146,5451548298110878267,5413624312989028988,16090831444411819186,3076642570402670049,2384977855228218657,11679837099919559182,14925438396580041291,2160121592265896514,16275883837606399358,1302312278235930409,5414648421131547087,1266061453202590196,4272590357711773499,18035585614441888529,4257282763129509917,21192309520078001]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w44,w0,w3,w12,w26,w65,w135],[w203,w44,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w65,w389],[w54,w44,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w310,w26,w65],[w175,w5,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w301,w65],[w311,w5,w0,w3,w12,w65],[w5,w0,w3,w12,w26,w65,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 424 [11004980593817661323,13094415725101796622,14463745170897502143,11660346856083864242,10059397462899603866,10041772958517806025,16275913063367748523,10058998545541281980,11003505074347501883,4958362694137197492,11080535930340739988,5426076257485540235,11366439727133997451,13530145659884844217,2443529991556215012,12332459199105764251,2521485821922451986,10059090564039515636,10491453746646453138,10057142489543991179,1034485802167146793,14534177798352920379,12910468499988789683,13744620385744371938,1962266235801678514,4358090312159410958,7724533364844960667,6056808532750838835,5022276335020591029,12876964939263381083,13741260978192850418,16336159704130434126,3340341569659450800,16335089875608351199,12694524489995772341,17501464152427753953,2298276288281884524,3125028589251010032,2158035927394595371,16719717021753926275,6582970409990403505,12738910699880035270,8265778631912678073,6971825640059383339,17847983556592558278,868145845737320221,12805171173682311647,690]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w5,w0,w3,w12,w26,w177],[w5,w19,w3,w12,w13,w26,w65],[w5,w19,w3,w12,w26,w27,w65],[w5,w19,w0,w3,w12,w35,w65],[w23,w5,w19,w0,w3,w12,w65],[w333,w0,w3,w12,w26,w65],[w5,w3,w80,w12,w26,w85],[w5,w0,w3,w161,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 359 [7375588931164384043,6598650808101072731,4479780781231824750,3147767593578394079,7117425168622517038,17345439008356591463,868134236082388765,12877405104398791135,12876830260191409077,17357645859879862966,12912579593321275165,13744620697159909054,11753820738815373488,13051183173317909339,12618513495063089842,17343374741523671851,12732311695086321437,795926700388233395,1011967472788245248,3310339999864500404,13542851222816471040,4254506367800148144,4295320287470898699,4252805470554397696,2387103379484639967,4269477318924173537,16179313039936029755,14059845993978979248,6817230677616627251,7358326218694177251,206884342464570987,13094750408111689218,13095823117865825725,7953606216431025597,7206567751768860267,1043910938339998526,12953261526770720363,4515873792220312522,6659464213295209972,5996101133899881579,4646420120455930292,33405724012016]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w5,w0,w3,w161,w26,w65],[w172,w5,w0,w3,w12,w26,w65],[w172,w5,w0,w3,w26,w65],[w5,w0,w3,w80,w12,w35,w65],[w334,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w181,w26,w65],[w5,w0,w3,w335,w12,w26,w65],[w5,w0,w3,w12,w26,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 333 [6930462491447344811,13098356410597401056,3935636890570857990,2162262244036108032,14108283300552564540,12805209503032586931,7638913560086543185,17576057560588859318,14318565202325402397,3329957838476195509,2165108677844066054,1057167433447158246,7358320917189716828,280136506229523167,7401210653374015006,1233429820971680479,1297844838024937984,53112064301182734,8632130209106152206,361096387993842144,2002707665778650608,11226082374115688475,11194711980998116158,16365565825390994334,2188996741069538153,4353562139805725152,12687448958085839963,12876093560308544313,3310182207354981938,7384585837698482225,11185915888596114299,16383580072888802108,7472967178208490340,3127187271198984118,7052772200116642590,12876556289310909214,1010234440405130807,1966566]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w312,w5,w3,w12,w26,w85],[w312,w5,w0,w3,w12,w35,w65],[w390,w5,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w336,w26,w65],[w391,w5,w0,w3,w12,w26,w65],[w5,w0,w338,w3,w12,w26,w65],[w5,w0,w3,w12,w26,w65,w340],[w392,w5,w0,w3,w12,w26,w65],[w20,w5,w3,w12,w13,w26,w65],[w21,w20,w5,w3,w12,w26,w65],[w20,w5,w3,w12,w26,w27,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 468 [3103312138638614059,11413470443578215534,7740364009560530807,2310068290933876556,3310729425561104397,12804209009581359153,1251297030758690816,3123365329035520,537637956398133259,12952547034508820656,6180824080186591673,7713675868577340267,12974425285680458619,14322650534496353462,14250448822464791238,13165914751088445875,3654044129940417330,18209098614389981995,8886078931729084717,7714274096610741260,13068438055686978620,13263909096995377585,1436897624244860598,7799050846252985132,14252120174676526188,7725294811425715269,14560946197449747956,6248378015742867125,890722432859380572,16557404546302415583,13669634412924063424,4367150705614370413,7401523835992206235,7472229078598660987,14302608742649965435,7040563651878635200,4340584996661836907,12805218853176372070,13311996656027593553,13899915462720556646,3128672869760677472,3705214744996506411,14318827656852194155,12877698741225043634,14032291435114642610,12876691502667248309,12876554076567026870,6583237824132967238,16072005579653798971,17776467152794074642,8589828304556892461,14472871851782400,8264878353956932791,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w36,w20,w5,w3,w12,w26,w65],[w20,w5,w0,w12,w26,w65,w170],[w248,w20,w5,w0,w12,w26,w65],[w20,w5,w0,w3,w12,w35,w65],[w23,w20,w5,w0,w3,w12,w65],[w341,w5,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w302,w65],[w313,w5,w0,w3,w12,w65],[w5,w0,w3,w12,w26,w65,w145]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 384 [3099090016135393323,12876554076597432363,10672956828326122956,14322354649448893296,16962728514329888453,12343538282213650630,17522220477655204662,12877962006482653741,13345057838645062503,8136998389435047357,13238250156449299207,4282562050535899373,795729914887171767,17639416052489370804,3312620843221893421,11825877455505771473,849785052270939083,12948888983979614011,12843984915992018108,1237561773622344883,9761626631423897602,4268020480926089233,3653485522149902283,1953249160319787699,16551491381089060789,17488518258582992321,12731876000232317485,4254549445874794174,2246833380519521067,6565715767163282877,17599551802118646558,13097913433445909037,5972254425408782817,143642268148874932,16144889142196954395,13703079466637405731,5502039040116950496,11185915888246950747,3110856132332919612,1030333841442483131,13545473919603719692,18089847322651796191,6606992634545616820,11587925275]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w5,w0,w3,w12,w26,w145],[w5,w303,w3,w12,w13,w26,w65],[w5,w303,w3,w12,w26,w27,w65],[w5,w303,w0,w83,w3,w26,w65],[w14,w5,w303,w0,w3,w26,w65],[w5,w303,w0,w3,w12,w35,w65],[w5,w303,w0,w3,w35,w65],[w23,w5,w303,w0,w3,w12,w26,w65],[w23,w5,w303,w0,w3,w12,w65],[w343,w0,w3,w12,w13,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 379 [5705597894340061995,16099906684489754045,3326895883620103970,12876556263541514975,13477950677157891143,2512740016158673996,16121491435964723386,868275515088981026,12628345917933312955,3128641899267679674,18090445003628028639,13742107278003675871,4665486080341095102,5718211821904325611,2512774788478793150,804830602314822322,3310905184294517547,13744622951992581891,16099078988544995808,4925898673385288498,14250292773417856604,14177584257523732725,17777330826888263108,1011979249631626029,13096718124894766004,14140154987239196342,6652430142046155493,16555569640098253838,2021638841505096736,4251448673103114724,12734019403166823435,4662870531163434495,12987039121762362079,18108890587355656368,15051228064520085003,15942192392314896845,16191323428077915604,10367492100657917427,12987831549041901488,12805153396473330869,15279373382088964945,3665792855100829181,5607232379897820121,18137267025578573086,4399528483206447661,17960191829239641339,12948905446589047597,3200770975521785270,13093871542660459371,7767421196717391029,118113402907595]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w343,w0,w3,w12,w26,w65],[w241,w5,w3,w12,w13,w26,w65],[w5,w3,w12,w13,w26,w65,w85],[w5,w3,w12,w13,w26,w85],[w165,w5,w3,w12,w13,w26,w65],[w5,w0,w83,w3,w12,w13,w26,w65],[w5,w0,w3,w12,w13,w15,w26,w65],[w14,w5,w0,w3,w12,w13,w26,w65],[w164,w5,w0,w3,w12,w13,w26,w65],[w5,w0,w228,w3,w12,w13,w26,w65],[w5,w0,w228,w3,w12,w26,w65],[w218,w5,w0,w3,w12,w13,w26,w65],[w5,w0,w232,w3,w12,w13,w26,w65],[w243,w5,w0,w3,w12,w13,w26,w65],[w5,w0,w3,w12,w13,w26,w65,w170],[w5,w0,w12,w13,w26,w65,w170],[w248,w5,w0,w3,w12,w13,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 478 [16840025246107922075,13165629977244840896,13165629977258210997,3187218911841400501,7790817704101589700,14930241613965687988,5100529673155688630,7740346484838329195,7730066681298250604,7740680899580882028,7762793087108853707,13170138497386515307,17782006019051439798,3759927632962720813,16126030356212837611,13789999330812675138,7744902504326579918,8893337659187624718,3412368608172165996,3412378296587629307,7735839436421444347,14653529406084701035,4818688235149159259,11830385861785300471,7718830453372119915,13493592825623620382,12819135359769622758,14030613769080713909,16094481838415196854,13744623665220531025,14897547819877266098,13018676125054251190,4818793724256319154,13453468009178723790,16099008967189853619,5971609498428880962,3311108016538301873,3659529698509810725,3128694718821273436,5971602879104242399,11830382021216761543,1038971607352688475,3196547945066265779,3214229396486110252,12928482960867077275,3110634834591334630,899406198294129747,17965667244347980556,16135531304101651757,14208279317526723410,7725563125929323372,3230538839799673538,18398012805339617011,13412109876120978989,10726254149836811772,3312061841535884171,14081694262490770196,3690187456843267766,14514139368767843435,3380915704183950230,12845075291574168428,13170041396409529326,8897824274969788910,16948148736440986380,15802962549544790798,3657840849727490964,8455831073644]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w248,w5,w0,w12,w13,w26,w65],[w5,w0,w3,w328,w12,w13,w26,w65],[w5,w0,w3,w12,w13,w35,w65],[w23,w5,w0,w3,w12,w13,w26,w65],[w23,w5,w0,w3,w12,w13,w65],[w5,w0,w3,w12,w13,w26,w65,w135],[w5,w0,w3,w13,w26,w65,w135],[w203,w5,w0,w3,w12,w13,w26,w65],[w203,w5,w0,w3,w13,w26,w65],[w5,w0,w3,w12,w26,w65,w393],[w351,w5,w0,w3,w12,w26,w65],[w54,w5,w0,w3,w12,w13,w26,w65],[w353,w0,w3,w12,w26,w65],[w5,w0,w146,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 469 [7848625576495344619,10058448285969633259,16964192745737128812,1075082875837275966,16199086879511330924,18209230555935389376,4919039897037145645,17356961885344256223,2597955929800402205,14644522689875541172,17055382528810939403,13330446951003729394,17609883559350022203,3313721608749409837,13281592200248090534,15433269385552604668,14673320573672319835,4899462155913508299,13099787172834140895,18315932925888225105,3311311364120940355,4414604828713607107,18105278935905120484,17681940293944593292,3310834979201447469,10057905002518394935,6065775640789049179,2823187844001655595,7816889318857538539,17201157476258213099,13741255139380868800,11670742802883333810,3133233392459152236,18208932263547890555,7848520247074051885,12930643453682827103,12879928516521543374,11443310987528025806,16964192749436574060,4570146601928813598,13168163329359656885,7785750988814861518,11199215582991641404,3941577790818360939,1969958832954981323,12955089984891699637,13237419819025217207,14318831193298547378,7740433993883242166,13892404608393551372,13359697351708560310,11172440366622096568,4327566974731901742,10056022486718045851,12732456536862105131,16072016394437973440,18017507409445042034,16982420998666950445,11185915888465021931,6871382918071884604,3738747638786475442,13891270703674780508,13744622960877356976,64921235484851]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w5,w0,w3,w12,w26,w65,w84],[w5,w0,w3,w12,w26,w84],[w21,w241,w5,w3,w12,w26,w65],[w21,w5,w3,w12,w26,w65,w85],[w21,w5,w3,w12,w26,w85],[w21,w5,w0,w83,w3,w12,w26,w65],[w21,w5,w0,w83,w3,w26,w65],[w21,w14,w5,w0,w3,w12,w26,w65],[w21,w14,w5,w0,w3,w26,w65],[w21,w5,w0,w232,w3,w12,w26,w65],[w21,w5,w0,w3,w328,w12,w26,w65],[w21,w5,w0,w3,w12,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 428 [2187495268257835867,3133183914961312572,14072706764999904379,13530834164662853424,7744838894289625019,1971363604002447227,10019931814348632501,13682698616166100571,8277571232559444663,13024554020791776462,13024622073818952907,12863088724466856123,13889980001890840752,3151125613097004528,7714150882310499828,12876834064045059019,4270638701765112898,10041668086417124331,12879369912991492907,13741247412635350962,3314285274465681093,17000064049998654552,3601418501726714319,13741361983341456363,3128645130100322494,6589596273270251326,12118613638857744174,9430358159571780319,12736042167075089917,661454954111616448,2967292577349558027,16099079255013692127,16117046844969498002,17362174494737560914,844475457675115951,17911624670676161247,17526482387118889261,14181398580020665424,1034905621592235077,14424465285979597675,849260538445651036,6655450733083811598,17493013584902564844,3168614346122524461,17561169577058181099,11736110346565310509,6643704849769575873,14177475522532760701,7726538684201840117,18356866376017075307,9430515897316624941,3123859822408484302,11736372030247480373,12844475675284483574,9956884558632684476,13218873325243809035,809240618358087856,8277347287495194059,812292849752616443,5899709962250514204,1011976074129629374,10583189791638944207,795801161429893368,17999141750748060828,723904]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w21,w5,w0,w3,w35,w65],[w21,w23,w5,w0,w3,w12,w26,w65],[w21,w23,w5,w0,w3,w12,w65],[w5,w356,w0,w3,w12,w26,w65],[w241,w5,w0,w3,w12,w306,w65],[w5,w0,w3,w12,w306,w65],[w241,w5,w0,w314,w3,w12,w65],[w5,w0,w314,w3,w12,w65],[w5,w0,w3,w12,w26,w65,w394],[w395,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 426 [18005594113736183307,14352396833446930221,13898303904911885023,801108836528419553,852014724648460078,16191583724083351422,13050054387007429459,17344129224140336523,2673917918135920941,12988983671266341949,18137077910716264451,15826457816777570349,4414668976174018035,15263890163146938223,4412746079537151299,6121886242339132127,3189723109258992444,13165907834605584703,14035385891750589234,7744919413318102512,18348473277904280683,16081451864153651757,5097739168158761138,7726887487073389675,14318850549375240971,7728430607996110518,1039280846481877963,16108321120652561355,9286295120025241216,7790694118483856454,12733559295131961540,13169054960172709552,12987039125352138422,12876599592433926625,13169983380629695987,1976054589439028735,12807305945217188414,7748086609072074758,12974426097919610324,136583679031133878,16158442544356844094,5830027951290018625,13972427043819035454,14321667540735282870,13527615598014745011,16196288652277954230,12738092620267140289,13164502314820745138,12953415416385287110,16264386419580154086,14181473147000542896,7740486456751917892,14679132016596491788,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w241,w5,w3,w12,w26,w27,w65],[w36,w241,w5,w3,w12,w26,w65],[w243,w241,w5,w0,w3,w12,w26,w65],[w241,w5,w0,w3,w12,w26,w65,w170],[w241,w5,w0,w12,w26,w65,w170],[w248,w241,w5,w0,w12,w26,w65],[w241,w5,w0,w3,w12,w35,w65],[w23,w241,w5,w0,w3,w12,w26,w65],[w23,w241,w5,w0,w3,w12,w65],[w241,w5,w0,w3,w26,w65,w135],[w203,w241,w5,w0,w3,w26,w65],[w54,w241,w5,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w315,w26,w65],[w316,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 458 [13054576229656999610,17779003338012317366,7052487542883448845,13170432631852713650,13308945501290966524,12877698724036789958,7722313931547653564,13808845471975418667,6610082855262048946,16126242285749124159,7726966257584356018,5887554011086108084,16071990217821041375,12889077193421554098,11438781058040717821,1111264233322540171,8893483829821124089,3741219207147883643,7786419658818321387,7853146416748489707,13397060317415751403,14048627257940678344,14895576631795233503,14897836888147017952,13816956721111678646,14646343905587937518,3665872101211090948,7562358363296955272,4269954179750999261,14650135598367230923,1953245808081243083,3313728703254179317,18099401565842306283,4896578562031665887,15296682548416196612,4679166056525016653,18023243996455464089,16964069666428046125,16964193294922607468,3133145773566012203,11033514710978472827,3311622838056446828,7816961336875445339,13170430689839209963,1957776571700010846,12154820643309493,2577855448566591714,3110751266414566204,194416930941774619,9288053068988089102,8901499964928412504,1957705859003554620,8871618154886136624,3167171968595295112,5008249261651209003,34901]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w5,w0,w3,w12,w26,w317],[w5,w318,w0,w3,w12,w35,w65],[w5,w3,w12,w26,w27,w65,w85],[w165,w5,w3,w12,w26,w27,w65],[w5,w0,w83,w3,w12,w26,w27,w65],[w14,w5,w0,w3,w12,w26,w27,w65],[w243,w5,w0,w3,w12,w27,w65],[w5,w0,w396,w3,w12,w26,w65],[w5,w0,w12,w26,w27,w65,w170],[w248,w5,w0,w12,w26,w27,w65],[w23,w5,w0,w3,w12,w27,w65],[w5,w0,w3,w397,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 470 [6368616737341972011,3110613321853821470,16149435338378128251,2462996103333459281,11969991386521928229,6680333928172428059,14665229708373480462,12803742585748917003,5437166027006105601,7387922289648657594,3312037760000899975,16729512982798187324,7744932098378313201,6569392290202629499,13054618889767824171,8481890375201991554,13169333917493790312,12875843182284800690,16076473278449004022,17604838316047202242,1957776294424845357,14042149068679000773,3311192288603070348,3311583143000204764,2474757743790186476,6247301219351261696,121606822997951941,12952660507758555576,6004191175715173321,4810886855479703216,200330433173512627,1846723244703354395,16207048151822008601,18089005873278716848,10281924115549875308,8106535437520580832,13375942337964177422,12745445366878129044,16099362595587165835,10283978608419254994,12890844802231860091,154672377061769906,3310148041560145696,12686231910837575459,12262723105939521969,14534176877064192440,4748682054784534963,5886697018024538819,13236291268815101467,16865]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w55,w5,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w26,w27,w65,w135],[w203,w5,w0,w3,w12,w26,w27,w65],[w54,w5,w0,w3,w12,w27,w65],[w398,w5,w0,w3,w12,w26,w65],[w5,w0,w399,w3,w12,w26,w65],[w5,w0,w3,w12,w229,w26,w65],[w5,w0,w3,w400,w12,w26,w65],[w5,w0,w3,w12,w26,w65,w162],[w5,w0,w3,w12,w26,w162],[w36,w5,w3,w12,w26,w65,w85],[w36,w5,w0,w83,w3,w12,w26,w65],[w36,w14,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 478 [1661248724104568636,16072877384795896892,17415897785458406194,13891270647840352813,1008576579117119408,1360086116776140567,15614788510499941887,13169333709946925491,3310635845766884854,2169377320862932749,17459150832342311647,2286539071392869677,1948963504966256330,3310622573873294123,13170431037809642365,15194951813625333694,13029476818423493976,17936523867220610593,2011844458085637165,8870714110082667231,3997883082007616316,1953290567390334067,13309464070804151163,1949081235120221060,11185863244778245256,5964366820002208572,3196502066975650643,3205286930802651996,6569444544373436848,4349136892918610287,17490214943215795355,3123724487643300397,12876276987528434357,3657815886282960370,13740890241229384683,14390497738142653278,11185892208336679104,4819613748943362876,16263935436054540995,1016541432581412161,10041749204566458036,3106247052606840411,14443264424768156974,5191538249163028352,13236608976631565324,16336159703897847729,13226841602543248816,12889783593762927073,14784745498601828578,897555400950099447,14975277920731455927,3124123868062412992,13238378571244630710,11941113553982304946,10067922186216869467,13487768480342914936,12962167985307080072,2795941477275059009,1968342535030647597,3311770541265052383,15404821098744960733,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w36,w23,w5,w0,w3,w12,w65],[w401,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w320,w26,w65],[w5,w0,w3,w320,w26,w65],[w5,w321,w0,w3,w12,w26,w65],[w5,w321,w0,w3,w26,w65],[w41,w5,w0,w3,w12,w35,w65],[w57,w0,w3,w12,w26,w65,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 402 [1946035878247904539,9345448730216493488,7714200525788336863,17437975256778531551,10140614182848960285,11178754168529321998,7735809778503509278,9825565234031848283,16725894584841687520,2818677093794192977,11185986257081823711,1957776159807347467,3473085131750972203,9359899841752563792,8897847210294687006,4478134624049922232,16149382581415977952,9586789589469016241,64463618876278456,6344198039028847902,11185986257081656709,8205351684036270859,1031380401332007604,827405018923644171,6354025381353950059,805618663902197003,7713291917730907106,16721391206166170475,16505277811404381697,1968269115905089025,795823265084146949,13766976304557085109,1957670605349944310,6341097969427679243,14526328572674685061,10786342720046150852,13505146756083170318,14486967917245717401,14536436365536218256,14528099985594290368,412566773478166720]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w57,w0,w3,w12,w26,w65],[w5,w0,w83,w3,w12,w26,w65,w85],[w14,w5,w0,w3,w12,w26,w65,w85],[w5,w0,w3,w12,w26,w85,w170],[w5,w0,w12,w26,w85,w170],[w248,w5,w0,w3,w12,w26,w85],[w248,w5,w0,w12,w26,w85],[w5,w0,w187,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 409 [3358469459506999785,1052076024310522591,7735895374822103899,6587455834378224351,5412814335435267947,5466011892942728089,16113003016811654363,5684351743926640098,16793692085640421195,13165336226768563700,5165840736625323714,16086626915470764907,8011327921013519602,14389212773378079115,17018165654646601394,12623020152117472758,11004086763414043468,7199512176036473227,4818828642249143007,12877588725713305265,7562352344677968742,893646964485678952,14103003738842576396,7385907646928203248,13180178702222975671,877812575114137240,13511061331505048555,13890896481657272350,917480541490494336,900938053454005215,13890896481766244552,3110692877591322256,3127583231080954747,13369889772008598371,3759941308256029848,17500817671279311851,3904835707107502185,10377423697889919967,6973274705464003614,13180177987108890472,10068843834848865944,13311321350770003579,579847661473161419,4367151175982373644,7472365527568698523,9134345340134843259,14216786829812393655,1020993833127698868,14356181345908451254,30308]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w5,w0,w3,w12,w35,w65,w85],[w23,w5,w0,w3,w12,w65,w85],[w5,w0,w3,w12,w26,w85,w135],[w203,w5,w0,w3,w12,w26,w85],[w5,w0,w3,w114,w12,w26,w65,w85],[w5,w0,w3,w114,w12,w26,w65],[w93,w5,w0,w3,w12,w26,w65,w85],[w93,w5,w0,w3,w12,w26,w65],[w54,w5,w0,w3,w12,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 473 [8205464841439988427,2075065189930573304,16348008657794675293,13632287154845562750,17909893000356478140,17716242545293352749,3476199486340722477,9280515536624803771,17871373742471247320,14647353073265774653,18211435250779358175,2002707426000490557,2201331027564764107,13022339428667590021,3313440628719006340,13513240847019112446,506527107568399336,16158347821681720248,868799699741481912,7999482606822421215,8897911904581987830,5506508623820033067,18137970282194160652,13236326440409727037,13164779011176926343,1038937518374962866,8897789489975077644,1432004772084035784,10570705642907026096,6911730257417595212,17754531993061605055,14680531936145543229,15616662768294162624,14631082944918944589,921885488652138424,4883271487385725708,12876998274606471996,17776911383953898311,3657845072854179788,18089869253644891060,5167128567041321835,5405410041949064747,10025362413950077966,8018574142212649657,14631082944926461424,12903902807939812364,8897753026505666793,12805259223545097259,3598625367186701137,17325316913320659835,16077405581990668061,4463281771843024626,14681802912064015424,14060203118511850463,7746949923518627312,4701186773482178667,7717810195779370488,16828710521429733816,16999904857910276290,8603699908636847608,13957139082434705611,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w57,w0,w3,w12,w26,w85],[w5,w0,w83,w3,w12,w26,w85],[w5,w0,w3,w12,w15,w26,w85],[w14,w5,w0,w3,w12,w26,w85],[w164,w5,w0,w3,w12,w26,w85],[w5,w0,w232,w3,w12,w26,w85],[w243,w5,w0,w3,w12,w26,w85],[w5,w0,w187,w3,w12,w26,w85],[w92,w5,w0,w3,w12,w26,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 473 [17637437955332729691,13194975948461531453,1432022901878952927,7735792846921055162,6587476920345844587,10859786968044831455,5530769938976071438,1431914246774148283,7773562583032576957,10513297873218821934,2234416503603305935,15922687438464474363,7715297241408934879,17709955502359961387,14424461721049265197,4465431880587796326,16106319083242982210,2584902820356290083,4464811322338697064,16140270211027951522,18384784266652278051,10853237358282015549,7371507565789109142,13126601356020826847,17811289179083925170,7261621771965429410,4845302222673647211,7733593097830543243,3620316524850700046,8304066014262750671,16110288396906673119,3387826427490335283,7404267407129648634,16129692599094271836,3737818581714759298,3737826969785915100,4463141859861853918,13372984187181295892,17358609279148059490,7152806401637050076,7369083011794908854,3311945410569953243,16098050063894731940,13423951450425881923,9419326361466747828,16106990405809064806,13288862903565256259,13298204496688725499,3141654933229385371,4465675131081111147,9710954845902431908,7763566784140764854,7720259817667153078,10721184606797477918,15293649035565419659,13166188533459812831,7739073582426972855,14349558490188934251,13884849200110452212,12451152138722495620,4466927167196094315,8892272469903763188,4464761844177185659,2161083948472890901,2192430443894070056,8986570985949653867,112350175]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w5,w0,w3,w328,w12,w26,w85],[w5,w0,w3,w12,w35,w85],[w23,w5,w0,w3,w12,w26,w85],[w23,w5,w0,w3,w12,w85],[w5,w0,w3,w114,w12,w26,w85],[w93,w5,w0,w3,w12,w26,w85],[w5,w0,w402,w3,w12,w26,w65],[w5,w0,w3,w12,w189,w26,w65],[w5,w0,w3,w403,w12,w26,w65],[w165,w5,w0,w83,w3,w12,w26,w65],[w165,w14,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 495 [8913954396061800267,14664485833298850487,8310231504290616031,9966334083472899576,14684843167090194539,18234825100170828811,1139676516637940740,13599943444640833021,17346947331876761776,849996202992427309,17055660364866445067,2539464095426559472,13061529511395144671,14674122783293750460,16090104777467956078,7506241306119144787,8411519498988861558,13221359834706446923,8583452681986190844,13514098021456464776,13305028271969006776,10067813234049039756,13232970686094068667,16115210584281943972,4465965249789736321,3313721186296741345,16072938823023017396,8914783649734295075,16106347793755886559,11004837120084209808,10439263800633057163,8875271115478932976,13236840797697702763,2584800565085991142,4467328797843382119,14665610113606183684,6043702417295133451,6043583083990826492,17972682854679766711,502361725405488445,13166188516261158809,7196583374707931063,15365710229979707056,8655338422316068715,7778066161176898411,17358761456158272332,7774406963183420221,7770184868865973963,7393569850685872910,12932978563874499675,14042987985220873058,7472908960891585734,11482819346694563766,11185915890021299632,3133145432057486140,868129040061311867,875455284542122795,8866579943781414156,13381260691778513755,3133145774862072645,7786208549350894635,13169980149200597699,5167511994241564897,14179234567028785348,9274533097946864884,14179234567028958175,14389214899769942772,4603381]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w165,w5,w0,w3,w12,w35,w65],[w165,w23,w5,w0,w3,w12,w65],[w141,w5,w0,w83,w3,w12,w26],[w14,w141,w5,w0,w3,w12,w26],[w141,w5,w0,w3,w12,w35],[w23,w141,w5,w0,w3,w12],[w64,w0,w83,w3,w12,w26,w65],[w5,w0,w83,w3,w120,w12,w26,w65],[w5,w0,w3,w120,w12,w26,w65],[w258,w5,w0,w83,w3,w12,w26,w65],[w14,w5,w0,w83,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 450 [13525347623065750338,12973476049730793648,841254697476141488,13299019725406293788,3317961252079628464,5061469166511370424,845475551001643787,542724113603003659,17923002371602889584,8812261223399876772,15921947118055296247,11365356869069026939,18148211557069076955,16643998399882554155,8049736315093646208,16103596104883895143,10932407175638640227,15842421307199742943,9288387445402577817,7411758535445276791,17806792803167682523,9563525433328641597,13315869538538933067,14663927888597454012,5474982192168520651,18143959621049825228,5461735774313204684,14661200081844898763,2165047294184590091,4465991791889604603,18342236642338453430,16480897156550019847,18095039449081465720,4884922019097558475,7196486401540464428,12692234161293116124,18258682787436112975,10077919337072879165,8349441348271332235,2827681621027770288,13574939275404049220,18208811011040261194,17612249099204245309,14534178897969240333,9358296467258128819,16623968058996077263,13170429025472394946,5886685417368105782,14227961712829295483,7439372379159742150,12836348950285047222,3737222928294952432,14516192293813236540,18100598004079542978,4970642098823353395,358956217835156447]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w5,w0,w83,w3,w12,w26,w110,w65],[w5,w0,w83,w3,w12,w110,w65],[w5,w0,w3,w12,w110,w65],[w223,w5,w0,w83,w3,w12,w65],[w223,w5,w0,w3,w12,w65],[w5,w0,w3,w12,w26,w65,w272],[w373,w5,w0,w3,w12,w26,w65],[w5,w0,w83,w12,w15,w26,w65],[w5,w0,w83,w232,w12,w26,w65],[w243,w5,w0,w83,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 417 [5772215957402828273,3478202998083280684,5156867044761091574,5607233177777992769,4466606418061675275,5899899396363189058,15509819599322828727,5742096393908268283,17384089467793694715,8722893404704373005,8160872285610046484,795953007453536267,5527900037540078004,1948497191144799728,181234088661681982,16087847291917250075,16148574419749139587,4693068712583249728,17542610456958428127,5926171491942299453,16645374627870203975,16158394178982772304,4746827136778579491,4465464617815917279,13668961466680666210,4385165104123852397,12877494044583476379,13117910838757733046,9502454165696576359,5887747567014143861,12876857559004268059,16262714919978448566,13670234380500227440,8387404612025868488,1057068695583884255,2584886262200593076,4463145862435189609,3487490372666785800,18343969677468942691,3184890330848141885,613579418873368091,8073128800901165872,17561854893094809143,12925346587921598525,14250112560786783738,17525390979057331701,16734802682792630077,942304]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w5,w0,w83,w12,w26,w65,w170],[w248,w5,w0,w83,w12,w26,w65],[w5,w0,w83,w3,w12,w26,w35,w65],[w5,w0,w83,w3,w12,w35,w65],[w5,w0,w83,w3,w26,w35,w65],[w5,w0,w83,w3,w35,w65],[w300,w5,w0,w83,w3,w26,w65],[w23,w5,w0,w83,w3,w12,w65],[w5,w0,w83,w3,w26,w65,w135],[w203,w5,w0,w83,w3,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 500 [13454714695469210297,6659956802009131711,16073259329875271516,14279902557217096067,69873899440945072,1130653135303801702,7384544837958853475,15825009018368165420,7848486532948921132,8268665424516738284,892495269385634783,8581958700216580966,10511138949404092155,8349392585041988275,17727297524646933435,2252965352957028669,15849364758588378581,17594987878087177437,4273841433653842655,4464258278926025440,70926442425462983,17501350157570494391,1085386262060144445,14249478234449162421,4976284123386576853,16183753362082104656,8102046580228706545,4702907635735006990,8349547546850770708,17394574119767491058,13002245519462110307,4269615254553968112,17658421688211028736,18240668515666725181,8349457475761026621,5009093481589645820,4254093910012756959,16104735786429660656,4464491893890679187,1023826042610245577,4819264347379610373,4973240422818121759,10655308775115749200,1302123108164177422,4420069678559302132,16161134543650348868,13668678857329768320,7803853489680538525,9502454162651896940,14281167814612465523,8878765047103780660,17959782796091418547,7249066545768713335,9502441713311336134,16072897899801327476,118382739]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w224,w0,w3,w12,w26,w65],[w404,w5,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w15,w35,w65],[w14,w121,w0,w3,w12,w26,w65],[w121,w0,w3,w12,w26,w65],[w14,w5,w0,w231,w3,w12,w26,w65],[w5,w0,w231,w3,w12,w26,w65],[w14,w5,w260,w0,w3,w12,w26,w65],[w14,w5,w0,w3,w12,w26,w374,w65],[w14,w5,w0,w3,w12,w26,w65,w95],[w14,w5,w0,w3,w12,w26,w95],[w5,w0,w3,w12,w26,w65,w95]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 450 [4367150295361461915,17708685205268336283,3737818494848992557,738009811410685537,14535846917585133792,12805188855605706291,12336392557295991633,13129799412939961147,210529748617531660,4268023367870775309,514322937944257551,152844996871659012,17800205199171893104,11808205387078507069,11808186137179247298,13016493136876868291,12334282245559661256,16083266806594091820,3200438606261602403,16107755134129775583,11185721282563127715,13900839374582222638,16087643722132875699,12767049831986418002,7196712120736413885,15828774665707105097,13420148183722068907,5666618884598047711,13311990360166081503,16080733579294481848,7789888093123954048,4464013168245711583,11185864413280073347,9286359714392677180,2191894483521052149,13168779008625578719,3705110878772998854,868749955524834603,12961301919132515179,12881058775738795715,14293085957825183230,4196781680186572277,15290503017010633473,17849467847193440311,14180062673238788925,10036902857909581364,3178202126372297516,16102173464096156907,4548121582202177459,12961222554886783681,16081434244189414090,12961301719537600691,15809565276856628157,11185986258322962059,18116621665317208262,8891808146718091110,16104507089946961846,8878765353248194483,3485130196154211]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w5,w0,w3,w12,w26,w95],[w375,w5,w0,w3,w12,w26,w65],[w14,w5,w0,w3,w12,w276,w26],[w14,w164,w5,w0,w12,w26,w65],[w14,w5,w0,w12,w26,w159,w65],[w309,w14,w5,w0,w12,w26,w65],[w14,w5,w0,w12,w26,w65,w170],[w248,w14,w5,w0,w12,w26,w65],[w14,w5,w0,w3,w12,w26,w35,w65],[w14,w5,w0,w3,w12,w35,w65],[w14,w5,w0,w3,w26,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 500 [14977718830867647451,13312306088763045486,13248336503586551997,18352949610336334029,16991006034047477037,17493879469024267959,17757908694924171069,893056519446666301,4272858263640307214,8557928961283997175,14821603319084726028,1036042004300215235,15842516655718642101,7383197241874045798,18280895352472991547,7812668492911172157,17074883477520036831,4264024182034761592,4495373683706340063,3726581098846860903,17742775378873123807,6981427433172241469,3737777592514298847,14196255006509696108,4466308450271616850,16072972575180715707,3749200978580289681,5790718585062229552,5994621439411356756,16246502825413857324,10064272198886412992,3741203130526313387,13141722014009504224,13371714022735329207,991881984795947882,7473296298413867958,13669209041814308788,4519017867292556728,8891808132686182147,4281219961123167099,12805189098318881719,16075665106668303697,3205919986451921553,17598711387681471235,14684843161033165373,18175949416685388811,12949190195088847800,2446493890547834243,13123411377474744635,4464105869238924211,897306232759771091,4313390647670160192,3260033538551838464,15725991049894810591,15370798120506690321,8985771101121741751,9009399382086258958,4022242743215833213,16102568683360202755,1235]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w14,w5,w0,w3,w35,w65],[w300,w14,w5,w0,w3,w26,w65],[w14,w23,w5,w0,w3,w12,w65],[w14,w5,w0,w3,w12,w26,w65,w135],[w14,w5,w0,w3,w26,w65,w135],[w203,w14,w5,w0,w3,w26,w65],[w225,w0,w3,w12,w26,w65],[w5,w0,w166,w3,w12,w26,w65],[w5,w166,w3,w12,w26,w65],[w5,w191,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 409 [13737069087681278897,3115911171788445907,14356899127432044347,4464707561329067583,4466924178385008493,1856573176887065595,1153518624039844667,15266986217588069199,15266986133992586007,12623017585310947288,13131923969542075359,13636319383123124027,15267059582270637831,12913444935112146429,2279911112154685187,1229046970891415729,16074387558936046848,4268073188738535603,8485871810998305853,1153222904931813511,5184555704062524219,4014871972491981280,18099029882775123894,16110720695418432571,8606298377830644387,13238246681565613179,3802381434463088061,14066365367534909283,12950493011486433140,7261974642779670941,8207331375588277115,12365543233571471003,6648770958425562779,16361122539933933060,2188995770675364713,4157888654882812384,14318565973661973171,3595679441388177077,5886685659840338974,13130165232657132411,16400891221539269388,2189278185713232563,7358326218962616803,16419843000998356587,11181077907758255617,2158039732244392747,4315206981999780089,16577190456119539390,7681]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w5,w0,w3,w12,w322,w65],[w5,w0,w3,w226,w12,w65],[w5,w0,w3,w12,w26,w167],[w164,w5,w0,w3,w12,w35,w65],[w5,w0,w3,w323,w12,w26,w65],[w5,w0,w3,w12,w234,w26,w65],[w235,w5,w0,w3,w12,w26,w65],[w5,w0,w232,w3,w12,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 376 [729005804558171819,849785179003559451,13034277606619472308,1954110537024822833,16081828587861434910,16094772505366913441,1036746965997962834,12819019502198155747,189678050860741610,13209866857947981342,17429790817163272270,16068903248621448253,4463416883576439779,2179175627575394318,7202397109648034560,16100384696118951408,4675017962770400227,6070276219169120735,17358843769821335047,11185986256484064829,6155078551995031026,361162295482955883,12922294864944524104,12745750042996357255,12955083449925508595,7722382731651953593,4464105746365115179,13989203395936392,4071506104949407973,4358227127167989051,1957776571053677467,12913317345515346739,2158365652055210119,16178974813458396266,23121778336679296,13050054556538613986,6132592946681958588,4253746956007957819,9237361336701780959,454789205]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w405,w0,w3,w12,w26,w65],[w168,w5,w0,w3,w12,w26,w65],[w5,w0,w3,w406,w12,w26,w65],[w325,w5,w0,w3,w12,w26,w65],[w169,w5,w0,w3,w12,w26],[w348,w0,w3,w12,w26,w65],[w5,w0,w192,w3,w12,w26,w65],[w5,w192,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 339 [3358343978830470811,4664797592119319467,3935636892181470747,11185848676304039451,5816030267544124571,7739073651150232347,4224903851849526139,1973533975094802099,4371654055914308016,7722348147516325019,3760002984592501547,2169419137759785998,7350404246000874832,14108283300550532924,13065010906536522419,3723258063440531681,3948251356711600043,6800465562261632558,12817721616380606059,13592390541915337706,2002953720351830497,3581272940649263150,16374019423988488990,16839492401329976256,7054121088445062705,6140269074829295094,16529708055858308063,17452463665595555360,6248118542024305181,14318563771774580254,14655693292476192437,16302531138494276965,13971043874852445682,11399145149829596853,5901420140953556278,58725]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w5,w193,w3,w12,w26,w65],[w5,w0,w3,w12,w131,w26,w65],[w5,w0,w3,w131,w26,w65],[w5,w0,w326,w3,w12,w26,w65],[w5,w0,w326,w3,w26,w65],[w243,w5,w0,w3,w12,w35,w65],[w220,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 337 [2586081220758285099,2175773112873901870,3738745138991930923,16577287213148354206,1953985966194695761,11185986257081774559,6698310554458252255,3312031073730081503,18195632345015252460,6189010481330772029,7871718187433538403,5887889430892405221,16099493316599985678,3324750805984591331,6637797765212464095,16092785602269799391,1038717290831306690,7871717498726923763,6220986160330465509,5310810159494996494,12876831332057101211,17607955437578531510,2184726603252544573,4464550896633341563,4557072048024839471,5709990115713897443,14140729305329448028,1032155405152563430,16419882233782743526,6477266753487185240,4464564446361940149,5977366619353243644,2157472711717520667,17415614036278562635,1012891960153431869,9608431667785228059,10649076446246527416,16798034819662167086,16163052250412555825,16815931839409420689,26617941692641283]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w407,w5,w0,w3,w12,w26,w65],[w248,w5,w0,w12,w26,w170],[w5,w0,w3,w12,w35,w65,w170],[w203,w5,w0,w3,w12,w26,w170],[w5,w0,w3,w250,w12,w26,w65],[w194,w5,w0,w3,w12,w26,w65],[w220,w0,w12,w26,w65,w170],[w5,w0,w12,w26,w35,w65,w170]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 446 [12747352859828001596,5886686210682481462,4231896793981892534,13164271761295202995,16960806225705349134,7353285706064289995,13180081706423674380,12890179552113028760,16081845060420628494,57421862123092467,2159390117919678209,3661449675010443,1309966991434702593,3235806336578575,14114000823394480331,6737395002775953165,5132827239921213296,16072770784272006640,1945640800727564019,891924720328405424,899447860548209766,11004086775703455335,7977580194140219787,7451315218439987195,351108931025337211,12955364929169962626,13164783309895087049,8878564288420034226,3905468889092601779,8891930119306851411,5617051276097609476,7722332217322412848,5828778382362618731,17074954050626460443,12817151302931544934,18113481961554799289,4465868646243303907,17742887311156048095,16149533928068948045,2162271744011476625,350999425627786393,2202791903628955140,10381090302155395555,10444094382870204817,39326020709298332,580877356219162875,12738637737594723848,9237730904106897655,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w5,w0,w12,w35,w65,w170],[w300,w5,w0,w12,w26,w65,w170],[w23,w5,w0,w12,w65,w170],[w203,w5,w0,w12,w26,w170],[w5,w0,w250,w12,w26,w65,w170],[w194,w5,w0,w12,w26,w65,w170],[w248,w5,w0,w3,w12,w35,w65],[w248,w5,w0,w3,w12,w26,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 430 [12817150096063963553,351177059314900474,1156511811681143686,18130443363264234719,18138370979440168860,702572287219142717,13294711843579090958,5618808840931790335,17924412260515961008,17315760085311410253,13335608144812669199,8889278488334747342,583955989979495304,576666910996859824,16724269421691952590,18110369806576991744,10066081857711684488,930850994710938336,1012325719168940814,895821287254658150,893415370369023723,13892400591005416376,13378953584536766048,3939395867962485658,16073259329821863603,14270895357962354708,40618094049081264,3904896915296619622,17201950378472159417,13141721469574578993,12913697597893359543,351010312001998526,136228444333039627,14659412805807234870,16085581783683594375,13447756300330694595,12266473840484797556,4284958696699486011,4467491059988929595,8108515022285272857,2194290982605353951,899447843831485663,10058330804895924454,8052067585655484617,7137139092591380027,530345522099]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w248,w5,w0,w12,w26,w35,w65],[w248,w5,w0,w12,w35,w65],[w248,w300,w5,w0,w12,w26,w65],[w248,w23,w5,w0,w12,w65],[w248,w5,w0,w12,w26,w135],[w248,w54,w5,w0,w12,w26],[w5,w0,w3,w12,w327,w26,w65],[w5,w0,w12,w196,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 407 [29105588033521528,10716742700031938123,13302721772096108875,647120367618275022,9261045770789564424,14464303851374777567,8914799921345116080,13507162658569959355,5430654221982715383,16116777413442774202,11870024394327588273,3314570484297045215,5618746514990668902,9644664555325601889,15590771103472007966,465692108233882549,1060253353466612624,13294846807551872944,10353929177004292023,1492012026646530992,9261661981819930087,5410144215826980126,16139527268926272689,12891760130354640738,6973274682739461771,6972523053607968966,9362615043718082198,16121636190029396923,866958852859082516,8534859161312168968,8603542659430006,16695090733345071339,12682680473546878608,9585551311056398,43695258830839282,218572708556723892,3340741499879012355,16360484501119010939,6667066831911919187,16588232930902744628,16577286324090117680,8140512817]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w236,w5,w0,w12,w26,w65],[w5,w0,w3,w328,w12,w35,w65],[w281,w0,w3,w12,w26,w65],[w63,w5,w0,w3,w12,w26,w65],[w5,w0,w51,w3,w12,w26,w65],[w5,w0,w51,w12,w26,w65],[w62,w5,w0,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 341 [16108848659333798368,17970170937221206465,9535210611790875181,5765207740930712846,1953203370555483426,5789600569279691957,9231001549466637535,6365938218488779189,13929060706095839365,828270063728147611,12817723977217289233,1351445702130841780,3322267741708819995,16263827257787487455,3941126534667547585,13054645654191780019,7713676031790854625,17420942726398704398,1016523836132899869,13170431811502435179,1255408548626648561,1851764170823024956,3177800668299721968,805018482435124011,1960003934759668491,198207292401463326,506495794941009435,14974205639165177883,1355529745262914578,8154912686359043884,849785097300986635,8123575322539707147,17572814964525837515,1977294369528799094,5616592227378978606,16365548281559726898,6637732913664450703,13596574742116441627,207641563137180385,115995685350]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w23,w5,w0,w3,w12,w35,w65],[w23,w5,w0,w3,w35,w65],[w5,w0,w3,w12,w26,w35,w65,w135],[w5,w0,w3,w26,w35,w65,w135],[w203,w5,w0,w3,w12,w26,w35,w65],[w203,w5,w0,w3,w26,w35,w65],[w54,w5,w0,w3,w12,w35,w65],[w60,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 408 [13065173782896702037,6279389020231454204,14933408608046043216,17416012512338521329,1962948264115032397,17416229604084211483,3350679978644279885,1982232513998456859,16072096208723583205,16538715045764160036,16149384766089608736,4475186652276449713,2934557724701131232,18125781383736141023,8866597123650861960,9562470703827498267,18136247179615507641,13170434735349482061,16114433102926515083,5902243842727834404,6321848505989618616,5886686004990278523,13279069538277237944,5425443902046732219,9608636218312428475,10973947960450845624,7812770933848578379,4777744432662808763,8901613487913453687,818728403421870971,5887683441714332933,14955361383011590683,1948663504879858101,16148502751541250924,15154041572663025537,8870819659715333624,3128712199583537980,8887145174462940940,16479147914151467899,13279790974181788528,9766085992028096641,9277635691847386892,8081758235]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w60,w5,w0,w3,w12,w26],[w281,w0,w3,w12,w35,w65],[w5,w171,w0,w3,w12,w35,w65],[w63,w5,w0,w3,w12,w35,w65],[w5,w0,w51,w3,w12,w35,w65],[w5,w0,w51,w12,w35,w65],[w62,w5,w0,w3,w12,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 474 [895067388994423627,886096932127959915,13021545764517520607,13222837580270450872,13022360698368948404,8641153340188401144,16081821882034940875,16101938629411993570,13025221249700069059,4662505495293981409,954821255738476639,12741159265936641038,13596574742231682113,801107748375539888,7583486503683869643,18103937547387222843,1503986085376226271,18425382561249345461,4475446783772988237,2042929716090942018,2169500397629202190,6128214979155525643,795953832092872884,12745662899720076472,12806218497193275616,12806488849187981761,792856851697109793,13261723343575376052,2020932663127355580,16130800885752058079,12817452006577912529,15267072160933392609,3809793716943696313,16234902801248964084,1016515327379693339,12842924197511902431,17562007058272895187,16410394917400755196,849785165746871793,14630800781147311051,5781324447274965963,4288474906926100485,12483398603002601275,4297364169877756731,5616464209479726047,832263279716547507,14073172385486327692,14932684007526092684,14114770316746825215,13596574742147023800,12817733481538564272,4464119174259326128,17416472218752990105,5619987518378976077,16076567484158655475,4962690047233077540,279705927535162289,14627706020844330768,1969284633208308959,391036911363227675,17297789637148828660,16072817582238885133,3126031231614913,8985583814370331595,4463078860945702384,11767327139803946765,16264593580117921307,19568]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w62,w5,w0,w12,w35,w65],[w5,w0,w3,w12,w35,w65,w135],[w5,w0,w3,w35,w65,w135],[w203,w5,w0,w3,w12,w35,w65],[w203,w5,w0,w3,w35,w65],[w5,w0,w3,w12,w142,w35],[w60,w5,w0,w3,w12,w35,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 510 [12710580852166549264,17331062962176413180,17551617407991125069,17798711938589108541,12811359885852718157,17748931395143655184,4475431367623009549,12731883613641445841,13599946474450510268,18177899675353074544,13255305357730763853,2252955423188763617,18427124030930993086,1007438866558164253,7124689204444902436,14631064273938266570,5617991212158667531,18137046556522897156,13007671173188383053,3841007192490987003,11869980861991820283,14721131361859323066,5461823466403505338,14746118663149237720,4573295836812039391,13512264392005253570,13478142689030964191,1463101658479922107,12432038149616017911,15598151200111219935,13105396254630460341,4909579862114272651,3351716079109714098,5425927478781956020,11292263642979159876,17561570645577317876,13526566839772767309,18123651817311309455,5461946934094222559,16121492058893192123,12747602907424585347,4921102108308360699,5531740302978042955,4288751448122848331,7155650008532663159,17561180622360017848,8615180338692826189,5443256419534724488,13244044145788189643,5462017302950707124,13329843405121899771,849903844859806900,15905791166168943371,16139526794339799221,9785545678491974547,6772151470165685719,1971762016812555771,4304046838795412546,4319037738973336799,1016556041801159867,2160228932863904938,13959102421769772877,5616464483319336136,18200136582303517555,17713996226532990269,1246929769715203901,16095050904961867707,13282486895934944084,16264143241365245435,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w60,w5,w0,w3,w12,w35],[w5,w0,w307,w3,w12,w26,w65],[w5,w0,w408,w3,w12,w26,w65],[w5,w0,w3,w12,w26,w65,w409],[w300,w23,w5,w0,w3,w12,w65],[w300,w5,w0,w3,w26,w65,w135],[w203,w300,w5,w0,w3,w26,w65],[w227,w0,w3,w12,w26,w65],[w5,w0,w37,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 421 [2218879939497168780,6115823757712219915,454299877432970749,17394273561882416351,13101452710532556365,14415753630323617969,16203811790299037944,9293194925292189893,1984748349038121439,849785099968563979,4465377163693771531,15266950115358924617,14114762697474915827,13268975709286429108,12955083469108590257,16275758467506615993,13164222606568698290,3510193899202261430,13065706347618023091,7812754746854035889,12952659046248537883,3128641834386568137,3697932171991518059,12702322998755662645,13190563333116723633,908386387278215348,14445444748665074360,13077134765100069744,5900198960751030711,5616466039907488991,1969482267927321414,1017815859544293816,14524363945244600564,9834589853066950342,16121495008614747723,6128968887645746532,13021234412721257400,14526566587858120891,8902411080073443014,12704262085634625099,11177463413199848169,3302877903221549493,16144988309448826452,5930666010441948753,6365027191609249269,2308573962889716238,13128801183769879007,16093244817854311926,3099373944947889634,9778817487958907675,97155247572920]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w5,w37,w3,w12,w26,w65],[w5,w198,w3,w12,w26,w65],[w23,w227,w0,w3,w12,w65],[w23,w5,w0,w37,w3,w12,w65],[w23,w5,w37,w3,w12,w65],[w23,w5,w198,w0,w3,w12,w65],[w23,w5,w198,w3,w12,w65],[w23,w5,w0,w3,w12,w65,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 333 [16081830766969002786,3665681615140312545,3310679450113144502,64463618877326686,16721397182838933534,12878521089984398673,16532184211138677170,12746641965994155553,6127180286525309922,16725905180512953567,5617436653067058769,16302471970565936530,16586181412393189874,1046616182939689695,5617066141273851360,423998945254167910,3665681630017740576,18099400253944245753,11736129123698773176,6225346181229307978,1033669995184448773,16329522227907003362,16102143250405465601,602921500272359524,7268595759905133032,16077857138118692438,1952079489987336929,2162265028365401476,15567868537110454077,16529985200822693507,16293559616287165939,135879974612778499,877625621727886622,9261054561830100872,16481012676481121134,5414648935134153584,12858585928901047474,9833605095118048191,12819702532218010503,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w203,w23,w5,w0,w3,w12,w65],[w221,w0,w3,w12,w26,w65,w135],[w221,w0,w3,w12,w26,w65],[w410,w5,w0,w3,w12,w26,w65],[w5,w0,w385,w3,w12,w26,w65],[w203,w5,w0,w3,w12,w26,w135],[w5,w0,w388,w3,w12,w26,w65],[w5,w0,w381,w3,w12,w26,w65],[w203,w5,w0,w3,w12,w308,w65],[w5,w0,w3,w12,w308,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 480 [5619280996527888571,16770147652183374806,4748121179179998531,10067812878687367903,10431437675831016206,868327835352085449,13024631178304179435,13494277602134569165,13020122786831309243,4368039599392099483,15846793325873185513,5426473006504029403,17311266959932183263,3232260562290950377,6115802866880080347,7268604554432892401,13381256525692925109,13236851931624158153,14391172023245820599,13749153996570277552,13742381004927975359,12740314763661197542,12956220329823288510,13144235765855269837,893057096997843661,6272981345605745462,18090510193610090421,868327872541314551,4358212356090329932,13740704062458085609,16121556689715376334,13166422733816050260,13042088936611623886,2192104492389591885,3110715667992242956,894927128358925691,7785856296539618155,13742389904210714571,14823151444440632765,13117970619188032178,7261972052185690935,5617791274178735823,5510036831203976720,14893620231274805094,13890542181324738224,5461815991280253104,13496246755740347275,1046484055851142331,5443597729059800076,1006753218216823787,16275880734924491646,13222208189535216060,12738464648651390652,17561779316449837260,896435695088303421,4475312220205670840]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w203,w5,w0,w3,w12,w222,w65],[w5,w0,w3,w12,w222,w65],[w203,w54,w5,w0,w3,w12,w26],[w5,w0,w411,w3,w12,w26,w65],[w5,w0,w3,w12,w58,w26,w65],[w5,w0,w3,w329,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 982) (nx := stop_x_6) (decHints stop_P 306 [570563981453079730,1030058509289162864,14451697954055120055,16743684709493565312,17501619288314642624,18352696376567389725,1432013007821166381,5801164215857188480,1948966075881116085,14391172829418199054,7268676108785136048,10024615909504039055,15154039245427895193,4367150382688914936,13740488313470582939,16934432386320872790,7744919591266806635,13262543483357895451,1017815875311918270,12952982540393570783,2473209601055110089,15194981501997149163,1679263083158298456,9286510599535228127,17906564306260530399,8887039495190935117,8870714618540046264,16328711511386104453,13164785539346456384,1009654075718762174,12747356632833832280,9368738705841]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10)))) ++ (((stop_d_7_11 ++ (stop_d_7_12 ++ stop_d_7_13)) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))) ++ ((stop_d_7_17 ++ (stop_d_7_18 ++ stop_d_7_19)) ++ (stop_d_7_20 ++ (stop_d_7_21 ++ stop_d_7_22))))) ++ ((((stop_d_7_23 ++ stop_d_7_24) ++ (stop_d_7_25 ++ (stop_d_7_26 ++ stop_d_7_27))) ++ ((stop_d_7_28 ++ (stop_d_7_29 ++ stop_d_7_30)) ++ (stop_d_7_31 ++ (stop_d_7_32 ++ stop_d_7_33)))) ++ (((stop_d_7_34 ++ (stop_d_7_35 ++ stop_d_7_36)) ++ (stop_d_7_37 ++ (stop_d_7_38 ++ stop_d_7_39))) ++ ((stop_d_7_40 ++ (stop_d_7_41 ++ stop_d_7_42)) ++ (stop_d_7_43 ++ (stop_d_7_44 ++ stop_d_7_45))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_11 (LevelN_append stop_l_7_12 stop_l_7_13)) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))) (LevelN_append (LevelN_append stop_l_7_17 (LevelN_append stop_l_7_18 stop_l_7_19)) (LevelN_append stop_l_7_20 (LevelN_append stop_l_7_21 stop_l_7_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_23 stop_l_7_24) (LevelN_append stop_l_7_25 (LevelN_append stop_l_7_26 stop_l_7_27))) (LevelN_append (LevelN_append stop_l_7_28 (LevelN_append stop_l_7_29 stop_l_7_30)) (LevelN_append stop_l_7_31 (LevelN_append stop_l_7_32 stop_l_7_33)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_34 (LevelN_append stop_l_7_35 stop_l_7_36)) (LevelN_append stop_l_7_37 (LevelN_append stop_l_7_38 stop_l_7_39))) (LevelN_append (LevelN_append stop_l_7_40 (LevelN_append stop_l_7_41 stop_l_7_42)) (LevelN_append stop_l_7_43 (LevelN_append stop_l_7_44 stop_l_7_45))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 436 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w10,w0,w3,w12,w26,w65],[w44,w0,w3,w12,w26,w65],[w5,w19,w0,w3,w12,w26,w65],[w5,w0,w3,w80,w12,w26,w65],[w312,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 396 [1124508185699003291,11217229733995068090,17590835509022403472,17879022373554167570,8039892303628701841,17551375487735125748,5734199700205401812,547492964189888271,11599511426953378233,16413139641256489567,6878960063472925104,8066787232666120083,1005534049536562169,18003403732573699948,17460197340185792422,5704367958423592886,11316969304034473459,17699090520474621087,576302315211844877,11051285881009706655,12876849861521961343,13092723577356272313,6607332278378279138,6582961225817931566,16338884484741664310,13393950543753121264,12878853333257497426,12877958161210978993,13236610084968040946,17153632511656667959,3184826563463949867,793736820035879683,498751021552548255,4229642813571249671,4157732912688741454,18065550791341699295,16086350663904256242,12694357808899637088,1036588224014068482,2176785941864344803,3580611640312723071,9795337656536890126,11183348484602224864,16369233604407868063,16410850895424589299,1006048171028001200,13092723568850101199,2164383340818215138,6874994090332533222,684265902965908154,503440910]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w20,w5,w0,w3,w12,w26,w65],[w5,w303,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w13,w26,w65],[w21,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 425 [4349240751626665051,16094850179007688931,134927738136342529,8891514923490067714,13132529458814771052,17704427170791010999,1005908139896469005,410123606045699318,3652669072348659126,6925958661200112427,12729409740106050411,3657816162084239026,12698883655988555824,7984537760005077500,4335729676269609072,6561229377691687723,6799172042193186606,13619412124772285995,12876553481817551538,15705506739663914993,3168843772409379627,16336894776722553630,4277548783101532147,14249583506895475167,13119512429014937278,12972883361235990512,12876001061122326206,16210071406151196917,16210061582312783375,17565655103194906127,13695231356004154592,13597980335355796985,17489383623032037621,13042951647224655373,13501628041037935282,12877676702338584054,17487916174027436726,2157261464974127389,2440724627255844626,1161355529391578612,18211632349286113759,11681766932346602013,2440685102721332143,18384221220668046525,2530443762156176157,13099682976658305503,7744903103798620598,8893310869518496223,12953116444922465132,3142153007164666546,3112747372061146155,13054775277848703455,3133145599934902706,2174028186469392171,6561229377691679611,6799104971983957806,2158317917783928363,16365515011575917507,6630457533286784555,12916850793111221679,7707279568461480112,12613187451846373131,2247857784037022456,12500659]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w241,w5,w0,w3,w12,w26,w65],[w5,w318,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w26,w27,w65],[w36,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 410 [12953964097651883099,12915027367328462326,6246741968464853814,7760860981915410379,13637426733989743387,13172289401163007926,1005908190095061687,3967097035110593591,12996057800929920436,3128642105428958021,14059660461182249771,7762783746828233515,12949092936631151403,2159128093737564995,13000989372362907445,14163668124618268156,7812801001657008054,4348706185961910219,16302468674779556693,16508882446962783218,17358538659124819248,6796459076473710074,3337929689896024862,5801164215857200683,12876324728803252469,17506914462508322293,17658036353897657613,13043549668601975007,4331226007921709489,12693380947470621467,12877688538399897266,16508818901094964726,13775110611005780658,13042916012794538880,1969794811008340193,13796322119039115699,17417779170617963778,7052507694446287675,17661740397861817339,7052371052677765979,12806462401012019646,3581221638056952249,1979596888598503195,12805899648354082574,12817723316129701361,6566497526721198007,17704313532236913408,3124132214316578052,1969685964393185070,13002418851144709403,1953243356640047586,17658081223328575621,1968554136827361053]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w41,w5,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w26,w65,w85],[w5,w0,w3,w12,w26,w85],[w165,w5,w0,w3,w12,w26,w65],[w141,w5,w0,w3,w12,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 389 [13971721981800043461,5788061267066704835,17430521679988252446,9618314811576137501,4468181120016953573,12694273105612829410,5959077505417292546,5788565917956225067,9287983692255453198,16817277638406591774,13365435643948803826,11041716414304786359,3127235331615519199,3593638422472996534,16080953620219213501,16090933943766582385,8892190757266350209,8878879615049916174,8897802374533644767,4620120043131363148,2159699738083768374,8901637040644193160,13056462448532045691,1043682954158527990,13080625675866438603,10572120624261857718,5978901193329654107,10327591030210139967,17972549968744532894,3114228914676948818,16080974342295829087,16696729166274805297,4115712342813646320,17767228071345913279,2159636410090092829,13339095549582756761,16099079873221136863,16806480218003652241,12910466506976375746,12727699273886014962,12804495887294132450,10749946262239490482,8871687329322069902,17374309992998054686,12747351757969894955,4187773889275815858,11664054221068990086,5979627697555341492,1509525316155588219,3128642105428324841,17756037432579140459,11664265338287454749,41370487992]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w5,w0,w83,w3,w12,w26,w65],[w5,w0,w3,w12,w15,w26,w65],[w14,w5,w0,w3,w12,w26,w65],[w164,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 412 [6980364653736707243,2159955668970980291,12336263237966892970,5713577221528663407,17488720616021995778,17594396191580348411,2440924558957685860,2157294873184771568,10511128980080738086,16081345046349749745,18022830667976998561,122752905268736479,18121187141262422495,16083334349994635743,2157281302128281265,12817023035650540411,6898140171862138729,12817049590391578110,4738314553723576079,16374713725856432607,16374019260893293235,7052703115800949696,4277313665981604638,7358324071889515187,3941176559303561695,17294887940944441486,12746122760328076317,2163895374689537585,3183193578724408491,17488255548751063963,1161351227286457373,16134741543494533599,13959964634829960032,2160815086823080370,14928584070584721372,14036233188243791715,12336424783364410034,6858044541417209119,3687439557945110789,12619682044249586476,558195597415554549,4187771036363136502,2179357249589878262,5556861660531197135,16069790108582015843,2159988254376327121,7841293668087446445,15122871963329876447,2159954531203444847,17982625044790108942,17502018337211887133,16379061818701854221,2158969675648720721,4482184128945578862,2175773111626968747,17753717796302348124,6786982703153604315,136812265698426934,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w5,w0,w232,w3,w12,w26,w65],[w5,w0,w3,w12,w26,w159,w65],[w309,w5,w0,w3,w12,w26,w65],[w243,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 377 [23991729010791394,2477513912671666227,3482737547587554902,4266067694289107715,5887709295515558373,4242917576690229006,2157359523052369166,217070968005395323,9827106991631586176,16405394267636375126,12805187272214031139,11183494381891208017,14630821014117686771,16369230394550504203,2175492381298531826,13057780528130019807,16081860459219669217,5886685413013090273,2158946296024740272,12806462401012019983,3102446883905454521,1022332624554799333,1236151106105211675,5697635307767202066,12696498514987522899,13214998485921742000,6139762947723916924,5828138640625127907,3691880448454457184,16374028445596901275,16080980102906604785,8006826131716977905,5996808846056485347,4482175072311064499,13971043874843783906,7563043024436076021,16082607608488681701,16092828346852718769,64569172093196785]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w5,w0,w3,w12,w26,w65,w170],[w5,w0,w12,w26,w65,w170],[w248,w5,w0,w3,w12,w26,w65],[w248,w5,w0,w12,w26,w65],[w5,w0,w3,w328,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 372 [2203473179317321193,10649109386954898299,4518147394358557710,16135150747510066990,12862807732186383185,17563790000798773479,63997202890201885,9004862992167403747,8867040048818695803,4607709324296445726,3329622370670534446,2203279939983866651,206935307780193147,311276052395458225,9358334319157207519,206900270896048051,206888518263254514,207019760900237237,229717096776201015,7188564401690999675,16695607155112338987,7279615588641591136,7919996898897933851,8871697438343077455,18355404783252059678,16103600164471302970,7366395713479488641,16696593168371955151,3312118145687190320,8908170604901238672,891930481574522958,10932434749387989190,12676259090307260270,13238589678745747124,12695075665709899255,16153841011456213727,3311526433597127547,11192506369089633025,16293557667692368837,5959688570907467265,9808369856949641029,3311606861350408671,5899773997196051745,2237815904031334430,1359902029765770064,130223189588]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w5,w0,w3,w12,w26,w35,w65],[w5,w0,w3,w12,w35,w65],[w300,w5,w0,w3,w12,w26,w65],[w23,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 415 [1153152458069957810,1004532317501073471,15356741523619241933,13959383905618608560,2644265188990759347,12735248119423303864,13312449053386038448,13598725924821512881,15789052610013266108,2158642393396354544,16076618245844376510,16263372921000539922,2318773854683470640,1969219687408479735,16551060638557664539,1360035607922007936,1971821142258822654,8897738590150063387,1955175701927632411,6482052987371785595,3310376287223209327,17978237743672462642,18312163815943430073,12980182701422317434,17834781591267570097,9952381045156325661,2158844763860500063,2512865784323235725,17880098778131869174,3471710103048917549,1359908692475577055,11686266929359553018,15934544456678318815,18384501939731559893,1989213605380948781,12768513145228237723,17416294080730804449,12803963408368345901,4790438138624209335,5697067344982182692,17594597132966354735,5886686260385270029,12731883610688726194,13598708898537189564,17559811053197164732,3310292077586201885,5886685546644633408,17605465944653837023,6141873830116221741,16518143634297773979,3107018867965373937,13065034135189992159,4478742854276685393,5931819398094267360,18384220392003739173,6368616600766111626,16769467640716947935,9358573505654103552,6562553184988892752,1033591859434500831,8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w23,w5,w0,w3,w12,w65],[w5,w0,w3,w12,w26,w65,w135],[w203,w5,w0,w3,w12,w26,w65],[w5,w0,w3,w12,w26,w65,w389]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 349 [3311555241424641829,3314142310713974723,12767135477623227891,2242826707654771981,17439610114397045232,2644292411255168769,3593600908757341688,2159618818325846768,2159935477692620745,5777538332973985804,3310219253824630263,16203773970821847060,4364242822748642964,17456760954872042441,3593850428236444717,16107493485667622385,16697587630527658849,3101945631409880752,17734082416756318187,8892190814443134237,8930688603076615982,3908263298658918220,15072978555568729592,3312488982960087775,14233318481471634180,17723836832526205360,16135037421534221257,14919347957478246210,1043573071581242208,11830377574165363544,14136224959600007948,6814332777224167291,7416054725538603231,16952426352703695852,13238589816182218228,13126899947930355959,17849936268293381619,9360650473968496413,18379999054340690655,1454091359567008301,8902759839589928571,16695944532661467369,13186673384444476561,8900535749250563262,3322296545322978171,4502303363749146744,1016497460953069595,8899923994482736005,1424471326]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w54,w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 436) (nx := stop_x_7) (decHints stop_P 83 [16442062681947411401,1031415930855534821,16694934936634737375,9083183106166979409,12817260463485596649,6626305436896402942,1043700546260152549,8863901763561148896,16501802516400313055,16696284709540456368,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ stop_d_8_6) ++ (stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 stop_l_8_6) (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 40 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w5,w0,w3,w12,w26,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 40) (nx := stop_x_8) (decHints stop_P 54 [4324285652390612540,3409771578168909662,8355918462612128242,5751648058287256431,18397085697264908221,8926972560259890949,8892066297858093663,18176395000927419199,3421464492271172594,8119288]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 11601167966132023500
def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [14, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 2) (p1 := 18) (p2 := 22) (p3 := 30) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130426__k12

theorem PEqualNP.Outside.V_meta_130426__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11601167966132023500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11601167966132023500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130426__k12.upper, PEqualNP.Outside.V_meta_130426__k12.lower⟩
