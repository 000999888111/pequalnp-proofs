import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128237__k12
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
def w2 : Nat := 18446744069414584320
def w3 : Nat := 18374966859414961920
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18446462603027742720
def w6 : Nat := 14757170082422194176
def w7 : Nat := 9838263505978427528
def w8 : Nat := 8574984534393648896
def w9 : Nat := 2863311530
def w10 : Nat := 225176545447116
def w11 : Nat := 18446744072277895850
def w12 : Nat := 67555025218437360
def w13 : Nat := 14699973487531969536
def w14 : Nat := 18446744073692839680
def w15 : Nat := 18422818335611355050
def w16 : Nat := 14738254668489084040
def w17 : Nat := 47851476196393130
def w18 : Nat := 12249977906276641280
def w19 : Nat := 14703351238792891404
def w20 : Nat := 3435973836
def w21 : Nat := 17294086455919964160
def w22 : Nat := 6124988953138320640
def w23 : Nat := 18413248040372076424
def w24 : Nat := 11574427654092267680
def w25 : Nat := 4278255360
def w26 : Nat := 13889313184910721216
def w27 : Nat := 18446744070840669440
def w28 : Nat := 18446744072109465760
def w29 : Nat := 18446744073441177600
def w30 : Nat := 4042322160
def w31 : Nat := 4919131752989213764
def w32 : Nat := 5787213827046133840
def w33 : Nat := 18446744073456906480
def w34 : Nat := 18446744073692774400
def w35 : Nat := 3675217672255110912
def w36 : Nat := 868082074056920076
def w37 : Nat := 57421771435671756
def w38 : Nat := 14468034567615334600
def w39 : Nat := 4210752250
def w40 : Nat := 18378344610675883788
def w41 : Nat := 18422537230001766400
def w42 : Nat := 18422724877122972330
def w43 : Nat := 18442521884633399280
def w44 : Nat := 4294901760
def w45 : Nat := 12297641735351828480
def w46 : Nat := 18446744071411103488
def w47 : Nat := 17216886076613765802
def w48 : Nat := 18374686483949813760
def w49 : Nat := 71776119077928960
def w50 : Nat := 2459715994191571626
def w51 : Nat := 18378908608601456640
def w52 : Nat := 723401728380766730
def w53 : Nat := 48038393173158570
def w54 : Nat := 18085043209519168250
def w55 : Nat := 6148820867675914240
def w56 : Nat := 18446744072850505728
def w57 : Nat := 18432387754677305088
def w58 : Nat := 17510262536618963712
def w59 : Nat := 6872211557990727680
def w60 : Nat := 70369817935872250
def w61 : Nat := 1080880403494997760
def w62 : Nat := 1085086035472220160
def w63 : Nat := 18014673391583296000
def w64 : Nat := 9857404096456984780
def w65 : Nat := 17361376567555522560
def w66 : Nat := 14738029784001413120
def w67 : Nat := 1085102592520617984
def w68 : Nat := 4289396650
def w69 : Nat := 71777214289019050
def w70 : Nat := 10127624197330734220
def w71 : Nat := 14703126886881165312
def w72 : Nat := 3684788551609941930
def w73 : Nat := 6872316418017198080
def w74 : Nat := 9871759537017454592
def w75 : Nat := 5497853135693827148
def w76 : Nat := 18446463633819894000
def w77 : Nat := 18084767257870336000
def w78 : Nat := 18446744069425725610
def w79 : Nat := 14770906264011328764
def w80 : Nat := 18374966855992357632
def w81 : Nat := 18374966859428331468
def w82 : Nat := 14450019894223751304
def w83 : Nat := 11596945995831746800
def w84 : Nat := 8286749760128316160
def w85 : Nat := 14738179901698377864
def w86 : Nat := 14757395258954271744
def w87 : Nat := 18446744073703980970
def w88 : Nat := 18374966859426103210
def w89 : Nat := 14770681912099602672
def w90 : Nat := 281105609588650
def w91 : Nat := 17361641479790960800
def w92 : Nat := 14757395257822316680
def w93 : Nat := 1152657617521213440
def w94 : Nat := 6845575888801652480
def w95 : Nat := 17339123139398922400
def w96 : Nat := 8102099357864587376
def w97 : Nat := 18412967080791375872
def w98 : Nat := 18446744071705233544
def w99 : Nat := 3472540227093983472
def w100 : Nat := 18446639212082995360
def w101 : Nat := 17072196900484849824
def w102 : Nat := 18446744073451663520
def w103 : Nat := 14719114078010526788
def w104 : Nat := 12321755117702348800
def w105 : Nat := 18374966857988876800
def w106 : Nat := 2868554490
def w107 : Nat := 17361641481122672640
def w108 : Nat := 12252792698994076170
def w109 : Nat := 18446744069430313200
def w110 : Nat := 12320347724212513530
def w111 : Nat := 17361641480329887744
def w112 : Nat := 18062524867779689130
def w113 : Nat := 3684563667122271010
def w114 : Nat := 12297829379620864170
def w115 : Nat := 18420003542893920160
def w116 : Nat := 18446744072266754560
def w117 : Nat := 18229710309516177648
def w118 : Nat := 13474975696904305408
def w119 : Nat := 6510615555426900570
def w120 : Nat := 6172840429334713770
def w121 : Nat := 14699973487540882568
def w122 : Nat := 2497847057451721386
def w123 : Nat := 768438411859724970
def w124 : Nat := 5832250510525092080
def w125 : Nat := 17361641478443520080
def w126 : Nat := 12297829382461893120
def w127 : Nat := 18446742978492890880
def w128 : Nat := 9799982325021313024
def w129 : Nat := 3617229403222899450
def w130 : Nat := 17940362863843014904
def w131 : Nat := 12658122850304700330
def w132 : Nat := 12297829383899119530
def w133 : Nat := 14721365912184474700
def w134 : Nat := 14467813806296268800
def w135 : Nat := 14702225321705917448
def w136 : Nat := 14739380585576057996
def w137 : Nat := 4539697694678990592
def w138 : Nat := 14757395258963184776
def w139 : Nat := 18378064183671128064
def w140 : Nat := 14757395258955058188
def w141 : Nat := 14699973487532755980
def w142 : Nat := 13892690936171643084
def w143 : Nat := 2290649224
def w144 : Nat := 3526372316402430192
def w145 : Nat := 12610271374108307200
def w146 : Nat := 4957412933946328268
def w147 : Nat := 18446744072837188608
def w148 : Nat := 6148914691230946560
def w149 : Nat := 12297829380182385186
def w150 : Nat := 17361641477111808240
def w151 : Nat := 922126094231669964
def w152 : Nat := 14771675935032475648
def w153 : Nat := 14757320200119158920
def w154 : Nat := 14757170374479970372
def w155 : Nat := 13889326430589865164
def w156 : Nat := 9259626012575059148
def w157 : Nat := 12731870419501494448
def w158 : Nat := 14754017507706719424
def w159 : Nat := 11141290
def w160 : Nat := 11577242446809702570
def w161 : Nat := 18446744070762025040
def w162 : Nat := 1083695196212432650
def w163 : Nat := 18446744072648442048
def w164 : Nat := 18374966856562791680
def w165 : Nat := 18446744069666246400
def w166 : Nat := 12297829383820475130
def w167 : Nat := 12297829379778152970
def w168 : Nat := 18374966859430690800
def w169 : Nat := 17361641477904543792
def w170 : Nat := 9871759539310332074
def w171 : Nat := 8574984536686526378
def w172 : Nat := 9291067801709084912
def w173 : Nat := 18446744072846049280
def w174 : Nat := 18446744072837922816
def w175 : Nat := 224884487670920
def w176 : Nat := 5497769246392582144
def w177 : Nat := 14757311369666396288
def w178 : Nat := 18446744072098979840
def w179 : Nat := 18446744069425070240
def w180 : Nat := 11574511543393512684
def w181 : Nat := 14701099404618943492
def w182 : Nat := 18446744073525064960
def w183 : Nat := 18414373957459050380
def w184 : Nat := 18446744070756782080
def w185 : Nat := 12317532931495078640
def w186 : Nat := 18422593451123684130
def w187 : Nat := 14467963923993233544
def w188 : Nat := 224351911726092
def w189 : Nat := 67779377130163452
def w190 : Nat := 17197820544983690922
def w191 : Nat := 14699974363705298124
def w192 : Nat := 18446744070559908932
def w193 : Nat := 11529390970613309440
def w194 : Nat := 18377781652132396810
def w195 : Nat := 17654379923751630080
def w196 : Nat := 5764695485306654720
def w197 : Nat := 18397485201154441040
def w198 : Nat := 2852170240
def w199 : Nat := 71777214293606640
def w200 : Nat := 17316604797659443280
def w201 : Nat := 18374966859163299840
def w202 : Nat := 12259548201515919906
def w203 : Nat := 12295014589755599520
def w204 : Nat := 6147507294877799760
def w205 : Nat := 4293984240
def w206 : Nat := 15728880
def w207 : Nat := 18446744073491510016
def w208 : Nat := 12297829382304604320
def w209 : Nat := 18374966855388368640
def w210 : Nat := 187647121205930
def w211 : Nat := 12321755120565660330
def w212 : Nat := 18446744073701687296
def w213 : Nat := 18423850777030077098
def w214 : Nat := 18446744073693560832
def w215 : Nat := 17198871678100089514
def w216 : Nat := 2495744791218924202
def w217 : Nat := 17940089119807373312
def w218 : Nat := 8584554829632927522
def w219 : Nat := 14766740961777025194
def w220 : Nat := 3689573991001008810
def w221 : Nat := 14757170082994891434
def w222 : Nat := 4008618666
def w223 : Nat := 18446744069987281578
def w224 : Nat := 3963228146148325120
def w225 : Nat := 19365474966228172
def w226 : Nat := 17361641481133158560
def w227 : Nat := 6849693559848632320
def w228 : Nat := 1148435428713435120
def w229 : Nat := 18062249259728240640
def w230 : Nat := 54268372086475980
def w231 : Nat := 4289374890
def w232 : Nat := 8608349214746279936
def w233 : Nat := 4899991162510656512
def w234 : Nat := 16927600444109941482
def w235 : Nat := 3038287259199220266
def w236 : Nat := 13835269164735971328
def w237 : Nat := 14757395258765525184
def w238 : Nat := 18394107449893519172
def w239 : Nat := 45036683478958240
def w240 : Nat := 2694881440
def w241 : Nat := 3368601800
def w242 : Nat := 18446744069583014410
def w243 : Nat := 22518341739479120
def w244 : Nat := 1347440720
def w245 : Nat := 18379188984066604800
def w246 : Nat := 17341937932116357290
def w247 : Nat := 723578337436019370
def w248 : Nat := 11574438692158220970
def w249 : Nat := 18084954904991541930
def w250 : Nat := 12659524727630441130
def w251 : Nat := 17294102948594384640
def w252 : Nat := 17721934948970067440
def w253 : Nat := 12321567108377804800
def w254 : Nat := 1426085120
def w255 : Nat := 18429010879589711808
def w256 : Nat := 18446744072277852160
def w257 : Nat := 9838338564826909900
def w258 : Nat := 18446744070846218240
def w259 : Nat := 11719107999768421026
def w260 : Nat := 18446744073456844800
def w261 : Nat := 14757395256676992068
def w262 : Nat := 18446744069616700428
def w263 : Nat := 12316969972951591662
def w264 : Nat := 18446744069667225600
def w265 : Nat := 17361641481340517628
def w266 : Nat := 18446744069427953868
def w267 : Nat := 14757395255733783564
def w268 : Nat := 4026593280
def w269 : Nat := 6148914691152302160
def w270 : Nat := 12297829383618359022
def w271 : Nat := 1145324612
def w272 : Nat := 3233857728
def w273 : Nat := 3422604288
def w274 : Nat := 13369548
def w275 : Nat := 1152640029898506240
def w276 : Nat := 14757395255545037004
def w277 : Nat := 18229723555195321596
def w278 : Nat := 18432388630850633676
def w279 : Nat := 3674993371882992384
def w280 : Nat := 18446687779573189836
def w281 : Nat := 18446727516610621680
def w282 : Nat := 14757432788391882478
def w283 : Nat := 2459565876494606882
def w284 : Nat := 14770822649587990768
def w285 : Nat := 9155676271865263872
def w286 : Nat := 14974203846565036032
def w287 : Nat := 2292877482
def w288 : Nat := 18432238221095892736
def w289 : Nat := 3689573990428311552
def w290 : Nat := 1085102592318504960
def w291 : Nat := 17361641477096079360
def w292 : Nat := 8594124832814429952
def w293 : Nat := 3689573991286243242
def w294 : Nat := 71777214293475498
def w295 : Nat := 3675217672257339306
def w296 : Nat := 3612725459997096618
def w297 : Nat := 6510516212833320960
def w298 : Nat := 6510615553911029760
def w299 : Nat := 17197745778192984746
def w300 : Nat := 9151454082924314368
def w301 : Nat := 3675218256370663304
def w302 : Nat := 17866052336102733808
def w303 : Nat := 5479838462302243852
def w304 : Nat := 4551519824092217130
def w305 : Nat := 18441958634032136106
def w306 : Nat := 18446744073423202986
def w307 : Nat := 66991774617174186
def w308 : Nat := 18384537738769792938
def w309 : Nat := 13522901939891404714
def w310 : Nat := 8606510212828919664
def w311 : Nat := 9869789184413698296
def w312 : Nat := 8608480567723325184
def w313 : Nat := 14736002834315136128
def w314 : Nat := 6872316418185628170
def w315 : Nat := 14411738713266636800
def w316 : Nat := 3673304496252531450
def w317 : Nat := 18084822448200102450
def w318 : Nat := 10145638870722317516
def w319 : Nat := 14717988160923552832
def w320 : Nat := 14757395257889688716
def w321 : Nat := 15875430926332779600
def w322 : Nat := 10091594850547567628
def w323 : Nat := 14757395257813403648
def w324 : Nat := 14757395258958728260
def w325 : Nat := 913681716079365294
def w326 : Nat := 6124988956001632170
def w327 : Nat := 14757395257826773196
def w328 : Nat := 6124988955838445040
def w329 : Nat := 3746770585886794410
def w330 : Nat := 14699973487536426052
def w331 : Nat := 17294086456098880170
def w332 : Nat := 45786593358949034
def w333 : Nat := 935637099275357436
def w334 : Nat := 17578661999636706048
def w335 : Nat := 9839389423065401484
def w336 : Nat := 9856278179370010824
def w337 : Nat := 10126498280243760264
def w338 : Nat := 9838263506045799564
def w339 : Nat := 9838263507056380104
def w340 : Nat := 14699973487544552640
def w341 : Nat := 9838263505982884044
def w342 : Nat := 9838263507119295624
def w343 : Nat := 17294086456134663372
def w344 : Nat := 1152657617772875520
def w345 : Nat := 14757170907055915200
def w346 : Nat := 9802234159195260936
def w347 : Nat := 2495595223277773474
def w348 : Nat := 3675068138673698560
def w349 : Nat := 18446744071570489472
def w350 : Nat := 9259542123273814144
def w351 : Nat := 280959580700552
def w352 : Nat := 4287168392
def w353 : Nat := 18374966859423874952
def w354 : Nat := 18374966857133225728
def w355 : Nat := 4629771061636907072
def w356 : Nat := 18446744070555452416
def w357 : Nat := 1280068684
def w358 : Nat := 14757395257687572608
def w359 : Nat := 220761319065800
def w360 : Nat := 18446744072783186120
def w361 : Nat := 345656545701004492
def w362 : Nat := 18446744073608952320
def w363 : Nat := 18446744069430968570
def w364 : Nat := 14757395255599039492
def w365 : Nat := 14178673876263027908
def w366 : Nat := 14901859258551110154
def w367 : Nat := 15914683491453522000
def w368 : Nat := 17207315197258934784
def w369 : Nat := 18446744072846101640
def w370 : Nat := 3431517320
def w371 : Nat := 12297829379609766570
def w372 : Nat := 12297829383904668330
def w373 : Nat := 2295105740
def w374 : Nat := 14757395256672535552
def w375 : Nat := 15982242639840564480
def w376 : Nat := 14738254084373531648
def w377 : Nat := 18398892232440938240
def w378 : Nat := 12250071364765024000
def w379 : Nat := 12249978636421081770
def w380 : Nat := 17361641481306831610
def w381 : Nat := 12587190073825341102
def w382 : Nat := 12321754755499010730
def w383 : Nat := 18446744072635858944
def w384 : Nat := 57646071807790284
def w385 : Nat := 4279041804
def w386 : Nat := 67818908009165040
def w387 : Nat := 17361641477096141040
def w388 : Nat := 18226345803934399728
def w389 : Nat := 14757394382794312704
def w390 : Nat := 868294004923223244
def w391 : Nat := 18446744070223098096
def w392 : Nat := 4291624704
def w393 : Nat := 18446744070270287616
def w394 : Nat := 18216198479838769152
def w395 : Nat := 3688729501932519408
def w396 : Nat := 14973359357260730112
def w397 : Nat := 3689573991236825328
def w398 : Nat := 14757170083230707952
def w399 : Nat := 3689573991284014848
def w400 : Nat := 14757170083277897472
def w401 : Nat := 202116108
def w402 : Nat := 214699212
def w403 : Nat := 3423390732
def w404 : Nat := 13421772
def w405 : Nat := 14757395258752942080
def w406 : Nat := 18446744072837975052
def w407 : Nat := 14703351187253283840
def w408 : Nat := 14718964544429114436
def w409 : Nat := 18446744069425769130
def w410 : Nat := 14757395258954219520
def w411 : Nat := 14699973487545338880
def w412 : Nat := 17307597460963651632
def w413 : Nat := 12297818344407081120
def w414 : Nat := 18446744009285042160
def w415 : Nat := 1030792151280
def w416 : Nat := 264913582878960
def w417 : Nat := 2449995581255328256
def w418 : Nat := 17361641479959390890
def w419 : Nat := 14771526401451098112
def w420 : Nat := 2449995583548205738
def w421 : Nat := 4899916398015021056
def w422 : Nat := 18085043205308416000
def w423 : Nat := 13527687379282471594
def w424 : Nat := 18085043208171727530
def w425 : Nat := 12659530246579202730
def w426 : Nat := 3472549057546746104
def w427 : Nat := 18446744073449566336
def w428 : Nat := 9757796331596458
def w429 : Nat := 33776992910311424
def w430 : Nat := 8608480565726806016
def w431 : Nat := 71777214277877760
def w432 : Nat := 9155536569599197184
def w433 : Nat := 6148914689804861440
def w434 : Nat := 17063189014033244160
def w435 : Nat := 11529475409670368460
def w436 : Nat := 14721141285394841600
def w437 : Nat := 224626789633100
def w438 : Nat := 14766177968873799840
def w439 : Nat := 45261310268591340
def w440 : Nat := 18446744073535550880
def w441 : Nat := 18446744073703301280
def w442 : Nat := 72057589753487520
def w443 : Nat := 14699973487536950348
def w444 : Nat := 18374686483956039680
def w445 : Nat := 14757170082961203360
def w446 : Nat := 225179240295660
def w447 : Nat := 99342593579610
def w448 : Nat := 1515870810
def w449 : Nat := 18446744069953593504
def w450 : Nat := 6872316419611033600
def w451 : Nat := 18430981479305052160
def w452 : Nat := 14483294930018959360
def w453 : Nat := 18446744070337345280
def w454 : Nat := 18446462602101391360
def w455 : Nat := 18446744073693102080
def w456 : Nat := 14699973487545076936
def w457 : Nat := 18374686483966197760
def w458 : Nat := 18374686483966262010
def w459 : Nat := 16448250
def w460 : Nat := 18085043209502720000
def w461 : Nat := 14702000986974060544
def w462 : Nat := 224334731856904
def w463 : Nat := 3675780665158336266
def w464 : Nat := 18377557317400539906
def w465 : Nat := 14739155683908517888
def w466 : Nat := 224901667540108
def w467 : Nat := 14761674025647997008
def w468 : Nat := 22743243407019228
def w469 : Nat := 18446744072644247680
def w470 : Nat := 18228319496026193920
def w471 : Nat := 14956172891002961920
def w472 : Nat := 18413247456256524032
def w473 : Nat := 3708714288844636160
def w474 : Nat := 17361641480325742720
def w475 : Nat := 1085102592520358920
def w476 : Nat := 18446462602164305920
def w477 : Nat := 18446518897158533922
def w478 : Nat := 14757170082417737728
def w479 : Nat := 225176545447048
def w480 : Nat := 17076700843710652656
def w481 : Nat := 11597029610255084796
def w482 : Nat := 18446462600327659520
def w483 : Nat := 13889313185045727436
def w484 : Nat := 17361376567724277760
def w485 : Nat := 16208632015332876528
def w486 : Nat := 18446744069699818752
def w487 : Nat := 17361641480868896928
def w488 : Nat := 18374966859129727488
def w489 : Nat := 14699749187168763904
def w490 : Nat := 224300372118664
def w491 : Nat := 18374742559053984546
def w492 : Nat := 17361641480599392336
def w493 : Nat := 13835269164879104136
def w494 : Nat := 17361641481301588650
def w495 : Nat := 18446744070840931588
def w496 : Nat := 68679890022432768
def w497 : Nat := 18134306853782945792
def w498 : Nat := 2459790760982277802
def w499 : Nat := 18229499203283595504
def w500 : Nat := 2516987355872502442
def w501 : Nat := 18446744073122370816
def w502 : Nat := 18446744072244207776
def w503 : Nat := 18446744073642504192
def w504 : Nat := 18446744070219952128
def w505 : Nat := 17361641481135255552
def w506 : Nat := 17361641480333033712
def w507 : Nat := 14757170082425340144
def w508 : Nat := 17216886076580077728
def w509 : Nat := 14771526401454244080
def w510 : Nat := 18062304381338530338
def w511 : Nat := 225176561175804
def w512 : Nat := 12297904441153088748
def w513 : Nat := 72001514665725180
def w514 : Nat := 12297829381327709798
def w515 : Nat := 17361641478106659900
def w516 : Nat := 18374966856005727180
def w517 : Nat := 14449799407782592512
def w518 : Nat := 220486441158792
def w519 : Nat := 6148820867854827520
def w520 : Nat := 14757395258896074888
def w521 : Nat := 18446462602938286080
def w522 : Nat := 18446650250059492010
def w523 : Nat := 187647300119210
def w524 : Nat := 17198684030978883584
def w525 : Nat := 15950905458930024448
def w526 : Nat := 18446744070555714564
def w527 : Nat := 18378344559136276224
def w528 : Nat := 3743617185956757504
def w529 : Nat := 18446462602156179456
def w530 : Nat := 14757170082409611264
def w531 : Nat := 225176545446924
def w532 : Nat := 12297829382309847280
def w533 : Nat := 14699749187160637440
def w534 : Nat := 224300372118540
def w535 : Nat := 18446744073451643040
def w536 : Nat := 13891573815177693384
def w537 : Nat := 4042980090
def w538 : Nat := 14757395258963167368
def w539 : Nat := 17361641481133138080
def w540 : Nat := 1085102592570821130
def w541 : Nat := 12659530246663088810
def w542 : Nat := 11574427654092925610
def w543 : Nat := 13889313184911510732
def w544 : Nat := 18410996206198128512
def w545 : Nat := 18446744071301001328
def w546 : Nat := 18446744071696320512
def w547 : Nat := 17330115802703130752
def w548 : Nat := 1083132237668945672
def w549 : Nat := 18446744069423497352
def w550 : Nat := 9871608910517829632
def w551 : Nat := 17908837185407744136
def w552 : Nat := 10342674360942759816
def w553 : Nat := 17940239237504338056
def w554 : Nat := 10344636989198796936
def w555 : Nat := 8608480567613223024
def w556 : Nat := 9838263507864844536
def w557 : Nat := 18413117198488340616
def w558 : Nat := 9871759028214794376
def w559 : Nat := 9838263507974946696
def w560 : Nat := 9838263507982715016
def w561 : Nat := 18446744070492536896
def w562 : Nat := 5714786453487026176
def w563 : Nat := 18446744072378953904
def w564 : Nat := 4282711876
def w565 : Nat := 18446744069419040836
def w566 : Nat := 18446744072551971584
def w567 : Nat := 4966983229185606894
def w568 : Nat := 17601461820663854148
def w569 : Nat := 13524516048731159472
def w570 : Nat := 4968672104816067828
def w571 : Nat := 5711777382218878788
def w572 : Nat := 17650807902529930308
def w573 : Nat := 5714861512335508548
def w574 : Nat := 13527612320535064752
def w575 : Nat := 4919131755953583348
def w576 : Nat := 18393901841219077188
def w577 : Nat := 4971767573646361668
def w578 : Nat := 13527612320708082432
def w579 : Nat := 4919131756126601028
def w580 : Nat := 4919131756138808388
def w581 : Nat := 83889301245004
def w582 : Nat := 18446744070694653004
def w583 : Nat := 5533882482476993740
def w584 : Nat := 4288741280
def w585 : Nat := 9280934547926319308
def w586 : Nat := 18446744071008444160
def w587 : Nat := 18374966857821102080
def w588 : Nat := 18446744073703325600
def w589 : Nat := 1593859840
def w590 : Nat := 71777214288363680
def w591 : Nat := 18446462601427681280
def w592 : Nat := 1600061440
def w593 : Nat := 14757395256811736140
def w594 : Nat := 6848390681519087370
def w595 : Nat := 17699416607230588320
def w596 : Nat := 17050888365133589664
def w597 : Nat := 11595820078744772844
def w598 : Nat := 2315026818062655648
def w599 : Nat := 11574427655372336364
def w600 : Nat := 18419899089289257120
def w601 : Nat := 11601167776886005920
def w602 : Nat := 6872316419611057920
def w603 : Nat := 11574427655686127520
def w604 : Nat := 11574427655692329120
def w605 : Nat := 5835065303242526970
def w606 : Nat := 18037191733322775120
def w607 : Nat := 18431262713763659720
def w608 : Nat := 56295854348697800
def w609 : Nat := 3978648796731473920
def w610 : Nat := 18028747355170470450
def w611 : Nat := 18085043206150566450
def w612 : Nat := 432064089351454720
def w613 : Nat := 18376093858833694720
def w614 : Nat := 289581452671372492
def w615 : Nat := 4194368000
def w616 : Nat := 18374966859431346170
def w617 : Nat := 16384250
def w618 : Nat := 18374966855220593920
def w619 : Nat := 4210688000
def w620 : Nat := 18446462598817054720
def w621 : Nat := 70644695842880250
def w622 : Nat := 18014674465325120250
def w623 : Nat := 18085043209502784000
def w624 : Nat := 18085043205324800250
def w625 : Nat := 18085043205308480250
def w626 : Nat := 18446744072715814084
def w627 : Nat := 3301229764
def w628 : Nat := 4278910730
def w629 : Nat := 633891319966337228
def w630 : Nat := 14757395255666411528
def w631 : Nat := 14846905667382070794
def w632 : Nat := 778571665642490574
def w633 : Nat := 723401731681996494
def w634 : Nat := 18377512271783528970
def w635 : Nat := 792363097690933770
def w636 : Nat := 17723342345312728320
def w637 : Nat := 723401732491247370
def w638 : Nat := 723401732507240970
def w639 : Nat := 18446744071772605580
def w640 : Nat := 2358021260
def w641 : Nat := 4283498320
def w642 : Nat := 18446744069419827280
def w643 : Nat := 4669178159680995532
def w644 : Nat := 18446744072350641920
def w645 : Nat := 14757395256609620032
def w646 : Nat := 5787213829909445370
def w647 : Nat := 5826620925090222300
def w648 : Nat := 1157513409031327824
def w649 : Nat := 5787213829404155100
def w650 : Nat := 18397292786619535440
def w651 : Nat := 5836471947981967440
def w652 : Nat := 12659530246651948800
def w653 : Nat := 5787213829982191440
def w654 : Nat := 5787213829993615440
def w655 : Nat := 18446744070568821964
def w656 : Nat := 1154237644
def w657 : Nat := 18446744070772510960
def w658 : Nat := 14757395256685905100
def w659 : Nat := 6196766166001254570
def w660 : Nat := 16915778314696714944
def w661 : Nat := 12541590431802895884
def w662 : Nat := 2450145114836740608
def w663 : Nat := 12249977907430878924
def w664 : Nat := 6192543978356758000
def w665 : Nat := 18082139425079339520
def w666 : Nat := 12614488001201809920
def w667 : Nat := 6196766167348039920
def w668 : Nat := 12249977907634567920
def w669 : Nat := 12249977907719416320
def w670 : Nat := 17555862178641408930
def w671 : Nat := 13871298511519137920
def w672 : Nat := 18228597638108347640
def w673 : Nat := 866956156969946120
def w674 : Nat := 3490342969619263600
def w675 : Nat := 3708432819026329600
def w676 : Nat := 18422818332179837730
def w677 : Nat := 1128731879691390890
def w678 : Nat := 886096747448503372
def w679 : Nat := 1083959766197927850
def w680 : Nat := 17339139675023015850
def w681 : Nat := 18422818335359037600
def w682 : Nat := 18422818331574275850
def w683 : Nat := 14757395255536123972
def w684 : Nat := 18422818331322023850
def w685 : Nat := 18446744072841645124
def w686 : Nat := 3427060804
def w687 : Nat := 904111420840086668
def w688 : Nat := 18446744073446420560
def w689 : Nat := 14757395255540580488
def w690 : Nat := 13901135314323947754
def w691 : Nat := 9570879354831018
def w692 : Nat := 47851479623453934
def w693 : Nat := 17364192047467724970
def w694 : Nat := 1130122761900851370
def w695 : Nat := 18398892597261168720
def w696 : Nat := 47851480228229370
def w697 : Nat := 47851480480153770
def w698 : Nat := 18446744071709690060
def w699 : Nat := 18446744072114708720
def w700 : Nat := 17361641478438277120
def w701 : Nat := 18446744073540793840
def w702 : Nat := 2700124400
def w703 : Nat := 1085102592402392320
def w704 : Nat := 18446462600158904320
def w705 : Nat := 2868838400
def w706 : Nat := 15402545749803718080
def w707 : Nat := 6704836252929907980
def w708 : Nat := 1225072557418370304
def w709 : Nat := 6124988955433426380
def w710 : Nat := 17721757996317431040
def w711 : Nat := 6849787018337015040
def w712 : Nat := 12321755120402473200
def w713 : Nat := 6124988956007159040
def w714 : Nat := 18446744070559943884
def w715 : Nat := 1145359564
def w716 : Nat := 10127482910086532108
def w717 : Nat := 18446744070762066160
def w718 : Nat := 4289396480
def w719 : Nat := 9857254562875572428
def w720 : Nat := 18446744070840712960
def w721 : Nat := 14757395257822281728
def w722 : Nat := 16927554084232937664
def w723 : Nat := 12587011257156897804
def w724 : Nat := 17197782431443897344
def w725 : Nat := 12316782909945938124
def w726 : Nat := 12297641736497188044
def w727 : Nat := 18062513142518968320
def w728 : Nat := 6147694899049332720
def w729 : Nat := 12320160764286075120
def w730 : Nat := 12657946198299774720
def w731 : Nat := 6149102338273505520
def w732 : Nat := 12297641736699310320
def w733 : Nat := 6149102338352152320
def w734 : Nat := 12297641736777957120
def w735 : Nat := 18446744071705251020
def w736 : Nat := 2290666700
def w737 : Nat := 5497782492071726092
def w738 : Nat := 18446744072109486320
def w739 : Nat := 14719113785952750592
def w740 : Nat := 4283825920
def w741 : Nat := 4957338167155622092
def w742 : Nat := 18446744072266776320
def w743 : Nat := 14757395256676974592
def w744 : Nat := 15408433634571829440
def w745 : Nat := 6727546665606908940
def w746 : Nat := 15948877959487933440
def w747 : Nat := 6187102340690804940
def w748 : Nat := 6148820869966580940
def w749 : Nat := 17678299799219466240
def w750 : Nat := 12295108391841366000
def w751 : Nat := 6193857894752256240
def w752 : Nat := 6869413300897386240
def w753 : Nat := 12297923205865206000
def w754 : Nat := 6148820870370816240
def w755 : Nat := 12297923206022496000
def w756 : Nat := 6148820870528106240
def w757 : Nat := 4557430888445127210
def w758 : Nat := 17578661998288347810
def w759 : Nat := 18389322300846680610
def w760 : Nat := 1152657617700129450
def w761 : Nat := 18442521883202071200
def w762 : Nat := 18379189047064701450
def w763 : Nat := 17365863668866785450
def w764 : Nat := 1085367506069793450
def w765 : Nat := 17361658036889889450
def w766 : Nat := 868082075134872652
def w767 : Nat := 72057589754145450
def w768 : Nat := 18374967953205537450
def w769 : Nat := 57421772576539852
def w770 : Nat := 13889313185045465288
def w771 : Nat := 17294086456087738880
def w772 : Nat := 67555025219092730
def w773 : Nat := 17361376567723950080
def w774 : Nat := 868082076212825228
def w775 : Nat := 18374686483960954880
def w776 : Nat := 57421773717407948
def w777 : Nat := 13889313185618127594
def w778 : Nat := 868082076785487534
def w779 : Nat := 14699973488113544874
def w780 : Nat := 57421774290070254
def w781 : Nat := 572697258
def w782 : Nat := 18442521881770743120
def w783 : Nat := 67555028071262970
def w784 : Nat := 1080880406190534570
def w785 : Nat := 17361376567723993770
def w786 : Nat := 1085086038167104170
def w787 : Nat := 18374686483960998570
def w788 : Nat := 71776121930099370
def w789 : Nat := 16927342153366634496
def w790 : Nat := 3941264106
def w791 : Nat := 18446744070121990698
def w792 : Nat := 4290838464
def w793 : Nat := 18446744069427167424
def w794 : Nat := 18446744070471565056
def w795 : Nat := 18428941610357145792
def w796 : Nat := 13907046108447621312
def w797 : Nat := 4557430888794701568
def w798 : Nat := 13889313185967701952
def w799 : Nat := 13889313185971814592
def w800 : Nat := 2930683566
def w801 : Nat := 18446744072143151778
def w802 : Nat := 12252229740450589192
def w803 : Nat := 6126114870225294596
def w804 : Nat := 280427004755724
def w805 : Nat := 18134583561346022314
def w806 : Nat := 624321024727058602
def w807 : Nat := 936467247734390784
def w808 : Nat := 936481536872546304
def w809 : Nat := 18378077429350272012
def w810 : Nat := 936480493413534732
def w811 : Nat := 868082078133845772
def w812 : Nat := 868082078149708812
def w813 : Nat := 17197558131071778816
def w814 : Nat := 4004179626
def w815 : Nat := 18446744069996159658
def w816 : Nat := 14920144093975609344
def w817 : Nat := 18446744070235631856
def w818 : Nat := 18226291996584102912
def w819 : Nat := 14920368394347727872
def w820 : Nat := 3746770586126266608
def w821 : Nat := 14699973488353017072
def w822 : Nat := 14699973488404319232
def w823 : Nat := 2867768046
def w824 : Nat := 18446744072268982818
def w825 : Nat := 18446744073444323376
def w826 : Nat := 17364755143450165452
def w827 : Nat := 1139130107186577612
def w828 : Nat := 18389322302022021168
def w829 : Nat := 57421775465410812
def w830 : Nat := 57421775717204172
def w831 : Nat := 16204128072107073696
def w832 : Nat := 17149894301996591616
def w833 : Nat := 15046614663075745872
def w834 : Nat := 15924821744578221312
def w835 : Nat := 12153140206344118432
def w836 : Nat := 6076570103172059216
def w837 : Nat := 18158777584576425984
def w838 : Nat := 70932724939751664
def w839 : Nat := 4244435184
def w840 : Nat := 13455342791504362234
def w841 : Nat := 9982802564410378762
def w842 : Nat := 3459028397416574976
def w843 : Nat := 18388478689092370416
def w844 : Nat := 13511829677408496
def w845 : Nat := 14915938461998386944
def w846 : Nat := 808513776
def w847 : Nat := 12288258503118203392
def w848 : Nat := 6144129251559101696
def w849 : Nat := 17348129651460993024
def w850 : Nat := 18446744073706209024
def w851 : Nat := 9847684267636293802
def w852 : Nat := 13902613083721826544
def w853 : Nat := 855703296
def w854 : Nat := 12297829381900337152
def w855 : Nat := 6148914690950168576
def w856 : Nat := 18374966858559258624
def w857 : Nat := 71777214291247104
def w858 : Nat := 6148820869966528512
def w859 : Nat := 17361376567757635584
def w860 : Nat := 18374966859415748364
def w861 : Nat := 18374966859213632256
def w862 : Nat := 18374686483963183104
def w863 : Nat := 3435187392
def w864 : Nat := 18442521881198211888
def w865 : Nat := 67555028641828092
def w866 : Nat := 1080880406729641932
def w867 : Nat := 3234644172
def w868 : Nat := 17361376567757688012
def w869 : Nat := 202165452
def w870 : Nat := 1085086038706080972
def w871 : Nat := 3233860812
def w872 : Nat := 18374686483963235532
def w873 : Nat := 71776122500533452
def w874 : Nat := 3422604492
def w875 : Nat := 4205509290
def w876 : Nat := 14142644529479861316
def w877 : Nat := 18446744069593500330
def w878 : Nat := 18446744069629283532
def w879 : Nat := 12297829382294118400
def w880 : Nat := 18446744073620093610
def w881 : Nat := 178916010
def w882 : Nat := 6148914691147059200
def w883 : Nat := 18446462602759372800
def w884 : Nat := 268369920
def w885 : Nat := 14757395255746366668
def w886 : Nat := 17294086456188334080
def w887 : Nat := 4921383587163161676
def w888 : Nat := 18446744072277240480
def w889 : Nat := 18446744070845912400
def w890 : Nat := 18446744072849771712
def w891 : Nat := 14757395255532453900
def w892 : Nat := 18442521880339480560
def w893 : Nat := 4955161099772380356
def w894 : Nat := 18446744072267409930
def w895 : Nat := 17198946462070664878
def w896 : Nat := 4901117079597630468
def w897 : Nat := 3743335716146577408
def w898 : Nat := 14757395255544250560
def w899 : Nat := 67555029496692720
def w900 : Nat := 67555029497610480
def w901 : Nat := 2947198890
def w902 : Nat := 5495601301519879236
def w903 : Nat := 18446744072110121130
def w904 : Nat := 18446744072649228492
def w905 : Nat := 14757395255732997120
def w906 : Nat := 1080880407538241280
def w907 : Nat := 4210731690
def w908 : Nat := 14178532589018825796
def w909 : Nat := 18446744069583055530
def w910 : Nat := 18446744069616749772
def w911 : Nat := 14754016683072998400
def w912 : Nat := 4293984000
def w913 : Nat := 13892479829939060940
def w914 : Nat := 18446744069666307840
def w915 : Nat := 14757395258765475840
def w916 : Nat := 1085367506153045760
def w917 : Nat := 17361376567807246080
def w918 : Nat := 10127619782104352904
def w919 : Nat := 2947525290
def w920 : Nat := 5497844305241064516
def w921 : Nat := 18446744072109468330
def w922 : Nat := 18446744072648445132
def w923 : Nat := 4279238400
def w924 : Nat := 922112900092133580
def w925 : Nat := 18446744073441181440
def w926 : Nat := 14757395255733780480
def w927 : Nat := 17361658038221602560
def w928 : Nat := 1085086039498817280
def w929 : Nat := 4919131753123957836
def w930 : Nat := 72057589758750960
def w931 : Nat := 18374967954379960560
def w932 : Nat := 57421771637001420
def w933 : Nat := 4919131755145118916
def w934 : Nat := 57421774656946380
def w935 : Nat := 18374686483965604080
def w936 : Nat := 71776123104522480
def w937 : Nat := 3684544975424594466
def w938 : Nat := 17339035178468679840
def w939 : Nat := 1083689698654292490
def w940 : Nat := 17364467268972116730
def w941 : Nat := 17316428875798958160
def w942 : Nat := 18446744069428006092
def w943 : Nat := 14703140132560309260
def w944 : Nat := 18446744069430374640
def w945 : Nat := 12297829382461849600
def w946 : Nat := 18446744073703959210
def w947 : Nat := 11184810
def w948 : Nat := 6148914691230924800
def w949 : Nat := 17361641481122611200
def w950 : Nat := 18446744073708564720
def w951 : Nat := 15790320
def w952 : Nat := 1085102592570163200
def w953 : Nat := 9857403804399208584
def w954 : Nat := 2868882090
def w955 : Nat := 4957412349830775876
def w956 : Nat := 18446744072266754730
def w957 : Nat := 18446744072837188812
def w958 : Nat := 922125269597948940
def w959 : Nat := 18446744073441177840
def w960 : Nat := 14757395255545036800
def w961 : Nat := 4919131752998126796
def w962 : Nat := 868082074069503180
def w963 : Nat := 18446650250143378090
def w964 : Nat := 187647132347050
def w965 : Nat := 4919131755270949956
def w966 : Nat := 868082077278194700
def w967 : Nat := 9838263507123734664
def w968 : Nat := 4919131755279828036
def w969 : Nat := 868082077290728460
def w970 : Nat := 57421774858223820
def w971 : Nat := 38281180957114504
def w972 : Nat := 17651002172490708212
def w973 : Nat := 19140590478557252
def w974 : Nat := 13527405908887011328
def w975 : Nat := 12659337080509235200
def w976 : Nat := 18082228416801733360
def w977 : Nat := 6196671613727866880
def w978 : Nat := 17364456273855836410
def w979 : Nat := 18398611856975790080
def w980 : Nat := 4919281870686178508
def w981 : Nat := 5787390436101386480
def w982 : Nat := 18422817605466914560
def w983 : Nat := 6125175870115086080
def w984 : Nat := 11574515958619894000
def w985 : Nat := 1085102592486935050
def w986 : Nat := 18446462601596108800
def w987 : Nat := 18446462600164474880
def w988 : Nat := 54044020174749888
def w989 : Nat := 4557361348983324672
def w990 : Nat := 3746713415867891712
def w991 : Nat := 17365019232399323388
def w992 : Nat := 18389041707765399552
def w993 : Nat := 3435921408
def w994 : Nat := 18446462599591821312
def w995 : Nat := 18442520853841248000
def w996 : Nat := 1081144286285725440
def w997 : Nat := 18446462598985482240
def w998 : Nat := 17294087486712115440
def w999 : Nat := 18446744069431296000
def w1000 : Nat := 1085102592570167040
def w1001 : Nat := 18446462603011031040
def w1002 : Nat := 17361641481390063600
def w1003 : Nat := 18446462598749552640
def w1004 : Nat := 14757395255531719884
def w1005 : Nat := 18374966859431673600
def w1006 : Nat := 18374966855136771840

def s0_T : Nat := 48414434739880108
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 4095 4 12 4096 68736258049 281474976710655 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 10000958525046164170
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,3,6,7,9,11,15],[0,2,4,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,64,128,512,2048,32768]
def s1_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9870352142957185274
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s2_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9261917248778989738
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,8,12),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3689348814741910323,4,[2,0,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false)]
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
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,13,14,19,31],[0,6,9,10,17,18,27,29,30])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8192,16384,524288,2147483648]
def s3_QM : List Nat := [1,64,512,1024,131072,262144,134217728,536870912,1073741824]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 511 5 9 512 68853957121 35184372088831 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,3,2]]
def s3_d_4 : List (List Nat) := [[w1,w4,w21,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 1 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 1) (nx := s3_x_4) (decHints s3_P 6 [3280912]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 12154274953883855020
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s4_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 17220338886723170042
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s5_QM : List Nat := [1,4,256,4096]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 12 4 16 18764998447377 281474976710655 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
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
def s6_d_2 : List (List Nat) := [[w1,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 9845019008500271264
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [32,128,2048,32768]
def s7_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12163282290579646668
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s8_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12153716264537861260
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (1085102592571150095,4,[1,0,4,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,4,[0,1,4,2],false),(12297829382473034410,4,[1,2,4,3],false),(2459565876494606882,3,[2,4,3],false),(18374966859414961920,4,[0,1,2,4],false),(3689348814741910323,4,[0,2,4,3],false),(1085102592571150095,4,[1,0,4,3],false),(281470681808895,4,[0,1,3,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_6
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,7,10,13,17,19,21,27,29],[0,1,4,5,6,8,9,12,16,18,25,26])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,128,1024,8192,131072,524288,2097152,134217728,536870912]
def s9_QM : List Nat := [1,2,16,32,64,256,512,4096,65536,262144,33554432,67108864]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 7 7 4095 9 12 4096 (ofL [281543712968705,68736258049]) (ofL [1152921504606846975,281474976710655]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,1,4,5,2,7,8,6,9,10,11,12,13,14,15]]
def s9_d_4 : List (List Nat) := [[w1,w0,w277,w278,w5],[w279,w1,w0,w5,w280],[w413,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w52,w1,w4,w0,w3,w5],[w18,w1,w4,w0,w5],[w17,w1,w4,w0,w5],[w210,w1,w4,w0,w3,w5],[w1,w4,w0,w277,w3,w5],[w1,w4,w0,w278,w5],[w279,w1,w4,w0,w5],[w1,w4,w0,w3,w5,w280],[w1,w4,w0,w3,w5,w281]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 32 [3897127779579069728,186678383509246211,1]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 9 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 9) (nx := s9_x_5) (decHints s9_P 44 [2893864508447794467,3652473934952051498,74384933804868411,1]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 12154279351930367148
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(18374966859414961920,4,[0,1,2,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,7,10,27,29],[0,6,25,26])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,128,1024,134217728,536870912]
def s10_QM : List Nat := [1,64,33554432,67108864]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 5 4 16 69905 1048575 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 9867537350239750384
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,64,128,2048,32768]
def s11_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 9259587753006377472
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,19,23),(3,1,9),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[9,15,23],[1,7,8,17,19,22,25])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [512,32768,8388608]
def s12_QM : List Nat := [2,128,256,131072,524288,4194304,33554432]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 3 7 128 16513 2097151 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 3327647950551526958
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32]
def s13_QM : List Nat := [1,16,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_2 : List (List Nat) := [[w1,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 3 := lowSearch s13_B s13_l_2 (by decide +kernel)

def s14_T : Nat := 9849522676848167088
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,128,2048,32768]
def s14_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,0,1,3]]
def s14_d_3 : List (List Nat) := [[w7,w4,w0,w3],[w12,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [12816]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 792082670686178046
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s15_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12320910682756000508
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,256,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9838301061172472496
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false),(67555025218437360,3,[4,1,0],true),(3689348814741910323,4,[0,2,3,4],false),(723401728380766730,3,[1,3,4],false),(56294136361779,3,[0,2,3],false),(281470681808895,4,[0,2,3,1],false),(17361641481138401520,4,[4,3,1,0],true),(1085102592571150095,4,[0,1,3,4],false),(12297829382473034410,4,[1,2,3,4],false)]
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
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[]),(8,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[4,5,7,9,11,13,19,27],[0,1,3,6,8,12,20,21,25,26])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,128,512,2048,8192,524288,134217728]
def s17_QM : List Nat := [1,2,8,64,256,4096,1048576,2097152,33554432,67108864]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 10 10 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[8,5,6,7,2,9,10,11,4,0,1,3,12,13,14]]
def s17_d_3 : List (List Nat) := [[w1,w282,w0,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w1,w282,w0,w3,w5],[w210,w1,w4,w0,w127],[w1,w4,w5,w127,w414],[w415,w1,w4,w5,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 4 [43366]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w283,w1,w4,w0,w3,w5],[w210,w1,w4,w0,w3,w5],[w1,w4,w3,w5,w281],[w416,w1,w4,w3,w5],[w1,w4,w0,w5,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 32 [10608828233980250950,1950366987524444723,43]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 5 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 5) (nx := s17_x_5) (decHints s17_P 38 [5004926216043714132,12840853341283943234,15837834033]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 182961526633267850
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,8,128,512]
def s18_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 777445748555516618
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s13_B s13_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,64,128,512,2048]
def s19_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 9845098516934873328
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,5,13),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (18374966859414961920,5,[1,0,2,4],false) := mkSlice (w := 8) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (3689348814741910323,4,[2,0,4,3],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (3472328296227680304,3,[3,4,0],true) := mkSlice (w := 4) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(14699973487531969536,3,[0,2,4],false),(18374966859414961920,5,[1,0,2,4],false),(3689348814741910323,4,[2,0,4,3],false),(12297829382473034410,4,[1,2,4,3],false),(3472328296227680304,3,[3,4,0],true),(14757395258967641292,4,[0,2,3,4],false),(12297641735351828480,3,[1,2,3],false),(18446462603027742720,4,[0,1,2,3],false),(17361641481138401520,4,[4,3,0,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[]),(8,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,12,15,21,23,27,31],[0,1,11,13,17,19,20,22,25,26,29])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,4096,32768,2097152,8388608,134217728,2147483648]
def s20_QM : List Nat := [1,2,2048,8192,131072,524288,1048576,4194304,33554432,67108864,536870912]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 10 10 2047 8 11 2048 (ofL [36046397799139329,131136]) (ofL [1152921504606846975,268435455]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[8,3,2,5,10,6,7,11,9,0,1,4,12,13,14]]
def s20_d_3 : List (List Nat) := [[w59,w18,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w59,w1,w4,w0,w3],[w24,w18,w4,w0,w5],[w128,w18,w1,w0,w5],[w417,w18,w1,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 4 [43332]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 4 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w7,w1,w0,w3,w5],[w283,w1,w0,w3,w5],[w24,w1,w4,w0,w3,w5],[w18,w1,w4,w0,w5],[w1,w4,w65,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 4) (nx := s20_x_4) (decHints s20_P 32 [1385192378482795026,1237112211348152657,5399]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 5 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 5) (nx := s20_x_5) (decHints s20_P 36 [16153006142511329602,3617021633927143761,2063841079776]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 9836011809243433120
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[5,15,23,27],[1,4,13,14,19,21,26])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [32,32768,8388608,134217728]
def s21_QM : List Nat := [2,16,8192,16384,524288,2097152,67108864]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 127 4 7 128 2113665 268435455 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_4 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 12153244848927342540
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,17,21),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,4,[1,0,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,7,8,13,19,21,27,29],[0,5,17,18,20,22,24,25,26])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,128,256,8192,524288,2097152,134217728,536870912]
def s22_QM : List Nat := [1,32,131072,262144,1048576,4194304,16777216,33554432,67108864]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 5 5 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,0,5,2,3,6,4]]
def s22_d_4 : List (List Nat) := [[w45,w4,w0,w3,w5],[w1,w4,w0,w5,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 2 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 2) (nx := s22_x_4) (decHints s22_P 10 [6958683787793]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 48128845184433390
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,2,5,11,12,13],[0,4,9,18,29])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [2,4,32,2048,4096,8192]
def s23_QM : List Nat := [1,16,512,262144,536870912]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 31 6 5 32 34636833 1073741823 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_4 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 2791728743050
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[4,3,2,1],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,7,9],[0,5,6,11,13,15,17,23])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,128,512]
def s24_QM : List Nat := [1,32,64,2048,8192,32768,131072,8388608]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 3 8 256 65793 16777215 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w1,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 13902753821205104810
def s25_R : List Nat := [0,1,2,3,4,5]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,19,23),(3,1,9),(4,3,19),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (281470681808895,6,[0,1,2,5,3],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (14757395258967641292,7,[2,0,4,3,5],false) := mkSlice (w := 2) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (71777214294589695,5,[2,0,5,1,4],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (6148914691236517205,5,[2,1,4,5,3],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (18446462603027742720,7,[2,1,0,5,3],false) := mkSlice (w := 16) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (4294967295,7,[1,2,0,4,3],false) := mkSlice (w := 0) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (18374966859414961920,5,[1,2,0,4,5],false) := mkSlice (w := 8) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (17361641481138401520,6,[1,0,4,5,3],false) := mkSlice (w := 4) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (12297829382473034410,5,[3,5,4,1,2],true) := mkSlice (w := 1) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (1085102592571150095,5,[0,1,3,4,5],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(281470681808895,6,[0,1,2,5,3],false),(14757395258967641292,7,[2,0,4,3,5],false),(71777214294589695,5,[2,0,5,1,4],false),(6148914691236517205,5,[2,1,4,5,3],false),(18446462603027742720,7,[2,1,0,5,3],false),(4294967295,7,[1,2,0,4,3],false),(18374966859414961920,5,[1,2,0,4,5],false),(17361641481138401520,6,[1,0,4,5,3],false),(12297829382473034410,5,[3,5,4,1,2],true),(1085102592571150095,5,[0,1,3,4,5],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(3,5,4)]),(1,[(3,1,3),(1,1,4)]),(1,[(1,1,3)]),(2,[(0,3,4)]),(3,[(0,1,2)]),(4,[(0,1,2),(3,5,4)]),(1,[(1,1,3),(2,5,2)]),(1,[(1,1,3),(0,5,2)]),(1,[(3,1,3)]),(4,[(1,2,4),(1,1,4)]),(1,[(3,3,4),(1,5,1)]),(1,[(2,0,3)]),(1,[(3,1,3),(3,5,0)]),(1,[(3,1,3),(0,5,0)]),(1,[(2,0,3),(1,5,1)]),(1,[(0,0,3)]),(4,[(1,2,3),(1,1,3)]),(1,[]),(4,[(1,1,3),(2,5,0)]),(1,[(1,0,1),(0,5,2)]),(1,[(2,0,3),(1,5,2)]),(1,[(2,0,3),(3,5,2)]),(0,[(0,0,1)]),(1,[(0,0,1),(1,5,3)]),(3,[]),(1,[(0,0,1),(3,5,3)]),(1,[(0,0,1),(1,5,4)]),(4,[(1,2,3)]),(5,[]),(4,[(0,1,2),(1,5,4)]),(5,[(0,0,2),(3,5,4)]),(4,[]),(1,[(2,1,3)]),(6,[]),(5,[(0,0,2),(1,5,4)]),(2,[]),(4,[(1,2,4),(0,5,1)]),(1,[(0,0,3),(1,5,1)]),(5,[(0,0,3),(0,0,2)]),(1,[(3,1,3),(1,5,4)]),(1,[(3,1,3),(1,1,3)]),(5,[(3,0,4),(3,5,2)]),(4,[(1,1,4)]),(1,[(0,1,3)]),(1,[(3,1,3),(3,5,4)]),(1,[(2,1,4),(3,1,3)]),(1,[(1,1,4)]),(7,[]),(1,[(2,1,4),(1,5,3)]),(1,[(2,1,4),(3,5,3)]),(1,[(2,0,1)]),(1,[(1,0,1)]),(8,[]),(4,[(1,2,4)]),(4,[(2,2,4)]),(1,[(3,1,4)]),(5,[(0,0,2),(0,0,1)]),(5,[(0,0,3),(3,0,2)]),(1,[(2,1,4)]),(4,[(2,2,3)]),(0,[(0,1,4)]),(4,[(0,1,2)]),(1,[(3,1,2)]),(0,[(2,0,1)]),(4,[(1,0,1)]),(4,[(1,1,3)]),(0,[]),(5,[(3,0,4),(1,5,2)]),(1,[(0,0,1),(1,5,2)]),(4,[(0,0,2),(1,5,3)]),(4,[(0,0,2),(3,5,3)]),(5,[(0,0,3)]),(5,[(2,0,3)]),(9,[]),(5,[(0,1,2),(1,5,3)]),(4,[(0,0,2)]),(1,[(0,0,1),(3,5,2)]),(5,[(0,1,2),(3,5,3)]),(7,[(3,1,2)]),(7,[(1,1,3)]),(5,[(0,1,2)]),(5,[(1,2,4),(0,5,0)]),(5,[(1,2,4),(0,5,3)]),(4,[(3,2,4),(1,5,3)]),(5,[(3,2,4)]),(4,[(2,2,3),(1,3,4)]),(9,[(2,0,4)]),(5,[(0,0,4),(0,0,3)]),(5,[(0,3,4),(1,5,2)]),(4,[(1,3,4)]),(7,[(2,0,2)]),(7,[(0,0,2)]),(4,[(1,0,2),(0,5,1)]),(5,[(1,1,2),(0,5,0)]),(4,[(1,0,2),(2,5,1)]),(4,[(1,0,2),(0,5,4)]),(4,[(1,0,2),(2,5,4)]),(4,[(1,0,2),(2,5,3)]),(1,[(1,0,1),(2,5,2)]),(1,[(1,0,1),(0,5,3)]),(1,[(1,0,1),(2,5,3)]),(1,[(1,0,1),(2,5,4)]),(5,[(1,1,2),(2,5,4)]),(5,[(1,1,2)]),(1,[(0,2,3),(3,5,1)]),(5,[(0,3,4),(3,5,2)]),(1,[(0,2,3),(1,5,4)]),(1,[(3,0,1),(1,5,3)]),(1,[(3,0,1),(3,5,3)]),(1,[(1,1,3),(3,5,0)]),(4,[(3,0,1),(3,5,4)]),(1,[(1,1,3),(0,5,0)]),(4,[(1,2,4),(2,5,1)]),(5,[(1,2,4),(2,5,0)]),(1,[(2,1,2),(1,1,3)]),(4,[(3,1,4),(1,2,4)]),(1,[(1,1,2),(1,1,3)]),(1,[(0,0,3),(1,5,4)]),(4,[(0,0,4),(1,5,3)]),(5,[(1,2,4),(2,5,3)]),(5,[(1,2,4),(0,5,1)]),(1,[(3,0,2),(3,5,1)]),(4,[(3,2,4),(3,5,3)]),(5,[(0,2,4)]),(5,[(2,0,1),(1,5,4)]),(5,[(2,1,4),(3,5,0)]),(5,[(2,1,4),(3,5,3)]),(1,[(0,1,2),(1,5,3)]),(7,[(1,3,4)]),(4,[(1,2,3),(2,5,4)]),(4,[(2,2,3),(2,0,3)]),(4,[(2,2,3),(1,5,4)]),(4,[(2,0,4),(3,5,1)]),(4,[(3,0,1),(1,5,4)]),(1,[(0,0,3),(2,0,3)]),(5,[(2,0,1),(3,5,4)]),(1,[(0,0,3),(3,5,4)]),(1,[(1,0,3)]),(4,[(1,1,2)]),(4,[(3,1,2)]),(7,[(0,0,4)]),(4,[(0,1,4)]),(1,[(2,2,3)]),(0,[(3,1,4)]),(1,[(3,3,4)]),(5,[(3,0,4)]),(4,[(3,1,4),(1,3,4)]),(0,[(0,2,3)]),(4,[(1,1,3),(0,5,0)]),(0,[(3,2,3)]),(4,[(2,0,4),(1,5,1)]),(4,[(3,0,4),(1,5,1)]),(4,[(3,0,1)]),(1,[(2,1,2),(1,5,3)]),(4,[(2,1,4)]),(4,[(0,1,3)]),(1,[(1,0,2),(2,5,3)]),(4,[(2,1,2)]),(1,[(1,2,4),(0,5,0)]),(1,[(1,2,4),(2,5,0)]),(5,[(0,0,3),(2,5,1)]),(1,[(1,2,4),(2,5,3)]),(1,[(1,0,4),(2,5,3)]),(4,[(0,0,4),(3,5,3)]),(5,[(2,1,4),(1,5,0)]),(5,[(2,1,4),(1,5,3)]),(4,[(2,0,4)]),(1,[(0,2,3),(1,5,1)]),(4,[(3,0,4),(3,5,1)]),(1,[(3,0,2),(1,5,3)]),(5,[(3,1,3)]),(4,[(1,2,4),(1,3,4)]),(5,[(0,3,4)]),(4,[(1,3,4),(1,5,2)]),(4,[(2,3,4),(3,5,1)]),(1,[(0,0,1)]),(5,[(0,0,2)]),(4,[(0,1,2),(1,5,3)]),(5,[(2,0,2)]),(5,[(3,0,2)]),(1,[(3,0,1)]),(5,[(1,0,2)]),(1,[(0,1,4)]),(5,[(2,1,2)]),(1,[(0,0,1),(3,5,4)]),(5,[(1,2,4)]),(4,[(3,2,4)]),(4,[(3,0,2)]),(5,[(3,2,3)]),(5,[(3,1,2)]),(5,[(0,0,4)]),(5,[(2,0,4)]),(4,[(2,1,3)]),(5,[(2,3,4)]),(4,[(3,3,4)]),(4,[(0,2,4)]),(5,[(2,2,4)]),(4,[(2,0,2)]),(1,[(0,1,2)]),(5,[(0,2,3)]),(4,[(1,0,2)]),(5,[(1,1,2),(0,5,4)]),(5,[(1,1,2),(0,5,3)]),(1,[(0,2,3)]),(1,[(1,3,4)]),(1,[(2,3,4)]),(1,[(2,2,4)]),(4,[(0,2,4),(1,5,3)]),(4,[(0,0,1)]),(4,[(0,0,4)]),(1,[(3,0,3)]),(4,[(3,0,4)]),(1,[(0,0,2)]),(1,[(3,0,2)]),(1,[(1,0,4)]),(4,[(1,0,3)]),(1,[(2,0,4)]),(4,[(2,0,3)]),(4,[(1,2,3),(1,5,4)]),(4,[(1,2,4),(2,5,3)]),(4,[(2,2,4),(1,5,3)]),(4,[(1,3,4),(3,5,2)]),(4,[(2,2,4),(0,0,4)]),(4,[(2,2,4),(2,0,4)]),(5,[(0,0,1)]),(5,[(2,0,1)]),(5,[(1,1,4)]),(5,[(2,1,4)]),(5,[(0,1,3)]),(1,[(0,1,2),(3,5,3)]),(1,[(0,1,2),(1,5,4)]),(4,[(3,2,3)]),(4,[(0,2,3)]),(4,[(1,2,3),(1,0,3)]),(7,[(3,0,4)]),(4,[(3,0,1),(1,5,2)]),(4,[(3,0,1),(3,5,2)]),(4,[(3,0,1),(1,5,3)]),(5,[(2,0,1),(0,0,4)]),(4,[(0,1,4),(1,5,2)]),(4,[(0,1,4),(3,5,2)]),(4,[(0,1,4),(1,5,3)]),(4,[(3,1,4)]),(5,[(1,0,4)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(2,0,2)]),(4,[(2,0,1)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(1,[(1,2,4)]),(4,[(1,0,4)]),(1,[(1,0,2)]),(1,[(0,0,4)]),(5,[(3,0,1)]),(1,[(0,3,4)]),(4,[(0,0,4),(1,5,2)]),(4,[(0,0,4),(3,5,2)]),(5,[(0,1,4)]),(5,[(3,1,4)]),(4,[(0,0,4),(1,3,4)]),(7,[(0,2,4)]),(4,[(2,0,4),(1,3,4)]),(4,[(3,0,4),(1,5,2)]),(4,[(3,0,4),(3,5,2)]),(4,[(3,0,4),(1,5,3)]),(5,[(0,1,3),(3,5,0)]),(1,[(3,0,2),(1,5,1)]),(5,[(3,1,3),(3,5,0)]),(1,[(3,0,2),(3,5,3)]),(1,[(3,0,2),(1,5,4)]),(1,[(1,0,4),(0,5,3)]),(7,[(3,1,3)]),(7,[(2,3,4)]),(4,[(2,3,4)]),(4,[(0,3,4)]),(4,[(3,3,4),(1,5,2)]),(4,[(3,3,4),(3,5,2)]),(5,[(1,2,3)]),(5,[(2,2,3)]),(4,[(0,0,3)]),(5,[(2,1,3)]),(5,[(1,3,4)]),(5,[(3,3,4)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,11,15,17,21,23,30,31,36,37,38,39,47,52,53,54,55,62,63],[0,2,4,6,9,10,13,14,16,18,19,20,22,25,26,27,28,29,33,34,35,42,43,44,45,46,48,49,50,58,60,61])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,128,2048,32768,131072,2097152,8388608,1073741824,2147483648,68719476736,137438953472,274877906944,549755813888,140737488355328,4503599627370496,9007199254740992,18014398509481984,36028797018963968,4611686018427387904,9223372036854775808]
def s25_QM : List Nat := [1,4,16,64,512,1024,8192,16384,65536,262144,524288,1048576,4194304,33554432,67108864,134217728,268435456,536870912,8589934592,17179869184,34359738368,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,288230376151711744,1152921504606846976,2305843009213693952]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 284 284 4294967295 22 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[66,47,52,17,31,24,28,73,33,35,2,71,8,11,91,4],[3,72,90,15,22,53,60,32,27,43,59,84,54,46,0,258],[58,80,89,36,50,175,51,137,61,141,39,204,6,117,210,224],[128,140,7,5,21,123,132,176,26,227,30,178,75,180,20,166],[205,225,183,195,196,216,190,79,185,186,191,103,214,294,305,172],[209,29,92,194,285,69,83,154,157,170,192,211,228,289,38,135],[200,34,81,118,197,217,284,287,292,323,152,167,187,290,293,1],[13,337,106,125,669,142,208,226,251,307,62,112,199,912,215,286],[291,295,306,310,334,397,97,101,104,643,133,203,906,259,288,299],[302,303,308,318,330,341,344,405,446,87,99,100,616,139,188,189],[193,198,213,300,311,313,314,316,321,322,325,333,339,346,347,348],[411,412,415,442,68,444,76,77,82,93,95,96,518,560,561,565],[566,567,124,644,670,701,206,297,298,301,304,309,14,315,324,326],[343,345,349,396,398,399,401,408,409,416,418,422,423,428,429,434],[435,439,443,445,461,88,497,504,512,519,105,110,126,645,656,757],[780,212,246,296,12,312,317,319,320,329,332,336,338,19,340,342],[350,37,361,362,364,369,370,371,374,387,390]]
def s25_d_3 : List (List Nat) := [[w1,w284,w0,w46],[w170,w6,w0,w46],[w171,w6,w0,w46],[w1,w152,w0,w46],[w8,w211,w152,w0],[w8,w152,w0,w11],[w67,w8,w6,w11],[w285,w6,w0,w11],[w8,w286,w0,w11],[w8,w6,w418,w0],[w67,w153,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 11 = s25_d_3.length := rfl
def s25_d_4_0 : List (List Nat) := [[w4,w0,w23,w42,w212],[w72,w8,w7,w0,w2],[w72,w8,w1,w0,w2],[w8,w66,w0,w15,w2],[w72,w8,w0,w15,w2],[w8,w6,w0,w2,w87],[w68,w8,w6,w0,w2],[w8,w154,w0,w15,w2],[w8,w6,w0,w88,w2],[w9,w8,w6,w0,w14],[w8,w1,w89,w0,w2],[w8,w211,w6,w0,w2],[w8,w1,w419,w0,w2],[w172,w1,w6,w0,w46],[w8,w1,w284,w0,w2],[w170,w4,w0,w5,w46],[w8,w6,w0,w46,w11],[w171,w4,w0,w5,w46],[w9,w8,w6,w0,w46],[w74,w1,w6,w0,w46],[w8,w6,w0,w46,w87],[w287,w8,w6,w0,w46],[w1,w6,w0,w288,w46],[w8,w74,w211,w6,w0],[w420,w8,w74,w6,w0],[w8,w74,w1,w152,w0],[w421,w8,w74,w1,w0],[w129,w8,w1,w0,w2],[w8,w1,w6,w0,w422],[w39,w8,w1,w6,w0],[w8,w170,w6,w0,w2],[w8,w74,w6,w0,w11],[w8,w6,w0,w11,w56],[w289,w8,w6,w0,w11],[w8,w6,w0,w11,w33],[w290,w8,w6,w0,w11],[w8,w171,w6,w0,w2],[w9,w8,w74,w6,w0],[w9,w8,w6,w291,w0],[w9,w30,w8,w6,w0],[w8,w1,w152,w0,w2],[w8,w1,w6,w111,w2],[w67,w8,w1,w6,w2],[w8,w423,w6,w0,w2],[w8,w6,w0,w424,w2],[w285,w1,w6,w0,w2],[w8,w425,w6,w0,w2],[w8,w1,w286,w0,w2],[w292,w6,w0,w15,w2],[w293,w7,w0,w3,w2],[w67,w7,w6,w3,w11],[w294,w7,w6,w0,w2],[w295,w7,w0,w3,w2],[w296,w7,w0,w3,w2],[w297,w298,w1,w4,w3],[w84,w6,w0,w2,w11],[w9,w84,w6,w0,w2],[w50,w35,w16,w0,w2],[w16,w299,w0,w3,w173],[w35,w1,w16,w0,w173],[w67,w4,w47,w3,w11],[w4,w0,w40,w213,w214],[w67,w35,w1,w13,w2],[w67,w35,w1,w4,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_0 : LevelN true s25_T 4 s25_d_4_0 := levelStep_fast (nl := 11) (nx := s25_x_3) (decHints s25_P 28 [17604449967579265839,3401893716137094980,6121024262990935548,18171800145857084719,4549195478351363874,8690]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4_1 : List (List Nat) := [[w19,w215,w0,w3,w174],[w216,w35,w19,w0,w2],[w35,w1,w19,w0,w174]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_1 : LevelN true s25_T 4 s25_d_4_1 := levelStep_fast (nl := 11) (nx := s25_x_3) (decHints s25_P 0 []) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4 : List (List Nat) := (s25_d_4_0 ++ s25_d_4_1)
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := (LevelN_append s25_l_4_0 s25_l_4_1)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_4 : 67 = s25_d_4.length := by decide +kernel
def s25_d_5_0 : List (List Nat) := [[w300,w4,w0,w5,w2,w11],[w1,w38,w0,w23,w5,w2],[w1,w4,w0,w217,w23,w2],[w8,w1,w38,w0,w5,w2],[w8,w1,w6,w0,w130,w2],[w8,w1,w4,w0,w217,w2],[w426,w7,w1,w0,w3,w2],[w96,w8,w1,w6,w0,w2],[w128,w6,w0,w3,w2,w11],[w1,w4,w0,w23,w5,w46],[w8,w1,w16,w0,w5,w2],[w8,w1,w6,w0,w23,w2],[w8,w1,w4,w0,w97,w2],[w301,w7,w1,w0,w3,w2],[w7,w6,w0,w23,w2,w11],[w7,w1,w66,w0,w23,w2],[w1,w6,w153,w0,w23,w2],[w7,w6,w47,w0,w23,w2],[w301,w7,w1,w0,w23,w2],[w7,w1,w154,w0,w23,w2],[w1,w4,w0,w23,w5,w27],[w1,w66,w16,w0,w3,w2],[w1,w4,w0,w23,w5,w29],[w4,w0,w23,w42,w5,w2],[w1,w4,w0,w23,w5,w34],[w1,w4,w0,w77,w23,w2],[w39,w1,w4,w0,w23,w5],[w1,w66,w16,w0,w23,w2],[w175,w1,w16,w0,w23,w2],[w1,w4,w0,w23,w5,w427],[w1,w155,w0,w23,w5,w2],[w1,w4,w0,w23,w5,w212],[w4,w0,w97,w23,w42,w2],[w428,w4,w0,w97,w23,w2],[w1,w4,w0,w97,w23,w212],[w429,w1,w4,w0,w97,w23],[w7,w1,w6,w0,w3,w46],[w8,w7,w6,w0,w15,w2],[w8,w7,w1,w6,w0,w46],[w8,w7,w74,w1,w6,w0],[w8,w1,w6,w0,w2,w98],[w8,w7,w6,w0,w2,w11],[w8,w1,w6,w153,w0,w2],[w8,w430,w1,w6,w0,w2],[w8,w7,w6,w47,w0,w2],[w12,w1,w4,w0,w5,w46],[w8,w1,w6,w0,w15,w2],[w8,w1,w4,w0,w41,w2],[w8,w16,w0,w15,w5,w2],[w8,w6,w0,w15,w5,w2],[w8,w6,w0,w15,w2],[w8,w4,w0,w41,w15,w2],[w90,w8,w4,w0,w15,w2],[w8,w4,w0,w5,w2,w87],[w68,w8,w4,w0,w5,w2],[w8,w6,w0,w3,w2,w11],[w8,w4,w0,w88,w5,w2],[w9,w8,w6,w0,w3,w2],[w9,w8,w4,w0,w5,w14],[w8,w1,w6,w0,w57,w2],[w8,w1,w6,w0,w43,w2],[w12,w8,w1,w6,w0,w2],[w8,w1,w6,w0,w2,w14],[w431,w8,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 67) (nx := s25_x_4) (decHints s25_P 56 [4340444899808579132,12896006787210396735,4896608288662469423,1007732352525519387,6900347739945261968,2519007265290134259,3446082951254503999,4551797964900611069,17042381749560051]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w8,w1,w19,w0,w5,w2],[w8,w1,w4,w0,w51,w2],[w8,w1,w6,w0,w302,w2],[w172,w1,w4,w0,w5,w46],[w303,w8,w1,w0,w5,w2],[w8,w432,w1,w4,w0,w2],[w8,w172,w1,w6,w0,w2],[w8,w4,w0,w5,w46,w11],[w9,w8,w4,w0,w5,w46],[w8,w1,w6,w0,w2,w46],[w8,w4,w0,w5,w46,w87],[w287,w8,w4,w0,w5,w46],[w8,w1,w6,w0,w5,w46],[w8,w1,w6,w0,w46],[w8,w74,w1,w6,w0,w5],[w8,w74,w1,w6,w0],[w8,w1,w6,w0,w54,w2],[w8,w1,w4,w0,w77,w2],[w39,w8,w1,w4,w0,w5],[w32,w8,w1,w6,w0,w2],[w8,w1,w6,w0,w2,w11],[w8,w170,w4,w0,w5,w2],[w8,w6,w0,w5,w2,w11],[w8,w6,w0,w2,w11],[w8,w4,w0,w5,w11,w33],[w8,w171,w4,w0,w5,w2],[w9,w8,w6,w0,w5,w2],[w9,w8,w6,w0,w2],[w9,w30,w8,w4,w0,w5],[w8,w1,w6,w0,w288,w2],[w8,w74,w1,w6,w0,w2],[w8,w1,w6,w47,w0,w2],[w433,w8,w1,w6,w0,w2],[w8,w1,w6,w0,w117,w2],[w99,w8,w1,w6,w0,w2],[w8,w1,w6,w0,w2,w56],[w289,w8,w1,w6,w0,w2],[w8,w1,w6,w291,w0,w2],[w8,w1,w6,w0,w2,w33],[w30,w8,w1,w6,w0,w2],[w290,w8,w1,w6,w0,w2],[w129,w7,w1,w0,w3,w2],[w7,w1,w6,w0,w63,w2],[w60,w7,w1,w6,w0,w2],[w39,w7,w1,w6,w0,w3],[w72,w7,w1,w0,w3,w2],[w218,w16,w0,w3,w5,w2],[w218,w6,w0,w3,w15,w2],[w304,w7,w0,w3,w5,w2],[w7,w66,w0,w3,w15,w2],[w72,w7,w0,w3,w5,w2],[w7,w6,w0,w15,w57,w2],[w35,w7,w6,w0,w15,w2],[w7,w6,w0,w3,w305,w2],[w72,w7,w6,w0,w3,w2],[w72,w7,w0,w3,w15,w2],[w72,w7,w0,w3,w2],[w7,w6,w0,w3,w2,w87],[w68,w7,w6,w0,w3,w2],[w7,w154,w0,w3,w15,w2],[w7,w6,w0,w3,w2,w78],[w17,w12,w7,w26,w5,w2],[w7,w6,w219,w0,w3,w2],[w17,w7,w6,w21,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 67) (nx := s25_x_4) (decHints s25_P 121 [10348132591089957948,18343028191431284988,5414159492687748949,6582910249739023455,17753009174791698255,4565343140742111224,1870471060447524350,12030181610612158268,3398520552522276683,14697602644922316530,15852037270734326603,16644582212791913291,6878396313053101615,8010201433771828470,2158526004563231741,8019648825775836020,13357496088944150014,4582127569183448564,15866000364067035637,10516419010354740209,10024261745012896303]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_2 : List (List Nat) := [[w17,w12,w7,w6,w0,w2],[w7,w1,w6,w0,w3,w27],[w69,w7,w13,w0,w5,w2],[w7,w6,w0,w3,w11,w56],[w7,w6,w0,w3,w2,w306],[w220,w7,w6,w0,w3,w2],[w7,w6,w0,w3,w11,w33],[w69,w7,w6,w0,w3,w2],[w7,w6,w0,w3,w88,w2],[w7,w6,w221,w0,w3,w2],[w9,w30,w7,w6,w0,w3],[w9,w7,w6,w0,w3,w14],[w307,w7,w6,w0,w3,w2],[w222,w7,w6,w0,w3,w2],[w7,w6,w0,w3,w308,w2],[w7,w6,w0,w3,w2,w223],[w50,w99,w7,w0,w3,w2],[w50,w35,w7,w0,w3,w2],[w292,w1,w6,w0,w3,w2],[w7,w309,w6,w0,w3,w2],[w7,w1,w6,w111,w3,w2],[w67,w7,w1,w6,w3,w2],[w7,w6,w0,w112,w3,w2],[w7,w1,w6,w0,w3,w29],[w310,w1,w6,w0,w3,w2],[w311,w1,w6,w0,w3,w2],[w7,w1,w89,w0,w3,w2],[w7,w131,w6,w0,w3,w2],[w312,w1,w6,w0,w3,w2],[w7,w132,w6,w0,w3,w2],[w1,w118,w19,w0,w5,w2],[w176,w1,w4,w0,w3,w28],[w176,w73,w1,w4,w0,w3],[w75,w1,w177,w0,w3,w2],[w75,w156,w1,w0,w3,w2],[w1,w6,w4,w0,w3,w178],[w10,w1,w4,w0,w3,w178],[w1,w4,w434,w0,w3,w2],[w435,w1,w4,w0,w3,w2],[w1,w313,w6,w0,w3,w2],[w1,w133,w6,w0,w3,w2],[w10,w1,w133,w0,w3,w2],[w1,w436,w133,w0,w3,w2],[w437,w1,w133,w0,w3,w2],[w1,w6,w4,w0,w3,w179],[w10,w1,w4,w0,w3,w179],[w1,w4,w438,w0,w3,w2],[w439,w1,w4,w0,w3,w2],[w4,w0,w3,w100,w28,w11],[w1,w177,w4,w0,w3,w28],[w73,w1,w177,w4,w0,w3],[w156,w1,w4,w0,w3,w28],[w73,w156,w1,w4,w0,w3],[w59,w1,w16,w0,w3,w2],[w59,w1,w4,w0,w3,w27],[w314,w4,w0,w3,w5,w28],[w1,w4,w101,w0,w3,w28],[w180,w1,w4,w0,w3,w28],[w1,w16,w0,w3,w5,w28],[w1,w4,w0,w3,w41,w28],[w1,w4,w0,w3,w5,w440],[w1,w13,w6,w0,w3,w28],[w4,w47,w0,w3,w5,w28],[w6,w4,w47,w0,w3,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_2 : LevelN true s25_T 5 s25_d_5_2 := levelStep_fast (nl := 67) (nx := s25_x_4) (decHints s25_P 33 [17964796172981721899,18243976597363225629,17416296195235393292,11466461516994010107,17415901028370060532,24456157985]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_3 : List (List Nat) := [[w50,w6,w4,w0,w3,w28],[w4,w0,w3,w42,w5,w28],[w1,w4,w0,w3,w5,w441],[w442,w1,w4,w0,w3,w5],[w1,w443,w0,w3,w5,w28],[w1,w4,w0,w444,w3,w28],[w1,w445,w4,w0,w3,w2],[w446,w1,w4,w0,w3,w2],[w73,w1,w4,w101,w0,w3],[w73,w180,w1,w4,w0,w3],[w297,w119,w1,w4,w3,w2],[w447,w119,w1,w4,w3,w2],[w298,w119,w1,w4,w3,w5],[w448,w119,w1,w4,w3,w5],[w119,w1,w6,w4,w3,w2],[w10,w119,w1,w4,w3,w2],[w4,w101,w0,w3,w2,w11],[w9,w4,w101,w0,w3,w2],[w1,w13,w101,w0,w3,w2],[w1,w6,w4,w0,w3,w449],[w450,w1,w4,w0,w3,w5],[w1,w315,w134,w0,w3,w2],[w1,w38,w0,w3,w451,w2],[w1,w38,w452,w0,w3,w2],[w1,w38,w0,w3,w5,w453],[w224,w1,w134,w0,w3,w2],[w1,w38,w0,w3,w454,w2],[w53,w38,w0,w3,w5,w2],[w1,w38,w0,w3,w5,w34],[w316,w1,w6,w0,w3,w2],[w129,w1,w13,w0,w3,w2],[w60,w1,w13,w6,w0,w2],[w39,w1,w13,w6,w0,w3],[w1,w181,w6,w0,w3,w2],[w60,w1,w181,w6,w0,w2],[w1,w134,w0,w317,w3,w2],[w53,w60,w4,w0,w5,w2],[w60,w1,w4,w0,w5,w34],[w60,w1,w4,w0,w5,w455],[w39,w1,w456,w0,w3,w5],[w39,w1,w4,w0,w457,w3],[w1,w4,w0,w458,w3,w5],[w459,w1,w4,w0,w3,w5],[w39,w53,w4,w0,w3,w5],[w1,w4,w0,w460,w3,w5],[w1,w135,w6,w0,w3,w2],[w10,w1,w135,w0,w3,w2],[w1,w461,w135,w0,w3,w2],[w462,w1,w135,w0,w3,w2],[w463,w1,w4,w0,w3,w2],[w1,w4,w0,w3,w464,w2],[w1,w6,w4,w0,w3,w182],[w10,w1,w4,w0,w3,w182],[w32,w84,w1,w6,w0,w2],[w70,w1,w6,w0,w183,w2],[w84,w70,w1,w6,w0,w2],[w84,w4,w0,w5,w2,w11],[w9,w84,w4,w0,w5,w2],[w84,w1,w6,w0,w5,w2],[w84,w1,w6,w0,w2],[w70,w6,w0,w3,w2,w11],[w9,w70,w6,w0,w3,w2],[w70,w6,w47,w0,w3,w2],[w50,w70,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_3 : LevelN true s25_T 5 s25_d_5_3 := levelStep_fast (nl := 67) (nx := s25_x_4) (decHints s25_P 15 [17401719787504857551,9155355508645780284,261749685489]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_4 : List (List Nat) := [[w318,w1,w6,w0,w3,w2],[w1,w6,w4,w0,w3,w184],[w10,w1,w4,w0,w3,w184],[w1,w319,w6,w0,w3,w2],[w1,w136,w6,w0,w3,w2],[w10,w1,w136,w0,w3,w2],[w1,w465,w136,w0,w3,w2],[w466,w1,w136,w0,w3,w2],[w1,w4,w467,w0,w3,w2],[w468,w1,w4,w0,w3,w2],[w1,w6,w320,w0,w3,w2],[w1,w6,w321,w0,w3,w2],[w322,w1,w6,w0,w3,w2],[w1,w6,w323,w0,w3,w2],[w120,w1,w6,w4,w0,w2],[w10,w120,w1,w4,w0,w2],[w120,w6,w4,w0,w3,w2],[w10,w120,w4,w0,w3,w2],[w1,w185,w79,w0,w5,w2],[w64,w6,w0,w3,w15,w2],[w137,w1,w16,w0,w5,w2],[w1,w16,w0,w58,w5,w2],[w1,w4,w0,w58,w41,w2],[w72,w1,w13,w0,w3,w2],[w72,w1,w16,w0,w3,w2],[w1,w16,w0,w3,w186,w2],[w225,w1,w16,w0,w3,w2],[w1,w16,w154,w0,w3,w2],[w50,w16,w0,w3,w5,w2],[w35,w1,w16,w0,w5,w2],[w16,w6,w47,w0,w3,w2],[w50,w16,w6,w0,w3,w2],[w1,w16,w6,w0,w57,w2],[w35,w1,w16,w6,w0,w2],[w1,w16,w0,w80,w5,w2],[w1,w16,w0,w3,w5,w102],[w1,w16,w0,w3,w5,w469],[w1,w16,w0,w470,w3,w2],[w1,w16,w471,w0,w3,w2],[w1,w16,w0,w3,w5,w173],[w66,w16,w299,w0,w3,w2],[w50,w66,w16,w0,w3,w2],[w1,w66,w16,w0,w472,w2],[w35,w1,w66,w16,w0,w2],[w1,w66,w16,w0,w3,w173],[w473,w1,w66,w16,w0,w3],[w1,w16,w474,w3,w5,w2],[w475,w1,w16,w3,w5,w2],[w1,w16,w0,w3,w476,w2],[w1,w16,w0,w3,w5,w29],[w53,w16,w0,w3,w5,w2],[w1,w16,w0,w3,w5,w34],[w113,w1,w0,w3,w5,w102],[w50,w35,w4,w0,w15,w2],[w1,w6,w4,w0,w3,w102],[w293,w1,w4,w0,w3,w2],[w1,w6,w138,w0,w3,w2],[w1,w6,w4,w226,w3,w2],[w1,w66,w0,w3,w186,w2],[w10,w1,w4,w0,w3,w102],[w1,w4,w0,w3,w477,w2],[w10,w1,w138,w0,w3,w2],[w10,w1,w4,w226,w3,w2],[w1,w4,w0,w80,w41,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_4 : LevelN true s25_T 5 s25_d_5_4 := levelStep_fast (nl := 67) (nx := s25_x_4) (decHints s25_P 14 [11959976340126692671,17640417197314929871,133848921]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_5 : List (List Nat) := [[w1,w4,w0,w3,w41,w29],[w1,w4,w0,w3,w41,w102],[w90,w1,w4,w0,w3,w102],[w1,w478,w138,w0,w3,w2],[w479,w1,w138,w0,w3,w2],[w103,w6,w47,w0,w3,w2],[w50,w103,w6,w0,w3,w2],[w1,w6,w324,w0,w3,w2],[w17,w64,w6,w0,w3,w2],[w12,w325,w1,w4,w5,w2],[w17,w187,w0,w3,w5,w2],[w17,w85,w0,w3,w5,w2],[w64,w1,w6,w0,w3,w27],[w64,w1,w104,w6,w0,w3],[w64,w6,w0,w3,w2,w11],[w9,w64,w6,w0,w3,w2],[w64,w1,w6,w0,w57,w2],[w35,w64,w1,w6,w0,w2],[w227,w1,w4,w0,w3,w27],[w227,w1,w104,w4,w0,w3],[w1,w4,w480,w0,w3,w2],[w481,w1,w4,w0,w3,w2],[w326,w4,w0,w3,w5,w27],[w1,w4,w0,w81,w5,w27],[w1,w4,w0,w40,w5,w27],[w1,w4,w0,w57,w5,w27],[w1,w6,w4,w0,w57,w27],[w35,w1,w6,w4,w0,w27],[w1,w19,w0,w3,w5,w27],[w1,w4,w0,w3,w51,w27],[w1,w4,w0,w3,w482,w27],[w1,w483,w0,w3,w5,w27],[w1,w4,w484,w0,w3,w27],[w1,w6,w327,w0,w3,w2],[w9,w328,w4,w0,w3,w5],[w1,w6,w4,w485,w3,w2],[w1,w6,w4,w0,w3,w486],[w1,w4,w91,w58,w5,w2],[w329,w1,w6,w0,w3,w2],[w69,w1,w13,w6,w0,w2],[w4,w47,w0,w3,w11,w56],[w6,w92,w47,w0,w3,w2],[w50,w6,w92,w0,w3,w2],[w1,w6,w92,w0,w3,w56],[w67,w1,w6,w4,w3,w11],[w1,w6,w4,w487,w3,w2],[w1,w6,w4,w0,w488,w2],[w294,w1,w6,w4,w0,w2],[w1,w330,w6,w0,w3,w2],[w69,w1,w4,w0,w5,w29],[w1,w19,w0,w105,w5,w2],[w1,w4,w0,w105,w51,w2],[w69,w1,w4,w0,w5,w34],[w1,w121,w6,w0,w3,w2],[w10,w1,w121,w0,w3,w2],[w1,w489,w121,w0,w3,w2],[w490,w1,w121,w0,w3,w2],[w295,w1,w4,w0,w3,w2],[w1,w4,w0,w491,w3,w2],[w1,w6,w4,w492,w3,w2],[w1,w493,w0,w3,w5,w2],[w1,w4,w331,w0,w5,w14],[w9,w187,w0,w3,w5,w2],[w9,w85,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_5 : LevelN true s25_T 5 s25_d_5_5 := levelStep_fast (nl := 67) (nx := s25_x_4) (decHints s25_P 11 [75982527155624795,14984634816789871455,0]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_6 : List (List Nat) := [[w1,w4,w0,w494,w3,w5],[w1,w71,w19,w0,w3,w2],[w20,w12,w1,w26,w5,w14],[w4,w0,w40,w42,w5,w2],[w53,w4,w0,w40,w5,w2],[w1,w4,w0,w40,w5,w34],[w1,w4,w0,w40,w5,w495],[w1,w71,w19,w0,w40,w2],[w188,w1,w19,w0,w40,w2],[w4,w0,w40,w213,w5,w2],[w332,w4,w0,w40,w5,w2],[w1,w4,w0,w40,w5,w214],[w4,w0,w139,w40,w213,w2],[w332,w4,w0,w139,w40,w2],[w1,w4,w0,w139,w40,w214],[w496,w1,w4,w0,w139,w40],[w12,w1,w19,w58,w5,w2],[w12,w1,w4,w58,w76,w2],[w12,w1,w4,w58,w51,w2],[w1,w82,w0,w58,w5,w2],[w1,w4,w0,w58,w497,w2],[w333,w1,w19,w3,w5,w2],[w12,w1,w4,w334,w5,w2],[w498,w1,w13,w0,w3,w2],[w122,w6,w47,w0,w3,w2],[w1,w13,w0,w499,w3,w2],[w500,w1,w6,w0,w3,w2],[w50,w35,w1,w13,w0,w2],[w35,w1,w13,w0,w117,w2],[w35,w1,w13,w0,w2,w56],[w1,w13,w6,w111,w3,w2],[w67,w1,w13,w6,w3,w2],[w1,w13,w89,w0,w3,w2],[w1,w4,w0,w57,w5,w29],[w35,w1,w19,w0,w5,w2],[w67,w1,w4,w47,w3,w2],[w1,w6,w4,w0,w3,w501],[w1,w6,w4,w0,w3,w502],[w1,w6,w4,w0,w3,w503],[w1,w6,w4,w0,w3,w504],[w1,w6,w4,w0,w57,w29],[w1,w19,w6,w0,w57,w2],[w1,w6,w86,w0,w57,w2],[w1,w6,w4,w505,w3,w2],[w1,w6,w4,w506,w3,w2],[w67,w35,w1,w4,w3,w2],[w35,w1,w4,w0,w56,w14],[w35,w1,w6,w4,w0,w29],[w35,w1,w19,w6,w0,w2],[w35,w1,w6,w86,w0,w2],[w67,w1,w6,w4,w3,w14],[w1,w6,w86,w0,w3,w56],[w296,w1,w4,w0,w3,w2],[w1,w82,w6,w0,w3,w2],[w228,w1,w6,w4,w3,w2],[w335,w1,w6,w0,w3,w2],[w336,w1,w6,w0,w3,w2],[w106,w1,w6,w4,w0,w3],[w1,w19,w89,w0,w3,w2],[w1,w4,w89,w0,w2,w14],[w25,w1,w4,w89,w0,w2],[w1,w507,w4,w0,w3,w2],[w1,w6,w140,w0,w3,w2],[w337,w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_6 : LevelN true s25_T 5 s25_d_5_6 := levelStep_fast (nl := 67) (nx := s25_x_4) (decHints s25_P 15 [9162563131446776591,16392865089270560242,5768595858416]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_7 : List (List Nat) := [[w1,w4,w508,w0,w3,w2],[w338,w1,w6,w0,w3,w2],[w1,w4,w509,w0,w3,w2],[w1,w141,w6,w0,w3,w2],[w339,w1,w6,w0,w3,w2],[w1,w340,w6,w0,w3,w2],[w341,w1,w6,w0,w3,w2],[w342,w1,w6,w0,w3,w2],[w1,w4,w0,w510,w3,w2],[w10,w1,w82,w0,w3,w2],[w10,w228,w1,w4,w3,w2],[w189,w1,w19,w0,w3,w2],[w189,w1,w71,w0,w3,w2],[w106,w10,w1,w4,w0,w3],[w511,w1,w4,w0,w3,w2],[w10,w1,w140,w0,w3,w2],[w10,w12,w1,w142,w3,w2],[w1,w512,w4,w0,w3,w2],[w513,w1,w4,w0,w3,w2],[w10,w1,w141,w0,w3,w2],[w514,w4,w0,w3,w5,w2],[w1,w4,w515,w3,w5,w2],[w1,w4,w0,w516,w5,w2],[w1,w4,w0,w81,w5,w29],[w4,w0,w81,w42,w5,w2],[w1,w4,w0,w81,w5,w34],[w1,w19,w0,w80,w5,w2],[w1,w4,w0,w80,w51,w2],[w1,w4,w343,w0,w5,w14],[w1,w82,w0,w3,w5,w29],[w93,w1,w82,w0,w3,w5],[w1,w4,w0,w229,w3,w29],[w93,w1,w4,w0,w229,w3],[w1,w82,w0,w23,w5,w2],[w224,w1,w82,w0,w5,w2],[w1,w517,w82,w0,w3,w2],[w518,w1,w82,w0,w3,w2],[w344,w1,w4,w0,w5,w29],[w519,w1,w4,w0,w3,w29],[w1,w520,w0,w3,w5,w29],[w1,w4,w0,w3,w521,w29],[w4,w0,w3,w5,w522,w29],[w523,w4,w0,w3,w5,w29],[w106,w1,w79,w0,w3,w5],[w106,w1,w19,w0,w3,w5],[w106,w1,w4,w0,w3,w76],[w106,w1,w4,w0,w3,w51],[w25,w1,w79,w0,w76,w2],[w1,w19,w345,w0,w3,w2],[w230,w1,w19,w0,w3,w2],[w346,w1,w71,w0,w3,w2],[w1,w19,w524,w0,w3,w2],[w1,w19,w525,w0,w3,w2],[w347,w1,w71,w0,w3,w2],[w1,w19,w0,w3,w5,w526],[w19,w215,w0,w3,w5,w2],[w216,w19,w0,w3,w5,w2],[w1,w19,w0,w3,w5,w174],[w71,w19,w215,w0,w3,w2],[w216,w71,w19,w0,w3,w2],[w1,w71,w19,w0,w527,w2],[w35,w1,w71,w19,w0,w2],[w1,w71,w19,w0,w3,w174],[w528,w1,w71,w19,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_7 : LevelN true s25_T 5 s25_d_5_7 := levelStep_fast (nl := 67) (nx := s25_x_4) (decHints s25_P 9 [17843114339678821211,1559527260]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_8 : List (List Nat) := [[w1,w19,w0,w3,w529,w2],[w19,w0,w3,w42,w5,w2],[w53,w19,w0,w3,w5,w2],[w1,w19,w0,w3,w5,w34],[w1,w530,w140,w0,w3,w2],[w531,w1,w140,w0,w3,w2],[w532,w1,w4,w0,w3,w5],[w1,w533,w141,w0,w3,w2],[w534,w1,w141,w0,w3,w2],[w1,w85,w0,w23,w5,w2],[w348,w1,w85,w0,w5,w2],[w85,w0,w23,w42,w5,w2],[w348,w85,w0,w42,w5,w2],[w231,w85,w0,w3,w5,w2],[w4,w0,w3,w42,w5,w535],[w53,w536,w0,w3,w5,w2],[w537,w53,w4,w0,w3,w5],[w1,w538,w0,w3,w5,w34],[w1,w4,w539,w3,w5,w34],[w540,w1,w4,w3,w5,w34],[w541,w4,w0,w3,w5,w34],[w542,w4,w0,w3,w5,w34],[w1,w543,w0,w3,w5,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_8 : LevelN true s25_T 5 s25_d_5_8 := levelStep_fast (nl := 67) (nx := s25_x_4) (decHints s25_P 2 [15420]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (((s25_d_5_0 ++ s25_d_5_1) ++ (s25_d_5_2 ++ s25_d_5_3)) ++ ((s25_d_5_4 ++ s25_d_5_5) ++ (s25_d_5_6 ++ (s25_d_5_7 ++ s25_d_5_8))))
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append (LevelN_append (LevelN_append s25_l_5_0 s25_l_5_1) (LevelN_append s25_l_5_2 s25_l_5_3)) (LevelN_append (LevelN_append s25_l_5_4 s25_l_5_5) (LevelN_append s25_l_5_6 (LevelN_append s25_l_5_7 s25_l_5_8))))
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 535 = s25_d_5.length := by decide +kernel
def s25_d_6_0 : List (List Nat) := [[w7,w1,w157,w0,w3,w5,w2],[w7,w1,w118,w0,w3,w5,w2],[w1,w4,w0,w544,w5,w2],[w300,w1,w4,w0,w5,w2],[w1,w4,w0,w3,w5,w2,w349],[w1,w4,w0,w3,w5,w349],[w350,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w130,w23,w5,w2],[w8,w1,w4,w0,w130,w5,w2],[w7,w1,w26,w130,w3,w5,w2],[w7,w1,w38,w0,w3,w5,w2],[w7,w1,w6,w0,w130,w3,w2],[w7,w1,w4,w0,w217,w3,w2],[w96,w1,w4,w0,w23,w5,w2],[w96,w8,w1,w4,w0,w5,w2],[w96,w7,w1,w26,w3,w5,w2],[w96,w7,w1,w6,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w545],[w96,w4,w0,w3,w5,w2,w11],[w9,w96,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w546],[w128,w4,w0,w3,w5,w2,w11],[w128,w1,w6,w0,w3,w5,w2],[w128,w1,w6,w0,w3,w2],[w8,w1,w4,w0,w23,w5,w2],[w7,w1,w13,w0,w23,w5,w2],[w7,w1,w16,w0,w3,w5,w2],[w7,w1,w6,w0,w3,w23,w2],[w7,w1,w4,w0,w3,w97,w2],[w232,w1,w4,w0,w23,w5,w2],[w1,w4,w0,w23,w5,w2,w98],[w7,w4,w0,w23,w5,w2,w11],[w7,w1,w26,w0,w23,w5,w2],[w7,w1,w16,w0,w23,w5,w2],[w7,w1,w6,w0,w23,w5,w2],[w7,w1,w6,w0,w23,w2],[w7,w1,w4,w0,w97,w23,w2],[w351,w7,w1,w4,w0,w23,w2],[w22,w1,w4,w0,w23,w5,w2],[w1,w16,w0,w3,w5,w2],[w1,w4,w21,w0,w23,w5,w2],[w61,w1,w4,w0,w23,w5,w2],[w1,w4,w0,w48,w23,w5,w2],[w25,w1,w4,w0,w23,w5,w2],[w352,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w54,w23,w5,w2],[w32,w1,w4,w0,w23,w5,w2],[w55,w1,w4,w0,w23,w5,w2],[w1,w4,w0,w23,w5,w2,w11],[w1,w16,w0,w23,w5,w2],[w1,w4,w547,w0,w23,w5,w2],[w548,w1,w4,w0,w23,w5,w2],[w1,w4,w65,w0,w23,w5,w2],[w62,w1,w4,w0,w23,w5,w2],[w1,w4,w0,w23,w5,w2,w33],[w30,w1,w4,w0,w23,w5,w2],[w1,w4,w0,w97,w23,w5,w2],[w1,w4,w0,w97,w23,w2],[w351,w1,w4,w0,w23,w2],[w352,w1,w4,w0,w23,w5,w2],[w44,w1,w4,w0,w23,w5,w2],[w1,w4,w0,w3,w5,w2,w549],[w7,w1,w4,w0,w3,w5,w46],[w8,w7,w4,w0,w15,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 156 [12895794609859195803,18293015927942352373,3414278615112014770,13560217500900079100,12839556869896484345,4734641104510473465,5429963579766131531,2276058561938505007,11178489016745944306,10128484761658832463,2448022889318430911,9726268997793608799,11871083015615657503,17924139550017050874,18052168902734405445,6871999775702486065,11495103424191816439,17973736941529555440,4591132173166151851,13819003121297432414,13800709732811921371,10610349356737192444,3606166975]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w8,w7,w1,w13,w0,w5,w2],[w8,w7,w1,w6,w0,w3,w2],[w233,w8,w7,w1,w0,w5,w2],[w8,w7,w1,w4,w0,w5,w46],[w8,w7,w74,w1,w4,w0,w5],[w8,w232,w1,w4,w0,w5,w2],[w8,w1,w4,w0,w5,w2,w98],[w8,w7,w4,w0,w5,w2,w11],[w8,w7,w1,w26,w0,w5,w2],[w8,w7,w1,w6,w0,w5,w2],[w8,w7,w1,w6,w0,w2],[w1,w4,w0,w3,w5,w2,w46],[w1,w4,w0,w3,w5,w46],[w8,w1,w4,w0,w15,w5,w2],[w8,w4,w0,w15,w5,w2],[w8,w4,w0,w3,w5,w2,w11],[w9,w8,w4,w0,w3,w5,w2],[w8,w1,w6,w0,w3,w5,w2],[w8,w1,w6,w0,w3,w2],[w8,w1,w4,w0,w43,w5,w2],[w12,w8,w1,w4,w0,w5,w2],[w49,w8,w1,w4,w0,w5,w2],[w8,w1,w4,w0,w5,w2,w14],[w8,w1,w4,w0,w302,w5,w2],[w8,w172,w1,w4,w0,w5,w2],[w8,w550,w1,w4,w0,w5,w2],[w8,w1,w4,w0,w5,w2,w46],[w8,w1,w4,w0,w5,w46],[w8,w74,w1,w4,w0,w5],[w8,w1,w4,w0,w54,w5,w2],[w32,w8,w1,w4,w0,w5,w2],[w55,w8,w1,w4,w0,w5,w2],[w8,w1,w4,w0,w5,w2,w11],[w8,w4,w0,w5,w2,w11],[w9,w8,w4,w0,w5,w2],[w8,w1,w6,w0,w5,w2],[w8,w1,w6,w0,w2],[w8,w1,w4,w65,w0,w5,w2],[w62,w8,w1,w4,w0,w5,w2],[w8,w1,w4,w0,w5,w2,w33],[w30,w8,w1,w4,w0,w5,w2],[w44,w8,w1,w4,w0,w5,w2],[w7,w1,w6,w0,w3,w2,w98],[w1,w26,w0,w3,w5,w2,w98],[w1,w13,w0,w3,w5,w2,w98],[w1,w4,w0,w3,w5,w98,w33],[w1,w4,w0,w353,w5,w2],[w1,w4,w0,w354,w5,w2],[w143,w1,w26,w0,w3,w5,w2],[w143,w1,w13,w0,w3,w5,w2],[w143,w1,w4,w0,w3,w5,w14],[w7,w1,w6,w0,w54,w3,w2],[w7,w1,w4,w0,w63,w5,w2],[w60,w7,w1,w4,w0,w5,w2],[w7,w1,w4,w0,w77,w3,w2],[w39,w7,w1,w4,w0,w3,w5],[w32,w7,w1,w6,w0,w3,w2],[w7,w1,w6,w0,w3,w15,w2],[w7,w1,w4,w0,w3,w41,w2],[w218,w4,w0,w3,w15,w5,w2],[w7,w26,w0,w3,w15,w5,w2],[w7,w13,w0,w3,w15,w5,w2],[w7,w16,w0,w3,w15,w5,w2],[w7,w6,w0,w3,w15,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 355 [7274636316245205535,16641714463136640843,4179293433365722671,4363298969632309103,13704426117051426383,6866648634385281457,2158547618162341043,18251953445772844916,2447140830807314373,11048893065559891739,574245096821489599,2159512165655902543,10524333777271967732,5546850773346021759,6571817114887290691,13741808174034268955,13022527052294960565,4348777096011051445,9177029176444541787,10180371269752976818,14944006378706089887,2159967902227194868,1593703417037921269,16084076103806902751,17985501273551795297,7052467820518044957,11515642466331918279,10159031002647599613,11250237893722726879,15428762566360494495,4392731464947465613,7205710346123156981,17600011250673384143,6277443247559270211,15136035210302324053,1007998035749109199,6564849645466418642,5443999148824890765,1953397837466996109,10177164547803942204,16094473204964876059,16094559903691422065,17705848428807172705,13194971568903530269,17734599986538822731,8205360389671739211,17567822925053500919,2158296734424164125,18360938314883784456,2158475325019539485,12943130842564255528,1004356453526483652,11030175241918711811,17690666670734559617,17906839003395645436,17834781747191806316,7052501749644517129,10808465244281118206,4746663723167075099,11508981809503246779,3048719802236140728,2583343231]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_2 : List (List Nat) := [[w7,w6,w0,w3,w15,w2],[w7,w4,w0,w3,w41,w15,w2],[w90,w7,w4,w0,w3,w15,w2],[w7,w4,w0,w3,w5,w2,w87],[w68,w7,w4,w0,w3,w5,w2],[w7,w4,w0,w3,w5,w2,w78],[w17,w7,w26,w0,w3,w5,w2],[w17,w7,w13,w0,w3,w5,w2],[w17,w7,w6,w0,w3,w5,w2],[w17,w7,w6,w0,w3,w2],[w17,w7,w4,w21,w0,w5,w2],[w17,w12,w7,w4,w0,w5,w2],[w7,w1,w4,w0,w3,w5,w27],[w22,w7,w1,w6,w0,w3,w2],[w7,w1,w6,w0,w3,w2,w11],[w7,w26,w0,w3,w5,w2,w11],[w7,w13,w0,w3,w5,w2,w11],[w7,w6,w0,w3,w5,w2,w11],[w7,w6,w0,w3,w2,w11],[w7,w4,w0,w3,w5,w11,w33],[w69,w7,w4,w0,w3,w5,w2],[w7,w4,w0,w3,w88,w5,w2],[w9,w7,w26,w0,w3,w5,w2],[w9,w7,w13,w0,w3,w5,w2],[w9,w7,w6,w0,w3,w5,w2],[w9,w7,w6,w0,w3,w2],[w9,w30,w7,w4,w0,w3,w5],[w9,w7,w4,w0,w3,w5,w14],[w7,w26,w234,w0,w3,w5,w2],[w235,w7,w26,w0,w3,w5,w2],[w7,w1,w236,w0,w3,w5,w2],[w137,w7,w1,w0,w3,w5,w2],[w7,w1,w26,w3,w43,w5,w2],[w12,w7,w1,w26,w3,w5,w2],[w1,w13,w16,w0,w3,w5,w2],[w7,w13,w190,w0,w3,w5,w2],[w122,w7,w13,w0,w3,w5,w2],[w144,w7,w1,w0,w3,w5,w2],[w99,w7,w1,w0,w3,w5,w2],[w35,w7,w1,w0,w3,w5,w2],[w7,w1,w6,w153,w0,w3,w2],[w7,w1,w6,w47,w0,w3,w2],[w7,w6,w47,w0,w3,w2],[w50,w7,w6,w0,w3,w2],[w7,w1,w6,w0,w117,w3,w2],[w99,w7,w1,w6,w0,w3,w2],[w7,w1,w6,w0,w3,w57,w2],[w35,w7,w1,w6,w0,w3,w2],[w7,w1,w6,w0,w3,w2,w56],[w7,w1,w6,w21,w0,w3,w2],[w7,w1,w6,w0,w3,w43,w2],[w12,w7,w1,w6,w0,w3,w2],[w61,w7,w1,w6,w0,w3,w2],[w7,w1,w6,w0,w3,w2,w33],[w30,w7,w1,w6,w0,w3,w2],[w7,w1,w6,w0,w3,w2,w14],[w25,w7,w1,w6,w0,w3,w2],[w1,w4,w0,w551,w3,w5,w2],[w7,w4,w0,w112,w3,w5,w2],[w7,w1,w4,w0,w3,w5,w29],[w310,w1,w4,w0,w3,w5,w2],[w7,w1,w158,w0,w3,w5,w2],[w311,w1,w4,w0,w3,w5,w2],[w7,w1,w19,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_2 : LevelN true s25_T 6 s25_d_6_2 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 253 [13352992399058250667,5695116166045375985,16084920471797086714,17767228046260876433,14950013388389872669,2157733554692551120,14635603928138162025,18035592322459415347,9176944381454470089,7493320363522746357,15644936303938609039,13200295729483068207,13533086609326673396,17401899054083010797,17834134737601486796,3674830755478806322,8205359905576451167,16134460095867124212,3521614926122382241,13087987406477262776,18157155024571604468,5425561146736184907,8205333059697570607,11471550175014488824,17901612544332381101,13506822996317915977,4746768715006079988,16859403187331054008,12258228315268686303,13022638485853560651,292157486397061556,6481436220915020255,4952727767694303196,16085439175765122907,8646755012502745233,12804260454431243935,17523324685571017461,5429966712518691765,7707487905428976095,18361169025769102155,17415291244840648458,14926535249635527621,6555399326875074646,12816991605404409333,162823973]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_3 : List (List Nat) := [[w7,w1,w4,w0,w3,w51,w2],[w552,w1,w4,w0,w3,w5,w2],[w7,w131,w4,w0,w3,w5,w2],[w7,w1,w142,w0,w3,w5,w2],[w1,w4,w0,w553,w3,w5,w2],[w554,w1,w4,w0,w3,w5,w2],[w7,w1,w155,w0,w3,w5,w2],[w555,w1,w4,w0,w3,w5,w2],[w7,w1,w237,w0,w3,w5,w2],[w556,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w557,w5,w2],[w7,w4,w0,w3,w42,w5,w2],[w7,w1,w4,w0,w3,w5,w34],[w558,w1,w4,w0,w3,w5,w2],[w7,w1,w191,w0,w3,w5,w2],[w312,w1,w4,w0,w3,w5,w2],[w7,w1,w86,w0,w3,w5,w2],[w559,w1,w4,w0,w3,w5,w2],[w7,w132,w4,w0,w3,w5,w2],[w560,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w561],[w9,w355,w4,w0,w3,w5,w2],[w31,w562,w1,w4,w0,w3,w2],[w157,w4,w0,w3,w5,w2,w11],[w9,w157,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w563],[w1,w4,w0,w3,w5,w2,w356],[w1,w4,w0,w3,w5,w356],[w9,w233,w4,w0,w3,w5,w2],[w1,w4,w21,w0,w238,w5,w2],[w564,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w565],[w118,w4,w0,w3,w5,w2,w11],[w9,w118,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w566],[w12,w1,w118,w4,w0,w5,w2],[w30,w1,w4,w0,w3,w5,w192],[w1,w4,w0,w3,w5,w192,w14],[w31,w59,w1,w4,w0,w3,w2],[w31,w1,w4,w0,w3,w5,w28],[w68,w31,w4,w0,w3,w5,w2],[w17,w567,w4,w0,w3,w5,w2],[w31,w4,w0,w3,w5,w2,w78],[w159,w31,w4,w0,w3,w5,w2],[w17,w31,w4,w21,w0,w5,w2],[w17,w12,w31,w4,w0,w5,w2],[w31,w4,w0,w3,w5,w11,w33],[w69,w31,w4,w0,w3,w5,w2],[w31,w4,w0,w3,w88,w5,w2],[w9,w30,w31,w4,w0,w3,w5],[w9,w31,w4,w0,w3,w5,w14],[w1,w4,w0,w568,w3,w5,w2],[w123,w31,w4,w0,w3,w5,w2],[w31,w1,w4,w0,w3,w5,w29],[w1,w569,w4,w0,w3,w5,w2],[w570,w1,w4,w0,w3,w5,w2],[w31,w1,w19,w0,w3,w5,w2],[w31,w1,w4,w0,w3,w51,w2],[w571,w1,w4,w0,w3,w5,w2],[w31,w160,w4,w0,w3,w5,w2],[w1,w4,w0,w572,w3,w5,w2],[w573,w1,w4,w0,w3,w5,w2],[w1,w574,w4,w0,w3,w5,w2],[w575,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_3 : LevelN true s25_T 6 s25_d_6_3 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 53 [17370971656106506744,11185457013168669110,2159848797467547487,13176296225327633035,2416167185059663823,70952678539487]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_4 : List (List Nat) := [[w1,w4,w0,w3,w576,w5,w2],[w53,w31,w4,w0,w3,w5,w2],[w31,w1,w4,w0,w3,w5,w34],[w577,w1,w4,w0,w3,w5,w2],[w1,w578,w4,w0,w3,w5,w2],[w579,w1,w4,w0,w3,w5,w2],[w31,w114,w4,w0,w3,w5,w2],[w580,w1,w4,w0,w3,w5,w2],[w176,w24,w1,w4,w0,w3,w2],[w75,w1,w4,w0,w3,w100,w2],[w75,w59,w1,w4,w0,w3,w2],[w75,w1,w4,w0,w3,w5,w28],[w75,w73,w1,w4,w0,w3,w5],[w176,w75,w1,w4,w0,w3,w2],[w581,w75,w1,w4,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w582],[w357,w1,w4,w0,w3,w5,w2],[w75,w4,w0,w3,w5,w2,w11],[w9,w75,w4,w0,w3,w5,w2],[w75,w1,w13,w0,w3,w5,w2],[w32,w24,w1,w6,w4,w3,w2],[w10,w32,w24,w1,w4,w3,w2],[w583,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w178],[w1,w4,w0,w3,w5,w178],[w193,w4,w0,w3,w5,w2,w11],[w193,w1,w6,w4,w0,w3,w2],[w10,w193,w1,w4,w0,w3,w2],[w1,w4,w0,w3,w115,w100,w2],[w59,w1,w4,w0,w3,w115,w2],[w1,w4,w0,w3,w115,w5,w28],[w73,w1,w4,w0,w3,w115,w5],[w1,w313,w4,w0,w3,w5,w2],[w1,w6,w4,w0,w3,w115,w2],[w10,w1,w4,w0,w3,w115,w2],[w584,w1,w4,w0,w3,w5,w2],[w1,w133,w4,w0,w3,w5,w2],[w1,w133,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w179],[w1,w4,w0,w3,w5,w179],[w239,w1,w6,w4,w0,w3,w2],[w10,w239,w1,w4,w0,w3,w2],[w94,w1,w4,w0,w3,w100,w2],[w94,w59,w1,w4,w0,w3,w2],[w94,w1,w4,w0,w3,w5,w28],[w94,w73,w1,w4,w0,w3,w5],[w585,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w586],[w94,w4,w0,w3,w5,w2,w11],[w9,w94,w4,w0,w3,w5,w2],[w94,w1,w6,w4,w0,w3,w2],[w10,w94,w1,w4,w0,w3,w2],[w1,w4,w0,w3,w100,w2,w28],[w1,w4,w0,w3,w100,w28],[w73,w1,w4,w0,w3,w100],[w24,w4,w0,w3,w100,w2,w11],[w24,w1,w177,w4,w0,w3,w2],[w59,w1,w4,w0,w3,w5,w28],[w59,w73,w1,w4,w0,w3,w5],[w156,w24,w1,w4,w0,w3,w2],[w59,w1,w4,w0,w3,w2,w28],[w59,w1,w4,w0,w3,w28],[w59,w73,w1,w4,w0,w3],[w59,w24,w4,w0,w3,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_4 : LevelN true s25_T 6 s25_d_6_4 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 108 [12628278037391603248,18050323916703265800,12971364118743507981,18424753017673441213,2157255136531647517,12736706698993929211,13970008873864650582,16094772105377169459,2159689186928359105,16090268498382675868,13969942551687379137,17947090141761510901,17711564374754577437,17014025052233539482,18032658975760466143,13970054962015105175,18166955059432395006,12105607488979653087,14410873762686751199]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_5 : List (List Nat) := [[w156,w1,w4,w0,w3,w2],[w59,w1,w4,w0,w3,w15,w2],[w22,w59,w1,w4,w0,w3,w2],[w59,w1,w4,w0,w3,w2,w11],[w59,w1,w13,w4,w0,w3,w2],[w37,w59,w1,w4,w0,w3,w2],[w20,w59,w1,w4,w0,w3,w2],[w59,w1,w4,w0,w3,w2,w14],[w25,w59,w1,w4,w0,w3,w2],[w24,w4,w0,w3,w5,w28,w11],[w24,w1,w6,w4,w0,w3,w28],[w10,w24,w1,w4,w0,w3,w28],[w1,w4,w0,w3,w5,w28,w11],[w1,w6,w4,w0,w3,w2,w28],[w10,w1,w4,w0,w3,w2,w28],[w20,w1,w4,w0,w3,w5,w28],[w1,w358,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w28,w14],[w25,w1,w4,w0,w3,w5,w28],[w44,w1,w4,w0,w3,w5,w28],[w1,w4,w0,w3,w15,w5,w28],[w22,w1,w4,w0,w3,w5,w28],[w55,w1,w4,w0,w3,w5,w28],[w1,w13,w4,w0,w3,w5,w28],[w37,w1,w4,w0,w3,w5,w28],[w1,w6,w4,w0,w3,w5,w28],[w1,w6,w4,w0,w3,w28],[w10,w1,w4,w0,w3,w28],[w1,w358,w4,w0,w3,w5,w28],[w357,w1,w4,w0,w3,w5,w28],[w1,w4,w0,w48,w3,w5,w28],[w49,w1,w4,w0,w3,w5,w28],[w1,w4,w0,w587,w3,w5,w28],[w1,w4,w0,w3,w5,w28,w588],[w589,w1,w4,w0,w3,w5,w28],[w590,w1,w4,w0,w3,w5,w28],[w1,w4,w0,w3,w591,w5,w28],[w592,w1,w4,w0,w3,w5,w28],[w1,w593,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w28],[w240,w1,w6,w4,w0,w3,w2],[w240,w10,w1,w4,w0,w3,w2],[w73,w24,w1,w6,w4,w0,w3],[w10,w73,w24,w1,w4,w0,w3],[w119,w1,w4,w3,w5,w2],[w24,w1,w6,w4,w54,w3,w2],[w10,w24,w1,w4,w54,w3,w2],[w594,w1,w4,w0,w3,w5,w2],[w24,w1,w16,w0,w3,w5,w2],[w24,w1,w4,w0,w3,w41,w2],[w1,w4,w0,w595,w3,w5,w2],[w24,w1,w4,w0,w3,w5,w27],[w314,w24,w4,w0,w3,w5,w2],[w24,w6,w4,w0,w3,w2,w11],[w10,w24,w4,w0,w3,w2,w11],[w9,w24,w6,w4,w0,w3,w2],[w9,w10,w24,w4,w0,w3,w2],[w9,w24,w4,w0,w3,w5,w14],[w1,w4,w596,w0,w3,w5,w2],[w24,w1,w13,w6,w0,w3,w2],[w597,w1,w4,w0,w3,w5,w2],[w1,w4,w101,w0,w3,w5,w2],[w24,w4,w47,w0,w3,w5,w2],[w24,w1,w4,w101,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_5 : LevelN true s25_T 6 s25_d_6_5 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 123 [16120619274888867840,16133035122806485713,12631785462879448257,17669514831903715511,15123049534457140672,11321476380654281207,16122075201161318879,15123049761398373585,16095251402718313945,15378878998899457745,7790697365497585149,18289168793099686917,9173302467185884701,2161118970321444346,16275883837704232814,12546461084463013369,16077039199060746719,9186531734411474641,17497011982749736445,14852295228853619997,13167929233586772747,16275838688964960111,16070037950743575486,21987985513712337]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_6 : List (List Nat) := [[w1,w6,w4,w101,w0,w3,w2],[w1,w4,w101,w0,w3,w2],[w598,w1,w6,w4,w0,w3,w2],[w24,w6,w4,w47,w0,w3,w2],[w50,w24,w6,w4,w0,w3,w2],[w24,w180,w1,w4,w0,w3,w2],[w180,w1,w4,w0,w3,w2],[w599,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w600,w5,w2],[w24,w4,w0,w3,w42,w5,w2],[w24,w1,w4,w0,w3,w5,w34],[w601,w1,w4,w0,w3,w5,w2],[w602,w1,w4,w0,w3,w5,w2],[w603,w1,w4,w0,w3,w5,w2],[w604,w1,w4,w0,w3,w5,w2],[w605,w1,w4,w0,w3,w5,w2],[w18,w1,w38,w0,w3,w5,w2],[w60,w18,w1,w4,w0,w5,w2],[w18,w1,w4,w0,w77,w3,w2],[w39,w18,w1,w4,w0,w3,w5],[w1,w4,w0,w606,w3,w5,w2],[w17,w1,w38,w0,w3,w5,w2],[w17,w1,w4,w0,w63,w5,w2],[w17,w1,w4,w0,w77,w3,w2],[w39,w17,w1,w4,w0,w3,w5],[w45,w1,w38,w0,w3,w5,w2],[w45,w1,w4,w0,w63,w5,w2],[w60,w45,w1,w4,w0,w5,w2],[w39,w45,w1,w4,w0,w3,w5],[w9,w1,w38,w0,w3,w5,w2],[w9,w1,w4,w0,w63,w5,w2],[w9,w60,w1,w4,w0,w5,w2],[w9,w1,w4,w0,w77,w3,w2],[w9,w39,w1,w4,w0,w3,w5],[w1,w134,w38,w4,w0,w3,w2],[w359,w1,w38,w4,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w360],[w241,w1,w4,w0,w3,w5,w2],[w1,w38,w13,w0,w3,w5,w2],[w37,w1,w38,w0,w3,w5,w2],[w1,w38,w6,w0,w3,w5,w2],[w1,w38,w6,w0,w3,w2],[w10,w1,w38,w0,w3,w2],[w20,w1,w38,w0,w3,w5,w2],[w1,w315,w38,w0,w3,w5,w2],[w1,w38,w0,w3,w607,w5,w2],[w608,w1,w38,w0,w3,w5,w2],[w224,w1,w38,w0,w3,w5,w2],[w1,w134,w38,w0,w3,w5,w2],[w1,w134,w38,w0,w3,w2],[w359,w1,w38,w0,w3,w2],[w609,w1,w38,w0,w3,w5,w2],[w1,w38,w0,w3,w5,w2,w360],[w241,w1,w38,w0,w3,w5,w2],[w1,w38,w0,w48,w3,w5,w2],[w49,w1,w38,w0,w3,w5,w2],[w1,w38,w0,w3,w5,w2,w14],[w25,w1,w38,w0,w3,w5,w2],[w44,w1,w38,w0,w3,w5,w2],[w316,w1,w4,w0,w3,w5,w2],[w1,w13,w6,w0,w54,w3,w2],[w60,w1,w13,w4,w0,w5,w2],[w1,w13,w4,w0,w77,w3,w2],[w39,w1,w13,w4,w0,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_6 : LevelN true s25_T 6 s25_d_6_6 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 110 [4962436811367336779,18311065986364531167,17639788235282313227,16086963447348026653,14605135237247364817,5072195701829656327,13480402967726866710,13093569933159380033,2247047705897709575,17578076501251832871,13195370015647289117,17428854656039070969,8006821503284507125,4503541318657451807,18138794915828538865,16133578256377687837,932772595300695281]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_7 : List (List Nat) := [[w1,w4,w0,w610,w3,w5,w2],[w37,w1,w4,w0,w63,w5,w2],[w37,w1,w4,w0,w77,w3,w2],[w39,w37,w1,w4,w0,w3,w5],[w129,w1,w4,w0,w3,w5,w2],[w1,w6,w4,w0,w63,w5,w2],[w60,w1,w6,w4,w0,w5,w2],[w39,w1,w6,w4,w0,w3,w5],[w129,w1,w6,w4,w0,w3,w2],[w129,w1,w4,w0,w3,w2],[w1,w6,w4,w0,w63,w3,w2],[w1,w6,w4,w0,w63,w2],[w60,w1,w6,w4,w0,w3,w2],[w60,w1,w6,w4,w0,w2],[w39,w1,w6,w4,w0,w3,w2],[w39,w1,w6,w4,w0,w3],[w1,w4,w0,w317,w3,w2],[w10,w1,w4,w0,w63,w3,w2],[w10,w1,w4,w0,w63,w2],[w10,w60,w1,w4,w0,w3,w2],[w10,w60,w1,w4,w0,w2],[w39,w10,w1,w4,w0,w3,w2],[w39,w10,w1,w4,w0,w3],[w1,w4,w0,w611,w3,w5,w2],[w20,w1,w4,w0,w63,w5,w2],[w20,w60,w1,w4,w0,w5,w2],[w20,w1,w4,w0,w77,w3,w2],[w20,w39,w1,w4,w0,w3,w5],[w361,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w362],[w49,w1,w4,w0,w63,w5,w2],[w1,w4,w0,w63,w5,w2,w14],[w361,w1,w4,w0,w63,w5,w2],[w612,w1,w4,w0,w63,w5,w2],[w1,w4,w0,w63,w5,w2,w362],[w44,w1,w4,w0,w63,w5,w2],[w1,w181,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w363],[w60,w1,w4,w0,w48,w5,w2],[w25,w60,w1,w4,w0,w5,w2],[w60,w1,w181,w4,w0,w5,w2],[w60,w1,w4,w0,w613,w5,w2],[w60,w1,w4,w0,w5,w2,w363],[w44,w60,w1,w4,w0,w5,w2],[w614,w1,w4,w0,w3,w2],[w1,w4,w0,w77,w3,w2,w14],[w25,w1,w4,w0,w77,w3,w2],[w1,w364,w4,w0,w3,w5,w2],[w39,w1,w4,w0,w3,w5,w14],[w39,w25,w1,w4,w0,w3,w5],[w39,w44,w1,w4,w0,w3,w5],[w241,w39,w1,w4,w0,w3,w5],[w39,w1,w364,w4,w0,w3,w5],[w615,w39,w1,w4,w0,w3,w5],[w39,w1,w4,w0,w3,w616,w5],[w617,w39,w1,w4,w0,w3,w5],[w39,w1,w4,w0,w618,w3,w5],[w619,w39,w1,w4,w0,w3,w5],[w39,w1,w4,w0,w3,w620,w5],[w39,w1,w4,w0,w48,w3,w5],[w39,w49,w1,w4,w0,w3,w5],[w53,w4,w0,w54,w3,w5,w2],[w621,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w54,w3,w5,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_7 : LevelN true s25_T 6 s25_d_6_7 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 118 [648377493122925331,5643256507969784655,12948518391015928891,6572355360356507123,6592135155785989983,8052187635283607391,8032202916232103664,4306840380356888816,887155379232526139,645069725890507231,1240240009521090363,1165866807188200945,16130472124194644191,2252099982071820802,17582861932191473440,17444962549299802804,13896694293293293546,12617105115358165745,3312327226677621756,102272]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_8 : List (List Nat) := [[w1,w4,w0,w622,w3,w5,w2],[w1,w4,w0,w623,w3,w5,w2],[w1,w4,w0,w624,w3,w5,w2],[w1,w4,w0,w625,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w626],[w627,w1,w4,w0,w3,w5,w2],[w20,w1,w365,w0,w3,w5,w2],[w1,w135,w4,w0,w3,w5,w2],[w1,w135,w0,w3,w5,w2],[w1,w6,w4,w0,w3,w194,w2],[w10,w1,w4,w0,w3,w194,w2],[w25,w1,w4,w0,w194,w5,w2],[w628,w1,w4,w0,w3,w5,w2],[w629,w1,w4,w0,w3,w5,w2],[w1,w6,w4,w0,w195,w3,w2],[w10,w1,w4,w0,w195,w3,w2],[w1,w4,w0,w3,w5,w2,w182],[w1,w4,w0,w3,w5,w182],[w1,w4,w0,w195,w5,w2,w14],[w1,w6,w4,w0,w3,w2,w242],[w10,w1,w4,w0,w3,w2,w242],[w1,w630,w4,w0,w3,w5,w2],[w52,w32,w1,w6,w4,w3,w2],[w10,w52,w32,w1,w4,w3,w2],[w52,w1,w16,w0,w3,w5,w2],[w52,w1,w4,w0,w3,w41,w2],[w52,w1,w4,w0,w3,w5,w27],[w1,w4,w631,w0,w3,w5,w2],[w52,w1,w13,w6,w0,w3,w2],[w632,w1,w4,w0,w3,w5,w2],[w1,w4,w366,w0,w3,w5,w2],[w1,w6,w4,w366,w0,w3,w2],[w633,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w634,w5,w2],[w52,w4,w0,w3,w42,w5,w2],[w52,w1,w4,w0,w3,w5,w34],[w635,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w636,w3,w5,w2],[w52,w1,w4,w107,w3,w5,w2],[w637,w1,w4,w0,w3,w5,w2],[w638,w1,w4,w0,w3,w5,w2],[w32,w1,w4,w0,w183,w5,w2],[w32,w84,w1,w4,w0,w5,w2],[w32,w70,w1,w6,w0,w3,w2],[w70,w1,w4,w0,w183,w5,w2],[w1,w4,w0,w183,w5,w2],[w84,w70,w1,w4,w0,w5,w2],[w84,w1,w4,w0,w5,w2],[w1,w4,w0,w3,w5,w2,w639],[w640,w1,w4,w0,w3,w5,w2],[w70,w4,w0,w3,w5,w2,w11],[w9,w70,w4,w0,w3,w5,w2],[w70,w1,w13,w0,w3,w5,w2],[w70,w1,w6,w0,w3,w5,w2],[w70,w1,w6,w0,w3,w2],[w318,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w184],[w1,w4,w0,w3,w5,w184],[w9,w196,w4,w0,w3,w5,w2],[w196,w1,w6,w4,w0,w3,w2],[w10,w196,w1,w4,w0,w3,w2],[w1,w319,w4,w0,w3,w5,w2],[w1,w6,w4,w0,w3,w197,w2],[w10,w1,w4,w0,w3,w197,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_8 : LevelN true s25_T 6 s25_d_6_8 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 109 [1005430143207956801,1006730636028993462,3310357029834645430,16087860821062901712,18185780570706804226,3312028171075579949,2160287320783380464,1237919985434888382,16107160548626476531,3543761748400930144,6049762424522666985,6049811429777085151,3312418276011538819,3774348489397559121,12903621215967884355,12767135477630316021,13920056425208877791,1359865953256280799,16225894683615768060,1109604785381227]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_9 : List (List Nat) := [[w641,w1,w4,w0,w3,w5,w2],[w1,w136,w4,w0,w3,w5,w2],[w1,w136,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w642],[w243,w1,w6,w4,w0,w3,w2],[w10,w243,w1,w4,w0,w3,w2],[w145,w4,w0,w3,w5,w2,w11],[w9,w145,w4,w0,w3,w5,w2],[w643,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w644],[w1,w145,w6,w4,w0,w3,w2],[w10,w1,w145,w4,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w161],[w10,w1,w4,w0,w3,w2,w161],[w1,w645,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w161,w14],[w1,w320,w4,w0,w3,w5,w2],[w244,w1,w6,w4,w0,w3,w2],[w244,w10,w1,w4,w0,w3,w2],[w32,w6,w4,w0,w3,w2,w11],[w10,w32,w4,w0,w3,w2,w11],[w32,w646,w4,w0,w3,w5,w2],[w9,w32,w6,w4,w0,w3,w2],[w9,w10,w32,w4,w0,w3,w2],[w9,w32,w4,w0,w3,w5,w14],[w1,w4,w321,w0,w3,w5,w2],[w32,w1,w13,w6,w0,w3,w2],[w647,w1,w4,w0,w3,w5,w2],[w1,w4,w367,w0,w3,w5,w2],[w50,w32,w4,w0,w3,w5,w2],[w1,w6,w4,w367,w0,w3,w2],[w648,w1,w6,w4,w0,w3,w2],[w32,w6,w4,w47,w0,w3,w2],[w50,w32,w6,w4,w0,w3,w2],[w649,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w650,w5,w2],[w53,w32,w4,w0,w3,w5,w2],[w32,w1,w4,w0,w3,w5,w34],[w651,w1,w4,w0,w3,w5,w2],[w1,w652,w4,w0,w3,w5,w2],[w653,w1,w4,w0,w3,w5,w2],[w654,w1,w4,w0,w3,w5,w2],[w18,w4,w0,w3,w5,w2,w78],[w17,w146,w4,w0,w3,w5,w2],[w17,w18,w6,w4,w0,w3,w2],[w10,w17,w18,w4,w0,w3,w2],[w17,w1,w4,w21,w0,w5,w2],[w1,w4,w0,w3,w5,w2,w655],[w656,w1,w4,w0,w3,w5,w2],[w146,w4,w0,w3,w15,w5,w2],[w146,w4,w0,w3,w5,w2,w11],[w9,w146,w4,w0,w3,w5,w2],[w12,w18,w1,w4,w0,w5,w2],[w322,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w657],[w124,w4,w0,w3,w5,w2,w11],[w9,w124,w4,w0,w3,w5,w2],[w36,w124,w1,w4,w3,w5,w2],[w124,w1,w6,w4,w0,w3,w2],[w10,w124,w1,w4,w0,w3,w2],[w83,w18,w1,w4,w0,w5,w2],[w22,w18,w1,w6,w4,w0,w2],[w10,w22,w18,w1,w4,w0,w2],[w1,w4,w0,w3,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_9 : LevelN true s25_T 6 s25_d_6_9 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 59 [3310184070881604616,3310747020835026962,16069456942181048114,12764009709731446112,16096478541523055157,3312699750275397650,16087776191882387314,5424027246822099474,5197962358029154580,265274395]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_10 : List (List Nat) := [[w1,w6,w4,w0,w3,w2,w116],[w10,w1,w4,w0,w3,w2,w116],[w20,w1,w4,w0,w3,w5,w116],[w1,w323,w4,w0,w3,w5,w2],[w1,w4,w21,w0,w5,w2,w116],[w12,w1,w4,w0,w5,w2,w116],[w1,w4,w0,w3,w5,w116,w33],[w1,w658,w4,w0,w3,w5,w2],[w198,w1,w6,w4,w0,w3,w2],[w198,w10,w1,w4,w0,w3,w2],[w198,w12,w1,w4,w0,w5,w2],[w120,w1,w4,w0,w3,w5,w2],[w18,w1,w16,w0,w3,w5,w2],[w18,w1,w4,w0,w3,w41,w2],[w120,w1,w4,w0,w5,w2],[w18,w1,w6,w4,w0,w15,w2],[w10,w18,w1,w4,w0,w15,w2],[w18,w1,w4,w95,w0,w5,w2],[w120,w4,w0,w3,w5,w2],[w18,w6,w4,w0,w3,w15,w2],[w10,w18,w4,w0,w3,w15,w2],[w68,w18,w4,w0,w3,w5,w2],[w659,w18,w4,w0,w3,w5,w2],[w18,w6,w4,w0,w3,w2,w11],[w10,w18,w4,w0,w3,w2,w11],[w18,w4,w21,w0,w5,w2,w11],[w12,w18,w4,w0,w5,w2,w11],[w18,w4,w0,w3,w5,w11,w33],[w9,w18,w6,w4,w0,w3,w2],[w9,w10,w18,w4,w0,w3,w2],[w9,w18,w4,w21,w0,w5,w2],[w9,w12,w18,w4,w0,w5,w2],[w9,w30,w18,w4,w0,w3,w5],[w9,w18,w4,w0,w3,w5,w14],[w1,w4,w660,w0,w3,w5,w2],[w12,w18,w1,w26,w4,w5,w2],[w1,w661,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w40,w5,w2],[w12,w36,w18,w1,w4,w5,w2],[w1,w4,w368,w0,w3,w5,w2],[w1,w6,w4,w368,w0,w3,w2],[w662,w1,w6,w4,w0,w3,w2],[w18,w1,w6,w4,w21,w0,w2],[w12,w18,w1,w6,w4,w0,w2],[w10,w18,w1,w4,w21,w0,w2],[w10,w12,w18,w1,w4,w0,w2],[w663,w1,w4,w0,w3,w5,w2],[w664,w1,w4,w0,w3,w5,w2],[w1,w185,w4,w0,w3,w5,w2],[w18,w1,w19,w0,w3,w5,w2],[w18,w1,w4,w0,w3,w51,w2],[w12,w1,w185,w4,w0,w5,w2],[w18,w1,w185,w4,w0,w5,w2],[w12,w18,w1,w79,w0,w5,w2],[w12,w18,w1,w19,w0,w5,w2],[w12,w18,w1,w4,w0,w76,w2],[w12,w18,w1,w4,w0,w51,w2],[w1,w4,w0,w665,w3,w5,w2],[w1,w666,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w245,w5,w2],[w667,w1,w4,w0,w3,w5,w2],[w199,w18,w1,w4,w0,w5,w2],[w668,w1,w4,w0,w3,w5,w2],[w669,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_10 : LevelN true s25_T 6 s25_d_6_10 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 33 [3311713827052659423,3312998819928661922,16094688788284104626,13020114535815445538,3115236623587217606,248687165103995]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_11 : List (List Nat) := [[w17,w1,w6,w4,w0,w15,w2],[w10,w17,w1,w4,w0,w15,w2],[w17,w1,w4,w95,w0,w5,w2],[w64,w4,w0,w3,w15,w5,w2],[w22,w6,w4,w0,w3,w15,w2],[w10,w22,w4,w0,w3,w15,w2],[w68,w22,w4,w0,w3,w5,w2],[w45,w1,w16,w0,w3,w5,w2],[w9,w1,w16,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w41,w2],[w137,w1,w4,w0,w15,w5,w2],[w304,w1,w4,w0,w3,w5,w2],[w1,w26,w16,w0,w3,w5,w2],[w1,w26,w4,w0,w3,w41,w2],[w1,w4,w0,w58,w15,w5,w2],[w1,w4,w0,w670,w3,w5,w2],[w36,w1,w16,w0,w3,w5,w2],[w36,w1,w4,w0,w3,w41,w2],[w1,w13,w6,w0,w3,w15,w2],[w1,w13,w4,w0,w3,w41,w2],[w1,w66,w4,w0,w3,w15,w2],[w1,w16,w6,w0,w3,w15,w2],[w10,w1,w16,w0,w3,w15,w2],[w1,w16,w4,w0,w3,w41,w2],[w90,w1,w16,w4,w0,w3,w2],[w1,w66,w16,w4,w0,w3,w2],[w175,w1,w16,w4,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w369],[w370,w1,w4,w0,w3,w5,w2],[w1,w16,w6,w0,w3,w5,w2],[w1,w16,w6,w0,w3,w2],[w10,w1,w16,w0,w3,w2],[w20,w1,w16,w0,w3,w5,w2],[w1,w66,w16,w0,w3,w15,w2],[w175,w1,w16,w0,w3,w15,w2],[w1,w16,w95,w0,w3,w5,w2],[w162,w1,w16,w0,w3,w5,w2],[w1,w16,w0,w3,w41,w5,w2],[w1,w16,w0,w3,w41,w2],[w90,w1,w16,w0,w3,w2],[w68,w1,w16,w0,w3,w5,w2],[w1,w671,w16,w0,w3,w5,w2],[w1,w16,w0,w672,w3,w5,w2],[w673,w1,w16,w0,w3,w5,w2],[w674,w1,w16,w0,w3,w5,w2],[w1,w66,w16,w0,w3,w5,w2],[w1,w66,w16,w0,w3,w2],[w175,w1,w16,w0,w3,w2],[w675,w1,w16,w0,w3,w5,w2],[w1,w16,w0,w3,w5,w2,w369],[w370,w1,w16,w0,w3,w5,w2],[w1,w16,w21,w0,w3,w5,w2],[w61,w1,w16,w0,w3,w5,w2],[w1,w16,w65,w0,w3,w5,w2],[w62,w1,w16,w0,w3,w5,w2],[w1,w16,w0,w3,w5,w2,w33],[w30,w1,w16,w0,w3,w5,w2],[w1,w16,w0,w48,w3,w5,w2],[w25,w1,w16,w0,w3,w5,w2],[w44,w1,w16,w0,w3,w5,w2],[w113,w1,w95,w0,w3,w5,w2],[w162,w113,w1,w0,w3,w5,w2],[w113,w1,w0,w3,w41,w5,w2],[w113,w1,w0,w3,w41,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_11 : LevelN true s25_T 6 s25_d_6_11 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 180 [17450884656375548746,17478215750875301300,1005160276697254712,6567143225767240182,15730997851917630650,16082903657887168465,2269040719873754162,17590363670666565875,2438170783839518040,3665723951905325079,3601528263109636921,3313579360180717764,7685613504472059091,9026108631285968376,8286397772827234173,10127524602609150146,17312645284619977503,17925328759385415538,10605405939822634029,17600876088034280159,4818724661340361773,10677463257665777142,10102128976372264891,18033221263548923788,3665799032579535917,18321451593495752190,8133225147033187373,1392043949575969]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_12 : List (List Nat) := [[w90,w113,w1,w0,w3,w2],[w68,w113,w1,w0,w3,w5,w2],[w50,w4,w0,w3,w15,w5,w2],[w35,w1,w4,w0,w15,w5,w2],[w72,w1,w4,w0,w3,w5,w2],[w6,w4,w47,w0,w3,w15,w2],[w50,w6,w4,w0,w3,w15,w2],[w1,w6,w4,w0,w15,w57,w2],[w35,w1,w6,w4,w0,w15,w2],[w1,w6,w4,w0,w3,w305,w2],[w72,w1,w6,w4,w0,w3,w2],[w72,w1,w4,w0,w3,w15,w2],[w72,w1,w4,w0,w3,w2],[w1,w6,w4,w95,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w87],[w68,w1,w6,w4,w0,w3,w2],[w1,w4,w0,w3,w186,w15,w2],[w1,w4,w0,w3,w186,w2],[w10,w1,w4,w95,w0,w3,w2],[w10,w1,w4,w0,w3,w2,w87],[w68,w10,w1,w4,w0,w3,w2],[w1,w4,w0,w80,w15,w5,w2],[w1,w4,w0,w3,w676,w5,w2],[w20,w1,w4,w0,w3,w41,w2],[w677,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w15,w5,w29],[w1,w4,w21,w0,w3,w41,w2],[w1,w4,w246,w0,w3,w5,w2],[w61,w1,w4,w0,w3,w41,w2],[w1,w4,w0,w3,w15,w5,w102],[w1,w4,w95,w0,w3,w41,w2],[w90,w1,w4,w95,w0,w3,w2],[w678,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w102],[w1,w4,w0,w3,w5,w102],[w162,w1,w4,w0,w3,w41,w2],[w90,w162,w1,w4,w0,w3,w2],[w247,w4,w0,w3,w15,w5,w2],[w679,w1,w4,w0,w3,w5,w2],[w248,w4,w0,w3,w15,w5,w2],[w1,w4,w680,w0,w3,w5,w2],[w1,w4,w0,w3,w41,w2,w33],[w1,w4,w0,w3,w5,w33,w87],[w1,w4,w0,w3,w681,w5,w2],[w1,w4,w0,w3,w682,w5,w2],[w30,w1,w4,w0,w3,w41,w2],[w30,w68,w1,w4,w0,w3,w5],[w53,w4,w0,w3,w15,w5,w2],[w1,w4,w0,w3,w15,w5,w34],[w25,w1,w4,w0,w3,w41,w2],[w225,w1,w4,w0,w3,w15,w2],[w68,w1,w4,w0,w3,w41,w2],[w225,w1,w4,w0,w3,w2],[w1,w154,w4,w0,w3,w15,w2],[w68,w90,w1,w4,w0,w3,w2],[w1,w138,w4,w0,w3,w5,w2],[w1,w138,w0,w3,w5,w2],[w1,w4,w226,w3,w5,w2],[w1,w683,w4,w0,w3,w5,w2],[w371,w4,w0,w3,w15,w5,w2],[w1,w4,w0,w3,w684,w5,w2],[w17,w1,w103,w6,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w685],[w686,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_12 : LevelN true s25_T 6 s25_d_6_12 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 158 [3310832779639410461,4830448009614323843,16088843564155378163,8133220907505879602,775514115282251250,3665649248215838202,17478997044107262461,15290529001481564164,17427103028968948977,17425327317074135325,17349537788199958029,13065750884776883501,9042462605094493683,3312345183935310763,4130609571346803573,5971741417485783775,17500217255616444475,18266535414866101549,16128848150703108909,16514134134116712018,5971536096160870623,16087006363023388146,5756776738800798064,5170259912397102093,15022070948831793067,17605379359809008081,2451697621780108589,12916455282622943967,4]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_13 : List (List Nat) := [[w36,w1,w103,w0,w3,w5,w2],[w1,w103,w6,w0,w3,w5,w2],[w1,w103,w6,w0,w3,w2],[w20,w1,w103,w0,w3,w5,w2],[w687,w1,w4,w0,w3,w5,w2],[w1,w6,w4,w200,w0,w3,w2],[w10,w1,w4,w200,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w688],[w22,w4,w0,w3,w5,w2,w78],[w1,w6,w4,w0,w3,w2,w78],[w10,w1,w4,w0,w3,w2,w78],[w1,w689,w4,w0,w3,w5,w2],[w1,w4,w21,w0,w5,w2,w78],[w12,w1,w4,w0,w5,w2,w78],[w1,w4,w0,w3,w5,w78,w33],[w1,w324,w4,w0,w3,w5,w2],[w159,w1,w6,w4,w0,w3,w2],[w159,w10,w1,w4,w0,w3,w2],[w159,w1,w4,w21,w0,w5,w2],[w17,w1,w4,w0,w3,w5,w27],[w17,w83,w1,w4,w0,w5,w2],[w17,w22,w1,w6,w4,w0,w2],[w10,w17,w22,w1,w4,w0,w2],[w17,w64,w4,w0,w3,w5,w2],[w17,w22,w6,w4,w0,w3,w2],[w10,w17,w22,w4,w0,w3,w2],[w1,w690,w4,w0,w3,w5,w2],[w17,w12,w1,w26,w4,w5,w2],[w325,w1,w4,w0,w3,w5,w2],[w17,w1,w4,w0,w58,w5,w2],[w17,w12,w36,w1,w4,w5,w2],[w17,w1,w13,w6,w0,w3,w2],[w1,w4,w219,w0,w3,w5,w2],[w17,w4,w47,w0,w3,w5,w2],[w1,w6,w4,w219,w0,w3,w2],[w691,w1,w6,w4,w0,w3,w2],[w17,w6,w4,w47,w0,w3,w2],[w17,w50,w6,w4,w0,w3,w2],[w17,w1,w6,w4,w21,w0,w2],[w17,w12,w1,w6,w4,w0,w2],[w10,w17,w1,w4,w21,w0,w2],[w10,w17,w12,w1,w4,w0,w2],[w692,w1,w4,w0,w3,w5,w2],[w17,w1,w4,w0,w3,w5,w29],[w17,w1,w4,w246,w0,w5,w2],[w1,w4,w21,w246,w0,w5,w2],[w17,w1,w4,w21,w0,w5,w29],[w17,w93,w1,w4,w21,w0,w5],[w1,w4,w0,w693,w3,w5,w2],[w17,w4,w0,w249,w3,w5,w2],[w694,w1,w4,w0,w3,w5,w2],[w17,w250,w4,w0,w3,w5,w2],[w17,w1,w4,w251,w0,w5,w2],[w1,w4,w0,w3,w695,w5,w2],[w17,w1,w4,w0,w201,w5,w2],[w696,w1,w4,w0,w3,w5,w2],[w17,w4,w0,w3,w42,w5,w2],[w17,w1,w4,w0,w3,w5,w34],[w697,w1,w4,w0,w3,w5,w2],[w17,w372,w4,w0,w3,w5,w2],[w64,w1,w4,w0,w3,w5,w27],[w64,w1,w104,w4,w0,w3,w5],[w22,w64,w1,w6,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w698]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_13 : LevelN true s25_T 6 s25_d_6_13 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 63 [7124437522293109829,7124514973902124098,1991204514256052019,18168329339278140127,3310666882329036333,2157720426151862102,126490975723013033,3115180292902642399,10908526877395629695,18384502066444734831,7405231894]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_14 : List (List Nat) := [[w373,w1,w4,w0,w3,w5,w2],[w64,w4,w0,w3,w5,w2,w11],[w9,w64,w4,w0,w3,w5,w2],[w64,w1,w26,w0,w3,w5,w2],[w64,w1,w6,w0,w3,w5,w2],[w64,w1,w6,w0,w3,w2],[w1,w4,w0,w252,w3,w5,w27],[w1,w104,w4,w0,w252,w3,w5],[w83,w1,w4,w0,w3,w5,w27],[w83,w1,w104,w4,w0,w3,w5],[w22,w227,w1,w4,w0,w3,w2],[w303,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w699],[w83,w4,w0,w3,w5,w2,w11],[w9,w83,w4,w0,w3,w5,w2],[w36,w83,w1,w4,w3,w5,w2],[w83,w1,w6,w4,w0,w3,w2],[w10,w83,w1,w4,w0,w3,w2],[w62,w83,w1,w4,w3,w5,w2],[w1,w253,w4,w0,w3,w5,w27],[w1,w253,w104,w4,w0,w3,w5],[w9,w22,w4,w0,w3,w5,w27],[w22,w1,w6,w4,w0,w3,w27],[w10,w22,w1,w4,w0,w3,w27],[w9,w1,w4,w0,w3,w5,w27],[w1,w6,w4,w0,w3,w2,w27],[w10,w1,w4,w0,w3,w2,w27],[w20,w1,w4,w0,w3,w5,w27],[w1,w374,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w27,w33],[w30,w1,w4,w0,w3,w5,w27],[w1,w4,w0,w3,w5,w27,w14],[w44,w1,w4,w0,w3,w5,w27],[w45,w1,w4,w0,w3,w5,w27],[w1,w26,w4,w0,w3,w5,w27],[w36,w1,w4,w0,w3,w5,w27],[w37,w1,w4,w0,w3,w5,w27],[w1,w6,w4,w0,w3,w5,w27],[w1,w6,w4,w0,w3,w27],[w10,w1,w4,w0,w3,w27],[w1,w374,w4,w0,w3,w5,w27],[w373,w1,w4,w0,w3,w5,w27],[w1,w4,w0,w3,w43,w5,w27],[w12,w1,w4,w0,w3,w5,w27],[w1,w4,w65,w0,w3,w5,w27],[w62,w1,w4,w0,w3,w5,w27],[w1,w4,w700,w0,w3,w5,w27],[w1,w4,w0,w3,w5,w27,w701],[w702,w1,w4,w0,w3,w5,w27],[w703,w1,w4,w0,w3,w5,w27],[w49,w1,w4,w0,w3,w5,w27],[w1,w4,w0,w3,w704,w5,w27],[w705,w1,w4,w0,w3,w5,w27],[w1,w327,w4,w0,w3,w5,w2],[w254,w1,w6,w4,w0,w3,w2],[w254,w10,w1,w4,w0,w3,w2],[w22,w1,w104,w6,w4,w0,w3],[w10,w22,w1,w104,w4,w0,w3],[w22,w6,w4,w0,w3,w2,w11],[w10,w22,w4,w0,w3,w2,w11],[w22,w4,w0,w3,w5,w11,w33],[w22,w326,w4,w0,w3,w5,w2],[w9,w22,w6,w4,w0,w3,w2],[w9,w10,w22,w4,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_14 : LevelN true s25_T 6 s25_d_6_14 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 108 [4735022591304925141,3310675410278364187,7124595851827273714,16118943142438645243,3314476563487915618,7906560902951002086,3312889009555871483,12785715366892356631,17587158214736524720,16118938694164498221,17758502557086371217,3314591186305120045,3313276616313915703,18428943698486828951,3202868240494409517,17279593648424673036,18430340884395593200,8277447564468135469,485580477172166130]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_15 : List (List Nat) := [[w9,w30,w22,w4,w0,w3,w5],[w9,w22,w4,w0,w3,w5,w14],[w1,w4,w706,w0,w3,w5,w2],[w22,w1,w4,w0,w255,w5,w2],[w707,w1,w4,w0,w3,w5,w2],[w22,w1,w4,w0,w40,w5,w2],[w1,w4,w375,w0,w3,w5,w2],[w22,w1,w4,w0,w57,w5,w2],[w1,w6,w4,w375,w0,w3,w2],[w708,w1,w6,w4,w0,w3,w2],[w22,w1,w6,w4,w0,w57,w2],[w35,w22,w1,w6,w4,w0,w2],[w709,w1,w4,w0,w3,w5,w2],[w22,w1,w4,w0,w81,w5,w2],[w22,w1,w19,w0,w3,w5,w2],[w22,w1,w4,w0,w3,w51,w2],[w1,w4,w0,w710,w3,w5,w2],[w711,w1,w4,w0,w3,w5,w2],[w1,w712,w4,w0,w3,w5,w2],[w328,w1,w4,w0,w3,w5,w2],[w713,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w714],[w715,w1,w4,w0,w3,w5,w2],[w716,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w717],[w1,w376,w4,w0,w3,w5,w2],[w1,w376,w0,w3,w5,w2],[w718,w1,w4,w0,w3,w5,w2],[w719,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w720],[w1,w721,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w256,w33],[w1,w4,w0,w3,w5,w256,w14],[w1,w4,w722,w0,w3,w5,w2],[w1,w723,w4,w0,w3,w5,w2],[w45,w1,w4,w0,w40,w5,w2],[w45,w1,w4,w0,w58,w5,w2],[w1,w4,w724,w0,w3,w5,w2],[w1,w725,w4,w0,w3,w5,w2],[w726,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w727,w3,w5,w2],[w45,w1,w4,w0,w3,w5,w29],[w728,w1,w4,w0,w3,w5,w2],[w1,w729,w4,w0,w3,w5,w2],[w45,w1,w19,w0,w3,w5,w2],[w1,w730,w4,w0,w3,w5,w2],[w731,w1,w4,w0,w3,w5,w2],[w732,w1,w4,w0,w3,w5,w2],[w733,w1,w4,w0,w3,w5,w2],[w734,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w735],[w736,w1,w4,w0,w3,w5,w2],[w257,w1,w26,w0,w3,w5,w2],[w257,w1,w13,w0,w3,w5,w2],[w737,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w738],[w1,w739,w4,w0,w3,w5,w2],[w1,w4,w21,w0,w377,w5,w2],[w740,w1,w4,w0,w3,w5,w2],[w741,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w742],[w12,w378,w1,w4,w0,w5,w2],[w1,w743,w4,w0,w3,w5,w2],[w30,w1,w4,w0,w3,w5,w258]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_15 : LevelN true s25_T 6 s25_d_6_15 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 70 [3312889282957308639,12985062393103486791,3310339802267069939,7124442829693312966,16084375129843772925,4619560114570131570,17296501421393180256,13544309765504235277,114916559484389516,68528]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_16 : List (List Nat) := [[w1,w4,w0,w3,w5,w258,w14],[w1,w4,w744,w0,w3,w5,w2],[w745,w1,w4,w0,w3,w5,w2],[w55,w1,w4,w0,w40,w5,w2],[w55,w1,w4,w0,w58,w5,w2],[w1,w4,w746,w0,w3,w5,w2],[w747,w1,w4,w0,w3,w5,w2],[w748,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w749,w3,w5,w2],[w55,w1,w4,w0,w3,w5,w29],[w750,w1,w4,w0,w3,w5,w2],[w751,w1,w4,w0,w3,w5,w2],[w55,w1,w19,w0,w3,w5,w2],[w752,w1,w4,w0,w3,w5,w2],[w1,w753,w4,w0,w3,w5,w2],[w754,w1,w4,w0,w3,w5,w2],[w1,w755,w4,w0,w3,w5,w2],[w756,w1,w4,w0,w3,w5,w2],[w9,w1,w6,w4,w0,w3,w11],[w9,w10,w1,w4,w0,w3,w11],[w9,w1,w4,w91,w0,w3,w5],[w9,w69,w1,w4,w0,w3,w5],[w1,w4,w0,w3,w5,w11,w163],[w757,w1,w4,w0,w3,w5,w2],[w1,w26,w92,w0,w3,w5,w2],[w259,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w40,w5,w2,w11],[w1,w4,w0,w58,w5,w2,w11],[w1,w4,w0,w758,w3,w5,w2],[w36,w1,w4,w91,w3,w5,w2],[w329,w1,w4,w0,w3,w5,w2],[w1,w13,w6,w0,w3,w2,w11],[w1,w13,w92,w0,w3,w5,w2],[w69,w1,w13,w4,w0,w5,w2],[w202,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w3,w759,w5,w2],[w37,w1,w4,w0,w105,w5,w2],[w50,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w3,w5,w11,w56],[w220,w1,w4,w0,w3,w5,w2],[w1,w6,w92,w0,w3,w5,w2],[w6,w4,w47,w0,w3,w2,w11],[w50,w6,w4,w0,w3,w2,w11],[w1,w6,w4,w0,w3,w11,w56],[w1,w6,w4,w0,w3,w2,w306],[w220,w1,w6,w4,w0,w3,w2],[w1,w6,w92,w0,w3,w2,w11],[w1,w6,w92,w0,w3,w2],[w1,w6,w4,w0,w3,w11,w33],[w1,w6,w4,w91,w0,w3,w2],[w1,w6,w4,w0,w105,w3,w2],[w69,w1,w6,w4,w0,w3,w2],[w10,w1,w4,w0,w3,w11,w33],[w10,w1,w4,w91,w0,w3,w2],[w10,w1,w4,w0,w105,w3,w2],[w10,w69,w1,w4,w0,w3,w2],[w1,w4,w0,w3,w5,w11,w29],[w760,w1,w4,w0,w3,w5,w2],[w69,w1,w4,w21,w0,w5,w2],[w203,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w3,w761,w5,w2],[w108,w4,w0,w3,w5,w2,w11],[w1,w19,w0,w3,w5,w2,w11],[w1,w4,w0,w3,w51,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_16 : LevelN true s25_T 6 s25_d_6_16 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 93 [3174866536682797824,9430275398536205910,9430357106307030881,18325121723632252338,15819162259941163277,9189866081611350719,5665256214443339255,3313104371173567987,17491755284956132536,3672547916577466413,6572367991854291803,16497707842496492299,7376195660559408605,17883223371445797599,8]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_17 : List (List Nat) := [[w1,w4,w0,w3,w5,w109,w11],[w1,w4,w0,w3,w762,w5,w2],[w12,w1,w4,w0,w105,w5,w2],[w160,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w763,w3,w5,w2],[w61,w1,w4,w91,w3,w5,w2],[w247,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w3,w5,w11,w260],[w764,w1,w4,w0,w3,w5,w2],[w248,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w765,w3,w5,w2],[w62,w1,w4,w91,w3,w5,w2],[w1,w4,w91,w3,w5,w11,w33],[w69,w1,w4,w0,w3,w5,w33],[w766,w1,w4,w0,w3,w5,w2],[w53,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w3,w5,w11,w34],[w767,w1,w4,w0,w3,w5,w2],[w69,w1,w4,w0,w48,w5,w2],[w379,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w3,w768,w5,w2],[w49,w1,w4,w0,w105,w5,w2],[w769,w1,w4,w0,w3,w5,w2],[w1,w330,w4,w0,w3,w5,w2],[w1,w261,w4,w0,w3,w5,w14],[w9,w1,w770,w0,w3,w5,w2],[w9,w30,w1,w4,w380,w3,w5],[w9,w1,w4,w771,w0,w5,w2],[w9,w772,w1,w4,w0,w5,w2],[w9,w1,w4,w773,w0,w3,w2],[w9,w30,w1,w4,w125,w3,w5],[w774,w1,w4,w0,w3,w5,w2],[w36,w1,w4,w125,w3,w5,w2],[w1,w6,w4,w125,w0,w3,w2],[w10,w1,w4,w125,w0,w3,w2],[w62,w1,w4,w125,w3,w5,w2],[w9,w1,w121,w0,w3,w5,w2],[w9,w1,w4,w0,w88,w5,w14],[w9,w1,w4,w0,w775,w3,w2],[w1,w121,w4,w0,w3,w5,w2],[w1,w121,w0,w3,w5,w2],[w1,w6,w4,w0,w3,w88,w2],[w10,w1,w4,w0,w3,w88,w2],[w9,w1,w4,w0,w164,w5,w14],[w776,w1,w4,w0,w3,w5,w2],[w1,w6,w4,w0,w164,w3,w2],[w10,w1,w4,w0,w164,w3,w2],[w1,w777,w4,w0,w3,w5,w2],[w778,w1,w4,w0,w3,w5,w2],[w9,w381,w4,w0,w3,w5,w2],[w9,w1,w4,w0,w40,w5,w2],[w9,w1,w4,w0,w58,w5,w2],[w9,w1,w4,w0,w3,w5,w262],[w1,w779,w4,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w5,w147],[w9,w1,w13,w6,w0,w3,w2],[w780,w1,w4,w0,w3,w5,w2],[w9,w263,w4,w0,w3,w5,w2],[w1,w221,w4,w0,w3,w5,w2],[w9,w4,w47,w0,w3,w5,w2],[w1,w6,w221,w4,w0,w3,w2],[w781,w1,w6,w4,w0,w3,w2],[w9,w6,w4,w47,w0,w3,w2],[w9,w50,w6,w4,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_17 : LevelN true s25_T 6 s25_d_6_17 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 62 [4320657947285270005,16085716029885775996,3310199461532765314,3310199462643818265,17297000286364294969,4834946184594282797,6580648757907854047,5414461865786277116,13227880501548548019,16453556]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_18 : List (List Nat) := [[w9,w30,w1,w6,w4,w0,w3],[w9,w1,w6,w4,w0,w3,w14],[w9,w30,w10,w1,w4,w0,w3],[w9,w10,w1,w4,w0,w3,w14],[w1,w4,w331,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w5,w29],[w9,w1,w4,w21,w0,w5,w14],[w1,w4,w0,w3,w782,w5,w2],[w9,w204,w4,w0,w3,w5,w2],[w9,w205,w1,w4,w0,w3,w5],[w783,w1,w4,w0,w3,w5,w2],[w9,w110,w4,w0,w3,w5,w2],[w9,w1,w19,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w51,w2],[w206,w9,w1,w4,w0,w3,w5],[w9,w12,w1,w4,w0,w5,w14],[w784,w1,w4,w0,w3,w5,w2],[w9,w131,w4,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w5,w165],[w1,w4,w785,w0,w3,w5,w2],[w9,w4,w0,w249,w3,w5,w2],[w786,w1,w4,w0,w3,w5,w2],[w9,w250,w4,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w5,w264],[w9,w30,w166,w4,w0,w3,w5],[w9,w30,w167,w4,w0,w3,w5],[w9,w1,w4,w0,w3,w168,w5],[w1,w4,w0,w787,w3,w5,w2],[w9,w4,w0,w3,w42,w5,w2],[w9,w1,w4,w0,w3,w5,w34],[w788,w1,w4,w0,w3,w5,w2],[w9,w382,w4,w0,w3,w5,w2],[w9,w126,w4,w0,w3,w5,w14],[w9,w148,w4,w0,w3,w5,w14],[w9,w1,w4,w107,w0,w3,w5],[w1,w26,w4,w789,w0,w3,w2],[w790,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w791],[w1,w4,w0,w3,w5,w2,w383],[w1,w4,w0,w3,w5,w383],[w20,w1,w236,w0,w3,w5,w2],[w792,w1,w4,w0,w3,w5,w2],[w1,w19,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w793],[w1,w4,w0,w3,w5,w2,w794],[w20,w137,w1,w0,w3,w5,w2],[w20,w1,w26,w0,w3,w5,w163],[w1,w4,w0,w3,w5,w163,w14],[w149,w1,w26,w0,w3,w5,w2],[w20,w1,w26,w265,w3,w5,w2],[w20,w1,w26,w169,w3,w5,w2],[w20,w1,w26,w3,w43,w5,w2],[w20,w12,w1,w26,w3,w5,w2],[w20,w1,w26,w0,w3,w5,w14],[w12,w1,w26,w4,w5,w2,w14],[w25,w12,w1,w26,w4,w5,w2],[w26,w4,w0,w3,w42,w5,w2],[w53,w26,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w795,w5,w2],[w384,w1,w26,w0,w3,w5,w2],[w1,w26,w4,w0,w3,w5,w34],[w1,w796,w4,w0,w3,w5,w2],[w797,w1,w4,w0,w3,w5,w2],[w1,w798,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_18 : LevelN true s25_T 6 s25_d_6_18 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 55 [17797235183351541563,17481053964275517741,12190664827618826541,13115468235135258097,5827597641990090234,7187063251038032598,772806151013764919,1]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_19 : List (List Nat) := [[w1,w799,w4,w0,w3,w5,w2],[w800,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w801],[w259,w1,w13,w0,w3,w5,w2],[w1,w4,w0,w48,w40,w5,w2],[w25,w1,w4,w0,w40,w5,w2],[w385,w1,w4,w0,w3,w5,w2],[w802,w1,w4,w0,w40,w5,w2],[w803,w1,w4,w0,w40,w5,w2],[w1,w19,w0,w40,w5,w2],[w1,w4,w0,w139,w40,w5,w2],[w1,w4,w0,w139,w40,w2],[w804,w1,w4,w0,w40,w2],[w385,w1,w4,w0,w40,w5,w2],[w44,w1,w4,w0,w40,w5,w2],[w12,w1,w4,w58,w5,w2],[w1,w4,w0,w3,w5,w2,w207],[w1,w4,w0,w3,w5,w207],[w49,w1,w4,w0,w58,w5,w2],[w1,w4,w0,w58,w5,w2,w14],[w1,w4,w0,w58,w805,w5,w2],[w806,w1,w4,w0,w58,w5,w2],[w807,w1,w4,w0,w58,w5,w2],[w1,w4,w0,w58,w5,w2,w207],[w1,w4,w0,w58,w5,w207],[w808,w1,w4,w0,w58,w5],[w44,w1,w4,w0,w58,w5,w2],[w1,w13,w0,w3,w5,w2,w262],[w1,w13,w19,w0,w3,w5,w2],[w36,w144,w1,w13,w3,w5,w2],[w12,w36,w1,w13,w3,w5,w2],[w12,w333,w1,w4,w3,w5,w2],[w12,w36,w1,w19,w3,w5,w2],[w12,w36,w1,w4,w3,w76,w2],[w12,w36,w1,w4,w3,w51,w2],[w12,w36,w1,w4,w5,w2,w14],[w25,w12,w36,w1,w4,w5,w2],[w1,w4,w0,w3,w809,w5,w2],[w36,w4,w0,w3,w42,w5,w2],[w53,w36,w4,w0,w3,w5,w2],[w386,w36,w1,w4,w3,w5,w2],[w36,w1,w4,w0,w3,w5,w34],[w810,w1,w4,w0,w3,w5,w2],[w36,w1,w191,w0,w3,w5,w2],[w1,w4,w0,w334,w3,w5,w2],[w36,w1,w86,w0,w3,w5,w2],[w36,w1,w4,w107,w3,w5,w2],[w811,w1,w4,w0,w3,w5,w2],[w36,w1,w4,w150,w3,w5,w2],[w812,w1,w4,w0,w3,w5,w2],[w36,w1,w4,w387,w3,w5,w2],[w1,w13,w6,w190,w0,w3,w2],[w1,w13,w4,w813,w0,w3,w2],[w814,w1,w4,w0,w3,w5,w2],[w122,w1,w13,w6,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w815],[w122,w1,w6,w0,w3,w5,w2],[w122,w1,w6,w0,w3,w2],[w202,w1,w13,w0,w3,w5,w2],[w1,w13,w0,w3,w5,w2,w266],[w1,w13,w6,w0,w388,w3,w2],[w1,w13,w4,w816,w0,w3,w2],[w144,w1,w13,w6,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w817]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_19 : LevelN true s25_T 6 s25_d_6_19 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 136 [3310324808959261622,13226837007420329754,16107205628512100226,8716614684241687970,15697757057156251471,11736286268377856137,1006705102348612859,16130255528971657064,17984703858962464418,17745019662083739970,3390067795571767853,4486422600810156756,9286290550173942521,1275327714905766296,16082632045799518943,3111408905678871970,733517950829649665,3111415603204906905,3313447333438523281,1008442054789544763,5425512836823674792,769339017902939]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_20 : List (List Nat) := [[w20,w144,w1,w0,w3,w5,w2],[w1,w13,w6,w0,w3,w2,w147],[w20,w1,w13,w0,w3,w5,w147],[w1,w4,w0,w3,w5,w147,w33],[w50,w1,w13,w0,w3,w5,w2],[w1,w13,w0,w3,w5,w2,w56],[w1,w13,w6,w47,w0,w3,w2],[w50,w1,w13,w6,w0,w3,w2],[w1,w13,w6,w389,w0,w3,w2],[w1,w13,w6,w0,w117,w3,w2],[w99,w1,w13,w6,w0,w3,w2],[w1,w13,w6,w0,w3,w57,w2],[w1,w13,w6,w0,w57,w2],[w35,w1,w13,w6,w0,w2],[w1,w13,w6,w0,w3,w2,w56],[w1,w13,w6,w0,w3,w43,w2],[w12,w1,w13,w6,w0,w3,w2],[w1,w13,w6,w0,w3,w2,w33],[w30,w1,w13,w6,w0,w3,w2],[w1,w13,w6,w0,w3,w2,w14],[w149,w1,w13,w0,w3,w5,w2],[w20,w1,w13,w0,w81,w5,w2],[w20,w1,w13,w0,w80,w5,w2],[w20,w1,w13,w0,w3,w5,w14],[w1,w13,w4,w0,w3,w51,w2],[w1,w4,w0,w818,w3,w5,w2],[w390,w1,w13,w0,w3,w5,w2],[w1,w4,w819,w0,w3,w5,w2],[w820,w1,w4,w0,w3,w5,w2],[w1,w821,w4,w0,w3,w5,w2],[w1,w13,w267,w0,w3,w5,w2],[w1,w822,w4,w0,w3,w5,w2],[w823,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w824],[w1,w4,w0,w3,w5,w2,w825],[w37,w1,w4,w0,w3,w5,w29],[w1,w4,w0,w826,w3,w5,w2],[w827,w1,w4,w0,w3,w5,w2],[w37,w1,w155,w0,w3,w5,w2],[w1,w4,w0,w3,w828,w5,w2],[w829,w1,w4,w0,w3,w5,w2],[w37,w4,w0,w3,w42,w5,w2],[w53,w37,w4,w0,w3,w5,w2],[w37,w1,w4,w0,w3,w5,w34],[w830,w1,w4,w0,w3,w5,w2],[w222,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w223],[w1,w4,w0,w3,w5,w2,w391],[w1,w4,w21,w0,w57,w5,w2],[w25,w1,w4,w0,w57,w5,w2],[w392,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w393],[w12,w35,w1,w4,w0,w5,w2],[w35,w1,w4,w0,w5,w2,w14],[w30,w1,w4,w0,w3,w5,w56],[w1,w4,w111,w3,w5,w2,w56],[w1,w4,w111,w3,w5,w2],[w67,w1,w4,w3,w5,w2,w56],[w1,w4,w0,w3,w5,w56,w14],[w1,w4,w0,w394,w3,w5,w2],[w1,w6,w4,w0,w3,w5,w29],[w395,w1,w4,w0,w3,w5,w2],[w1,w158,w6,w0,w3,w5,w2],[w1,w4,w89,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_20 : LevelN true s25_T 6 s25_d_6_20 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 81 [12889280466195279159,13036930458639822662,4565422935818320821,13500440777061830138,10028948703113568187,16112522651023630267,12889245146753661618,10439268108831210428,12173626099213274033,1004604605307204319,1006353366010355513,4915731334148676953,1130958323]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_21 : List (List Nat) := [[w1,w19,w6,w0,w3,w5,w2],[w1,w4,w396,w0,w3,w5,w2],[w397,w1,w4,w0,w3,w5,w2],[w1,w398,w4,w0,w3,w5,w2],[w399,w1,w4,w0,w3,w5,w2],[w1,w6,w86,w0,w3,w5,w2],[w1,w400,w4,w0,w3,w5,w2],[w50,w1,w4,w47,w0,w3,w2],[w1,w4,w47,w0,w117,w3,w2],[w1,w4,w47,w0,w3,w2,w56],[w1,w6,w153,w47,w0,w3,w2],[w1,w6,w4,w831,w0,w3,w2],[w1,w6,w4,w832,w0,w3,w2],[w307,w1,w6,w4,w0,w3,w2],[w222,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w833,w0,w3,w2],[w1,w6,w4,w0,w3,w308,w2],[w1,w6,w4,w834,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w223],[w50,w99,w1,w4,w0,w3,w2],[w50,w35,w1,w4,w0,w3,w2],[w835,w1,w6,w4,w0,w3,w2],[w836,w1,w6,w4,w0,w3,w2],[w35,w1,w4,w0,w117,w3,w2],[w1,w6,w4,w0,w837,w3,w2],[w838,w1,w6,w4,w0,w3,w2],[w839,w1,w6,w4,w0,w3,w2],[w1,w840,w6,w4,w0,w3,w2],[w841,w1,w6,w4,w0,w3,w2],[w842,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w3,w843,w2],[w844,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w845,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w391],[w846,w1,w6,w4,w0,w3,w2],[w99,w1,w4,w0,w3,w2,w56],[w847,w1,w6,w4,w0,w3,w2],[w848,w1,w6,w4,w0,w3,w2],[w35,w1,w4,w0,w3,w57,w2],[w1,w6,w389,w0,w3,w57,w2],[w1,w6,w4,w21,w0,w57,w2],[w12,w1,w6,w4,w0,w57,w2],[w1,w6,w4,w849,w0,w3,w2],[w1,w6,w4,w0,w57,w2,w14],[w25,w1,w6,w4,w0,w57,w2],[w1,w6,w4,w0,w3,w2,w850],[w392,w1,w6,w4,w0,w3,w2],[w1,w309,w6,w4,w0,w3,w2],[w851,w1,w6,w4,w0,w3,w2],[w1,w852,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w393],[w853,w1,w6,w4,w0,w3,w2],[w35,w1,w4,w0,w3,w2,w56],[w35,w1,w6,w4,w21,w0,w2],[w12,w35,w1,w6,w4,w0,w2],[w35,w1,w6,w4,w0,w2,w14],[w25,w35,w1,w6,w4,w0,w2],[w854,w1,w6,w4,w0,w3,w2],[w855,w1,w6,w4,w0,w3,w2],[w30,w1,w6,w4,w0,w3,w56],[w1,w6,w4,w111,w0,w3,w2],[w1,w6,w4,w111,w3,w2,w56],[w1,w6,w4,w111,w3,w2],[w67,w1,w6,w4,w3,w2,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_21 : LevelN true s25_T 6 s25_d_6_21 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 139 [4747771533193305924,10948322021313131572,13813348245772826767,18357585502996211449,2161498270736550429,2247365249497767338,18132018813312300476,17559285542455326989,14042109253278176557,6596416601180614833,1008457981541663455,17008754585757301705,4449753866644435187,16108034123174829104,7795153369322878146,16114406388287796032,17523775190372400577,13313448893956022258,12406847163846045168,3155947950852403339,14051425297106649823,16134442467459021581,1007314138743829392,59826153]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_22 : List (List Nat) := [[w67,w1,w6,w4,w3,w2],[w1,w6,w4,w0,w3,w56,w14],[w1,w6,w4,w0,w856,w3,w2],[w857,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w112,w3,w2],[w123,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w394,w3,w2],[w12,w1,w6,w4,w21,w3,w2],[w1,w6,w4,w21,w0,w3,w29],[w1,w6,w4,w0,w3,w2,w29],[w1,w6,w4,w0,w3,w29],[w268,w1,w6,w4,w0,w3,w2],[w93,w1,w6,w4,w21,w0,w3],[w1,w6,w4,w21,w3,w43,w2],[w1,w6,w4,w21,w0,w2,w14],[w25,w1,w6,w4,w21,w0,w2],[w203,w1,w6,w4,w0,w3,w2],[w204,w1,w6,w4,w0,w3,w2],[w395,w1,w6,w4,w0,w3,w2],[w1,w158,w6,w0,w3,w2],[w205,w1,w6,w4,w0,w3,w2],[w1,w110,w6,w4,w0,w3,w2],[w108,w1,w6,w4,w0,w3,w2],[w12,w1,w4,w89,w0,w3,w2],[w1,w6,w4,w89,w0,w3,w2],[w1,w4,w89,w0,w3,w2],[w12,w1,w71,w4,w0,w3,w2],[w12,w1,w19,w6,w0,w3,w2],[w1,w19,w6,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w109],[w206,w1,w6,w4,w0,w3,w2],[w12,w61,w1,w6,w4,w3,w2],[w12,w1,w6,w4,w0,w2,w14],[w25,w12,w1,w6,w4,w0,w2],[w1,w131,w6,w4,w0,w3,w2],[w160,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w396,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w165],[w208,w1,w6,w4,w0,w3,w2],[w269,w1,w6,w4,w0,w3,w2],[w397,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w3,w33,w14],[w1,w6,w4,w0,w201,w3,w2],[w199,w1,w6,w4,w0,w3,w2],[w1,w166,w6,w4,w0,w3,w2],[w167,w1,w6,w4,w0,w3,w2],[w1,w6,w398,w4,w0,w3,w2],[w1,w6,w4,w0,w3,w168,w2],[w1,w6,w4,w0,w209,w3,w2],[w126,w1,w6,w4,w0,w3,w2],[w148,w1,w6,w4,w0,w3,w2],[w399,w1,w6,w4,w0,w3,w2],[w1,w6,w86,w0,w3,w2,w14],[w1,w6,w86,w0,w3,w2],[w1,w6,w4,w107,w0,w3,w2],[w25,w1,w6,w4,w0,w3,w14],[w1,w132,w6,w4,w0,w3,w2],[w114,w1,w6,w4,w0,w3,w2],[w1,w6,w400,w4,w0,w3,w2],[w1,w6,w4,w150,w0,w3,w2],[w10,w1,w4,w0,w112,w3,w2],[w10,w123,w1,w4,w0,w3,w2],[w10,w12,w1,w4,w21,w3,w2],[w10,w1,w4,w21,w0,w3,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_22 : LevelN true s25_T 6 s25_d_6_22 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 175 [16093910135253990971,1006698415185064369,16093910100939431690,3314527141360433602,14042131476475076588,18357528625163283967,3310377581415438861,13093569726862127901,5489310531152861936,17704444900465689311,16083281205080567085,3311047620741514194,12799051117903459149,16082618621053046580,1099739686746994320,3311006854016982851,17929638795250175947,17785523317990464816,3800274196765551507,18213365430040603435,3255533889253317933,12649817448723763935,16102917287278620150,6570150620838038738,16140107161514729261,2174662145452405408,12913223306847663283,18285423092798080180,12817036539571731501,17645911776148991481,460764438061]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_23 : List (List Nat) := [[w10,w1,w4,w0,w3,w2,w29],[w10,w1,w4,w0,w3,w29],[w268,w10,w1,w4,w0,w3,w2],[w10,w93,w1,w4,w21,w0,w3],[w10,w1,w4,w21,w3,w43,w2],[w10,w1,w4,w21,w0,w2,w14],[w25,w10,w1,w4,w21,w0,w2],[w10,w203,w1,w4,w0,w3,w2],[w10,w204,w1,w4,w0,w3,w2],[w205,w10,w1,w4,w0,w3,w2],[w12,w189,w1,w4,w0,w3,w2],[w189,w1,w4,w0,w3,w2],[w10,w1,w110,w4,w0,w3,w2],[w10,w108,w1,w4,w0,w3,w2],[w10,w12,w1,w19,w0,w3,w2],[w10,w1,w19,w0,w3,w2],[w10,w1,w4,w0,w3,w2,w109],[w206,w10,w1,w4,w0,w3,w2],[w10,w12,w61,w1,w4,w3,w2],[w10,w12,w1,w4,w0,w2,w14],[w25,w10,w12,w1,w4,w0,w2],[w10,w1,w131,w4,w0,w3,w2],[w10,w160,w1,w4,w0,w3,w2],[w10,w1,w142,w0,w3,w2],[w10,w1,w4,w0,w3,w2,w165],[w10,w208,w1,w4,w0,w3,w2],[w10,w269,w1,w4,w0,w3,w2],[w10,w1,w4,w0,w3,w33,w14],[w10,w1,w4,w0,w201,w3,w2],[w10,w199,w1,w4,w0,w3,w2],[w10,w1,w166,w4,w0,w3,w2],[w10,w167,w1,w4,w0,w3,w2],[w10,w1,w4,w0,w3,w168,w2],[w10,w1,w4,w0,w209,w3,w2],[w10,w126,w1,w4,w0,w3,w2],[w10,w148,w1,w4,w0,w3,w2],[w10,w1,w4,w107,w0,w3,w2],[w25,w10,w1,w4,w0,w3,w14],[w10,w1,w132,w4,w0,w3,w2],[w10,w114,w1,w4,w0,w3,w2],[w10,w1,w4,w150,w0,w3,w2],[w20,w1,w4,w0,w353,w5,w2],[w20,w1,w4,w0,w354,w5,w2],[w143,w270,w4,w0,w3,w5,w2],[w271,w149,w4,w0,w3,w5,w2],[w20,w858,w1,w4,w0,w3,w2],[w149,w1,w4,w0,w3,w5,w14],[w272,w1,w4,w265,w3,w5,w2],[w20,w1,w4,w859,w0,w3,w2],[w20,w1,w4,w0,w860,w5,w2],[w20,w1,w4,w0,w861,w5,w2],[w401,w1,w4,w169,w3,w5,w2],[w62,w1,w4,w169,w3,w5,w2],[w273,w1,w4,w0,w81,w5,w2],[w20,w1,w4,w0,w81,w5,w14],[w20,w1,w4,w0,w862,w3,w2],[w1,w4,w21,w0,w81,w5,w2],[w1,w4,w0,w48,w81,w5,w2],[w274,w1,w4,w0,w80,w5,w2],[w20,w1,w4,w0,w80,w5,w14],[w12,w1,w4,w0,w80,w5,w2],[w49,w1,w4,w0,w80,w5,w2],[w1,w4,w343,w0,w3,w5,w2],[w402,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_23 : LevelN true s25_T 6 s25_d_6_23 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 73 [7740401528160311343,10245119401203202516,16113367054445828560,15841762436659795938,16347843095078023867,12684033083132751355,3304883338372591095,8934629233773436717,13903420255934623228,3399639319162334711,16088194115668538079,7113421177911898866,6697121344]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_24 : List (List Nat) := [[w20,w1,w4,w0,w3,w5,w29],[w20,w1,w4,w21,w0,w5,w14],[w863,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w864,w5,w2],[w20,w1,w158,w0,w3,w5,w2],[w865,w1,w4,w0,w3,w5,w2],[w403,w1,w4,w0,w3,w5,w2],[w20,w1,w19,w0,w3,w5,w2],[w20,w1,w4,w0,w3,w51,w2],[w20,w12,w1,w4,w0,w5,w14],[w866,w1,w4,w0,w3,w5,w2],[w867,w1,w4,w0,w3,w5,w2],[w20,w1,w142,w0,w3,w5,w2],[w20,w1,w4,w0,w3,w5,w165],[w1,w4,w868,w0,w3,w5,w2],[w869,w1,w4,w0,w3,w5,w2],[w870,w1,w4,w0,w3,w5,w2],[w871,w1,w4,w0,w3,w5,w2],[w20,w1,w155,w0,w3,w5,w2],[w1,w4,w0,w872,w3,w5,w2],[w404,w1,w4,w0,w3,w5,w2],[w20,w4,w0,w3,w42,w5,w2],[w20,w53,w4,w0,w3,w5,w2],[w20,w1,w4,w0,w3,w5,w34],[w873,w1,w4,w0,w3,w5,w2],[w874,w1,w4,w0,w3,w5,w2],[w20,w1,w191,w0,w3,w5,w2],[w20,w1,w86,w0,w3,w5,w14],[w1,w82,w21,w0,w3,w5,w2],[w1,w4,w0,w112,w3,w5,w29],[w93,w1,w4,w0,w112,w3,w5],[w1,w4,w21,w0,w229,w3,w2],[w1,w82,w4,w0,w3,w5,w2],[w1,w82,w0,w3,w5,w2],[w875,w1,w4,w0,w3,w5,w2],[w123,w1,w4,w0,w3,w5,w29],[w123,w93,w1,w4,w0,w3,w5],[w1,w876,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w877],[w12,w151,w1,w4,w3,w5,w2],[w151,w1,w4,w0,w3,w5,w29],[w151,w93,w1,w4,w0,w3,w5],[w1,w4,w0,w3,w5,w2,w878],[w151,w1,w4,w3,w43,w5,w2],[w275,w1,w4,w0,w3,w5,w29],[w275,w93,w1,w4,w0,w3,w5],[w1,w4,w21,w0,w5,w29,w14],[w1,w405,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w29,w14],[w44,w1,w4,w0,w3,w5,w29],[w879,w1,w4,w0,w3,w5,w29],[w1,w4,w0,w3,w5,w29,w880],[w881,w1,w4,w0,w3,w5,w29],[w882,w1,w4,w0,w3,w5,w29],[w1,w405,w4,w0,w3,w5,w29],[w402,w1,w4,w0,w3,w5,w29],[w49,w1,w4,w0,w3,w5,w29],[w1,w4,w0,w3,w883,w5,w29],[w884,w1,w4,w0,w3,w5,w29],[w1,w885,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w29],[w228,w1,w4,w3,w5,w2],[w126,w1,w4,w21,w0,w5,w2],[w344,w1,w4,w21,w0,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_24 : LevelN true s25_T 6 s25_d_6_24 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 84 [7004954439315616479,11021073491889156831,5705484997790023990,11470094596101352201,3312729162602181343,10989029034267520959,18154818488319668959,17425235567293353773,16136166558616477229,4464819375521529842,278977152449201936,279179393889039059,17655200790750397172,3310940532048224317,17031022]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_25 : List (List Nat) := [[w114,w1,w4,w21,w0,w5,w2],[w1,w4,w886,w0,w3,w5,w2],[w887,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w888],[w335,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w889],[w1,w4,w0,w3,w5,w2,w890],[w4,w0,w3,w42,w43,w5,w2],[w53,w4,w0,w3,w43,w5,w2],[w1,w4,w0,w3,w43,w5,w34],[w1,w891,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w892,w5,w2],[w1,w110,w79,w0,w3,w5,w2],[w1,w110,w19,w0,w3,w5,w2],[w1,w110,w4,w0,w3,w76,w2],[w1,w110,w4,w0,w3,w51,w2],[w106,w12,w1,w4,w0,w3,w5],[w336,w1,w4,w0,w3,w5,w2],[w106,w1,w4,w0,w3,w5,w2],[w106,w1,w4,w0,w3,w5],[w108,w1,w79,w0,w3,w5,w2],[w108,w1,w19,w0,w3,w5,w2],[w108,w1,w4,w0,w3,w76,w2],[w108,w1,w4,w0,w3,w51,w2],[w893,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w894],[w1,w79,w0,w3,w76,w2],[w1,w79,w0,w3,w51,w5,w2],[w1,w79,w0,w3,w51,w2],[w1,w79,w0,w3,w5,w2,w109],[w25,w12,w1,w79,w0,w5,w2],[w1,w19,w4,w0,w3,w76,w2],[w1,w19,w4,w0,w3,w51,w2],[w1,w19,w0,w3,w76,w2],[w1,w19,w0,w3,w51,w5,w2],[w1,w19,w0,w3,w51,w2],[w1,w19,w0,w3,w5,w2,w109],[w12,w1,w71,w19,w0,w3,w2],[w188,w12,w1,w19,w0,w3,w2],[w25,w12,w1,w19,w0,w5,w2],[w1,w71,w19,w4,w0,w3,w2],[w188,w1,w19,w4,w0,w3,w2],[w1,w4,w0,w3,w5,w2,w406],[w346,w1,w19,w0,w3,w5,w2],[w1,w19,w895,w0,w3,w5,w2],[w347,w1,w19,w0,w3,w5,w2],[w896,w1,w19,w0,w3,w5,w2],[w1,w71,w19,w0,w3,w5,w2],[w1,w71,w19,w0,w3,w2],[w188,w1,w19,w0,w3,w2],[w897,w1,w19,w0,w3,w5,w2],[w1,w19,w0,w3,w5,w2,w406],[w403,w1,w19,w0,w3,w5,w2],[w1,w19,w0,w48,w3,w5,w2],[w25,w1,w19,w0,w3,w5,w2],[w44,w1,w19,w0,w3,w5,w2],[w1,w4,w0,w3,w76,w2,w109],[w12,w1,w345,w4,w0,w3,w2],[w25,w12,w1,w4,w0,w76,w2],[w1,w4,w0,w3,w51,w2,w109],[w230,w12,w1,w4,w0,w3,w2],[w25,w12,w1,w4,w0,w51,w2],[w230,w1,w4,w0,w3,w2],[w25,w1,w4,w0,w3,w51,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_25 : LevelN true s25_T 6 s25_d_6_25 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 137 [5336194034968778854,17906380254852088799,4463559300897266189,279082705545846688,5827461302630497785,3528462753303027494,15541990451179287311,13776779578280112361,15005423585084869589,15654404053733945592,17862084940148846075,17338187658164463885,5185965576706543451,16122251080586101727,1432012706038018067,17888647309112083442,16122187329679911725,4467012138610587155,10465793873320721681,11736305523874206687,16122250684339444179,1431911006278317218,16127739871436442588,17307606321498816019,4682340494715764528,3493722580]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_26 : List (List Nat) := [[w1,w898,w4,w0,w3,w5,w2],[w1,w140,w4,w0,w3,w5,w2],[w1,w140,w0,w3,w5,w2],[w12,w1,w142,w4,w3,w5,w2],[w12,w4,w0,w3,w42,w5,w2],[w53,w12,w4,w0,w3,w5,w2],[w12,w1,w4,w0,w3,w5,w34],[w12,w126,w1,w4,w0,w5,w2],[w12,w899,w1,w4,w0,w5,w2],[w12,w114,w1,w4,w0,w5,w2],[w900,w1,w4,w0,w3,w5,w2],[w337,w1,w4,w0,w3,w5,w2],[w901,w1,w4,w0,w3,w5,w2],[w902,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w903],[w1,w4,w0,w3,w5,w2,w904],[w1,w905,w4,w0,w3,w5,w2],[w906,w1,w4,w0,w3,w5,w2],[w1,w187,w4,w0,w3,w5,w2],[w1,w187,w0,w3,w5,w2],[w907,w1,w4,w0,w3,w5,w2],[w1,w908,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w909],[w1,w4,w0,w3,w5,w2,w910],[w1,w911,w4,w0,w3,w5,w2],[w912,w1,w4,w0,w3,w5,w2],[w1,w913,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w914],[w1,w915,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w260,w14],[w916,w1,w4,w0,w3,w5,w2],[w1,w4,w917,w0,w3,w5,w2],[w918,w1,w4,w0,w3,w5,w2],[w919,w1,w4,w0,w3,w5,w2],[w920,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w921],[w1,w4,w0,w3,w5,w2,w922],[w1,w407,w4,w0,w3,w5,w2],[w1,w407,w0,w3,w5,w2],[w25,w1,w4,w0,w245,w5,w2],[w923,w1,w4,w0,w3,w5,w2],[w924,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w925],[w1,w4,w251,w0,w5,w2,w14],[w1,w926,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w264,w14],[w1,w4,w0,w927,w3,w5,w2],[w62,w1,w4,w107,w3,w5,w2],[w928,w1,w4,w0,w3,w5,w2],[w62,w1,w4,w150,w3,w5,w2],[w929,w1,w4,w0,w3,w5,w2],[w208,w1,w4,w0,w3,w5,w14],[w338,w1,w4,w0,w3,w5,w2],[w1,w237,w4,w0,w3,w5,w14],[w4,w0,w3,w42,w5,w2,w33],[w53,w4,w0,w3,w5,w2,w33],[w1,w4,w0,w3,w5,w33,w34],[w930,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w931,w5,w2],[w148,w1,w4,w0,w3,w5,w33],[w1,w4,w107,w3,w5,w33,w14],[w932,w1,w4,w0,w3,w5,w2],[w1,w141,w4,w0,w3,w5,w2],[w1,w141,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_26 : LevelN true s25_T 6 s25_d_6_26 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 90 [2584993815824883520,16069965946723384816,2081012660984003859,17965993399460787184,7124456152221596973,2265866667267400230,11592189864920086967,1004324913726193928,13671690478611708826,16111764281743053192,1234617374624890322,16348063546164174656,2584839952778977167,4]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_27 : List (List Nat) := [[w339,w1,w4,w0,w3,w5,w2],[w933,w1,w4,w0,w3,w5,w2],[w1,w340,w4,w0,w3,w5,w2],[w934,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w935,w3,w5,w2],[w30,w4,w0,w3,w42,w5,w2],[w30,w53,w4,w0,w3,w5,w2],[w30,w1,w4,w0,w3,w5,w34],[w936,w1,w4,w0,w3,w5,w2],[w1,w85,w4,w0,w3,w5,w2],[w1,w85,w0,w3,w5,w2],[w231,w1,w4,w0,w3,w5,w2],[w85,w4,w0,w3,w42,w5,w2],[w85,w0,w3,w42,w5,w2],[w937,w0,w3,w42,w5,w2],[w4,w938,w0,w3,w42,w5,w2],[w939,w4,w0,w3,w42,w5,w2],[w4,w0,w3,w42,w5,w2,w14],[w231,w4,w0,w3,w42,w5,w2],[w1,w408,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w409],[w53,w408,w4,w0,w3,w5,w2],[w53,w4,w0,w940,w3,w5,w2],[w53,w4,w941,w0,w3,w5,w2],[w53,w4,w0,w3,w5,w2,w409],[w53,w4,w0,w3,w5,w2,w14],[w1,w4,w0,w3,w5,w2,w942],[w1,w943,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w944],[w1,w410,w4,w0,w3,w5,w2],[w945,w1,w4,w0,w3,w5,w34],[w1,w4,w0,w3,w5,w34,w946],[w947,w1,w4,w0,w3,w5,w34],[w948,w1,w4,w0,w3,w5,w34],[w1,w410,w4,w0,w3,w5,w34],[w404,w1,w4,w0,w3,w5,w34],[w1,w4,w949,w0,w3,w5,w34],[w1,w4,w0,w3,w5,w34,w950],[w951,w1,w4,w0,w3,w5,w34],[w952,w1,w4,w0,w3,w5,w34],[w953,w1,w4,w0,w3,w5,w2],[w954,w1,w4,w0,w3,w5,w2],[w955,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w956],[w1,w4,w0,w3,w5,w2,w957],[w958,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w959],[w1,w960,w4,w0,w3,w5,w2],[w961,w1,w4,w0,w3,w5,w2],[w341,w1,w4,w0,w3,w5,w2],[w962,w1,w4,w0,w3,w5,w2],[w114,w1,w4,w0,w3,w5,w14],[w1,w276,w4,w0,w3,w5,w14],[w4,w0,w3,w5,w963,w2,w14],[w964,w4,w0,w3,w5,w2,w14],[w342,w1,w4,w0,w3,w5,w2],[w965,w1,w4,w0,w3,w5,w2],[w966,w1,w4,w0,w3,w5,w2],[w967,w1,w4,w0,w3,w5,w2],[w968,w1,w4,w0,w3,w5,w2],[w969,w1,w4,w0,w3,w5,w2],[w1,w411,w4,w0,w3,w5,w2],[w1,w411,w0,w3,w5,w2],[w970,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_27 : LevelN true s25_T 6 s25_d_6_27 := levelStep_fast (nl := 535) (nx := s25_x_5) (decHints s25_P 130 [8938156651206206175,2323620779458051841,4466324942516347615,14535588566008061778,11170047137285081528,2323719135397404556,2483222764556422299,5701627065561923058,5702387319396303856,12655746006750793200,2584972777565956874,986179809035808777,851203154069401372,2584912242199692319,5474055235921133054,4545044550818662345,13043585141809823223,6746637514009694537,11592189577151111903,588042337214]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := ((((s25_d_6_0 ++ (s25_d_6_1 ++ s25_d_6_2)) ++ ((s25_d_6_3 ++ s25_d_6_4) ++ (s25_d_6_5 ++ s25_d_6_6))) ++ ((s25_d_6_7 ++ (s25_d_6_8 ++ s25_d_6_9)) ++ ((s25_d_6_10 ++ s25_d_6_11) ++ (s25_d_6_12 ++ s25_d_6_13)))) ++ (((s25_d_6_14 ++ (s25_d_6_15 ++ s25_d_6_16)) ++ ((s25_d_6_17 ++ s25_d_6_18) ++ (s25_d_6_19 ++ s25_d_6_20))) ++ ((s25_d_6_21 ++ (s25_d_6_22 ++ s25_d_6_23)) ++ ((s25_d_6_24 ++ s25_d_6_25) ++ (s25_d_6_26 ++ s25_d_6_27)))))
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s25_l_6_0 (LevelN_append s25_l_6_1 s25_l_6_2)) (LevelN_append (LevelN_append s25_l_6_3 s25_l_6_4) (LevelN_append s25_l_6_5 s25_l_6_6))) (LevelN_append (LevelN_append s25_l_6_7 (LevelN_append s25_l_6_8 s25_l_6_9)) (LevelN_append (LevelN_append s25_l_6_10 s25_l_6_11) (LevelN_append s25_l_6_12 s25_l_6_13)))) (LevelN_append (LevelN_append (LevelN_append s25_l_6_14 (LevelN_append s25_l_6_15 s25_l_6_16)) (LevelN_append (LevelN_append s25_l_6_17 s25_l_6_18) (LevelN_append s25_l_6_19 s25_l_6_20))) (LevelN_append (LevelN_append s25_l_6_21 (LevelN_append s25_l_6_22 s25_l_6_23)) (LevelN_append (LevelN_append s25_l_6_24 s25_l_6_25) (LevelN_append s25_l_6_26 s25_l_6_27)))))
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 1792 = s25_d_6.length := by decide +kernel
def s25_d_7_0 : List (List Nat) := [[w31,w7,w1,w0,w3,w5,w2],[w350,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w0,w130,w3,w5,w2],[w96,w7,w1,w4,w0,w3,w5,w2],[w96,w1,w4,w0,w3,w5,w2],[w128,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w0,w3,w23,w5,w2],[w7,w1,w4,w0,w23,w5,w2],[w1,w4,w0,w3,w23,w5,w2],[w1,w4,w0,w23,w5,w2],[w971,w1,w4,w0,w3,w5,w2],[w8,w7,w1,w4,w0,w3,w5,w2],[w8,w7,w1,w4,w0,w5,w2],[w8,w1,w4,w0,w3,w5,w2],[w8,w1,w4,w0,w5,w2],[w232,w7,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w0,w3,w5,w2,w98],[w1,w4,w0,w3,w5,w2,w98],[w143,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w0,w54,w3,w5,w2],[w32,w7,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w0,w3,w15,w5,w2],[w7,w4,w0,w3,w15,w5,w2],[w17,w7,w4,w0,w3,w5,w2],[w22,w7,w1,w4,w0,w3,w5,w2],[w55,w7,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w0,w3,w5,w2,w11],[w7,w4,w0,w3,w5,w2,w11],[w9,w7,w4,w0,w3,w5,w2],[w7,w1,w26,w0,w3,w5,w2],[w7,w1,w13,w0,w3,w5,w2],[w7,w1,w6,w0,w3,w5,w2],[w7,w1,w6,w0,w3,w2],[w7,w1,w4,w21,w0,w3,w5,w2],[w7,w1,w4,w0,w3,w43,w5,w2],[w12,w7,w1,w4,w0,w3,w5,w2],[w61,w7,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w65,w0,w3,w5,w2],[w62,w7,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w0,w3,w5,w2,w33],[w30,w7,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w0,w48,w3,w5,w2],[w49,w7,w1,w4,w0,w3,w5,w2],[w7,w1,w4,w0,w3,w5,w2,w14],[w25,w7,w1,w4,w0,w3,w5,w2],[w44,w7,w1,w4,w0,w3,w5,w2],[w355,w1,w4,w0,w3,w5,w2],[w31,w1,w4,w0,w972,w3,w5,w2],[w31,w1,w157,w4,w0,w3,w5,w2],[w1,w157,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_0 : LevelN true s25_T 7 s25_d_7_0 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1153 [11180501820258858035,6158017311729145139,6072066995939263736,4568432480614307328,18243894035698461778,2439978988134866739,4066545943880201555,4654337541673263889,7346883187545011716,10768412284512430535,2258948808056782875,6191301477090192211,4057638395023365983,6121981056673118575,17681683110325242101,6509290680881706406,9654217590942159519,8023265471173930175,3425735908368986686,9182707947831571006,7131557728961778033,6936814463881584120,6827274904162016760,16093084808910494047,9164445014145588033,17590488988209031296,17739507365975290063,17916994764607160092,3424318490356797281,6680339501591519734,7307642368510416657,14783051636348275592,11464836394933122549,17417055091456046583,17661804167391343901,5864213762450978258,2158721438474985951,7052385345439921462,4117014754003131893,306338718868517667,7393087726567939990,13122919309938097397,15428753675767224783,18402235369257853407,13617105136153855773,13338353183375712217,15656515588299758481,8583295532845359000,17661800203761352665,16093848182147356445,17714660629364562801,18406738609890518813,15623411378949916701,5196589714314370552,3623380653997686269,18117870594205547119,6196095250597226013,9808262502174122851,2158955734032518700,12745056692372753816,1247513788434091217,9358362766657684823,11886627380184237067,16135264748204658268,17334882361747306865,4115723663868813241,10511303802485682876,6861321602952843140,10628399612809518588,11505478209729837263,11761873766658711468,10511214245682970531,3690112718912167421,14651645678776038229,11664265834332460373,13087987501539048627,2158115520355433660,17987903696409709962,4663228904144581158,2571801433523339163,2257977141174607349,16120104847375542771,16101228444833922417,14033971995475833776,17524283292786834162,6128024666806024733,6132528256560543286,11310039935601407437,14172657974006149599,2158545694302690037,7707543387072388187,1239600477589418957,8655342760079324255,17481599332541999263,17524825263907512265,17919726133335011207,6882893553192633101,17906487410756739837,17484372890047200071,2161058359248157469,2026048633256980282,5702758740707220275,16129112055220241911,12869956073129885553,15896380802267556281,16112554683862588380,15896355643028255425,15896470682630593500,14144713487954467995,5442306263575403341,16103171034145291839,17631735339793905249,16094772126605593596,11478439032664667841,7492968656991548602,16090123547176984395,17704177127313504929,11249422016163322674,11221877329917763483,2159950129773986271,17523239097617997804,17523280693606423837,2158687623468498205,12634516562819118429,15551456844977506288,17929356857246343052,16095515282760654759,2161107498461133521,3137585824457947341,2158664383622791647,2160029074899023341,2157451842129096717,1288556269885145112,4792357098868563765,6239770263955503536,15123081080286076689,17687291460859076081,15122923850133790487,17584667516643434242,15628018039733452317,10007525265886011148,6366294833657133775,15122902278500770271,17698550459935890931,5556871792359239197,6349507436461563376,659820405713967876,12619691028784308292,2243552314439354827,3083610258190310909,12408354796145155570,17726295970625849122,1008367787805]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_1 : List (List Nat) := [[w233,w1,w4,w0,w3,w5,w2],[w31,w1,w4,w0,w3,w238,w5,w2],[w1,w4,w0,w3,w238,w5,w2],[w973,w1,w4,w0,w3,w5,w2],[w31,w1,w118,w4,w0,w3,w5,w2],[w1,w118,w4,w0,w3,w5,w2],[w31,w1,w974,w4,w0,w3,w5,w2],[w31,w1,w4,w0,w3,w5,w2,w192],[w1,w4,w0,w3,w5,w2,w192],[w271,w1,w4,w0,w3,w5,w2],[w31,w24,w1,w4,w0,w3,w5,w2],[w52,w31,w1,w4,w0,w3,w5,w2],[w31,w18,w1,w4,w0,w3,w5,w2],[w31,w4,w0,w3,w15,w5,w2],[w17,w31,w1,w4,w0,w3,w5,w2],[w17,w31,w4,w0,w3,w5,w2],[w31,w45,w1,w4,w0,w3,w5,w2],[w31,w4,w0,w3,w5,w2,w11],[w9,w31,w1,w4,w0,w3,w5,w2],[w9,w31,w4,w0,w3,w5,w2],[w31,w1,w4,w21,w0,w3,w5,w2],[w31,w1,w4,w0,w3,w43,w5,w2],[w12,w31,w1,w4,w0,w3,w5,w2],[w61,w31,w1,w4,w0,w3,w5,w2],[w31,w1,w4,w65,w0,w3,w5,w2],[w62,w31,w1,w4,w0,w3,w5,w2],[w31,w1,w4,w0,w3,w5,w2,w33],[w30,w31,w1,w4,w0,w3,w5,w2],[w31,w1,w4,w0,w48,w3,w5,w2],[w49,w31,w1,w4,w0,w3,w5,w2],[w31,w1,w4,w0,w3,w5,w2,w14],[w25,w31,w1,w4,w0,w3,w5,w2],[w44,w31,w1,w4,w0,w3,w5,w2],[w75,w24,w1,w4,w0,w3,w5,w2],[w75,w1,w4,w0,w3,w5,w2],[w32,w24,w1,w4,w3,w5,w2],[w32,w1,w4,w0,w3,w5,w2],[w193,w1,w4,w0,w3,w5,w2],[w24,w1,w4,w0,w3,w115,w5,w2],[w1,w4,w0,w3,w115,w5,w2],[w239,w1,w4,w0,w3,w5,w2],[w94,w24,w1,w4,w0,w3,w5,w2],[w94,w1,w4,w0,w3,w5,w2],[w24,w1,w4,w0,w3,w100,w2],[w59,w24,w1,w4,w0,w3,w5,w2],[w59,w24,w1,w4,w0,w3,w2],[w59,w1,w4,w0,w3,w2],[w24,w1,w4,w0,w3,w5,w2,w28],[w24,w1,w4,w0,w3,w5,w28],[w1,w4,w0,w3,w5,w2,w28],[w1,w4,w0,w3,w5,w28],[w240,w1,w4,w0,w3,w5,w2],[w73,w24,w1,w4,w0,w3,w5],[w24,w1,w4,w54,w3,w5,w2],[w24,w1,w4,w0,w3,w15,w5,w2],[w22,w24,w1,w4,w0,w3,w5,w2],[w55,w24,w1,w4,w0,w3,w5,w2],[w24,w1,w4,w0,w3,w5,w2,w11],[w24,w4,w0,w3,w5,w2,w11],[w9,w24,w4,w0,w3,w5,w2],[w24,w1,w13,w4,w0,w3,w5,w2],[w37,w24,w1,w4,w0,w3,w5,w2],[w24,w1,w6,w4,w0,w3,w5,w2],[w24,w1,w6,w4,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_1 : LevelN true s25_T 7 s25_d_7_1 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1109 [6936679389453201954,2765817040948108786,2457588334410541346,14667295256881181481,8176460074634228563,2787479646969791009,4909067015993621026,12297187355516076068,10752684051423990264,18226594536596673011,155111948037775133,1075118545464942660,3630501674700709369,69178812270780431,1718950156711235420,4650398727373250327,659820300129722944,2243059532690300996,12394173368182517245,12908216560201681867,17429717439472642602,4518520958573297709,13963856353536045603,17943149607017823409,2590096644313753613,7149009374612877791,1125950425105875654,6561166318173871904,16083316401970929445,2160513226447191042,7420801746722402127,207113003601976412,17428775458835661054,3312400682751750809,16078434368940412689,16127940102481670930,17406463137084835090,3310270168267055405,4621134319161967233,16080668578984882450,17352419902517050130,16127722258063081773,16078115849315089938,206886504247746818,16078573198625386286,16083482381740081698,3311591443601093666,1383029694510849890,658334341783564885,12839188610987253568,3313843243420754655,4688505387456886754,1241008394712535521,6936679394020279090,14539606556688131855,673097047761704281,16083249226171368517,10329275439094518834,16110270836063049046,17879608647599651378,3665710452905570573,4635631283452718589,3688981835550787076,601038422928535029,16079027101520708677,4818645090507772738,16101545103463503237,17526059360318257218,17727364768950559789,3313596952815973421,3314159903904423892,5921659118066956276,17682308569454474613,5859991278501318672,17678689378159037941,17312135232387101997,1222255468037928208,17678164752542654277,10605402582034544055,3312488645095861749,6158009682427336085,16196402173257143007,4674545110524591961,6796740379570820958,1007539114337063647,1598209965769488356,9162061050135706495,16104380646163537787,17537825948961832512,5971497325984433709,5867158297700123992,3311682234258677077,3312994928034706851,14237336328682296597,7124507018665489766,1591676220720164342,18291029462618615286,2512793512448931373,17781942470318290748,14454468817211872813,6053971286879609334,8485051285244337493,11670259495552364021,15958159032026869237,5129034635252038671,2296104832117956573,18291496192384118266,17852541331060922157,3312054207581845409,3313368255681929127,8277588824841969607,2240591366902525439,6365647320355394906,18324984499735381257,2186161509288296328,16093428700231020767,7209688342212860722,5971602878980313823,1694162048385374042,16073649322103533905,13271531827445496194,18234801310351417259,16073625808625518637,3314103336485912194,16069991295123382245,1657134309304627826,2509118460866479862,17128124928842658959,7380368644765986288,2967293342620513215,1540619635317459983,6273336309819295057,7302118386570183391,5827495504400061151,10766186916313902582,3310254440009838067,9884826657959382839,17614386378953203544,16070039763153711344,4256171754834146674,4596255453232431631,14067767510042646777,16128285223243491578,17753997923213767746,9430406736807695917,12727981758213042358,17478253805990443716,16117275804779354413,706450]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_2 : List (List Nat) := [[w10,w24,w1,w4,w0,w3,w2],[w20,w24,w1,w4,w0,w3,w5,w2],[w24,w1,w4,w0,w48,w3,w5,w2],[w49,w24,w1,w4,w0,w3,w5,w2],[w24,w1,w4,w0,w3,w5,w2,w14],[w25,w24,w1,w4,w0,w3,w5,w2],[w44,w24,w1,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w54,w3,w5,w2],[w17,w1,w4,w0,w54,w3,w5,w2],[w45,w1,w4,w0,w54,w3,w5,w2],[w9,w1,w4,w0,w54,w3,w5,w2],[w1,w38,w4,w0,w3,w5,w2],[w1,w38,w0,w3,w5,w2],[w1,w13,w4,w0,w54,w3,w5,w2],[w37,w1,w4,w0,w54,w3,w5,w2],[w1,w6,w4,w0,w54,w3,w5,w2],[w1,w6,w4,w0,w54,w3,w2],[w10,w1,w4,w0,w54,w3,w2],[w20,w1,w4,w0,w54,w3,w5,w2],[w1,w4,w0,w63,w3,w5,w2],[w1,w4,w0,w63,w5,w2],[w60,w1,w4,w0,w3,w5,w2],[w60,w1,w4,w0,w5,w2],[w1,w4,w0,w77,w3,w2],[w39,w1,w4,w0,w3,w5,w2],[w39,w1,w4,w0,w3,w5],[w1,w4,w0,w54,w48,w3,w5,w2],[w49,w1,w4,w0,w54,w3,w5,w2],[w1,w4,w0,w54,w3,w5,w2,w14],[w25,w1,w4,w0,w54,w3,w5,w2],[w44,w1,w4,w0,w54,w3,w5,w2],[w24,w1,w4,w0,w3,w5,w2],[w1,w365,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w194,w5,w2],[w1,w4,w0,w195,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w242],[w52,w32,w1,w4,w3,w5,w2],[w52,w1,w4,w0,w3,w15,w5,w2],[w52,w22,w1,w4,w0,w3,w5,w2],[w52,w55,w1,w4,w0,w3,w5,w2],[w52,w1,w4,w0,w3,w5,w2,w11],[w52,w1,w13,w4,w0,w3,w5,w2],[w37,w52,w1,w4,w0,w3,w5,w2],[w52,w1,w6,w4,w0,w3,w5,w2],[w52,w1,w6,w4,w0,w3,w2],[w10,w52,w1,w4,w0,w3,w2],[w20,w52,w1,w4,w0,w3,w5,w2],[w52,w1,w4,w0,w48,w3,w5,w2],[w49,w52,w1,w4,w0,w3,w5,w2],[w52,w1,w4,w0,w3,w5,w2,w14],[w25,w52,w1,w4,w0,w3,w5,w2],[w44,w52,w1,w4,w0,w3,w5,w2],[w32,w70,w1,w4,w0,w3,w5,w2],[w70,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_2 : LevelN true s25_T 7 s25_d_7_2 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1074 [17593925410119160052,2375572666805449744,16098391486360204204,17780003380839448114,13796546536896689709,13439549890484514290,5273137451344918455,18383513508793429493,5345192676769605165,11736171697875649541,550247324687982421,3312333134559572037,9956884304600686390,17697355290757141215,16070785405366230913,3312105253142596258,18276416110685511610,16139262770025589293,9417835834212479154,17632401304733332191,17776516312486567826,1120039446771694381,12334785201075876087,12175195492711117535,1238791971739214627,3311272636112799891,2030543726775911675,4336398830139285014,13572773906252545212,14879818866669068220,1349991508005891579,16078328816285703966,12889071782209725874,17997192854085165353,16126314925036383277,16135322104369380802,2102601389542211522,2265859075052805759,16090567614744309239,15194989005652882898,14042079799436472822,3312910858691206962,17372843567764991149,10219475917862849837,18243518108692042463,3401557881842954512,12701280022520802805,10965697515390643696,4254711079635783227,6786348171743134640,4306492607785024444,16085515506933093087,16347850299084240610,4254506622012763640,3390012249218408251,13055729914096864197,13900283846165671415,4306404613381932985,18294430357772104636,3314617300245278253,16103600593888312079,1279830895572677106,17500767987093679601,3312100618916547572,4117049680907806079,11372398256605164255,4902135063786218207,16113738276559576928,17996629971860167410,16080417011287591197,16082212598549783218,6886532878732044736,16347818355191655935,18401688483786651127,2260612596939856909,3312924389468010910,17868525063197555183,17525848272940298975,279047547159380029,11325975281726781057,2297644561661456264,6980439301297528606,15721488130030952326,10340793885453190904,16106565375881371520,16077307540810626656,16079646031013160882,16347835947244661682,17325082981501437689,6778039811139659277,645989328013910239,2162256835734835679,13897866226244166367,16077289786388438826,15194913123562620931,17500756132474334462,18068687299996101878,2786617636893462589,1634874779456692066,140140471805053281,17434243046692792562,2166266051858026241,2234345083226550303,3066672061760910576,18180966820278632946,1431882164275839293,5854103456837615090,4115716199704492879,16082251874066154738,16225149118750598322,5763813659796909553,5747995976258170364,1431966682207694331,4463772283886875895,1431880824261894033,4464227490910304538,4463366306394267505,10012310816861380545,15335565427333230400,17761229626283077104,4463376297058623323,3476208613516828641,1211536428714558431,16120906251733384689,16158341794696658930,4974604369845761297,7374051713413547332,6004242555157106961,6936679808244986133,2373702746205332447,16105525743834095374,9458190303635569504,6779645731117331331,9656922940845997560,16084981162160169951,18024495996399991075,4465706350787277373,16302457159619436482,16137028543041589529,1374228950510596147,1230613033144901985,17452538246466121202,1099790897335186237,16120685380345478642,14224271981926610483,3737766521765879574,1888097935207685912,4463256600461722624,14101350095520807859,13412809561115325371,12830556375024287216,2373748001827845043,1437796120284115935,17524086333526569279,17849493615890168608,13166185772479132221,14068666322418268087,4463386355167208415,3737809792622658003,4465336640942982911,4463423331161724642,8232001308704313636,16078466675468656409,1240534849102411075,16107198694884069923,811738211513502019,2797929422183686212,4465177485056949746,2683566295518845957,40092]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_3 : List (List Nat) := [[w196,w1,w4,w0,w3,w5,w2],[w32,w1,w4,w0,w3,w197,w5,w2],[w1,w4,w0,w3,w197,w5,w2],[w243,w1,w4,w0,w3,w5,w2],[w32,w1,w145,w4,w0,w3,w5,w2],[w1,w145,w4,w0,w3,w5,w2],[w32,w1,w975,w4,w0,w3,w5,w2],[w32,w1,w4,w0,w3,w5,w2,w161],[w1,w4,w0,w3,w5,w2,w161],[w244,w1,w4,w0,w3,w5,w2],[w32,w18,w1,w4,w0,w3,w5,w2],[w17,w32,w1,w4,w0,w3,w5,w2],[w32,w45,w1,w4,w0,w3,w5,w2],[w32,w4,w0,w3,w5,w2,w11],[w9,w32,w1,w4,w0,w3,w5,w2],[w9,w32,w4,w0,w3,w5,w2],[w32,w1,w13,w4,w0,w3,w5,w2],[w37,w32,w1,w4,w0,w3,w5,w2],[w32,w1,w6,w4,w0,w3,w5,w2],[w32,w1,w6,w4,w0,w3,w2],[w10,w32,w1,w4,w0,w3,w2],[w20,w32,w1,w4,w0,w3,w5,w2],[w32,w1,w4,w0,w48,w3,w5,w2],[w49,w32,w1,w4,w0,w3,w5,w2],[w32,w1,w4,w0,w3,w5,w2,w14],[w25,w32,w1,w4,w0,w3,w5,w2],[w44,w32,w1,w4,w0,w3,w5,w2],[w17,w18,w4,w0,w3,w5,w2],[w17,w1,w4,w0,w3,w5,w2],[w146,w18,w1,w4,w0,w3,w5,w2],[w146,w1,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w976,w3,w5,w2],[w124,w18,w1,w4,w0,w3,w5,w2],[w124,w1,w4,w0,w3,w5,w2],[w22,w18,w1,w4,w0,w5,w2],[w22,w1,w4,w0,w3,w5,w2],[w977,w18,w1,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w3,w5,w2,w116],[w1,w4,w0,w3,w5,w2,w116],[w198,w1,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w3,w15,w5,w2],[w18,w1,w4,w0,w15,w5,w2],[w18,w4,w0,w3,w15,w5,w2],[w55,w18,w1,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w3,w5,w2,w11],[w18,w4,w0,w3,w5,w2,w11],[w9,w18,w4,w0,w3,w5,w2],[w18,w1,w26,w4,w0,w3,w5,w2],[w36,w18,w1,w4,w0,w3,w5,w2],[w37,w18,w1,w4,w0,w3,w5,w2],[w18,w1,w6,w4,w0,w3,w5,w2],[w18,w1,w6,w4,w0,w3,w2],[w10,w18,w1,w4,w0,w3,w2],[w20,w18,w1,w4,w0,w3,w5,w2],[w18,w1,w4,w21,w0,w5,w2],[w18,w1,w4,w0,w3,w43,w5,w2],[w12,w18,w1,w4,w0,w3,w5,w2],[w12,w18,w1,w4,w0,w5,w2],[w18,w1,w4,w65,w0,w3,w5,w2],[w62,w18,w1,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w3,w5,w2,w33],[w30,w18,w1,w4,w0,w3,w5,w2],[w49,w18,w1,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w3,w5,w2,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_3 : LevelN true s25_T 7 s25_d_7_3 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 914 [4652906938025325090,2473951689898403332,16110852946051342950,5859791293403494227,16115354957709131249,6936671668181367635,16078751299235298808,4909067023817768275,17879962276060332068,2888564313681810957,7196512777058472274,155111766318068627,7367315686934143044,17376613734288942047,4465428840337252976,8592098290129166230,9910576680020174183,8270365880452530240,16078537804421829250,2356191261125115235,16078982269623741938,7123329283118607939,4467399166516094498,2814504655218544391,1674758652962168863,16093037390531076625,7089505819799975507,1006289771677512671,6286447221830573925,16079666921275782034,16082398747467876211,10590623400894660947,825249066130652219,16112881376246865052,4465129775692313171,16072052111413862309,18191128561811585123,4262931669962446653,8349662980110169055,3407472794057609970,11294037877949280073,16106347789592534067,17777787863870339923,8879117962940749373,8349400196898304991,16069639783138451235,4463212225066184563,4463632946083335960,5133526897982449334,2330680908858277362,16092883458863682880,4465464025710942083,6273897680667511192,6182129854006182914,16084630244395654293,2815160250877171587,4466308450883995955,17835345069162714824,6827098179903678525,6437091864503884145,1235483368329803025,17678443366722847753,17695733052658891069,5928190078061865277,17664555165896228338,1959947829101173053,16072262969879523602,1948978172357913491,16549979130075132345,12527111993529689441,14428957032977437663,3043854609296276979,13897935180768155565,11808213022059793119,16117626894573572435,11054716376504464547,16135142088648401887,11808197817900530083,18204640109757866586,10533220099742161469,18031841753239797240,13957745447596504031,10369606256432419057,16097795652300914164,5421757480299459251,15543012390679720927,15372339573638387850,888497614088298330,12961231350837634555,4466123546089438713,6824043441756037067,5840110926304245527,14114097879783162847,249088121971343794,16072424046708453444,16428767160248956099,16085515747500179123,10655247456544880275,11808415455533219324,11042255106664447483,13742751353635320799,1101063998276501173,13367774321539813192,16103600583473315516,10655353009929582483,4466625110418800125,12961264336239845131,11258428163649912308,10655336964844961269,1810747876340791662,12961123962064199569,10105504460020858357,16079253388308063481,4465336469145173187,2453685540698953964,15267089681401107423,16073676011032362483,4464953852725948835,14114048401997029307,17367390058635345399,16070136306605321533,12961233549772808867,17688683442689269655,15798047815811189565,88]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_4 : List (List Nat) := [[w44,w18,w1,w4,w0,w3,w5,w2],[w17,w1,w4,w0,w15,w5,w2],[w22,w4,w0,w3,w15,w5,w2],[w45,w1,w4,w0,w3,w15,w5,w2],[w9,w1,w4,w0,w3,w15,w5,w2],[w1,w26,w4,w0,w3,w15,w5,w2],[w36,w1,w4,w0,w3,w15,w5,w2],[w1,w13,w4,w0,w3,w15,w5,w2],[w1,w16,w4,w0,w3,w15,w5,w2],[w1,w16,w4,w0,w3,w5,w2],[w1,w16,w0,w3,w15,w5,w2],[w1,w16,w0,w3,w5,w2],[w113,w1,w0,w3,w15,w5,w2],[w1,w6,w4,w0,w3,w15,w5,w2],[w1,w6,w4,w0,w3,w15,w2],[w10,w1,w4,w0,w3,w15,w2],[w20,w1,w4,w0,w3,w15,w5,w2],[w1,w4,w21,w0,w3,w15,w5,w2],[w61,w1,w4,w0,w3,w15,w5,w2],[w1,w4,w95,w0,w3,w15,w5,w2],[w1,w4,w95,w0,w3,w5,w2],[w162,w1,w4,w0,w3,w15,w5,w2],[w1,w4,w65,w0,w3,w15,w5,w2],[w62,w1,w4,w0,w3,w15,w5,w2],[w1,w4,w0,w3,w15,w5,w2,w33],[w30,w1,w4,w0,w3,w15,w5,w2],[w1,w4,w0,w48,w3,w15,w5,w2],[w25,w1,w4,w0,w3,w15,w5,w2],[w1,w4,w0,w3,w41,w15,w5,w2],[w1,w4,w0,w3,w41,w15,w2],[w1,w4,w0,w3,w41,w2],[w90,w1,w4,w0,w3,w15,w2],[w1,w4,w0,w3,w5,w2,w87],[w68,w1,w4,w0,w3,w15,w5,w2],[w68,w1,w4,w0,w3,w5,w2],[w44,w1,w4,w0,w3,w15,w5,w2],[w18,w1,w4,w0,w3,w5,w2],[w17,w1,w103,w4,w0,w3,w5,w2],[w1,w103,w4,w0,w3,w5,w2],[w17,w1,w4,w0,w978,w3,w5,w2],[w17,w1,w4,w200,w0,w3,w5,w2],[w1,w4,w200,w0,w3,w5,w2],[w1,w4,w0,w3,w15,w5,w2],[w17,w1,w4,w0,w3,w979,w5,w2],[w17,w1,w4,w0,w3,w5,w2,w78],[w1,w4,w0,w3,w5,w2,w78],[w159,w1,w4,w0,w3,w5,w2],[w17,w22,w1,w4,w0,w3,w5,w2],[w17,w22,w1,w4,w0,w5,w2],[w17,w22,w4,w0,w3,w5,w2],[w17,w55,w1,w4,w0,w3,w5,w2],[w17,w1,w4,w0,w3,w5,w2,w11],[w17,w1,w26,w4,w0,w3,w5,w2],[w17,w36,w1,w4,w0,w3,w5,w2],[w17,w1,w13,w4,w0,w3,w5,w2],[w17,w1,w6,w4,w0,w3,w5,w2],[w17,w1,w6,w4,w0,w3,w2],[w10,w17,w1,w4,w0,w3,w2],[w20,w17,w1,w4,w0,w3,w5,w2],[w17,w1,w4,w21,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_4 : LevelN true s25_T 7 s25_d_7_4 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1138 [2691557204330102256,16126613950898000468,18248007222120283603,16078580892178850450,16419875928365986019,4640664626091063986,6790854039130016780,2483422793817875195,11402537623822525407,16419862673117645631,17509401474225135531,16419910248064458537,3067478196673723902,18024154111338738600,16086644507673567037,8224314561414706419,428931831250433809,9168754914626887488,16420028463075357663,11474593415227596716,18068228368795104223,2497560431409625714,16086280808579214888,351037775610311647,2459051094108480128,351042379362656140,16081372264429801252,16419886921429230643,17459960916881869859,16100454386888560717,5618988237291124740,12704083665148501904,5619653267781584095,1504071366246608864,17443813051451133424,17811526854320119666,1504069438793077069,11712861310584041350,5705541941701061258,2488543217688071664,17316097237175637215,15081976907965841741,17918603936836935458,4465884514255696205,16073995714367763359,11808344111554359844,1026254277036359163,17520374374583230235,5930660232571142733,9389432535875997168,4463616845587342303,16085611357581583279,16072165361318080611,13406841207452989988,2657030642518936250,4466625111483633148,16076476546429476619,13780437564067062243,7196606941461980067,2656960903143798705,16074277224358039039,14933366968968947955,10083645323817995763,1584439494368834783,5618017193925424351,17572767536085155073,3246975819330964991,12920258010997931506,17095098640833323297,1008631353458351927,9305248604621168630,5619706044390588437,17836240205752203235,17531935113961472077,5618998394457441503,2594712059921219345,18065139730161550559,2247663399526670669,17754401338404654577,17889668958858081357,7651497354554458445,5619009389574374623,941186686191165265,4962774332227948788,17367251989296218621,2511071186736423245,1098306391814906408,2327782935857349855,3041301600991870242,3278412356642885106,17473164537223922911,11114305894755784749,2730271185617945218,16104272200279385055,23889218117341155,3809901469083622783,16129626537028614278,9159773533718312260,12333866107508416397,2515574784208753887,5616638812753501736,3809976350297367088,2842016727834685995,1004909816958833887,18385065467018601133,17519885755968795981,2401911680147612749,15056699053838598433,1503991504096714594,2477580492937121277,1258286463516098038,16134693360425654375,1005116214231299074,16119031718824959933,16080254497943777332,5619006159756330836,1579412535898771313,6437432592613516657,6148298572114385621,8207024400207050187,6115712664219432721,9855369107362631162,1066197859928694731,6131675049463076063,5616962152378671455,1536401332201452294,9688198133959622952,17485940999830721191,2688967263123612642,5784540510819722240,11664152982166918428,16088632439997405425,16097383862292577488,16084435504833885540,16111150446204107604,9666563282958350948,1564523627484102720,16930597756181972337,5619477345565990789,5618139240729993174,6172814350237634550,5616587371616478491,2515891483684691735,2041598814120600799,9292461908471708057,11490203608837631260,17516055094560771583,12282687924687390029,17345418198628930872,306479305427633997,17357370638378824927,8421704150146582589,14669717068170644239,16085515658099315935,6218891345566495076,9574380463657346271,16126206478640788657,5616398714877638787,5619572545696767047,12817741640144052008,16126039841654193660,15266963378119619906,7770483927724026797,16131117582179617739,5617260730015150708,17535702892601537880,17835626264814155085,2192]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_5 : List (List Nat) := [[w17,w1,w4,w21,w0,w5,w2],[w17,w12,w1,w4,w0,w5,w2],[w17,w61,w1,w4,w0,w3,w5,w2],[w17,w1,w4,w65,w0,w3,w5,w2],[w17,w62,w1,w4,w0,w3,w5,w2],[w17,w1,w4,w0,w3,w5,w2,w33],[w30,w17,w1,w4,w0,w3,w5,w2],[w17,w1,w4,w0,w48,w3,w5,w2],[w25,w17,w1,w4,w0,w3,w5,w2],[w44,w17,w1,w4,w0,w3,w5,w2],[w22,w64,w1,w4,w0,w3,w5,w2],[w64,w1,w4,w0,w3,w5,w2],[w22,w1,w4,w0,w252,w3,w5,w2],[w22,w83,w1,w4,w0,w3,w5,w2],[w83,w1,w4,w0,w3,w5,w2],[w22,w1,w253,w4,w0,w3,w5,w2],[w22,w1,w4,w0,w3,w5,w2,w27],[w22,w1,w4,w0,w3,w5,w27],[w1,w4,w0,w3,w5,w2,w27],[w1,w4,w0,w3,w5,w27],[w254,w1,w4,w0,w3,w5,w2],[w22,w1,w104,w4,w0,w3,w5],[w22,w45,w1,w4,w0,w3,w5,w2],[w22,w4,w0,w3,w5,w2,w11],[w9,w22,w1,w4,w0,w3,w5,w2],[w9,w22,w4,w0,w3,w5,w2],[w22,w1,w26,w4,w0,w3,w5,w2],[w36,w22,w1,w4,w0,w3,w5,w2],[w37,w22,w1,w4,w0,w3,w5,w2],[w22,w1,w6,w4,w0,w3,w5,w2],[w22,w1,w6,w4,w0,w3,w2],[w10,w22,w1,w4,w0,w3,w2],[w20,w22,w1,w4,w0,w3,w5,w2],[w22,w1,w4,w0,w3,w43,w5,w2],[w12,w22,w1,w4,w0,w3,w5,w2],[w22,w1,w4,w65,w0,w3,w5,w2],[w62,w22,w1,w4,w0,w3,w5,w2],[w22,w1,w4,w0,w3,w5,w2,w33],[w30,w22,w1,w4,w0,w3,w5,w2],[w49,w22,w1,w4,w0,w3,w5,w2],[w22,w1,w4,w0,w3,w5,w2,w14],[w44,w22,w1,w4,w0,w3,w5,w2],[w980,w1,w4,w0,w3,w5,w2],[w981,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w982,w5,w2],[w983,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w256],[w45,w1,w4,w0,w3,w5,w2,w11],[w45,w1,w26,w4,w0,w3,w5,w2],[w36,w45,w1,w4,w0,w3,w5,w2],[w45,w1,w13,w4,w0,w3,w5,w2],[w37,w45,w1,w4,w0,w3,w5,w2],[w20,w45,w1,w4,w0,w3,w5,w2],[w45,w1,w4,w21,w0,w3,w5,w2],[w45,w1,w4,w0,w3,w43,w5,w2],[w12,w45,w1,w4,w0,w3,w5,w2],[w61,w45,w1,w4,w0,w3,w5,w2],[w45,w1,w4,w0,w3,w5,w2,w33],[w30,w45,w1,w4,w0,w3,w5,w2],[w45,w1,w4,w0,w3,w5,w2,w14],[w25,w45,w1,w4,w0,w3,w5,w2],[w257,w1,w4,w0,w3,w5,w2],[w984,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w377,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_5 : LevelN true s25_T 7 s25_d_7_5 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1038 [10974701116541602713,17343333912581299985,17081589134736392237,9574521176939726047,12848631271852101114,9378897290338572418,17943149172328849182,16102424753802837261,5617542204471769716,5616090461077856067,17312222367360075224,5616481955945510989,2976300550461675174,5617126409682345816,15058083705324160329,312882385973235184,17912186959329882908,2466447434006108493,13338310913905750563,14505526591651595265,5616961665636364838,13338528834766823385,1895435609101275569,11880260856372665115,16089758348762620435,8152103172880528804,5118641496033386291,17448766455811147588,16112276312019667261,17996274141100997284,11880347922570660429,2453140182411452494,13988756731474159116,16078594898031599407,3433114192262538404,11511680993096508940,5616565134134785247,13033236236970648139,13033149570362622150,17993251654900965176,13496717535865514829,13033331494311334089,14018049715967623372,2965114438337879855,3107252522770719967,18224746020125667852,10431708913002853599,18095459095014393055,5620427209832152141,10936111451420097628,11262934356671907039,18213928792848254175,18008854744775908429,18095459239480376141,15339035077692558669,16072256646761877793,2460043876477303699,16081264512314105612,2712538219766819220,873897198292623145,16112789709176738338,13033206951382480084,11118810070177158397,17753794884037098194,17858144082983141187,15056109870762462541,11334994078655100127,6043805746115584648,5617954642083859958,15136032240290892827,15338992863043835103,8281360991797464572,17644739261867052531,5616570260466040141,1151599872921508126,1085099564127400374,4900097673071355103,1987183507215764976,17646474474226056719,10727349125947350605,12949911471211278778,17347506859443637747,16081314087130049357,11664053703082373844,5616239284819194297,15339099037428408087,9101201884841763066,1144183552357571419,13411224901753303486,16103600704793457457,13033254506534403492,4417454836407815667,16116480871358649567,5617524612000510435,16491937407698263933,5618696067744353784,17781583297071134331,1129926257149206467,17112638387216338430,14186062234665242096,5616307448981820152,13033384309499576554,2942222671182631529,5617865936460571871,5617519170925629389,5616132622338676411,4842615023425560591,15128717703385257728,6210268112757940292,945475348477301237,285098088514800927,8427606407268366448,162768746592535894,5618345323747401600,16147401012225999727,9173261108436394113,1259025335330284102,6240287998928486407,986303776138595829,7930273452909679872,229487815032697167,12688635854033575899,2419549690351101,16069545018967196676,17302536057354915316,423057164972588877,2332284869074991361,213040481220690952,17655763382030065136,6768981022574972948,17367147204102260592,1183308565796982877,554046040624356849,4665832501483992287,1657382125404446192,17727379537456040305,18284652347359486045,1098615929513640285,8161666962011773952,5118754873949937459,17303506180038328324,2450256166820835344,13850877922518254917,4912865830369320433,27403352160]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_6 : List (List Nat) := [[w378,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w258],[w9,w55,w1,w4,w0,w3,w5,w2],[w55,w1,w26,w4,w0,w3,w5,w2],[w36,w55,w1,w4,w0,w3,w5,w2],[w55,w1,w13,w4,w0,w3,w5,w2],[w37,w55,w1,w4,w0,w3,w5,w2],[w20,w55,w1,w4,w0,w3,w5,w2],[w55,w1,w4,w21,w0,w3,w5,w2],[w55,w1,w4,w0,w3,w43,w5,w2],[w12,w55,w1,w4,w0,w3,w5,w2],[w61,w55,w1,w4,w0,w3,w5,w2],[w55,w1,w4,w0,w3,w5,w2,w33],[w30,w55,w1,w4,w0,w3,w5,w2],[w55,w1,w4,w0,w3,w5,w2,w14],[w25,w55,w1,w4,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w5,w11],[w1,w26,w4,w0,w3,w5,w2,w11],[w36,w1,w4,w0,w3,w5,w2,w11],[w1,w13,w4,w0,w3,w5,w2,w11],[w37,w1,w4,w0,w3,w5,w2,w11],[w1,w6,w4,w0,w3,w5,w2,w11],[w1,w6,w4,w0,w3,w2,w11],[w10,w1,w4,w0,w3,w2,w11],[w1,w92,w4,w0,w3,w5,w2,w11],[w1,w92,w4,w0,w3,w5,w2],[w1,w4,w21,w0,w3,w5,w2,w11],[w1,w4,w0,w3,w43,w5,w2,w11],[w12,w1,w4,w0,w3,w5,w2,w11],[w61,w1,w4,w0,w3,w5,w2,w11],[w1,w4,w65,w0,w3,w5,w2,w11],[w62,w1,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w3,w5,w11,w33],[w1,w4,w91,w0,w3,w5,w2,w11],[w1,w4,w91,w0,w3,w5,w2],[w985,w1,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w48,w3,w5,w2,w11],[w49,w1,w4,w0,w3,w5,w2,w11],[w1,w4,w0,w105,w3,w5,w2,w11],[w1,w4,w0,w105,w3,w5,w2],[w69,w1,w4,w0,w3,w5,w2,w11],[w69,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w986,w5,w2,w11],[w9,w1,w261,w4,w0,w3,w5,w2],[w1,w261,w4,w0,w3,w5,w2],[w9,w1,w4,w0,w380,w3,w5,w2],[w9,w1,w4,w125,w0,w3,w5,w2],[w1,w4,w125,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w88,w5,w2],[w1,w4,w0,w3,w88,w5,w2],[w9,w1,w4,w0,w164,w3,w5,w2],[w1,w4,w0,w164,w3,w5,w2],[w9,w1,w4,w0,w3,w987,w5,w2],[w9,w1,w26,w4,w0,w3,w5,w2],[w9,w36,w1,w4,w0,w3,w5,w2],[w9,w1,w13,w4,w0,w3,w5,w2],[w9,w37,w1,w4,w0,w3,w5,w2],[w9,w1,w6,w4,w0,w3,w5,w2],[w9,w1,w6,w4,w0,w3,w2],[w9,w10,w1,w4,w0,w3,w2],[w9,w1,w4,w21,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w43,w5,w2],[w9,w12,w1,w4,w0,w3,w5,w2],[w9,w61,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_6 : LevelN true s25_T 7 s25_d_7_6 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1021 [8149106699076719685,2479655310403584000,1121781108383449328,5063772214555246600,17577652646592774064,13933558291852812086,17294952867200275311,8129382091969302029,135492753533525491,6768980618848966111,6769115923202936850,1082516692869842978,10742738159404970048,6769209543141744388,6773201665804595298,10546851509020656770,6768915335345147905,1576096136283031474,6769047414179397740,5932479154735155666,2729148792403468882,2589910493179371007,17449023264796581362,17444496568280363869,2410373537620513629,17407360296120704497,16114827186315915825,3257755731203324725,6773191597062239711,15842320922139633668,15795353079012017631,17673777779733448159,16869906731312833629,16138154422489263148,2728912042916180915,825387929130033342,3881984535004732912,4271065718674604747,6769117248221266732,16455576608231603156,14935589124918879455,5599148679058578933,521839844468206811,16099079478888936415,6769803261364322085,16590688943324752645,15339245272439316347,7845030717157629427,2172483459338329906,6689538971989012759,14036653371243585014,15186924394405715442,6187764734646353116,6771469170144061284,1303886509049765733,18283020054278004210,6769516536141952349,16080354661260058581,1611708561993375573,447648557171072801,17455977525865209602,2295540988738885213,207159114394394110,15339114361999311098,1105187173111303672,8094621939751718748,7227703920975963615,8495191938867750367,2487779135471953516,6770812558632826335,10618915326598788867,10918733296749594079,17827321345184498752,7455365544354977373,7340623421545862764,7340588145758305723,1109538229170069405,7698929255223516930,8493570242136842882,6772927713765095730,4621508359409309477,11155827355134121476,7387332057986407126,2815158192176334214,801067171112305666,16075614229281571551,15230594728523264384,7304261720819916280,9864675358091402744,1109384152393410831,9842354691516020304,17709778950703563785,8165042923615817472,17709690712237693967,16106945909729748829,8139786949082724725,3987117331659485797,8493726628637799903,306411382178799101,8579347798118527222,16094748367879821653,12817071895373279621,2749032530589003249,3521678023151062520,9476497609351257584,5868602106790305267,17465034688678399877,7256670437618583248,6769918845938795999,16111730991265870728,14510672789019654789,331309888434683376,9941515332979355573,6769276699360057107,6739038464797382088,6959715056992814559,6027216330130675215,10799458827294669999,385442564269268819,8745410226277488095,17296930952819973621,6643755071540529501,11808393546509301903,10979208976773176820,10799536652428387807,16094840714729735355,5618438306162144146,14965655892477807533,18200698708972625397,7740368069344352605,6771082543117382492,7268643076361674727,17272095282492366333,17542610478934582720,17464386216603392829,7780353179276742251,17718935517741604341,17733589814065718589,6770381789972474461,8460678158333376074,16094835538246673375,12276239302144276645,14582076951238521823,31144626205613845]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_7 : List (List Nat) := [[w9,w1,w4,w65,w0,w3,w5,w2],[w9,w62,w1,w4,w0,w3,w5,w2],[w9,w30,w1,w4,w0,w3,w5],[w9,w1,w4,w0,w48,w3,w5,w2],[w9,w49,w1,w4,w0,w3,w5,w2],[w9,w1,w4,w0,w3,w5,w14],[w1,w26,w4,w234,w0,w3,w5,w2],[w1,w4,w234,w0,w3,w5,w2],[w235,w1,w26,w4,w0,w3,w5,w2],[w235,w1,w4,w0,w3,w5,w2],[w1,w236,w4,w0,w3,w5,w2],[w1,w26,w4,w0,w3,w255,w5,w2],[w1,w4,w0,w3,w255,w5,w2],[w988,w1,w4,w0,w3,w5,w2],[w137,w1,w26,w4,w0,w3,w5,w2],[w137,w1,w4,w0,w3,w5,w2],[w989,w1,w26,w4,w0,w3,w5,w2],[w1,w26,w4,w0,w3,w5,w2,w163],[w1,w4,w0,w3,w5,w2,w163],[w272,w1,w4,w0,w3,w5,w2],[w20,w1,w26,w0,w3,w5,w2],[w1,w26,w4,w3,w43,w5,w2],[w12,w1,w26,w4,w3,w5,w2],[w1,w26,w4,w0,w48,w3,w5,w2],[w49,w1,w26,w4,w0,w3,w5,w2],[w1,w26,w4,w0,w3,w5,w2,w14],[w25,w1,w26,w4,w0,w3,w5,w2],[w44,w1,w26,w4,w0,w3,w5,w2],[w1,w381,w4,w0,w3,w5,w2],[w259,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w40,w5,w2],[w1,w4,w0,w40,w5,w2],[w1,w4,w0,w58,w3,w5,w2],[w1,w4,w0,w58,w5,w2],[w1,w4,w0,w3,w5,w2,w262],[w36,w1,w13,w0,w3,w5,w2],[w12,w36,w1,w4,w3,w5,w2],[w36,w1,w4,w0,w48,w3,w5,w2],[w49,w36,w1,w4,w0,w3,w5,w2],[w36,w1,w4,w0,w3,w5,w2,w14],[w25,w36,w1,w4,w0,w3,w5,w2],[w44,w36,w1,w4,w0,w3,w5,w2],[w1,w13,w4,w190,w0,w3,w5,w2],[w1,w4,w190,w0,w3,w5,w2],[w122,w1,w13,w4,w0,w3,w5,w2],[w122,w1,w4,w0,w3,w5,w2],[w37,w1,w13,w0,w3,w5,w2],[w1,w13,w4,w0,w388,w3,w5,w2],[w144,w1,w13,w4,w0,w3,w5,w2],[w144,w1,w4,w0,w3,w5,w2],[w990,w1,w13,w4,w0,w3,w5,w2],[w1,w13,w4,w0,w3,w5,w2,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_7 : LevelN true s25_T 7 s25_d_7_7 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1092 [13105264294847208944,1247978541429029712,6770365297285101023,7066458495595296315,6771854590635105782,7736610651595809355,18231379892706649567,16126051018858259725,6769614885829344468,24688292600864713,476077538461572596,17754803118116877791,9646593672475959193,5616718569618824689,17775629930121715531,16088896318744813613,1005799014207978931,16130589785071148885,6769655571271253397,2839143935785689018,12970285422060548575,13993019535676812226,2594111329573878731,8444572610854019140,5985619475223392735,6219970123558816088,17461108930199900687,6936679734788459399,8531915312766672375,8616729548879009975,14002359559335909271,1374574032760942988,2694777515867914359,8108580961420228434,13287725968580965444,2699761607867728098,536835528231956818,4430124319487516740,4439107632142672863,8606459673987899166,2548458183017127414,2255478715689805133,7155433482283783697,619408620401937763,8608084733527028740,11599600615516539256,7017009291534660823,17430034871075325407,15764251716064595037,5570123011501449060,11029821984146052575,1728359646349177149,8579765447110652237,5620408631071274199,15411087214644760951,5574880013652418032,3476909573271836127,17315651577026434527,17836343346825567581,5561204408129138013,15411161217567160087,13912752944435289859,15590884383118201129,4900622904671220636,5843923847444558432,4922598791501163571,1929060085556183124,17371882800672542193,17906808956193144157,9419428339533553229,3135476674850204459,9288075071454372139,613023772513898319,3126313839537440832,16564107755937456414,1576247771998932468,10369641454067742975,16336954870624624151,17905852483471646233,16564107005038813172,17652674439482412937,11057708924558452005,1781377661618326327,2010258626332660499,6772540688115712017,17176158383685147102,16221556027613404665,6771478003063316369,4823396840822062848,2167410064446928351,6769439648538736825,10589615911614210494,16087694938194834911,13794347472241489397,17371037218786730224,18018727221967945565,3895438929967871584,6988989447438676278,17789172208721018944,9715169873153199965,15523203532247717592,12636527516503203318,3652911183068848351,16131715680418783027,17947151373562871541,16115935496632254045,495395263006030581,652562281674497808,495135404268219892,434279699927035380,16109065665356685105,16104993151501823973,495221136492017926,13866003920380096794,495132105740772831,16117923462023942413,6892190910802577141,11739759900589743933,16353326577286812130,2545151789924754211,2743094535809934336,6134305048267560248,4900851215977198389,16111006813609451360,5867614268614725872,9715446789694868427,8183947007689996339,10330680405046297453,11483601503279046636,3130907142179657439,4919904490405414367,2026046415911739399,13938063477331162923,1648152106185753751,2212589053]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_8 : List (List Nat) := [[w1,w4,w0,w3,w5,w2,w147],[w273,w1,w4,w0,w3,w5,w2],[w1,w13,w6,w0,w3,w5,w2],[w1,w13,w6,w0,w3,w2],[w20,w1,w13,w0,w3,w5,w2],[w1,w13,w4,w0,w3,w43,w5,w2],[w12,w1,w13,w4,w0,w3,w5,w2],[w1,w13,w4,w65,w0,w3,w5,w2],[w62,w1,w13,w4,w0,w3,w5,w2],[w1,w13,w4,w0,w3,w5,w2,w33],[w30,w1,w13,w4,w0,w3,w5,w2],[w49,w1,w13,w4,w0,w3,w5,w2],[w1,w13,w4,w0,w3,w5,w2,w14],[w44,w1,w13,w4,w0,w3,w5,w2],[w37,w1,w263,w4,w0,w3,w5,w2],[w1,w263,w4,w0,w3,w5,w2],[w37,w202,w1,w4,w0,w3,w5,w2],[w202,w1,w4,w0,w3,w5,w2],[w37,w1,w4,w0,w991,w3,w5,w2],[w37,w1,w4,w412,w0,w3,w5,w2],[w1,w4,w412,w0,w3,w5,w2],[w37,w1,w4,w0,w3,w992,w5,w2],[w37,w1,w4,w0,w3,w5,w2,w266],[w1,w4,w0,w3,w5,w2,w266],[w274,w1,w4,w0,w3,w5,w2],[w37,w1,w4,w21,w0,w3,w5,w2],[w37,w61,w1,w4,w0,w3,w5,w2],[w37,w1,w4,w65,w0,w3,w5,w2],[w37,w62,w1,w4,w0,w3,w5,w2],[w37,w1,w4,w0,w3,w5,w2,w33],[w30,w37,w1,w4,w0,w3,w5,w2],[w37,w1,w4,w0,w48,w3,w5,w2],[w25,w37,w1,w4,w0,w3,w5,w2],[w44,w37,w1,w4,w0,w3,w5,w2],[w1,w4,w47,w0,w3,w5,w2],[w50,w1,w4,w0,w3,w5,w2],[w99,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w57,w5,w2],[w35,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w56],[w1,w6,w4,w21,w0,w3,w5,w2],[w1,w6,w4,w0,w3,w43,w5,w2],[w12,w1,w6,w4,w0,w3,w5,w2],[w61,w1,w6,w4,w0,w3,w5,w2],[w1,w6,w4,w0,w3,w5,w2,w33],[w30,w1,w6,w4,w0,w3,w5,w2],[w1,w6,w4,w0,w3,w5,w2,w14],[w25,w1,w6,w4,w0,w3,w5,w2],[w1,w6,w4,w47,w0,w3,w2],[w50,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w117,w3,w2],[w99,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w3,w57,w2],[w35,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w56],[w1,w6,w4,w21,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_8 : LevelN true s25_T 7 s25_d_7_8 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1180 [940448738728344335,17396831993956719375,1006051187645053711,10746250153117290271,1121471115195154191,1648164603937378555,13541458467540040628,5675921719161013484,17526805285049916340,13527666407243453037,6623875777391488236,7922419845565382207,3633826723134135121,3737861444307443643,5620179933455662584,10799547647738731447,13036869955083822579,4185778487793939899,13539498047240624947,16121587515616732895,2801058354152994598,17707696044356008889,16133571428579521133,7923448438458285350,6932974576118750194,9310874940715068175,14258171826669841912,1144316684526513652,7866409421918101355,14480725629079052163,18083605254942977534,7922686423406264941,247013479527070563,3953898337847868340,8734414228784573944,17356840450886393657,16075895709780673410,12929254551544790822,2457648781634812816,2536007720485003803,16079544193088037143,7020540425716591670,158566144002962773,6407309853217218628,15055170813699175903,12930488021139157382,4900254045360928568,9244684448379101024,1648076831238592223,8002704119260139767,4629760024776218473,9831665510374319496,4399187292820341824,7921985611734900619,17511147727146256388,7923859716182647917,6083786995985778500,1008541834289759967,1004870616881164351,5616598495579349583,3757261433532973271,9408601789376168500,7585995977528718082,3747006438586351839,3477996713890878787,6192695049609207651,17295236409220232159,428087166127903837,4981634774560866927,3676141508000482355,8931414176290860534,8105336369607282160,2683668155639848704,3761777310709112613,8176501100118073096,4841603168201088513,4981639676922717000,3676143666467009587,1005360307133246966,17955585566461714335,391242723143753485,10472803177005773023,5034744286554550495,17356611752335397042,7255032852134289162,8239017806994993252,7922237762532759263,821183390007886165,12985056611285371273,14154240814789623808,13283049360327833785,17556559640045490432,17512165159836336339,3100004830505125229,17312962993530541071,289162647892463618,7921906513471790852,6259745569135326757,7412779878731251814,2769133504645790769,585359404296323081,17356692772563086832,5696478419071278580,2657061374266629888,12204180245687324145,7412703357492006384,3775826232426815236,1004908406964805428,13203977635721830223,17971296907656980191,11992514361735994957,3765694298836631563,7412708638830375755,17820176819339148795,10799603791322506975,1005622145467744441,16095598937951559519,5616592229091897506,2805946381066690328,2800965662023249392,13969889409007291891,17560574496166841848,265777249329882989,3761697349239535327,8565565905574373087,16085462843581658036,4465168258276832886,18916014023958455,18119916060969367263,16676263682212874093,8933384503522357259,17363467765971713008,2159404975820095355,16491955670924451756,17820168839284420086,16068854606754580191,16109109727423562374,1006819359473923878,17356648887798854799,9718583750165978936,9718486777369326518,7924513311864417783,16120755768493280168,6557952303103342052,12950512904757949252,18340591770864741875,13969892737886713965,9101198861193383419,7921835553630129648,13398454085051416616,7923443563622460917,10871471169879858969,17356815917867494900,6770483499535457786,1004418637963321220,2654156501151764,12614013176192368816,7922028846146182923,10871576723096788857,18128922798405317562,16820364880369404269,1123331415165470431,16071779121667742448,5617892949703389606,16069589897265356584,4085212222738790774,3114922978038887307,6516133233418779963,13305567866036594399,12945280033285714096,12811344965107]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_9 : List (List Nat) := [[w1,w6,w4,w0,w3,w43,w2],[w12,w1,w6,w4,w0,w3,w2],[w61,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w33],[w30,w1,w6,w4,w0,w3,w2],[w1,w6,w4,w0,w3,w2,w14],[w25,w1,w6,w4,w0,w3,w2],[w10,w1,w4,w21,w0,w3,w2],[w10,w1,w4,w0,w3,w43,w2],[w10,w12,w1,w4,w0,w3,w2],[w10,w61,w1,w4,w0,w3,w2],[w10,w1,w4,w0,w3,w2,w33],[w30,w10,w1,w4,w0,w3,w2],[w10,w1,w4,w0,w3,w2,w14],[w25,w10,w1,w4,w0,w3,w2],[w143,w20,w1,w4,w0,w3,w5,w2],[w20,w1,w270,w4,w0,w3,w5,w2],[w1,w270,w4,w0,w3,w5,w2],[w271,w20,w1,w4,w0,w3,w5,w2],[w20,w149,w1,w4,w0,w3,w5,w2],[w149,w1,w4,w0,w3,w5,w2],[w272,w20,w1,w4,w0,w3,w5,w2],[w20,w1,w4,w0,w265,w3,w5,w2],[w401,w20,w1,w4,w0,w3,w5,w2],[w20,w1,w4,w169,w0,w3,w5,w2],[w1,w4,w169,w0,w3,w5,w2],[w273,w20,w1,w4,w0,w3,w5,w2],[w20,w1,w4,w0,w3,w81,w5,w2],[w1,w4,w0,w3,w81,w5,w2],[w274,w20,w1,w4,w0,w3,w5,w2],[w20,w1,w4,w0,w80,w3,w5,w2],[w1,w4,w0,w80,w3,w5,w2],[w993,w20,w1,w4,w0,w3,w5,w2],[w20,w1,w4,w0,w3,w994,w5,w2],[w20,w1,w4,w21,w0,w3,w5,w2],[w20,w1,w4,w0,w3,w43,w5,w2],[w20,w12,w1,w4,w0,w3,w5,w2],[w20,w61,w1,w4,w0,w3,w5,w2],[w20,w1,w4,w65,w0,w3,w5,w2],[w20,w62,w1,w4,w0,w3,w5,w2],[w20,w1,w4,w0,w48,w3,w5,w2],[w20,w49,w1,w4,w0,w3,w5,w2],[w20,w1,w4,w0,w3,w5,w14],[w1,w4,w21,w0,w112,w3,w5,w2],[w1,w4,w0,w112,w3,w5,w2],[w123,w1,w4,w21,w0,w3,w5,w2],[w123,w1,w4,w0,w3,w5,w2],[w151,w1,w4,w21,w0,w3,w5,w2],[w151,w1,w4,w0,w3,w5,w2],[w12,w1,w4,w21,w3,w5,w2],[w12,w1,w4,w0,w3,w5,w2],[w275,w1,w4,w21,w0,w3,w5,w2],[w1,w4,w21,w0,w3,w5,w2,w29],[w1,w4,w21,w0,w3,w5,w29],[w1,w4,w0,w3,w5,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_9 : LevelN true s25_T 7 s25_d_7_9 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1169 [4268227645605331423,16069882289164494559,14757366264448732838,4268501828849033019,12876833481417139935,4818582270026952883,3129421627827908084,6588190896179342832,3110580429036156639,17921757145014858547,13177264006509574765,17491912641447947769,16081018309106957373,2801004957626398086,16085515616222569148,17563395194121747382,14330189817419918189,4308884077525402544,2157421797637557131,16407692835709467917,16073894428766072304,16085515556092951621,14330176595563967430,1293397245304139252,6660244271828873395,8966090386355707659,7196625133510802187,8565754604470169085,16071952481105088270,7924847566367094694,837936513895054284,13229006608836367839,12732714884683427312,18272756301685399024,16124661252602453101,10871540439181676230,17336727643321101811,15046720827521236077,15207866315634994672,14330396212533321520,13454186382074179765,16077300078224650419,5617350889749476310,7923756847768985389,8821976690722926840,7922026048175160123,13267412039680068413,5833767452416699894,15483107080994006751,17605121297580339379,15483249547350576721,5210093864089894393,13463193926499873675,15483302323911120818,18261532262889516540,12496909415405546347,14789590751052750715,8880656449677377356,12955784021511954299,3133165566321126903,1100767162135178107,4904217576146365940,16087126214954775567,7922223031339840834,3147574080881503134,14734524182863537887,16099205856941760363,15483127215436986819,18439671939455236026,15001212130839236461,15201583312136959923,12967797632212874195,8885441496253709511,807550500744362859,17775802146385835252,1294493382625419117,17358763809123275251,17849939018556079981,5345670453638438765,7925882206590726847,16099079631985577919,7925744768174128854,6770793403504098271,7713395587608701929,18416871903941084284,16129164873704664941,7922690672788160502,16099101403387453214,7740416579824234503,17586695022792738783,2341297465477046145,17524930225928131807,4647142759069048656,829215046614608747,567289792085288671,16091499938594600625,8105904767834965511,6561166482286256722,306288931775144758,15380652507728405302,9258825961223169484,1541135238615138079,3891202730434594161,16092400367145186659,1004363050105306309,17382502554291605099,12717593260163407712,2287967095176421233,1144052831064378751,3958802572789669658,16101322366719542751,6936679739062021616,9795063039397951027,1260437324256304911,16078270628950892440,2710689754947646231,3906457647621136165,4719192489562017272,16107213668772573560,10823100176890102768,16111734860582812431,1720202586498491927,10620447877902783063,1720253499090923743,17971952109519899032,17777001962025881981,16104624894794247949,17960775291718466071,9076654845799386205,16136817414390669265,17377103372288393157,2873076762471244413,3102239021550531059,8250020743519479775,16070693390050123569,16074480738287614503,3465483705923796007,251637700913670111,16074329982097260016,17597779286700192311,4025999366589272957,10796771432577604086,10936931709374044127,3953893417636007219,16072559216282362067,9077329844366081303,1889224393271643011,7862710040962920799,16068876396257206898,14930050953198382135,1697133514947783926,4910049636852503058,8436914626276225632,3698950938584907257,4900288128584075231,5769919634455650144,16076282719157221719,17530225916100950486,8607824012461950077,306264064224073523,13364268169521561078,9076802599432984760,16102786979586996020,1933978532048372551,13200955908980049777,8377944425525698034,3134918915776239104,5178981580434118414,11852900602593181176,9167041391102465225,15511661498524519929,10914400501909348242,10909063569261167351,17606223838373732215,17701080736058841693,17639500087808544109,14365765592541279357,7011150552416810612,4633311754157247585,30528]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_10 : List (List Nat) := [[w1,w4,w0,w3,w5,w29],[w268,w1,w4,w0,w3,w5,w2],[w93,w1,w4,w21,w0,w3,w5],[w1,w4,w21,w3,w43,w5,w2],[w49,w1,w4,w21,w0,w3,w5,w2],[w1,w4,w21,w0,w3,w5,w2,w14],[w1,w4,w21,w0,w5,w2,w14],[w25,w1,w4,w21,w0,w5,w2],[w44,w1,w4,w21,w0,w3,w5,w2],[w203,w1,w4,w0,w3,w5,w2],[w204,w1,w4,w0,w3,w5,w2],[w1,w158,w4,w0,w3,w5,w2],[w1,w4,w0,w48,w3,w43,w5,w2],[w25,w1,w4,w0,w3,w43,w5,w2],[w205,w1,w4,w0,w3,w5,w2],[w44,w1,w4,w0,w3,w43,w5,w2],[w12,w1,w110,w4,w0,w3,w5,w2],[w1,w110,w4,w0,w3,w5,w2],[w12,w108,w1,w4,w0,w3,w5,w2],[w108,w1,w4,w0,w3,w5,w2],[w12,w1,w79,w0,w3,w5,w2],[w12,w1,w19,w4,w0,w3,w5,w2],[w12,w1,w19,w0,w3,w5,w2],[w1,w19,w4,w0,w3,w5,w2],[w1,w19,w0,w3,w5,w2],[w1,w4,w21,w0,w3,w5,w2],[w12,w1,w4,w0,w3,w76,w2],[w12,w1,w4,w0,w3,w51,w5,w2],[w12,w1,w4,w0,w3,w51,w2],[w1,w4,w0,w3,w51,w2],[w12,w1,w4,w0,w3,w5,w2,w109],[w1,w4,w0,w3,w5,w2,w109],[w206,w1,w4,w0,w3,w5,w2],[w12,w61,w1,w4,w3,w5,w2],[w12,w1,w4,w0,w48,w3,w5,w2],[w12,w1,w4,w0,w5,w2,w14],[w25,w12,w1,w4,w0,w3,w5,w2],[w25,w12,w1,w4,w0,w5,w2],[w44,w12,w1,w4,w0,w3,w5,w2],[w1,w131,w4,w0,w3,w5,w2],[w160,w1,w4,w0,w3,w5,w2],[w1,w142,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w165],[w49,w61,w1,w4,w0,w3,w5,w2],[w61,w1,w4,w0,w3,w5,w2,w14],[w44,w61,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w249,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_10 : LevelN true s25_T 7 s25_d_7_10 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1161 [15497218313701282271,10918096945536398805,5935172766888429023,17318557133255362527,7922633794620167549,17498356881141135859,3253144787902455682,8491422050044565471,9077430531183204189,6160349012734900549,8440405612235192367,8089601239372259123,15483228656659586892,5518255723172259022,17973945138681870156,8450969001226909773,18261525459656802527,10699980118416660343,17989311453000726423,8762131165735882349,5178953703945601777,16080768725413945196,7924829974883596887,7532473499065994270,6896556901594187743,11046274483375883730,1828850029633568249,10585393965982599569,4643445952700061421,16536640816025520095,6331885446319591905,7923368165839541855,9075652778845986762,16095939857160986886,17628741679858458983,2157877696068049517,4627311388943043741,1255967593273882116,14770238849881721992,7484761020241010446,17078991145672851700,9075665946333554157,1226175811931936358,7922032814954773567,533640345116860766,16111203222812578420,18361497806398421607,11952316046035306109,1522798806198287863,9075358401524932882,16076146011946868710,539859464303276470,17543736234154751967,1533332681668264228,6304465551504774513,13177349260063569253,9076871449571913202,8612984119685723911,8637753896698548447,1006439609020153335,1021053465198321482,17810456314576930679,16080966120741255037,17489957155380459190,8748206520142887789,15526291051893585887,9078825700497522171,15267066358831904759,1764833504566048642,6019025204216498143,1359853079345623634,3652719650081568628,307801542466242527,15183712592094330358,17429696379465621366,18145762355040994669,3638330947132964461,9790694189531914027,14114130422315646457,15841418147535911053,16115390162413968891,17717010106492909733,9790591580856770440,18268816419477552635,10943738839453132925,8563433573657838576,4578991050151352173,9078087241180897160,10031510854805339449,306263567484295347,8148814342341479542,2845702834018030785,8637753896698318711,8088737091960667643,4412953281185486815,6448577489596178296,9076609085334844431,16102410393539305335,9077523414874291047,8644516533057320839,13796662969456719751,11353282050792439281,17908413875669612255,3312918543344834941,16101778101366552401,2013637616367865539,11345059606045611487,709462312522940895,9077517142388629278,8205646610706177346,9349224344300356063,16111484669749073887,7455594693401636999,17461123005695388952,17566710346693974893,7019007862625215101,3690547210009969665,610095465292725751,11952533540107142215,17404017715545075194,17977790854244898173,17320824848032128881,16071796691266640253,9568047960550142375,11952532958698965096,17716929340718611963,9078940081515621887,2159495326494537810,9076177958404484448,18176398050865979177,3123947789799606909,4070685030971085099,16097722684369526681,7925691988143109077,9078007186881114127,2959197909084603449,12096627221174689266,6936671879715431223,17789195910656982514,2674603437499568401,17682726969915228309,16093615328198750509,1238329367602356053,1238793224523293989,18133708029181899635,1004553240485196413,17402610396299714442,2676803242760862077,9075420993856587487,16228483622001696658,10384727305029247329,10830121299783975519,10981994523390284,819076797669330418,3617023440968394719,2893849935320732400,17729402838041379088,82]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_11 : List (List Nat) := [[w247,w1,w4,w0,w3,w5,w2],[w390,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w995,w5,w2],[w996,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w260],[w1,w4,w65,w0,w3,w5,w2,w14],[w25,w1,w4,w65,w0,w3,w5,w2],[w1,w250,w4,w0,w3,w5,w2],[w248,w1,w4,w0,w3,w5,w2],[w1,w155,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w245,w5,w2],[w1,w4,w251,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w264],[w62,w1,w4,w0,w3,w5,w2,w14],[w25,w62,w1,w4,w0,w3,w5,w2],[w208,w1,w4,w0,w3,w5,w2],[w269,w1,w4,w0,w3,w5,w2],[w1,w237,w4,w0,w3,w5,w2],[w1,w4,w0,w48,w3,w5,w2,w33],[w49,w1,w4,w0,w3,w5,w2,w33],[w1,w4,w0,w3,w5,w33,w14],[w1,w4,w0,w201,w3,w5,w2],[w199,w1,w4,w0,w3,w5,w2],[w30,w1,w166,w4,w0,w3,w5,w2],[w1,w166,w4,w0,w3,w5,w2],[w30,w167,w1,w4,w0,w3,w5,w2],[w167,w1,w4,w0,w3,w5,w2],[w30,w1,w267,w4,w0,w3,w5,w2],[w1,w267,w4,w0,w3,w5,w2],[w30,w1,w4,w0,w3,w168,w5,w2],[w1,w4,w0,w3,w168,w5,w2],[w30,w1,w4,w0,w209,w3,w5,w2],[w1,w4,w0,w209,w3,w5,w2],[w30,w1,w4,w0,w3,w997,w5,w2],[w30,w1,w4,w0,w48,w3,w5,w2],[w30,w49,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w42,w5,w2],[w4,w0,w3,w42,w5,w2],[w53,w1,w4,w0,w3,w5,w2],[w53,w4,w0,w3,w5,w2],[w384,w1,w4,w0,w3,w5,w2],[w386,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_11 : LevelN true s25_T 7 s25_d_7_11 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 1153 [9601977988840371456,8459215295084773781,17317015525650416863,10991390256197149971,17561750880816133136,7164654707838202493,16073117337368135359,2676562250765826561,1474880431675717599,6592698526177812500,1244884516285522518,475050455748317188,17293825830865010735,167285399383568386,8336864345187021647,17745943052912914735,38712786401353490,17329967604562936129,13249317156156320637,2385502485467304091,9075516169025193183,4900622904956433355,5843753697988702816,673377497306881843,16097548961522385989,22609553402190192,1220494263466681823,810497243493639461,12966989882243433233,1644515287042580548,810366467728963313,2018139375946037103,17880739160849888240,3659138970758912525,1243346514490701880,5206161429051738112,16110029347661674592,14996409912789274772,6936670499725713161,8970589920256509919,5932285107350053625,9078728946261569282,1288576035842814860,16114706579828121441,4629701007660677575,9325204266127587345,125113420066094577,18286830078698970900,2217986753000193149,6919011465824850278,6155383947080824517,14402249234918328031,7354615545131505359,1596261499058858017,6266441382168563489,7363685691879715410,1254056097099647123,2125119642913599775,15555219249115422541,17370388562359423076,7227703318479334781,17867714159713966047,10195577149136379261,15548614379260712407,5933906302849023477,17554325407649816466,1798870757975650333,16090400513687688726,9593328651821742167,2006318095252599608,17104680474111971686,16080680780595191655,5944426128376461254,2819840829641724383,1252620604036620062,6994677499095581334,17298853588264077023,3843078316070752769,4653772441999212019,14330265377003607556,2676652169456741881,1586463992625444471,1084981556765751137,17461107842476372454,17547129698431393731,17393297022297029741,4903363945437270301,16084928386979729760,1648156921076596695,2735392928829662998,4643466160900465145,4503022280135048688,17473436522834812678,10584371660355138051,17341957186750336498,17464534885663109802,1303698647109824125,2739354055854932139,4561405285845428191,7921901633311632880,17449733178578041172,12317533126378643203,7484859706297413695,16078623067924495859,9077760413632826599,5616597499464113965,770007680517529673,211244713736448798,1584842602403728048,1116318780776326257,4464704600935822693,10787332722259785105,2022027564798661088,3422160807477499125,16183039082945805813,6727814546871279441,18252980778196401487,5763182676727653485,17611290734586199549,4430978735990708861,17861155042643601375,1657414982243954581,6936882579777991793,18167246033903876063,873416893810048349,5919150612735265823,8088768398105637687,1082685766429048900,507064040896782196,16624]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_12 : List (List Nat) := [[w1,w4,w0,w3,w5,w2,w34],[w1,w4,w0,w3,w5,w34],[w1,w4,w0,w48,w3,w5,w2,w14],[w1,w382,w4,w0,w3,w5,w2],[w379,w1,w4,w0,w3,w5,w2],[w1,w191,w4,w0,w3,w5,w2],[w1,w4,w998,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w999],[w25,w49,w1,w4,w0,w3,w5,w2],[w126,w1,w4,w0,w3,w5,w2,w14],[w126,w1,w4,w0,w3,w5,w2],[w148,w1,w4,w0,w3,w5,w2,w14],[w148,w1,w4,w0,w3,w5,w2],[w1,w86,w4,w0,w3,w5,w2,w14],[w1,w86,w4,w0,w3,w5,w2],[w1,w4,w107,w0,w3,w5,w2,w14],[w1,w4,w107,w0,w3,w5,w2],[w1000,w1,w4,w0,w3,w5,w2,w14],[w25,w1,w4,w0,w3,w5,w14],[w1,w4,w0,w3,w1001,w5,w2,w14],[w25,w1,w132,w4,w0,w3,w5,w2],[w1,w132,w4,w0,w3,w5,w2],[w25,w114,w1,w4,w0,w3,w5,w2],[w114,w1,w4,w0,w3,w5,w2],[w25,w1,w276,w4,w0,w3,w5,w2],[w1,w276,w4,w0,w3,w5,w2],[w25,w1,w4,w0,w1002,w3,w5,w2],[w25,w1,w4,w150,w0,w3,w5,w2],[w1,w4,w150,w0,w3,w5,w2],[w25,w1,w4,w0,w3,w1003,w5,w2],[w1,w372,w4,w0,w3,w5,w2],[w371,w1,w4,w0,w3,w5,w2],[w1,w1004,w4,w0,w3,w5,w2],[w1,w4,w387,w0,w3,w5,w2],[w1,w4,w0,w3,w1005,w5,w2],[w1,w4,w0,w1006,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_12 : LevelN true s25_T 7 s25_d_7_12 := levelStep_fast (nl := 1792) (nx := s25_x_6) (decHints s25_P 826 [4754030854376649759,9076793126550512933,251625020541116211,2251375354279051763,7233979441256427892,8356677456484123360,4464935163023718207,5618548664675065777,12645529275610750916,18300341693108189151,10898518056489684317,17328758492171728703,10898710539744046973,16077297797865760735,10228247457860284424,17429003097716416560,1287862118416113277,13105228659940149186,4923016524853186043,1082641331016188930,6273890352008220686,9680215679541969476,1083132228665208837,8073335299074314840,6936929085734270737,16114994730117892319,16114988788065273606,639290304799442487,306267044071993401,2676546070676278774,3834779052374196720,19780800479237911,16080492872909996096,1567408745978629301,9681285662730773873,16136236926622456533,17684427232652425815,15027934928258128733,875391851943850258,17348466657972687839,900014038855969901,6379128828336141206,8149131643624223314,966498165727442531,16075156801138001631,7262916076693934550,6307528633081415647,16959980886946706002,16114000375396753207,4617985631652278998,8676035525956367876,10830144955184086519,10230472521115852167,7923070446506433793,1264937999331221309,5949404385380538591,4692172645484060450,2384413230083592434,16099540898873894182,17333784671946667222,2770018617108149589,3311664774278037605,16093911601431680290,9078227564974962134,10230370279512137562,7149025804664775937,17658501339941307456,17361403913613283152,11445501661713651481,7923860450322097445,1618833500836126656,16103032229768478817,10727328060522028487,3702396456676564999,4928702032091681138,1792207595539324678,7351076810531475799,16068931806474232902,10236102020992882449,833411281700392432,5094803286720059136,7740287737556911716,6246696152687250928,495241484303561298,4929603689700777742,5933370591850939494,9476595672050404850,584906588361449219,4928706309309668856,266149930263007238,7369120449599574495,10656316130884]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7 : List (List Nat) := (((s25_d_7_0 ++ (s25_d_7_1 ++ s25_d_7_2)) ++ (s25_d_7_3 ++ (s25_d_7_4 ++ s25_d_7_5))) ++ ((s25_d_7_6 ++ (s25_d_7_7 ++ s25_d_7_8)) ++ ((s25_d_7_9 ++ s25_d_7_10) ++ (s25_d_7_11 ++ s25_d_7_12))))
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := (LevelN_append (LevelN_append (LevelN_append s25_l_7_0 (LevelN_append s25_l_7_1 s25_l_7_2)) (LevelN_append s25_l_7_3 (LevelN_append s25_l_7_4 s25_l_7_5))) (LevelN_append (LevelN_append s25_l_7_6 (LevelN_append s25_l_7_7 s25_l_7_8)) (LevelN_append (LevelN_append s25_l_7_9 s25_l_7_10) (LevelN_append s25_l_7_11 s25_l_7_12))))
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_7 : 708 = s25_d_7.length := by decide +kernel
def s25_d_8_0 : List (List Nat) := [[w7,w1,w4,w0,w3,w5,w2],[w31,w1,w4,w0,w3,w5,w2],[w24,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w54,w3,w5,w2],[w52,w1,w4,w0,w3,w5,w2],[w32,w1,w4,w0,w3,w5,w2],[w18,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w15,w5,w2],[w17,w1,w4,w0,w3,w5,w2],[w22,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_0 : LevelN true s25_T 8 s25_d_8_0 := levelStep_fast (nl := 708) (nx := s25_x_7) (decHints s25_P 1018 [5856079328432026083,5702667838257349361,13791414175269901045,6864978695594952952,14796002531744900356,6885817322824482358,15877264443998270239,15762415556326918645,11474674249289592636,14697602644829259506,18221124136776170943,11519324900268679138,15913541711295282388,2572384298148298188,9222229789029300575,4548864271026048800,17592416873700334838,17698905534850539580,11469365528195184128,2855079799911776038,5899469286432253391,1144795434519502335,5052461958660759024,15131284846484480479,9005055065349120479,7052586426571747343,17298280117986853115,1233176946175450880,16138119245646828021,16126534557717459057,8205519992379012209,10889124520871271927,17345365451330241860,16653745662607083293,1737814446446703071,13111575377178910572,9358298397700910321,6903825880083193684,10961187033056772575,2160261630425896812,17370292112337120440,8177070860585970841,1083430108186898801,16080416890318426353,17623112080830153617,4476242759025843984,16079699907281099727,3215323977105745809,1238957318580335329,16121875097127432497,8643867548218949009,18366168468530667452,17555558142939437597,1447240834450803229,12613159656787678273,16092194003077690897,13411150838517332385,1526486031245897759,16869904972778650353,801061368254821345,1953983212283838737,17501386128479314193,4563467895206531402,8022795358980661073,17920349724954533396,1437228307768794912,18050182065732777903,6851084713377521952,8001803621968594685,1242742937104631540,3178964246269915665,2157852020360593887,2157906047396863820,3387441522277474172,13969992367468397129,10333245028197735931,1490428808530140207,15122858583452991967,17424953792124235552,16100675585438592285,15122977997482214609,10168557516556672502,1701407511309389724,18073472069879142167,2159211851273547666,10589950026754154445,16140089580136092127,16275786121733951713,1432672227860291057,2159860979056369429,17605838613053038446,16275901429863976477,9177972561187823450,14852307254767279954,18239004468974576095,18311061594180558329,15200175802224156149,11436031297827315194,2159179013966389227,16982489026861722495,2160304914020561375,2160002816191619007,18077433371532201967,16111644824523956186,1129749928459866626,2832537632116846072,17463536896636583722,17937307342116736541,10339734720127062061,16081526478460873457,12250599853391816706,18159322571073061599,3670484265300119597,1359858470101869554,18028241338228616689,9822682815130368720,2887615988293309151,3310586827710258977,16127666324094299041,16275882677413739538,17918571754130779632,16069456967632812240,3313158534591349026,4768734130672387122,13623215571636396767,16140089580546305530,2512785651898734626,1955371328339062265,3312628620876504853,16088337538319834960,3311615715439873826,5185274725922311971,6900041667015825311,3687873062575788511,2040625159252226783,9452485037192598927,9845763773824163787,2074966655589605323,3665872445278859999,17906385648050109630,2032299850378187821,17672933701421555484,9351852367035720749,17422473711371389199,3324464773187015725,3313034002271680847,1304991518852772532,7934772876916114143,3311312174544593631,17389206324569841908,14146614722331354413,17445580872241982960,16275888429662885917,17596372104997080870,17441366099501440840,17479928073273963821,1986574875251942701,18253897549365829403,2014566977516594477,7124573322282474252,18306910581365812721,16093100830565261280,10908527117403735650,10821584820221284719,3599]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_1 : List (List Nat) := [[w45,w1,w4,w0,w3,w5,w2],[w55,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w11],[w9,w1,w4,w0,w3,w5,w2],[w1,w26,w4,w0,w3,w5,w2],[w36,w1,w4,w0,w3,w5,w2],[w1,w13,w4,w0,w3,w5,w2],[w37,w1,w4,w0,w3,w5,w2],[w1,w6,w4,w0,w3,w5,w2],[w1,w6,w4,w0,w3,w2],[w10,w1,w4,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_1 : LevelN true s25_T 8 s25_d_8_1 := levelStep_fast (nl := 708) (nx := s25_x_7) (decHints s25_P 928 [748405692125152324,16068855989734015232,6935628513194019938,17683090779597581808,17657802654125782364,3311557380485805546,16097818294242047478,16097820493270675826,8004288399372907378,16093382329883897334,4632078520853329522,18046732497230843678,18118789531915518996,3472275648805848877,3310163387036937712,3310146787744940263,425369366955016,2158065291868899830,4630361167558996571,18324903354278571822,16137508796044447731,4555094034769770114,16107174641595330047,3335903846108887426,8059242095730177776,9430511428792426051,2985751261508548351,2159337345237512748,16077039171798954632,8443671408952406257,13771552526491935455,2967294642713734755,3191132331655225132,16130535320611820255,3312559012916152210,12190667138174956185,11022911696258437855,733513273397205979,2387649831560410726,15801492756669266351,17772012401204584411,4984906728621636141,3310680750964646623,7187576014160273578,13415646404363548006,15721487414320734943,16095762675835728209,16091839614606506977,12705695645314183730,6213830610929009999,1593694146308459199,17497011616218619381,6341876618750147869,6899432806480892639,7377951061023318011,16094857013456384735,12889122411398940594,14678040406238375417,12889206461843840613,18428642551251283454,3311883151821118509,3311945364121844540,16099293315940542044,6879744171170461634,17428773427052441401,11902442287592910323,5612887286630871775,16362506925175313119,14042149068831121265,14042201845439586172,8074160234898387071,15194989917783272950,5561380266571949267,8173239439190782323,9020134809079214449,3311510026232003391,16119496686330634141,1282731982277835730,16077307386747760113,1021738643400556242,1589792744880071391,17429245250464047839,16110270843847659293,10372633469505108818,1111032252946407672,16266495953609830710,17429318633473846769,17790027712823254573,17730546586064445280,3431513797502644064,14856807697599049202,2178457136703333087,5556868748200804831,8277504183422168569,4120225276695072450,10659507892701868767,3310587721973154527,10730962127603031823,16086626930994916852,16077347853407589618,16077356863887127522,10317173778327402226,3312871612909543315,16118661186428136639,18008939502687354354,1130677285905104685,16078405837457850059,279051619532665347,16105978573530086900,8087886043795029442,5209572989040329695,4465886238549279711,2157755762625738928,17713184598021013432,3976111478905790237,16136668506828700703,16081860655378723986,4465474078317100770,4466479848512282592,17443531046883626753,10308612139045347312,1432076507748242399,4463174149371642357,16107671500230951025,2159143829681077649,5971688640816013167,16093945255156400205,17298343762061212082,17293982264308302141,798226775908065597,16437636106703222272,16127739893464903221,793447194249002515,16430269513530876895,806775393445939970,16087488921063408644,16115271327236162851,9159749697911914129,13714269844679037663,4918136070503738864,4463192841075703280,12727803600357421186,2584888305524878896,16302464556670795259,795733323969453835,3739125836615332831,17847615762292685284,3665702695285525789,3312277539240881661,3737762557019253691,4464956414490787316,10609907561789644659,112866271]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_2 : List (List Nat) := [[w20,w1,w4,w0,w3,w5,w2],[w1,w4,w21,w0,w3,w5,w2],[w1,w4,w0,w3,w43,w5,w2],[w12,w1,w4,w0,w3,w5,w2],[w61,w1,w4,w0,w3,w5,w2],[w1,w4,w65,w0,w3,w5,w2],[w62,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w3,w5,w2,w33],[w30,w1,w4,w0,w3,w5,w2],[w1,w4,w0,w48,w3,w5,w2],[w49,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_2 : LevelN true s25_T 8 s25_d_8_2 := levelStep_fast (nl := 708) (nx := s25_x_7) (decHints s25_P 1040 [4466501964757939167,18389287281093763027,15194885924130784317,4463406146344205811,17635924883076800324,13804726894297314365,14140734673946689013,6977269844944417264,16116129753273066339,3311292377680706001,18383490466581766115,5561368426783629297,7162526484436742883,6043817772050538342,2301887326601952752,2253275297727462911,7295257886469386751,8242114583502517478,4465411249747655887,1257843361517395861,3665737879628406679,17662932118533320191,16116463270881320785,16084811415289121970,13362487097684786003,13924559099845802168,12912910099759703007,4465191367969649864,4980707482999709653,17321934225528840007,17813493487377520189,17372184092250752573,1663818194902017597,17975623103727343383,14583745868254381629,6868547313083741380,2157753319034768584,2045723921522591935,18248417662350909230,18127797482917388243,16077311715189735336,1377648345933711858,18215974037001990929,16126479856097812435,18294015577579900739,17929948277976982845,1446799075679533251,14120492871028119057,18288974321969659199,17852796089126565693,13673737118493398845,17902898371907501554,17849803794001401661,1082853049306699069,18335244005146050036,9502427023871637309,17792939541601467889,17803138765677079499,1454091543242592029,4680382917291172575,12889241857944093407,5633423789239795422,16080994734900719095,4464209811516292627,8264197534204635987,8175304217890477023,15582727768581960049,9502445946299211662,1445541397264330120,1232723917103259409,8349442934174585619,9502337997087183132,7052422877378122013,10539231686476504597,13271527761634685663,16223654376392356447,18380280373991914897,4423447360801989181,17573394382419382879,9502472272827467837,3397387986432941982,7779616336202638576,16069287531422048735,16136148936878457491,4630653552659659282,1364804952692698910,8149035073160622080,7781942939243770591,2683572253499712516,20615774305797823,10655241857972911600,3418582042948272134,4463400512690001681,1441684125866254201,1915119531099152145,1244202495535944465,1502300056299585009,16642508296021808660,16077313428887631727,3311345154541879281,16138981309124109382,8056708775289156034,2242300340026293751,4747206269681497854,2179814658061446721,16280692835298967071,7052375268805243364,4818782529583521304,5707460899553816053,7377075270018674163,16224848720923606513,2238638595610979825,5697615533130792433,4463382108189179379,6998142888845586746,4463998744515567406,4463461296722896474,1157960060630131066,16075631816968769812,11808327136492517795,4183629846490529275,8531764096069263159,8121080818953380831,8265195049251472351,7016673356723561200,8149119464196076447,17744991571305104095,18027807029940151853,1258241721740220461,1090220729018822135,3432007021632830970,1663832028212313594,5421760444746831639,8024963409246353967,17334882237146924543,17294012913340615197,10033439956962143037,16132225887698107888,11736171661119231810,6880706332211293684,16069687896988069360,5274064741232478899,17605660584984911424,17947050389766406149,2234599695942940221,16447696367516270068,12961301719475946497,16950978367604530701,12961078269807182329,217017210330087439,14114000861009134559,16956601218899522,13122920040468094816,13627326634542365599,17430186397645538015,17685438021985558358,18032252576765807917,8006907875149020973,7196651003630822389,16093316283906259079,3332740068828640675,532733849732463]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_3 : List (List Nat) := [[w1,w4,w0,w3,w5,w2,w14],[w25,w1,w4,w0,w3,w5,w2],[w44,w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_3 : LevelN true s25_T 8 s25_d_8_3 := levelStep_fast (nl := 708) (nx := s25_x_7) (decHints s25_P 283 [10511292613415879135,14780250691526598130,14660025026795995871,6642230999481448391,2512875292920135158,14114136362700693380,17354589136729484792,4463669621589278781,2188988235718069523,12411350767764919263,16106629231447636024,18411805340430010723,17757574443820677437,14114206731515357757,17427872774115787148,17023028138953206589,5192584259644671206,2160017247171804168,3312711152778338238,5474474158321819461,6718795409926993167,16075905444115529209,9363148992503740371,7981468570678588564,15428757344572948959,17348393230067274207,10971577869179411741,17883222509566587615,10245114175016530406,4465672239874807055,4465353463059177266,16115636456757989283,16111772662736220275,16576129514380327059,16097664710515105681,48763271977529027,4463120213453127152,62274071123984589,7277040673917582832,7052558932076392932,16076757697965923838,3312154393204096721,16077393471675228052,16120909618984057810,340291237573095683,2827692547422183908,2189281600330105823,814068611015684]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8 : List (List Nat) := ((s25_d_8_0 ++ s25_d_8_1) ++ (s25_d_8_2 ++ s25_d_8_3))
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := (LevelN_append (LevelN_append s25_l_8_0 s25_l_8_1) (LevelN_append s25_l_8_2 s25_l_8_3))
def s25_x_8 := toC16 s25_d_8
theorem s25_n_8 : 35 = s25_d_8.length := rfl
def s25_d_9 : List (List Nat) := [[w1,w4,w0,w3,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_9 : LevelN true s25_T 9 s25_d_9 := levelStep_fast (nl := 35) (nx := s25_x_8) (decHints s25_P 62 [6900346201673251631,3746202506930103027,7822624968137785887,4507883802292338063,2249054948478547295,5695355195005292387,8028352070108509256,5074360266417370187,18527]) s25_cfg s25_l_8 s25_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 10 := lowSearch s25_B s25_l_9 (by decide +kernel)

def T_raw : Nat := 13902753821205104810
def wit : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s25_T) (V := 12) (p0 := 1) (p1 := 9) (p2 := 11) (p3 := 27) (by decide +kernel) (by decide +kernel) s25_B (by change LowN true s25_R s25_T 10; exact s25_L) h hlt

end PEqualNP.Outside.V_meta_128237__k12

theorem PEqualNP.Outside.V_meta_128237__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13902753821205104810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13902753821205104810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128237__k12.upper, PEqualNP.Outside.V_meta_128237__k12.lower⟩
