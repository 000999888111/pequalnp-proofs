import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132926__k12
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
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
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
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)

def wBank : List (List Nat) := [[0xaa000000aa,0xcc000000cc,0x888800008888,0xaa000000aa00,0xaa220000aa22,0xaaaa0000aaaa,0xcc000000cc00,0xcc440000cc44,0xcccc0000cccc,0xf0000000f000,0xff000000ff00,0xa000a000a000a,0xc000c000c000c,0xf0f00000f0f00,0x22002200220022,0x2200aa002200aa],[0x22aa220022aa22,0x30003000300030,0x30300000303000,0x30303000303030,0x33330000333300,0x44004400440044,0x4400cc004400cc,0x44cc440044cc44,0x50005000500050,0x50500000505000,0x50505000505050,0x55550000555500,0x88008800880088,0x88888800888888,0xa000a000a000a0,0xa080a000a080a0],[0xa0a00000a0a000,0xa0a0a000a0a0a0,0xaa000000aa0000,0xaa00aa00aa00aa,0xaa880000aa8800,0xaa888800aa8888,0xaa88aa00aa88aa,0xaaaa0000aaaa00,0xaaaa2200aaaa22,0xaaaaaa00aaaaaa,0xaaff0000aaff00,0xc000c000c000c0,0xc080c000c080c0,0xc0c00000c0c000,0xc0c0c000c0c0c0,0xcc000000cc0000],[0xcc00cc00cc00cc,0xcc880000cc8800,0xcc888800cc8888,0xcc88cc00cc88cc,0xcccc0000cccc00,0xcccc4400cccc44,0xcccccc00cccccc,0xccff0000ccff00,0xee00ee00ee00ee,0xf0000000f00000,0xf000f000f000f0,0xf0a00000f0a000,0xf0a0a000f0a0a0,0xf0a0f000f0a0f0,0xf0c00000f0c000,0xf0c0c000f0c0c0],[0xf0c0f000f0c0f0,0xf0f00000f0f000,0xf0f03000f0f030,0xf0f05000f0f050,0xf0f0f000f0f0f0,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xff000000ff0000,0xff00a000ff00a0,0xff00c000ff00c0,0xffaa0000ffaa00,0xffaaaa00ffaaaa,0xffcc0000ffcc00,0xffcccc00ffcccc,0xffff0000ffff00,0x202020202020202],[0x2aa02aa02aa02aa,0x300030003000300,0x30c030c030c030c,0x330033003300330,0x404040404040404,0x4cc04cc04cc04cc,0x500050005000500,0x50a050a050a050a,0x550055005500550,0x808080808080808,0xa000a000a000a00,0xa0a0a0a0a0a0a0a,0xa0a0aaa0a0a0aaa,0xa8a0a8a0a8a0a8a,0xaa00aa00aa00aa0,0xaaa0aaa0aaa0aaa],[0xb0a0b0a0b0a0b0a,0xc000c000c000c00,0xc0c0c0c0c0c0c0c,0xc0c0ccc0c0c0ccc,0xc8c0c8c0c8c0c8c,0xcc00cc00cc00cc0,0xccc0ccc0ccc0ccc,0xd0c0d0c0d0c0d0c,0xe0e0e0e0e0e0e0e,0xf000f000f000f00,0xf080f080f080f08,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0e0f0e0f0e0f0e,0xf0f0a000f0f0a00,0xf0f0c000f0f0c00],[0xf0f0f000f0f0f00,0xfaa0faa0faa0faa,0xfcc0fcc0fcc0fcc,0xff00ff00ff00ff0,0x1010101010101010,0x10f010f010f010f0,0x1100110011001100,0x1122112211221122,0x1144114411441144,0x2020202020202020,0x2020a0202020a020,0x20a0a0a020a0a0a0,0x20f0a0f020f0a0f0,0x2200220022002200,0x2200aa002200aa00,0x2222222222222222],[0x222222aa222222aa,0x2222aa002222aa00,0x2222aa222222aa22,0x2222aaaa2222aaaa,0x2288228822882288,0x22a222a222a222a2,0x22a2a2a222a2a2a2,0x22aa22aa22aa22aa,0x22aaaa0022aaaa00,0x22aaaa2222aaaa22,0x22aaaaaa22aaaaaa,0x2322232223222322,0x2a2a2a2a2a2a2a2a,0x2aaa2aaa2aaa2aaa,0x2e2e2e2e2e2e2e2e,0x3000300030003000],[0x3030300030303000,0x3030303030303030,0x303030b0303030b0,0x303070f0303070f0,0x30b0303030b03030,0x30b030b030b030b0,0x30c030c030c030c0,0x30f030f030f030f0,0x30f0f00030f0f000,0x30f0f03030f0f030,0x30f0f0f030f0f0f0,0x3130313031303130,0x3232323232323232,0x3300330033003300,0x3300ff003300ff00,0x3320332033203320],[0x3322332233223322,0x3330333033303330,0x3332333233323332,0x3333330033333300,0x3333ff003333ff00,0x33aa33aa33aa33aa,0x33bb000033bb0000,0x33cc33cc33cc33cc,0x33ccff0033ccff00,0x33f033f033f033f0,0x33ff000033ff0000,0x33ffcc0033ffcc00,0x33ffff0033ffff00,0x3a3a3a3a3a3a3a3a,0x3c3c3c3c3c3c3c3c,0x3f003f003f003f00],[0x3f3f00003f3f0000,0x4040404040404040,0x4040c0404040c040,0x40c0c0c040c0c0c0,0x40f0c0f040f0c0f0,0x4400440044004400,0x4400cc004400cc00,0x4444444444444444,0x444444cc444444cc,0x4444cc004444cc00,0x4444cc444444cc44,0x4444cccc4444cccc,0x4488448844884488,0x44c444c444c444c4,0x44c4c4c444c4c4c4,0x44cc44cc44cc44cc],[0x44cccc0044cccc00,0x44cccc4444cccc44,0x44cccccc44cccccc,0x4544454445444544,0x4c4c4c4c4c4c4c4c,0x4ccc4ccc4ccc4ccc,0x4e4e4e4e4e4e4e4e,0x5000500050005000,0x5050500050505000,0x5050505050505050,0x505050d0505050d0,0x505070f0505070f0,0x50a050a050a050a0,0x50d0505050d05050,0x50d050d050d050d0,0x50f050f050f050f0],[0x50f0f00050f0f000,0x50f0f05050f0f050,0x50f0f0f050f0f0f0,0x5150515051505150,0x5454545454545454,0x5500550055005500,0x5500ff005500ff00,0x5540554055405540,0x5544554455445544,0x5550555055505550,0x5554555455545554,0x5555550055555500,0x5555ff005555ff00,0x55aa55aa55aa55aa,0x55aaff0055aaff00,0x55cc55cc55cc55cc],[0x55dd000055dd0000,0x55f055f055f055f0,0x55ff000055ff0000,0x55ffaa0055ffaa00,0x55ffff0055ffff00,0x5a5a5a5a5a5a5a5a,0x5c5c5c5c5c5c5c5c,0x5f005f005f005f00,0x5f5f00005f5f0000,0x6666666666666666,0x7070707070707070,0x70f070f070f070f0,0x7272727272727272,0x7474747474747474,0x7700770077007700,0x8080808080808080],[0x8282828282828282,0x8484848484848484,0x8800880088008800,0x8888880088888800,0x8888888888888888,0x88aa880088aa8800,0x88aa88aa88aa88aa,0x88cc880088cc8800,0x88cc88cc88cc88cc,0x8a888a888a888a88,0x8a8a8a8a8a8a8a8a,0x8aaa8aaa8aaa8aaa,0x8c888c888c888c88,0x8c8c8c8c8c8c8c8c,0x8ccc8ccc8ccc8ccc,0x8e8e8e8e8e8e8e8e],[0x8f008f008f008f00,0x9090909090909090,0x9900990099009900,0xa000a000a000a000,0xa020a0a0a020a0a0,0xa0a08000a0a08000,0xa0a0a000a0a0a000,0xa0a0a020a0a0a020,0xa0a0a0a0a0a0a0a0,0xa0aaa0aaa0aaa0aa,0xa0f0a000a0f0a000,0xa0f0a0f0a0f0a0f0,0xa0ff0000a0ff0000,0xa2a0a2a0a2a0a2a0,0xa2a2a222a2a2a222,0xa2a2a2a2a2a2a2a2],[0xa2aaa2aaa2aaa2aa,0xa500a500a500a500,0xa8a8a8a8a8a8a8a8,0xaa000000aa000000,0xaa0000aaaa0000aa,0xaa00aa00aa00aa00,0xaa00aaaaaa00aaaa,0xaa0a0a0aaa0a0a0a,0xaa0aaa0aaa0aaa0a,0xaa220000aa220000,0xaa222222aa222222,0xaa22aa22aa22aa22,0xaa22aaaaaa22aaaa,0xaa80aa80aa80aa80,0xaa88aa88aa88aa88,0xaa8aaa8aaa8aaa8a],[0xaaa0aaa0aaa0aaa0,0xaaa2aaa2aaa2aaa2,0xaaa8aaa8aaa8aaa8,0xaaaa0000aaaa0000,0xaaaa00aaaaaa00aa,0xaaaa8800aaaa8800,0xaaaaaa00aaaaaa00,0xaaaaaa22aaaaaa22,0xaaaeaaaeaaaeaaae,0xaabaaabaaabaaaba,0xaaeeaaeeaaeeaaee,0xaafaaafaaafaaafa,0xaaffaa00aaffaa00,0xab00ab00ab00ab00,0xae8cae8cae8cae8c,0xaeaaaeaaaeaaaeaa],[0xaeaeaeaeaeaeaeae,0xaf00af00af00af00,0xaf0aaf0aaf0aaf0a,0xaf0caf0caf0caf0c,0xafa0afa0afa0afa0,0xafaaafaaafaaafaa,0xb0303030b0303030,0xb0a0b0a0b0a0b0a0,0xb0b030b0b0b030b0,0xb0b0b0b0b0b0b0b0,0xb0f0b0f0b0f0b0f0,0xb2b2b2b2b2b2b2b2,0xb300b300b300b300,0xbaaabaaabaaabaaa,0xbab0bab0bab0bab0,0xbabababababababa],[0xbb003300bb003300,0xbb00bb00bb00bb00,0xbb22bb22bb22bb22,0xbb30bb30bb30bb30,0xbb88bb88bb88bb88,0xbbaabbaabbaabbaa,0xbebebebebebebebe,0xbf00bf00bf00bf00,0xbfa0bf00bfa0bf00,0xc000c000c000c000,0xc040c0c0c040c0c0,0xc0c08000c0c08000,0xc0c0c000c0c0c000,0xc0c0c040c0c0c040,0xc0c0c0c0c0c0c0c0,0xc0ccc0ccc0ccc0cc],[0xc0f0c000c0f0c000,0xc0f0c0f0c0f0c0f0,0xc0ff0000c0ff0000,0xc300c300c300c300,0xc4c0c4c0c4c0c4c0,0xc4c4c444c4c4c444,0xc4c4c4c4c4c4c4c4,0xc4ccc4ccc4ccc4cc,0xc8c8c8c8c8c8c8c8,0xcc000000cc000000,0xcc0000cccc0000cc,0xcc00cc00cc00cc00,0xcc00cccccc00cccc,0xcc0c0c0ccc0c0c0c,0xcc0ccc0ccc0ccc0c,0xcc440000cc440000],[0xcc444444cc444444,0xcc44cc44cc44cc44,0xcc44cccccc44cccc,0xcc80cc80cc80cc80,0xcc88cc88cc88cc88,0xcc8ccc8ccc8ccc8c,0xccc0ccc0ccc0ccc0,0xccc4ccc4ccc4ccc4,0xccc8ccc8ccc8ccc8,0xcccc0000cccc0000,0xcccc00cccccc00cc,0xcccc8800cccc8800,0xcccccc00cccccc00,0xcccccc44cccccc44,0xccceccceccceccce,0xccdcccdcccdcccdc],[0xcceecceecceeccee,0xccfcccfcccfcccfc,0xccffcc00ccffcc00,0xcd00cd00cd00cd00,0xce8ace8ace8ace8a,0xcecccecccecccecc,0xcececececececece,0xcf00cf00cf00cf00,0xcf0acf0acf0acf0a,0xcf0ccf0ccf0ccf0c,0xcfc0cfc0cfc0cfc0,0xcfcccfcccfcccfcc,0xd0505050d0505050,0xd0c0d0c0d0c0d0c0,0xd0d050d0d0d050d0,0xd0d0d0d0d0d0d0d0],[0xd0f0d0f0d0f0d0f0,0xd4d4d4d4d4d4d4d4,0xd500d500d500d500,0xdcccdcccdcccdccc,0xdcd0dcd0dcd0dcd0,0xdcdcdcdcdcdcdcdc,0xdd005500dd005500,0xdd00dd00dd00dd00,0xdd44dd44dd44dd44,0xdd50dd50dd50dd50,0xdd88dd88dd88dd88,0xddccddccddccddcc,0xdededededededede,0xdf00df00df00df00,0xdfc0df00dfc0df00,0xe0e0e0e0e0e0e0e0],[0xeaaaeaaaeaaaeaaa,0xeaeaeaeaeaeaeaea,0xeccceccceccceccc,0xecececececececec,0xee00ee00ee00ee00,0xee22ee22ee22ee22,0xee44ee44ee44ee44,0xee88ee88ee88ee88,0xeeaaeeaaeeaaeeaa,0xeeaeeeaeeeaeeeae,0xeecceecceecceecc,0xeeceeeceeeceeece,0xeeeeeeeeeeeeeeee,0xef00ef00ef00ef00,0xf000f000f000f000,0xf03030f0f03030f0],[0xf0307030f0307030,0xf030f030f030f030,0xf05050f0f05050f0,0xf0507050f0507050,0xf050f050f050f050,0xf080f080f080f080,0xf0a0f0a0f0a0f0a0,0xf0b0f0b0f0b0f0b0,0xf0c0f0c0f0c0f0c0,0xf0d0f0d0f0d0f0d0,0xf0e0f0e0f0e0f0e0,0xf0f0a000f0f0a000,0xf0f0a020f0f0a020,0xf0f0c000f0f0c000,0xf0f0c040f0f0c040,0xf0f0f000f0f0f000],[0xf0f0f030f0f0f030,0xf0f0f050f0f0f050,0xf0f0f0faf0f0f0fa,0xf0f0f0fcf0f0f0fc,0xf0f2f0f2f0f2f0f2,0xf0f4f0f4f0f4f0f4,0xf0faf0faf0faf0fa,0xf0fcf0fcf0fcf0fc,0xf100f100f100f100,0xf2a2f2a2f2a2f2a2,0xf2f0f2f0f2f0f2f0,0xf2f2f2f2f2f2f2f2,0xf300f300f300f300,0xf322f322f322f322,0xf330f330f330f330,0xf3c0f3c0f3c0f3c0],[0xf3f0f3f0f3f0f3f0,0xf4c4f4c4f4c4f4c4,0xf4f0f4f0f4f0f4f0,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500,0xf544f544f544f544,0xf550f550f550f550,0xf5a0f5a0f5a0f5a0,0xf5f0f5f0f5f0f5f0,0xf6f6f6f6f6f6f6f6,0xf700f700f700f700,0xf8f0f8f0f8f0f8f0,0xf8f8f8f8f8f8f8f8,0xfa00fa00fa00fa00,0xfa0afa0afa0afa0a,0xfa50fa50fa50fa50],[0xfaa0faa0faa0faa0,0xfaaafaaafaaafaaa,0xfabafabafabafaba,0xfaf0f0f0faf0f0f0,0xfaf0faf0faf0faf0,0xfaf2faf2faf2faf2,0xfafafafafafafafa,0xfb00fb00fb00fb00,0xfc00fc00fc00fc00,0xfc0cfc0cfc0cfc0c,0xfc30fc30fc30fc30,0xfcc0fcc0fcc0fcc0,0xfcccfcccfcccfccc,0xfcdcfcdcfcdcfcdc,0xfcf0f0f0fcf0f0f0,0xfcf0fcf0fcf0fcf0],[0xfcf4fcf4fcf4fcf4,0xfcfcfcfcfcfcfcfc,0xfd00fd00fd00fd00,0xfeaafeaafeaafeaa,0xfeccfeccfeccfecc,0xfef0fef0fef0fef0,0xfefefefefefefefe,0xff000000ff000000,0xff0000aaff0000aa,0xff0000ccff0000cc,0xff003300ff003300,0xff0033ccff0033cc,0xff005500ff005500,0xff0055aaff0055aa,0xff00ffaaff00ffaa,0xff00ffccff00ffcc],[0xff02ff02ff02ff02,0xff04ff04ff04ff04,0xff08ff08ff08ff08,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xff0eff0eff0eff0e,0xff10ff10ff10ff10,0xff20ff20ff20ff20,0xff22ff22ff22ff22,0xff22ffaaff22ffaa,0xff2aff2aff2aff2a,0xff30ff30ff30ff30,0xff32ff32ff32ff32,0xff330000ff330000,0xff3300ccff3300cc,0xff333300ff333300],[0xff3cff3cff3cff3c,0xff3f0000ff3f0000,0xff3f2020ff3f2020,0xff3f3f00ff3f3f00,0xff40ff40ff40ff40,0xff44ff44ff44ff44,0xff44ffccff44ffcc,0xff4cff4cff4cff4c,0xff50ff50ff50ff50,0xff54ff54ff54ff54,0xff550000ff550000,0xff5500aaff5500aa,0xff555500ff555500,0xff5aff5aff5aff5a,0xff5f0000ff5f0000,0xff5f4040ff5f4040],[0xff5f5f00ff5f5f00,0xff66ff66ff66ff66,0xff70ff70ff70ff70,0xff88ff88ff88ff88,0xffa0a000ffa0a000,0xffa0ff00ffa0ff00,0xffa0ffa0ffa0ffa0,0xffaa00aaffaa00aa,0xffaaaa00ffaaaa00,0xffaaaaaaffaaaaaa,0xffaaff00ffaaff00,0xffaaffaaffaaffaa,0xffc0c000ffc0c000,0xffc0ff00ffc0ff00,0xffc0ffc0ffc0ffc0,0xffcc00ccffcc00cc],[0xffcccc00ffcccc00,0xffccccccffcccccc,0xffccff00ffccff00,0xffccffccffccffcc,0xffeeffeeffeeffee,0xfff0f0f0fff0f0f0,0xfff0f3f0fff0f3f0,0xfff0f5f0fff0f5f0,0xfff0fff0fff0fff0,0xfffafffafffafffa,0xfffcfffcfffcfffc,0xffff00aaffff00aa,0xffff00ccffff00cc,0xffffa0a0ffffa0a0,0xffffaa00ffffaa00,0xffffaa22ffffaa22],[0xffffc0c0ffffc0c0,0xffffcc00ffffcc00,0xffffcc44ffffcc44,0xffffff00ffffff00]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x1818181818181818
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [8,0x10]
def n0_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 0x3f 2 6 0x40 0x41 0xfff n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n0_d2_0 := decStates n0_I wBank 10 15 [0x6bf8b6ec5b387a14,0x441ac98d4e45b862,0x3245b244e0d56069,0x20e448711839911c,0x488c444d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
def n0_x2 := toC16 n0_d2
set_option maxHeartbeats 0 in
theorem n0_len2 : 15 = n0_d2.length := by decide +kernel
def n0_d3_0 := decStates n0_I wBank 10 12 [0x5c78fe3d9c1e7a0f,0xf16c7bac3d081e5,0x6310f7847a9c3cc9,0x1223]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3_0 : LevelN true n0_T 3 n0_d3_0 := levelStep_fast (nl := 15) (nx := n0_x2) (decHints n0_P 18 [0xb0ba998765432100,0x3b3b2b1]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_d3 : List (List Nat) := n0_d3_0
theorem n0_l3 : LevelN true n0_T 3 n0_d3 := n0_l3_0
def n0_x3 := toC16 n0_d3
set_option maxHeartbeats 0 in
theorem n0_len3 : 12 = n0_d3.length := by decide +kernel
def n0_d4_0 := decStates n0_I wBank 10 1 [0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l4_0 : LevelN true n0_T 4 n0_d4_0 := levelStep_fast (nl := 12) (nx := n0_x3) (decHints n0_P 12 [0xba9876543210]) n0_cfg n0_l3 n0_len3 rfl (by decide +kernel)
def n0_d4 : List (List Nat) := n0_d4_0
theorem n0_l4 : LevelN true n0_T 4 n0_d4 := n0_l4_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 5 := lowSearch n0_B n0_l4 (by decide +kernel)

def n1_T : Nat := 0x380038003800380
def n1_R : List Nat := [0,1,2,3]
def n1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [0x80,0x100,0x200]
def n1_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 0x1fff 3 13 0x2000 0x4002001 0x7fffffffff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n1_d5_0 := decStates n1_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l5_0 : LevelN true n1_T 5 n1_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0xcfe0]) n1_cfg (LevelN_nil true n1_T 4) rfl rfl (by decide +kernel)
def n1_d5 : List (List Nat) := n1_d5_0
theorem n1_l5 : LevelN true n1_T 5 n1_d5 := n1_l5_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 6 := lowSearch n1_B n1_l5 (by decide +kernel)

def n2_T : Nat := 0x180018001800180
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[7,8],[0,1,2,3,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [0x80,0x100]
def n2_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 0x3fff 2 14 0x4000 0x4001 0xfffffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0,2,27,32,14,17,3,5,10,93,4,6,13,18,21,22],[99,1,11,12,20,23,26,31,42,47,72,78,86,89,92,98],[116,7,15,16,35,36,51,54,55,63,70,75,81,83,135,259],[8,68,73,117,131,195,243,254,24,29,37,38,39,43,45,62],[64,65,67,69,74,77,79,82,97,112,113,125,134,138,142,143],[145,147,148,160,170,184,192,197,198,205,206,209,211,214,262,314],[326,327,367,384,9,19,25,30,34,40,50,53,60,61,66,85],[87,88,101,104,105,107,114,123,124,126,132,133,144,146,149,150],[156,164,165,166,193,204,215,216,217,233,235,237,239,246,272,306],[333,365,383,418,422,423,426,427,431,432,460,466,473,474,28,41],[44,46,48,49,52,59,71,76,80,84,90,91,94,106,108,109],[110,111,115,118,120,121,127,128,129,136,137,139,140,141,151,157],[158,159,163,167,168,169,171,185,187,189,190,194,202,203,224,227],[229,236,241,245,250,251,256,268,278,288,292,296,297,299,319,329],[341,366,368,369,370,416,419,540,33,56,57,58,95,96,100,102],[103,119,130,152,153,154,155,161,162,172,179,186,188,191,196,210],[218,219,222,228,230,234,238,242,244,247,252]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n2_g2 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 0) (nx := []) hs n2_cfg (LevelN_nil true n2_T 1) rfl rfl
def n2_d2_0 := decStates n2_I wBank 10 48 [0x1c8499c24798ef28,0x48d2b3850cb8e1fe,0x5091c93d0a076070,0x2ce1233880942047,0x794f4286e0f42484,0x350437644dd9fa50,0x6d6428815bb224ec,0x790afe981437234d,0x17f5048581196f17,0x33048c20cb30bf94,0x7870c85f877c85f8,0x7a2afc26048a10ab,0x6699872261d64246,0x67e9230e9c913102,0x485c33e8a1891661,0x608cb868f143f6e1,0x69c44e489764e4a1,0x2b3448cd272509f0,0x2055d892057508a0,0xe28b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 := n2_g2 (decHints n2_P 0 []) (by decide +kernel)
def n2_d2_1 := decStates n2_I wBank 10 48 [0x246a141215051e24,0xeeb112862aa09f4,0x7889d01a75963288,0x2841131884140ac0,0x35d622758f12844,0x48f221050b9a1045,0x1976285d072085d8,0x2bbaac42ab27e50d,0x489d1558a1564c48,0x4290be6ee10be6e8,0x4df34fc8932137cd,0x234c44e22c848bc0,0x72871859c43f491c,0x24050fa30a42c2a1,0x24750fd284b87185,0x4045043a84504334,0x143c89664c485314,0x648d3334509989a6,0x1ac84bf1b084d82f,0x28b2141b25f9217e,0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_1 : LevelN true n2_T 2 n2_d2_1 := n2_g2 (decHints n2_P 0 []) (by decide +kernel)
def n2_d2_2 := decStates n2_I wBank 10 48 [0x2133ca121364cf22,0xe486c19e4467940,0x25c84871ac88a02,0xd62f911402f9214,0x2435495221ac6621,0x46443b846486a8c8,0x533088d52f090570,0x13611920ce11911a,0x197851d287e9e121,0x1c96908a21590bb6,0x54d4e2153946285,0x451003c242f09e05,0x4c0a1fb4c091e353,0x3887942ee8791350,0x27d1dc217d1d1227,0x8f122f226fa27e4,0x6f0fa246f1a8216f,0x7d142cc9f9437c2a,0x6ddf217ed982477c,0xbbacc42bba4044f,0x871b089a8660a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_2 : LevelN true n2_T 2 n2_d2_2 := n2_g2 (decHints n2_P 0 []) (by decide +kernel)
def n2_d2_3 := decStates n2_I wBank 10 28 [0x2277d1e282848724,0x2e445092e426c92e,0x417c88d819890d82,0x19c4e908d833108d,0x211e030242745d24,0x2c424e9084829060,0x30c090600c0849d2,0x1422f923a2b3141a,0x2136466247712028,0x7444428d2445e8d2,0x117888530e884580,0x1161d108d232908d,0x30c3a22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_3 : LevelN true n2_T 2 n2_d2_3 := n2_g2 (decHints n2_P 0 []) (by decide +kernel)
def n2_d2 : List (List Nat) := ((n2_d2_0 ++ n2_d2_1) ++ (n2_d2_2 ++ n2_d2_3))
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := (LevelN_append (LevelN_append n2_l2_0 n2_l2_1) (LevelN_append n2_l2_2 n2_l2_3))
def n2_x2 := toC16 n2_d2
set_option maxHeartbeats 0 in
theorem n2_len2 : 172 = n2_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n2_g3 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 172) (nx := n2_x2) hs n2_cfg n2_l2 n2_len2 rfl
def n2_d3_0 := decStates n2_I wBank 10 48 [0x6ecf42a670f42c0f,0x3f8db7636c39e84c,0x433d0a587177e05d,0x7236e18da827a12b,0x70ef2c5045e05174,0x4f09de52eb1de54c,0x2177c85d561d43c7,0x7090b9fa3a7d0f39,0x4871e670ea2c4005,0x58758db96365f8e,0x46d641d4787a1367,0x133380e160d436d2,0x691d2741c253541c,0x52587a1d258748f1,0x41a0b1e63d0b19c3,0x1e83b163287a161e,0x758f4188e0ec1e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := n2_g3 (decHints n2_P 20 [0xb0e7aa66b16b0e0,0x77b681092f5d6c]) (by decide +kernel)
def n2_d3_1 := decStates n2_I wBank 10 48 [0x38710f4265d8f42c,0x53347a163c27a0b6,0x1153d09d34750f42,0xeab67a1aa68c50f,0x3c3d095303d0b0ed,0x6bbe7a14b307a163,0x670959c5fca5441,0x40ace133389c953f,0x2a67108244e0c61e,0x603cce1fa58f3210,0x4538c9388219c264,0x2c8590db38181a33,0x1e6999c2a660799c,0x464d11b38119a32c,0x47994e2923874760,0x6ce12aec3ace1f45,0xa59a1d6711e2c7e,0x3b0604aca8eb50ce,0x1d4fc79b8177d45c,0x33a2efb0bb0a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_1 : LevelN true n2_T 3 n2_d3_1 := n2_g3 (decHints n2_P 5 [0x87070]) (by decide +kernel)
def n2_d3_2 := decStates n2_I wBank 10 48 [0x74d81e1d46de51b,0x3ee2e368db543650,0x61c8df86ec8d8d17,0x7664953768415376,0x26ed0f2a6ecb72a6,0x2edd846550db765,0x48df85fc8de2177c,0x3114bc2bf94b0ebf,0x157f295fcb7295fc,0x6bf93a52bfab652c,0x5f856c95801b6e86,0x12bf05b92bf04e92,0x20257e062257e1e1,0xe4cd48db6836fc1,0x72dc998708c9a1b6,0x30e841330e439330,0x2570c7f2961cc926,0x7e4c9c8fe54a08fe,0x72c785081fce2051,0x7e8f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_2 : LevelN true n2_T 3 n2_d3_2 := n2_g3 (decHints n2_P 35 [0x2f2b58c7c41b8b7b,0xbbb2fddab4b3b9ba,0xfdaf3cbc2fed36f2,0xcdaf43b2bb9b9cd2,0xd2f8b37]) (by decide +kernel)
def n2_d3_3 := decStates n2_I wBank 10 48 [0x2a5907f2c8207f26,0x613a3f84668d30fe,0x72c6f07f254c07f2,0x4082eef8fe52cc0f,0x5048e0570c8d4717,0x64894b86a714b86,0x188dc32970d56297,0x6eb8bbe22ee18605,0x4a9414e48e054e48,0x1c952722d953ac9c,0x64d52a4e5152a4fd,0x2a2a4c9d0db84369,0x2057589a053549a0,0xdc0a6c1340a2d93,0x2588d412569c6db5,0x24aa097e4aa0860,0x62dce141244954e5,0x16e4cbb16e58eb29,0x542dca99a2dcb1c4,0x516e586a96e181a3,0x1fb2dc94f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_3 : LevelN true n2_T 3 n2_d3_3 := n2_g3 (decHints n2_P 42 [0x6f2bcb5c2f8c9c1b,0xcb2fabdd4beda2f3,0xb46fe2f10f00ffda,0xfeb66f30f56f20fd,0x66fe2fbcf2f86f76,0x30fdb56f20feb46f,0xbcfdf2fac]) (by decide +kernel)
def n2_d3_4 := decStates n2_I wBank 10 48 [0x2c6a0b729478b72c,0x104ceb21054bb210,0x1c5dc4177cc5dc44,0x414bac62152782f0,0x608174c508236150,0x23ac90e8be3c988b,0x7a16758a8cf1b31,0x34c364f8eac63a90,0x233541e267581e2a,0x54728f1ca363483c,0x70a9d6394a908394,0x2b1539a84152104,0x751082a669082c42,0x64e38f22a840d264,0x20a8e61b67908354,0x284152ee8411a7e8,0xa5341b771082974,0x7e963e6eb11bacab,0x821d626758]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_4 : LevelN true n2_T 3 n2_d3_4 := n2_g3 (decHints n2_P 21 [0x496f86f10f76f00f,0xf0edc03fcc03f96f,0xc13f4a6f0bffafea,0xdc23fc]) (by decide +kernel)
def n2_d3_5 := decStates n2_I wBank 10 48 [0x1b7583a32759642c,0x1e3ce88f3acd3154,0x608c9a2875823327,0x446eb21e54568d8a,0xa973177f05df475,0x6a0dbacb314bac90,0x641d1583a237386d,0x3ab40e9b23c2a8eb,0x15f35d8946b1b288,0x4962ec7d16388bb1,0x232c86d762c5d8c,0x622ac4af9aac4abb,0x2556244a5e1558a5,0x494b3cab14aac649,0x62355c75751d5586,0x19246f98d246f9b3,0x732448df37848df3,0x4e3ab70ebe63591b,0x710232686dc4265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_5 : LevelN true n2_T 3 n2_d3_5 := n2_g3 (decHints n2_P 22 [0xec40f123fdc13fdc,0x6d70f9b33f60f50f,0xf7dfbb6ffc80f10f,0xc6f0d90]) (by decide +kernel)
def n2_d3_6 := decStates n2_I wBank 10 48 [0x297105f26710c926,0x3658988b646c28b6,0x416cb20816c98fd1,0xb6119934c2d952c,0x7716c8d3f16ca869,0x2bb82d94ba22d952,0x6296153125821852,0x30a52c28c452c2a9,0x83f495850e8a628,0x62607e962627e92c,0x31d3f4d52c454fd2,0x24d0422a4c7f0eb0,0x5bc76083649a0835,0x1d11c509891aca3a,0x3931234c4cf234c4,0x4cd19258988c446a,0x354c90e8c9d4324a,0x54fa192468799254,0xcb166324a520324,0x211933a811953341,0x668cf297519a2935,0x0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_6 : LevelN true n2_T 3 n2_d3_6 := n2_g3 (decHints n2_P 46 [0x170ffbb6f9b0ca0f,0xf50f0dec0c40fa0f,0xf6d90f33f7d60fc6,0xb1dd6fb0ffc10f80,0x3f1c43fe6f2dc0fa,0x3f2de6fc0f2c63f5,0x1c1d2cd6f63fb0f4,0x53fab]) (by decide +kernel)
def n2_d3_7 := decStates n2_I wBank 10 48 [0x2986d9a2c6691e2c,0x7e4a6797e52ea17e,0x727496232fc94d52,0x4505f92c365f9297,0x2a751202a2fc6925,0x1e466a99e470dba8,0x333c8ccf1a48e283,0x19e4e91c466791c3,0x1ac8d1528094dd17,0x54b222a586e8f22a,0x54d82637c5da6454,0x4931c22e8a8d8468,0x2325454a125454d,0x321aa58358464650,0xe1b21c99a6354a9,0x59404a528bc364b9,0x4a00c0955b1ac8d5,0x14b4cb2148d61811,0x2029661642c5906b,0x71404a500d652d31,0xa00e8959]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_7 : LevelN true n2_T 3 n2_d3_7 := n2_g3 (decHints n2_P 42 [0x17fbc923c07ff6f6,0xc4cfbd0f2bfcc1bf,0xf6f1bf69fb4c25b2,0xbf17f3c2c5b07fcc,0xf90f73f3bfd0fbc2,0xed73f90f4bf3bf4b,0x5bf]) (by decide +kernel)
def n2_d3_8 := decStates n2_I wBank 10 48 [0x1786c662586c5f26,0x561d11b3c35918e2,0x3584d526745a62a1,0x2d21aa4c4a8dbc03,0xdd08c98641d7747,0x1331611931ba6a93,0x2323360232672023,0x8464a6c8464c360,0x555074671b5f46ca,0x24b919aa43931363,0x35466253545f2635,0x7091852c10bbf42e,0x15e1538a54e4c0b1,0x53782efa0bb78a71,0x3175dd4e235393f2,0x2468f3203cbb8bbf,0x71e47478971b1987,0xb30ec3cf0949a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_8 : LevelN true n2_T 3 n2_d3_8 := n2_g3 (decHints n2_P 28 [0x3f83f93fed83f5bf,0xa3fa3f0c27f27f39,0xe0f367f57f47f37f,0x9bb3ff0fe0ff0f0c,0x5c77f77fb3f]) (by decide +kernel)
def n2_d3_9 := decStates n2_I wBank 10 48 [0xac95e10aca5a81b,0x3a570d8d2159193a,0x38ae29538d4292b8,0x2ec29c52f095c52a,0xa598538b14e144a,0x3aada9c3498bbea7,0x38a99e5389d316fc,0x6bd0dbb8a714ba2a,0x5e143ca92d178245,0x12bc27d163e8f091,0x3a317851e2c7ede1,0x60ebc2d414c46f08,0x628784303176875d,0x14bc290150a21812,0x237646ddf1b78566,0x3c280f3c63c28874,0x6c1b28474da1e488,0x637898133e898130,0x2c88d302c4c0912,0x9806]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_9 : LevelN true n2_T 3 n2_d3_9 := n2_g3 (decHints n2_P 19 [0xf97f6bf87f9b0e8d,0x7f8d5cc3fa70dfa7,0xfc0fd3f1c3f8d8d8,0x1]) (by decide +kernel)
def n2_d3_10 := decStates n2_I wBank 10 48 [0x2a6f10f267d10f26,0x5254cf21e5487922,0x788d101e4bc790f1,0x4891be83491be8c,0x479281e7d06c237d,0x5e0604b11b784a90,0x29bc19895bc24495,0x1162ee3111a7e311,0x622c7ec62253e86,0x3106062d40c4528f,0x706229744622a1a4,0x4bba7e4cfda7e4ce,0x993f0e8aa284fca,0x7d162ee7d133f67d,0x793d1e3e89d2c56c,0x593a4afdab64a7d8,0x71e4a479fb28495f,0x2ee1d11c50bb91a3,0x29660912c5dc9723,0x513a4887462ef922,0x480912]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_10 : LevelN true n2_T 3 n2_d3_10 := n2_g3 (decHints n2_P 42 [0xbfd7fc7fb7f5e3f4,0xf43d11f04ff3f9d7,0x3dd3f11f19de3f7b,0xc7f504f01ff3fc0f,0xf7fece7fdbd7fb7f,0x1fec28f18f08f21f,0x18fdb08ff7f2]) (by decide +kernel)
def n2_d3_11 := decStates n2_I wBank 10 48 [0x2a660302c5989129,0x3058cc12e54efb30,0x721ca9df21caa236,0x446439313a439312,0x2921c69268a08726,0x4c524e8604aef860,0x525c8e2377ca5df5,0x12e3491c504b9193,0x1756cd82688c9723,0x368f162b6361194e,0x6499a856ca4a71d5,0xad9424a548bab66,0xa9a8478a91e274b,0x36153506c1523c36,0x78d8263603026360,0x236060466c0744cc,0x962317c99a8274a,0x4f0d846390bc4633,0x6ddc6a0a46c0e88d,0x72364e9299c36ea8,0x1d21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_11 : LevelN true n2_T 3 n2_d3_11 := n2_g3 (decHints n2_P 37 [0x9c41f331f628fe7f,0x9d61f24f5c51f14f,0x51f641f9d71f371f,0x61f14f24f9c5c31f,0x38f34f44feb34feb,0x8bf28bf38f44f]) (by decide +kernel)
def n2_d3_12 := decStates n2_I wBank 10 48 [0xc095a1274945d1e,0xa181294e4e9294e,0x5364302670030255,0x4300da6e36508604,0x49d17c98d31e4347,0x163b8e89613a3312,0x512a7443a2a74466,0x30be58ee0be59143,0x62817c986917c986,0x12c50ee14bb81d14,0x3a238a066251a466,0x71424acf1b24c348,0x629679202a1cc5d9,0x2cc90160e636cf2c,0x2c480692a480a12c,0x744c6c94258b31b2,0x10e895661a4a4d90,0x349197a3acd8e94,0x692321479991e46,0x3987446af]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_12 : LevelN true n2_T 3 n2_d3_12 := n2_g3 (decHints n2_P 37 [0x4fbbfabf9bf3d9bf,0x58f68f3d58f248f5,0xdbfcbf0ccc81f68f,0xbf3d78f0c78f3d5c,0xfb64f5c81fdbfccc,0x8f84f74f9d74f64f,0x8]) (by decide +kernel)
def n2_d3_13 := decStates n2_I wBank 10 7 [0x234d43a231cc6923,0x3c458e9f83abd874,0xc31e3e4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_13 : LevelN true n2_T 3 n2_d3_13 := n2_g3 (decHints n2_P 8 [0xb8f9d91ffba8f98f,0xb8f91f]) (by decide +kernel)
def n2_d3 : List (List Nat) := ((((n2_d3_0 ++ n2_d3_1) ++ (n2_d3_2 ++ n2_d3_3)) ++ ((n2_d3_4 ++ n2_d3_5) ++ n2_d3_6)) ++ (((n2_d3_7 ++ n2_d3_8) ++ (n2_d3_9 ++ n2_d3_10)) ++ ((n2_d3_11 ++ n2_d3_12) ++ n2_d3_13)))
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n2_l3_0 n2_l3_1) (LevelN_append n2_l3_2 n2_l3_3)) (LevelN_append (LevelN_append n2_l3_4 n2_l3_5) n2_l3_6)) (LevelN_append (LevelN_append (LevelN_append n2_l3_7 n2_l3_8) (LevelN_append n2_l3_9 n2_l3_10)) (LevelN_append (LevelN_append n2_l3_11 n2_l3_12) n2_l3_13)))
def n2_x3 := toC16 n2_d3
set_option maxHeartbeats 0 in
theorem n2_len3 : 631 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n2_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 631) (nx := n2_x3) hs n2_cfg n2_l3 n2_len3 rfl
def n2_d4_0 := decStates n2_I wBank 10 48 [0x2dcb47f1f3d07f2e,0x660f9de3e5b8f9e8,0x1f3c87cea1f1647d,0x7a169dc3e0e0fc26,0x70f42c670f42e670,0x47a0b65ceb1e85cc,0xb4f4354b9153d0b,0x7a169e83116bc27a,0x707f2d3d09d2d56c,0x4ce2105cce16e5cc,0x4ba1b670b99c324b,0x4896b38a716b3811,0x70302d88d9c2d670,0x78d03ef30fb1e3ec,0x607e241f6507c741,0x7b383e7a0f8ec3e1,0x36ec7dbb1fcac791,0x278fb763]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_0 : LevelN true n2_T 4 n2_d4_0 := n2_g4 (decHints n2_P 171 [0x5d6b06c0b7a616b0,0x58c7c41b8b7b892f,0xfddab4b3b9ba2f2b,0x3cbc2fed36f2bbb2,0xf00ffdac9cd2fdaf,0xcc2fb2f446fe2f10,0x6f7c30f56f20fdb9,0xf2f86f76f3bdbeb6,0xc30fcc03f96fbccb,0xf4bdbf2feaf8cdca,0x13fdca6f3eb0bffa,0xf06b03ffd30f23f,0x33f460f50f06bec4,0xdfbb6ffc80f6d70f,0xca0f9cc6f0d90f7,0x2dc0f1dd6ffb4b0f,0x53f1c43f0c70fe6f,0xc1d6ddb2c7d63f9c,0xf93c20f07ff6f2df,0xf2bf1c0d56f1bf17,0xf30f73f3bf5b4cd0,0xbf4bf73b6b6b2cb0,0x5a3f27f93f83f715,0x67f57fa3f47f37f1,0xf0fe0fa2d]) (by decide +kernel)
def n2_d4_1 := decStates n2_I wBank 10 48 [0x5fc6d7f1f5fc7f2b,0x7c0fbf03f938fa3e,0x71fc9c0e1f7e05d,0x6e3f96b0e2ec38fb,0x64207f2e2dc7f2e2,0x65d0d8fe5c648fe5,0x188b5e11fcb47f08,0x3a3f96ab63f968fe,0xc7dc32dcacb11f2,0x496e562a0fb8636e,0x72d47d391b4e47d3,0x7028bc0a3f0296e4,0x5411f504b7270547,0xb65ceb16e5ca08b,0x552dcb9152dcb8b7,0x696e4896a9c5b969,0x32e2dc302d88cb72,0xc98f8b63e840b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_1 : LevelN true n2_T 4 n2_d4_1 := n2_g4 (decHints n2_P 205 [0xf8d5c977fb3fa40f,0xa7f97f8d6bf87f40,0x3fec6cc3fa70df1c,0xec5b01fd3f6cb3f8,0xbd7fd3fc7fb7fe3f,0x7f93f0b60b9d7bfc,0xf3f11f604ff3fbb7,0x3f87f00ff7fe7f3d,0x11f37f10f08f21fe,0x31fe7f27f528f18f,0xf14f41ff7fa3f66f,0xfbb24f51fccf3f57,0x1fb7f95c61f04f67,0xfc7f8d34f71fd6f3,0x5b38f44fd3f97f63,0x8bf7b4b61f01fa7f,0x54fbbfabf7b5d9bf,0x48f58f21f5d2b48f,0xfdbfcbf8fc81f68f,0x4f74f3c64f78f850,0x98f18f50f84f88f8,0x60f1bb8f91f0da8f,0xda0dfebf1b78fabf,0xdfea0df28f60f4c,0x1b0df30b0dfebffa,0xfbbf92f8b8b2b0df,0x8f92f4b0dffbf264,0xdf6b0df5b0dffbf0,0xa1fea0df3c74f7b0,0xa0df84f0cfc8f33f,0x1cfd8febf98fa0ff,0xf2be8fda0dfa8f4c,0xf8feafa1f6b0df54,0xbf68f7b0df48f2cf,0xdf81f294fb1f23ff,0xd3cfad09f0e8f4b0,0xd1fc1f2b2]) (by decide +kernel)
def n2_d4_2 := decStates n2_I wBank 10 48 [0x3247d08324acc41f,0xf83c3f0b0fa063e,0x56420b9d6420ace7,0x722a84173ac84153,0x12b785082b420d52,0xd256cf210568412,0x56324b9d616cad08,0x5bac1197436eb173,0x1f758622b7594e2,0x457143ac564e0fab,0x47e291f7347dd60e,0xb65a840f8ac3e22,0x16cb5761d5d87d76,0x6b0faac3aab0faac,0x731f7cc5b271687d,0x82d938163ef98bb,0x245b2b7105dc41f7,0x648b65c6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_2 : LevelN true n2_T 4 n2_d4_2 := n2_g4 (decHints n2_P 182 [0xdf8c0df7c0df7b5,0x4f4b929f19fad09c,0xd0dffc0dff1fe1fa,0xf4d0df12f4cf02f0,0xd4fc4fb4f22f5d0d,0xdf9c0df7c6cf5cf,0xf6db4f4cfdd0dfcd,0xdf12f39ffd0df7c,0x39f8cf49f2e0df1e,0x6d31f9cf8c59fc4f,0xf70f8e0df7e0df7b,0x9ff4facf59fe4f22,0x5f069fad49fd4f3,0x9f0f0df15f0adbcf,0xf89fdcfb4fbdccf7,0xf0df1decfa1f7c25,0xf99fa3ceb9f0dfa8,0xdf0dffcf89f7cfa9,0xb9f79fff0dfb4fcd,0x1df101dfbdfd0df,0xf501df401df4dcd2,0x9fadb9f25f39f32,0xf76f801df701df2b,0xf09fc8f901df3bc8,0x9f2dc9fb01dfa01d,0x1df8e01dfd01df6,0xf58f111df69f35ff,0xdfad311df211df35,0x1dfd1fcd511df411,0xd9fd1f05fd01df70,0x811df05f32f711df,0x1dfd9fa11df911df,0xfd11dfc11df12fb1,0xfe01df801df3cfc1,0xff11dfe11dff1fc1,0xe11dfe9f3cf0cf86,0x1df111df5cf121df,0xf6cf321df221df81,0x521dff9fe9fa01d]) (by decide +kernel)
def n2_d4_3 := decStates n2_I wBank 10 48 [0x2b16c232e86c5b2e,0x3656488b656f08b6,0x5324b46916cad9e1,0x26496b0a3ac28fb0,0x4c71f3f474fd1f3f,0x4102f040fc106493,0x4c47d313249c181f,0x649722a64972622e,0x24622b538c92b354,0x4648745714192566,0x1152d08c7d1508cb,0x17e5acd0eb343ecd,0x454acbf1d2fc7d15,0x6795ba836ea0fba8,0x552733c6ccf1f454,0x74368a939aa3e8a9,0x52788d152786d152,0xd24f1422a4e8a93,0x115]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_3 : LevelN true n2_T 4 n2_d4_3 := n2_g4 (decHints n2_P 204 [0x1df8cfe11dfb01df,0x1dfc9ff1f721df62,0x911df8f01df0aff1,0xafa11df35fecff2f,0xff0df211dfa21df1,0xdf32fc21df2afd9f,0x19f4b0af711df311,0xff21dfe21dfd21df,0x6bf221df19f7031d,0xcf945f131df031df,0x80ffc431df331dfb,0x9fbcf41f531df41f,0x1dfbd731df631dff,0x1df15fe1f931df83,0x1df42fe1f331dfd2,0x1df15f14fb6f4db3,0xfd31dfc31df42f52,0x1dfa4fa4f22fe31d,0x3af02f29f431dfe2,0x3af321df29f041df,0xf341df241df141df,0xf441df42f631dfdc,0xb31df731df4d541d,0xfb241dff21df752f,0x31df841df62f9cf,0xf4f3af131df341df,0xdf45f02fa41df4af,0x41dfb41df052f041,0x1df2b41df55f55fc,0xdfcbd8fbcf41dfe4,0x441df1e0dfd8f051,0x51df1cb41df151df,0x5af1b451df351df2,0x1df5b0df5af651df,0x51df851df451df75,0x251dfe41dfc41df9,0x12f541df2e0df02f,0x541dfa51df1cf96f,0x41dfcdc41dfb51df,0xdfe1fc51df351dff,0x1dfd51dfe51dfd51,0x61dfc51dff51df14,0xf451df55f0161df0,0x51df751df55fc51d,0x461df361df261dff,0xf561dfb51df151df,0x61df5af761df661d,0xa61df961df861df0,0xf03f161df651df1b,0xdfb61dfd51df851d,0xdf951dfe1f65fc61,0x49fe51]) (by decide +kernel)
def n2_d4_4 := decStates n2_I wBank 10 48 [0x2786cd52e86c2327,0x483f0d8604f0dab6,0x7d641d86d642d5,0x7139403b0d9405a5,0x5a61f86c3a2786d9,0xd63ed30dc36d315,0x4547c6b1b86c6b2b,0xfb6c3eb08fae03e,0x2e354232786c7da4,0x464e6a8464c6a846,0x8c9c9d08c9e230,0x3ec58f8d21193c5,0x4d52742c7dc81f3e,0x4f1aa4e6a8604ead,0xc1f6447cd50e89d,0x2256310fa9c31169,0x787d491f2447d4e2,0x563f0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_4 : LevelN true n2_T 4 n2_d4_4 := n2_g4 (decHints n2_P 183 [0xaf7af072f6af55f0,0x71df371df9af55f8,0xf7d0b671df571df4,0x1f90f0d871df771d,0xa71df971df5b7af5,0x1df0f0df51fb71df,0x71df0b7af661df62,0x71dfc71df3771df5,0x61df571dfd7f6afd,0xf82f75fe71df6af3,0xdf281dfe71df181d,0x81df75f79fc1f381,0xdf8af721dfccfbd4,0x4fc6f32fc71df971,0x761df721df581df2,0x481df381dfc1f8af,0x72fd71dfa71df22f,0xf461df381dfb11df,0xd21c871df671df72,0x781df681dfbb02fc,0xf981dff1f8b881df,0xf5b3a4fb81dfa81d,0xf561df261df32f22,0x681dfacd81dfc81d,0xb0fe81df981dfc4f,0x91df0c8b25ff81df,0xb0ffd471df191df0,0xdf291df89fa4f61f,0xaf25fd4f281df391,0x1df491dfe81df4c0,0x691dff81df4d6c59,0xc891df6cd1f791df,0xf2cac861df991dfd,0x1df59fa91dfd1fe8,0x52fb9fc4fb61dfb9,0x1dfd91dfc91df72b,0x1a1dfaaf0f91dfe9,0xf04a1dfbaf85f5fc,0x5f95f3b3c5a1dfaa,0x5fb5f9a1df8a1dfa,0xea1dfda1dfca1dfc,0x2b1df1b1dfe5fd5f,0x3b1df]) (by decide +kernel)
def n2_d4_5 := decStates n2_I wBank 10 48 [0x538b5e1538acaf1f,0x36a716bc2a714bc2,0x36794e2b5389d2d5,0x66a0fa243ea70d25,0x4b5e1244b5e1188a,0x7095bc21816c46f0,0x7dd81f7843a2b8a1,0x445c288f88c3f150,0x8b9301e4c07d301,0x70fa1e3c878fa1e3,0x41889c611f7847d4,0x6060fbe82efa0fbe,0x5bc176f07dbc1889,0x1692231169223115,0x622b188302d88c62,0x79225c348c456cf0,0x2244b93f1e4fc7d3,0x1f43c7d0f9f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_5 : LevelN true n2_T 4 n2_d4_5 := n2_g4 (decHints n2_P 185 [0x91df8c5b1df4b1df,0x1df7b1df6b1df1de,0xb1df1b1dfea1df8b,0xdfd5fbb1dfab1df9,0x1dfeb1dfdb1dfcb1,0xc1dffb1df2b1dfab,0xdffb1df1c1dfe5f0,0x1df3b1dfab1df2c1,0xdf4c1df3c1df89db,0xc1df0aaf5c1df6b1,0xf8c1df0aaf7c1df6,0x5fbc1dfac1df9c1d,0xec1dfdc1df1b1dff,0xfec1df0d1dffc1df,0xd1df1b1df06f1d1d,0x5d1df4d1dfac1df3,0x6ff5f9b1df6d1df,0x26f16f8d1df7d1df,0x54d1dffc1dfab1df,0xfcd1dfbd1dff91df,0xf71f531df4b71ffa,0xdfed1dfdd1dff91d,0xf0e1df5c1dffcfd1,0x47f62f8f0dfa1e1d,0x1df2e1df5c1df62f,0x1dfaafaaf4e1df3e,0x1dfbaf06f6e1df5e,0xfbaf6c1df0e1dfbd,0xf0df26f8e1df7e1d,0x9e1df6c1df841df9,0xfbe1dfae1df7e1df,0xfcd1df85fd5fce1d,0xfb5f85f1a1df1e1d,0xf34f0bfee1dfde1d,0xdfde1dffe1df1a1d,0x1df2e1df4b1df0f1,0xb1df2f1df1f1df9e,0x3f1dffe1dfdd1df5,0xfde1dfed1df4f1df,0x5f6f1df5f1dfeb1d,0x7f1dfee1dffd1dfb,0xf7e1df3d1df3e1df,0xe1df26f9f1df8f1d,0x1df3b7f1df8e1df4,0xe0dfbf1dfaf1df4a,0xa1df1af88f7b1af7,0xdf1dfcf1df1f1df4,0xf1dfef1df7c1df3c,0x8f901dff8fc0f2df,0x2df3f1df7c1dff,0x102df]) (by decide +kernel)
def n2_d4_6 := decStates n2_I wBank 10 48 [0x7ec7dfb2449c8f1f,0x3b9224e088fbf62e,0x5b244b577175dc7d,0x5c50489593a4896a,0x56cb9981f2443a2,0x6439710e3ecc0f33,0x7d5b0c0b4871e56,0xdbbe3eefab65618,0x1b25c7d5b25caddf,0x4e4e8fab64e9392e,0x6c9e2356cb62356c,0x48f0fab63493c50a,0xd81f4787a23478b,0x604e6c0f4466c17,0x236789e23274b623,0x5056d40fc461d13c,0x30ac6c1f6a06e236,0x360dc463]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_6 : LevelN true n2_T 4 n2_d4_6 := n2_g4 (decHints n2_P 202 [0xa5ff5f302df202df,0xf8c1dfef1dfaf1df,0xf16f502df402dfa5,0xf4f1df8c1df2cfe6,0xdf702df602df402d,0xdfbf1df95fe5f802,0xdfc5f5a1df95fff1,0x1df8e0dfa02df902,0x2df2f1df5a1dfa2,0xdc1df002dfb02df9,0xfd02dfc02df402df,0x2df502df102df16,0x2c1df902dfcf1dfe,0x1dfc5f012dff02df,0xfa6fe02dfa02dfdf,0xf212dfbb112df344,0xb1df44fb71df312d,0x112df412dfc02dfb,0x12df0d891df9af6c,0x3d9af712df612df5,0xf912df712df812df,0xfb12df112df0a12d,0xf512df212dfcafca,0x2dfcb1dfc5fb12d,0xfd12df38f13fd5fd,0x6fb12dfe12dfd02d,0xf12df612df312df0,0x2df122df022dfa5f,0x91df371dfb02df02,0x12df0f12df222df9,0x12dfcaff12dfcaf7,0x422df222df322df8,0xf622df412df522df,0xdf822df722dfe12d,0x2df022df922df912,0xfa12dfa5fb22dfa2,0x1f43f1cdb1df122d,0x2dfd22dfc22df4cb,0xf9c1dfb1f051dfe2,0x8bc22df622df5f1d,0x22dfcb091df961df,0xb0df132df032dff,0xf132df322df961df,0xf132df0332df232d,0x2dfc22df0432dfca,0xf232df632dfcaf53,0x5f932df832df732d,0xa32dfac1df332df8,0x2df6f1dfbc1dff5f,0xf26f532dff22dfd2,0xf6f1dfb32df94f53,0x32df85f532df822d,0xdfe22dfe5fa32df9,0x2dfae1df432df032,0x22df191dfa61df93,0x432df5]) (by decide +kernel)
def n2_d4_7 := decStates n2_I wBank 10 48 [0x47d5b1f46c7d2a1f,0x604f118fb423edb,0x1d0c0949d0c0b49d,0x78d21813c5018139,0x447dc01f3d87d451,0x64e8744ecf13a4ea,0x5d11e7459e2e7447,0xbe3ccf0be5c2f8f,0x77075dc678b5dc1f,0x330eb3c33168cc3e,0x69270e87d9e0e8ac,0x5c50cf138d23ecf0,0x480b9201f8a19e2,0x6c971b23e900f45,0x1662d5987cd91e8a,0x1425a508facc3b14,0x8a03a272847628]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_7 : LevelN true n2_T 4 n2_d4_7 := n2_g4 (decHints n2_P 184 [0x2df0bd32dfc32df2,0x32dfc5f06fbb0de3,0x5f142dfb5f042dff,0x422df26fe5f4ccb9,0xd342df242df722df,0x142df2b1dfe32dff,0xc1df542df2c442df,0xdfec1df642df95ff,0x1df3b1df832df742,0xdf842df5b7f1dffc,0xfa42df442df1b942,0xfbaf542df16fb42d,0xb1dfd42dfc42dfba,0x4d1df2b1dfa22dff,0xdf22f2afe4fe02df,0xf1f052dff42dfe42,0xf581df8f1df0c1df,0xfd1f052df152df2a,0xdf252dfbda91df82,0x121df82f452df352,0xf552dfc42df632df,0x5f9f1df1c1df452d,0x652df252dfe42dfe,0xb32dfc21dfacfb5f,0xf652df752df9f1df,0xff5fd42df732dfba,0xdf852df352dff42d,0x1df181df0f1df732,0x2df0852df952dfb9,0x52dfa52df652df05,0x52df852df452df0a,0xb52df552dfa52dfa,0xfd52dfc52df952df,0xdf752dfe52df152d,0x4affcfcd062dff52,0x62df262df162df4d,0xdf0d1df4afa51df3,0xa4f362dfe52dff02,0x2df12f291dfc61df,0x31df662df562df46,0x642df922dfc61dfc,0x1df06f662dfb52df,0x62df162df012df1d,0xdfdf0df762df16f4,0x2df012dfd12dfa41,0xfb22df95f762dff5,0x62df262dfd5f742d,0xb22df602df862df5,0x2dfc52df391df65f,0x2df862df662df086,0xa5]) (by decide +kernel)
def n2_d4_8 := decStates n2_I wBank 10 14 [0x4607d2b1f8a0692b,0xfb3c3eaf0fae23e,0x690e8ac690e89e28,0x123e9a8f8d21d118,0x53c7d7b1f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_8 : LevelN true n2_T 4 n2_d4_8 := n2_g4 (decHints n2_P 44 [0xa52df762df362df0,0xc1f02fa62df962df,0xfd62dfc62dfb62df,0xff1fbde62df85fc5,0x16fd5f4d12fb5ff5,0xff62df062dfd52df,0xb1dfb62dfd4f072d,0xdfb9f172dfe62df3,0x2df372df4d1df272,0x2df172dfe1f32f47,0x2dfa5f26f672df57,0x27]) (by decide +kernel)
def n2_d4 : List (List Nat) := ((((n2_d4_0 ++ n2_d4_1) ++ n2_d4_2) ++ (n2_d4_3 ++ n2_d4_4)) ++ ((n2_d4_5 ++ n2_d4_6) ++ (n2_d4_7 ++ n2_d4_8)))
theorem n2_l4 : LevelN true n2_T 4 n2_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n2_l4_0 n2_l4_1) n2_l4_2) (LevelN_append n2_l4_3 n2_l4_4)) (LevelN_append (LevelN_append n2_l4_5 n2_l4_6) (LevelN_append n2_l4_7 n2_l4_8)))
def n2_x4 := toC16 n2_d4
set_option maxHeartbeats 0 in
theorem n2_len4 : 398 = n2_d4.length := by decide +kernel
def n2_d5_0 := decStates n2_I wBank 10 24 [0x47c7f1f6707cf41f,0xb63eeb0fa103e5b,0x47e1b1f4547cc91f,0x3c23ea70f9aa3e11,0x47d5b1f2447c621f,0x33c3e4e8f8603f11,0x691f0e87e281f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l5_0 : LevelN true n2_T 5 n2_d5_0 := levelStep_fast (nl := 398) (nx := n2_x4) (decHints n2_P 684 [0x92f5d6c0b7a616b0,0xb58c7c1041b8b7b8,0xb41b8b4b3b9ba2f2,0xb36f2bbb2fdd6dda,0x2fdaf3cbc2fedab6,0xe2f10f00ffdac9cd,0xf56f20fdbab46f0,0xcf2f86f76feb66f3,0xafeafdccc03f96fb,0x23f13fa6fab00bff,0xf33f60f50fec40f,0xfc80f46f1dbdd6d7,0xfc6f0d90f7dfbb6f,0xdc0f1dd6fb0f0ca0,0x43f13fa6fdd1e6f2,0x7ff6f2c63f53f1c,0x2bf20f1bfa17f93c,0x4bf73f3bf5b4cd0f,0x993f83f5bf23fb2f,0xf47f37fa3f27fd0f,0x83f5bf43f7c67f57,0x3ff0f4cf0fe0f93f,0x7dd2f87f8d5c77fb,0xfa7f97fe0f17f6bf,0x3f901fd3fc3fa70d,0xbfebd7fc7fb7f0be,0xd11f04fe0ff3f9d7,0x18f08f21ff7fe7f3,0x1f31fe0f91c8c28f,0x71f61f24f51f14f4,0xf44f80f04ff0f34f,0xbbfabf9bfac8bf38,0xf58f48f54fe3fd0f,0xbb78fdbfcbf81f68,0xf41f31ff0fd0f40f,0x8f98f88f84f74f64,0xa0dfebf5db8f91fa,0xdffa0dfbcea0dfd,0xbf2b0df5b1b0df0b,0xdf5b0df11f4b0dff,0xf5c8fa1f7b0df6b0,0x1fd8f0cf64f27f53,0x2cff8fe8f1cfa1f9,0xfd8f0cf14fb3fec2,0xad09f94fc8f94fb1,0xdf1d00fd1fc1f3cf,0x19f9c0df8c0df7c0,0xfc3ff1fe1fa4f29f,0xf02f0d0dffc0df81,0xc12f84cf91fb1fb8,0x1f5d0df73f4d0dfd,0x50f36fb4fb1f22f2,0xfc4fb1f91f51f77f,0xdfcd0df6cf5cfd4,0xdfa0fb4f94f7cfdd,0xe0df54f39fe2ffd0,0xb4cfa1f2e0df01f1,0x94fa1f74fa3f63f2,0xf8cf49f5cfd4fc4f,0x8e0df7e0dfa9cf59,0xfe4f84f5c2ced80f,0x5fbcf05f69ff4fac,0x4fbdccf79f0f0df1,0xecf25f89fdcff4fe,0xf0df24f37f60fa2f,0xcf79f9f0dfebd2f8,0xfa9f69fa9f99fbdc,0xfcd99facfdf0dffc,0x1df101dfb9fff0d,0xf501df401df0b4d2,0xdf801df701df7d32,0xdf99fa01dfe4f901,0xe01dfd01dfc9fb01,0x1df111df35ff01df,0x8f8d33f9b311df21,0x11df411df99fe4f8,0xdf811df711dfd9f5,0xb11dfa11df20f911,0x11dfd11dfacc11df,0x4fb01dfa9ff11dfe,0xdf121dfe9fa01dff,0x521dff9f321df221,0xf6fc2f721df621df,0x11dfa9ff4f61f47f,0x21df1af0af511df4,0xd21dfc21df5d2afa,0xf031dff21dfe21df,0xf09f70f3ba0f131d,0x1df05f331df45f49,0xfc9f631df531df43,0x2f931df831df731d,0x31df0afdcfb31df4,0x31df42f45fd31dfc,0xf6cf1cf07fcb3afe,0xf241df141df041d,0x1df441df341dfdc0,0x1dfc31dfd9ffcf54,0x62fb31df62f52fd3,0x1dfa41df4af841df,0xff9f101dfc41dfb4,0x31dff41dfe41df55,0x51df1d051df852f3,0x51df15f251df45f1,0x35af52f451df35f3,0x11dfdf0df8cfad3c,0x51df651df52f45f7,0xa51df951df851df7,0xfc51dfe2fb51dfbc,0xf4dd51dfe9f5af62,0x6d4b251df42fe51d,0x2f1af89fcd0dfe8f,0xdf751df651df62f4,0xf5b061dff51df851,0xdf361df261df161d,0x54f661df561df461,0xf05f59f19f71f57f,0xdf961df861df761d,0xe9fc61dfb61dfa61,0x1df841df811df25f,0xaf7af72f6af65ff5,0x98f97f72f65f9af8,0x1df371dfdd0dff8f,0x1df21fc3f571df47,0xdfcd871df771df67,0x1df951dfe31dfa21,0x1dfb71dfa71df97,0xdfd71dfc71df35f1,0xf82f75f9af8afe71,0xdf73f75f6af82f7a,0xdf15f281df81f181,0xdf65f481dff9f381,0x8fa7f681df75f581,0xf2afff0df9cf29fa,0x1df75f65f061df4a,0xf11f981df881df78,0xfc9fb81df01fa81d,0xdf82fd81df4dc81d,0x4f67f581df72f681,0xf911dfecf7cf2cf3,0x1df82f72fa51df3a,0x981df881df78]) n2_cfg n2_l4 n2_len4 rfl (by decide +kernel)
def n2_d5 : List (List Nat) := n2_d5_0
theorem n2_l5 : LevelN true n2_T 5 n2_d5 := n2_l5_0
def n2_x5 := toC16 n2_d5
set_option maxHeartbeats 0 in
theorem n2_len5 : 24 = n2_d5.length := by decide +kernel
def n2_d6_0 := decStates n2_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l6_0 : LevelN true n2_T 6 n2_d6_0 := levelStep_fast (nl := 24) (nx := n2_x5) (decHints n2_P 24 [0x92f5d6c0b7a616b0,0xf2b58c7c41b8b7b8,0xab4b3b9ba2]) n2_cfg n2_l5 n2_len5 rfl (by decide +kernel)
def n2_d6 : List (List Nat) := n2_d6_0
theorem n2_l6 : LevelN true n2_T 6 n2_d6 := n2_l6_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 7 := lowSearch n2_B n2_l6 (by decide +kernel)

def n3_T : Nat := 0x1f8000001f8000
def n3_R : List Nat := [0,1,2,3,4]
def n3_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,0,16)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0x8888888888888888,5,[2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 3) n3_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 2) n3_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n3_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 4) n3_B n2_B n2_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2),(0,3,0)]),(1,[(3,2,3),(0,0,2),(2,5,3)]),(1,[(0,0,2),(1,4,3)]),(2,[(3,2,3),(2,2,3)]),(0,[(3,1,2),(2,1,2)]),(0,[(0,1,2)]),(0,[(0,1,2),(2,0,3)]),(3,[(0,2,3),(2,1,4),(2,0,4)]),(3,[(0,2,3),(1,4,0),(1,2,3),(0,6,1)]),(3,[(1,2,3),(0,2,3),(1,5,0)]),(3,[(0,2,3),(2,0,4),(1,2,3),(2,6,1)]),(3,[(0,2,3),(1,4,1),(1,2,3),(0,6,0)]),(3,[(1,2,3),(0,2,3),(1,5,1)]),(3,[(0,2,3),(2,1,4),(1,2,3),(2,6,0)]),(3,[(0,2,3),(2,1,4),(1,0,4)]),(3,[(0,2,3),(2,0,4),(1,1,4)]),(3,[(3,2,3),(0,2,3),(2,0,5)]),(3,[(3,2,3),(0,2,3),(2,1,5)]),(3,[(3,2,3),(2,2,3),(1,5,4)]),(3,[(0,2,3),(1,2,3),(2,5,0)]),(3,[(0,2,3),(1,2,3),(2,5,1)]),(3,[(1,2,3),(0,4,0),(0,1,4)]),(3,[(1,2,3),(2,4,0),(0,1,4)]),(3,[(1,2,3),(2,4,1),(0,0,4)]),(3,[(3,2,3),(1,2,3),(0,5,0)]),(3,[(3,2,3),(1,2,3),(0,5,1)]),(2,[(1,2,3)]),(2,[]),(2,[(0,2,3)]),(1,[(0,0,2),(2,4,3)]),(1,[(0,0,2),(0,2,3)]),(1,[(3,2,3),(0,0,2)]),(1,[(0,2,3),(2,0,4)]),(3,[(0,2,3),(2,0,4)]),(3,[]),(3,[(0,0,2),(0,4,3)]),(3,[(0,0,3),(2,2,4)]),(3,[(1,2,3),(0,2,3),(2,0,5)]),(2,[(3,2,3)]),(2,[(2,2,3)]),(1,[(1,2,3),(0,4,0)]),(0,[(1,1,2)]),(3,[(0,2,3),(1,2,3),(0,5,0)]),(3,[(3,2,3),(0,0,2),(2,5,3)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(3,[(3,2,3),(0,0,3),(0,0,2)]),(3,[(2,0,2),(2,1,4)]),(3,[(0,2,3),(2,0,2),(2,1,5)]),(3,[(3,2,3),(2,0,2),(2,1,5)]),(3,[(2,0,2),(1,4,3)]),(3,[(3,2,3),(2,0,2),(1,5,3)]),(3,[(2,0,2),(2,3,4)]),(3,[(1,2,3),(0,4,0)]),(3,[(2,0,2),(3,2,3),(2,0,3)]),(3,[(0,0,3),(2,1,4)]),(3,[(1,2,3),(0,0,3),(2,1,5)]),(3,[(3,2,3),(0,0,3),(2,1,5)]),(3,[(0,0,3),(1,4,2)]),(3,[(3,2,3),(0,0,3),(2,2,5)]),(3,[(0,2,3),(2,1,4)]),(3,[(0,1,3),(2,2,4)]),(3,[(1,2,3),(0,2,3),(2,1,5)]),(3,[(0,2,3),(1,2,3),(0,5,1)]),(3,[(3,2,3),(0,1,2),(2,5,3)]),(3,[(3,2,3),(0,1,2),(0,1,3)]),(3,[(2,1,2),(2,0,4)]),(3,[(0,2,3),(2,1,2),(2,0,5)]),(3,[(3,2,3),(2,1,2),(2,0,5)]),(3,[(2,1,2),(1,4,3)]),(3,[(3,2,3),(2,1,2),(1,5,3)]),(3,[(2,1,2),(2,3,4)]),(3,[(1,2,3),(0,4,1)]),(3,[(2,1,2),(3,2,3),(2,1,3)]),(3,[(0,1,3),(2,0,4)]),(3,[(1,2,3),(0,1,3),(2,0,5)]),(3,[(3,2,3),(0,1,3),(2,0,5)]),(3,[(0,1,3),(1,4,2)]),(3,[(3,2,3),(0,1,3),(2,2,5)]),(2,[(0,2,3),(1,4,1)]),(3,[(2,2,3),(0,2,3),(1,5,0)]),(1,[(0,2,3),(1,4,1)]),(3,[(2,2,3),(0,2,3),(1,5,1)]),(3,[(0,2,3),(1,0,4)]),(3,[(0,2,3),(1,1,4)]),(3,[(0,2,3),(1,2,3)]),(3,[(3,2,3),(0,2,3)]),(3,[(0,2,3),(1,0,3)]),(3,[(0,2,3),(1,1,3)]),(3,[(1,2,3),(3,2,3)]),(2,[(1,2,3),(2,4,1)]),(3,[(2,2,3),(1,2,3),(2,5,0)]),(1,[(1,2,3),(2,4,1)]),(3,[(2,2,3),(1,2,3),(2,5,1)]),(3,[(1,2,3),(3,0,4)]),(3,[(1,2,3),(3,1,4)]),(3,[(1,2,3),(3,0,2)]),(3,[(1,2,3),(3,1,2)]),(3,[(3,2,3),(2,2,3),(2,0,5)]),(3,[(3,2,3),(2,2,3),(2,1,5)]),(3,[(0,0,2),(2,0,2)]),(3,[(0,0,2),(1,4,3)]),(3,[(0,0,2),(2,4,3)]),(3,[(0,0,2),(2,3,4)]),(3,[(0,0,3),(0,0,2)]),(3,[(0,2,3),(0,0,2)]),(3,[(3,2,3),(0,0,2)]),(3,[(2,0,2),(0,4,3)]),(3,[(2,0,2),(2,4,3)]),(3,[(2,0,2),(2,0,3)]),(3,[(0,2,3),(2,0,2)]),(3,[(3,2,3),(2,0,2)]),(3,[(0,0,3),(2,0,3)]),(3,[(1,2,3),(0,0,3)]),(3,[(3,2,3),(0,0,3)]),(3,[(2,0,3),(1,4,2)]),(3,[(2,0,3),(2,2,4)]),(3,[(1,2,3),(2,0,3)]),(3,[(3,2,3),(2,0,3)]),(3,[(0,1,2),(2,1,2)]),(3,[(0,1,2)]),(3,[(0,1,2),(0,4,3)]),(3,[(0,1,2),(1,4,3)]),(3,[(0,1,2),(2,4,3)]),(3,[(0,1,2),(2,3,4)]),(3,[(0,1,2),(0,1,3)]),(3,[(0,1,2),(0,2,3)]),(3,[(3,2,3),(0,1,2)]),(3,[(2,1,2),(0,4,3)]),(3,[(2,1,2),(2,4,3)]),(3,[(2,1,2),(2,1,3)]),(3,[(0,2,3),(2,1,2)]),(3,[(3,2,3),(2,1,2)]),(3,[(0,1,3),(2,1,3)]),(3,[(0,1,3),(1,2,3)]),(3,[(3,2,3),(0,1,3)]),(3,[(2,1,3),(1,4,2)]),(3,[(2,1,3),(2,2,4)]),(3,[(1,2,3),(2,1,3)]),(3,[(3,2,3),(2,1,3)]),(3,[(0,2,3)]),(3,[(2,2,3),(3,2,3)]),(3,[(0,2,3),(2,2,3)]),(3,[(1,2,3),(2,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3),(2,0,4)]),(3,[(2,2,3),(2,1,4)]),(3,[(3,2,3),(2,0,4)]),(3,[(3,2,3),(2,1,4)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(0,0,3)]),(3,[(2,0,3)]),(3,[(2,1,2)]),(3,[(0,1,3)]),(3,[(2,1,3)]),(3,[(2,2,3)]),(3,[(3,2,3)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[15,16,17,18,19,20],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [0x8000,0x10000,0x20000,0x40000,0x80000,0x100000]
def n3_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 159 159 0x3ffffff 6 26 0x4000000 0x400000100000040000010000004000001 0xfffffffffffffffffffffffffffffffffffffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[46,42,6,5,45,0,1,7,34,54,73,61,165,86,19,142],[196,163,160,182,201,211,278,17,18,25,26,203,221,394,164,170],[171,218,225,228,229,267,8,159,161,166,168,179,38,43,63,64],[172,202,217,219,220,237,250,253,254,276,277,309,48,56,75,101],[141,145,162,169,173,178,209,210,258,262,271,279,294,295,338,386],[391,434,715,67,87,177,180,192,200,204,205,206,214,216,224,242],[261,290,293,299,396,410,412,433,442,489,629,712,22,37,62,90],[121,174,175,186,187,195,198,199,212,215,222,223,227,238,247,251],[259,266,286,296,297,308,310,314,315,317,335,349,383,432,436,509],[517,528,535,536,566,589,627,628,695,711,110,131,167,181,185,207],[208,226,230,231,232,233,234,235,239,244,246,248,249,252,256,257],[260,263,265,272,275,281,282,283,285,291,300,303,306,307,316,324],[331,344,385,392,395,401,405,414,425,435,437,443,447,454,469,510],[531,557,558,567,580,588,614,670,676,677,813,143,144,157,158,188],[189,190,191,193,194,213,236,245,255,264,268,269,270,273,280,292],[304,327,328,330,336,340,342,343,356,362,384,389,390,393,426,446],[450,461,470,475,478,482,484,486,487,488,499]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n3_d2_0 := decStates n3_I wBank 10 25 [0x221552ca10b29650,0x4a107058483a02c2,0x3e48875052843c82,0x21244020f920b00,0x5c481202e084c101,0x902485c109820f0,0x185080c212442017,0x1063043883142145,0x1050639062829886,0x4c0a9298831814c5,0x387a11cc08416423,0x5a6053847080c0a,0x8e168406042047]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxHeartbeats 0 in
theorem n3_len2 : 25 = n3_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n3_g3 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 25) (nx := n3_x2) hs n3_cfg n3_l2 n3_len2 rfl
def n3_d3_0 := decStates n3_I wBank 10 48 [0x50b3084b08416658,0x4a4a5a10588596b2,0x4e4652d062c42ad5,0x43b2188e18914470,0xe64498bb11cc823,0x2468508e6248cf71,0x2847322c22385264,0x1616111c4430ac24,0xc862386a4552908,0x20c58535082c08e2,0xcc423864119914d,0x49cbb11cc8238781,0x8e456bcbb11cc2,0x4202c2c1a02390cc,0x441c1e928e80cc98,0x1614e1ecb0160425,0x14a8a720a581ec2e,0x35a51531052c43c9,0x1c342288e1211a1d,0x10623990470f8862,0x1cc2b49ea239916c,0x46c470d8c8b4aa02,0x38886246cc211cc8,0xa08ca72085846c4,0x11c422188e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := n3_g3 (decHints n3_P 12 [0xf70fdcdc7b7bcccc,0x3c3c6b6b70]) (by decide +kernel)
def n3_d3_1 := decStates n3_I wBank 10 48 [0x114c41cb0a720e58,0x7e18184470c0253,0x1cc4b69062399047,0x10c8811c8cd79062,0x1898a703e5826047,0x80490b81f2c1601,0x1c293244b0c14a01,0x129af11c29312d82,0x58c912c405183070,0x6bc470d8c29308e1,0x385c109a1ff1c092,0x110c29308e221884,0x9a20e0b892b608e,0x240881098a2d0b82,0x1084950705c109a0,0x109a2300b8213440,0x51985c109a2010b8,0x491102e30c202212,0x10a35e5280c44248,0x1c6bca2f3a98831c,0x2a61454c41847384,0x63142aa620c7085,0x14c418e73835e862,0x3aa620c708750629,0x14c30a988315e708,0xe45420b22c35ea9,0xb21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_1 : LevelN true n3_T 3 n3_d3_1 := n3_g3 (decHints n3_P 26 [0xffcfc16fecec1b1b,0xf5d4c5c5d5c4c80,0xdf73f63f63f90f9,0xda0fa0fa1f73f0b,0xd]) (by decide +kernel)
def n3_d3_2 := decStates n3_I wBank 10 33 [0x20ba11cc89c08e45,0x1a22390cc111c8a8,0x187a11c8ca70f458,0x29c4108e645f8472,0x89911c864488e46,0x1a051841b0340a3,0x50c8238681399014,0x11c4109cc42384e0,0x38404611c27034c4,0x11c2732344239184,0x59909111c273229c,0x238820d988470d01,0x4034c2238821a184,0x23914470b48a2386,0x432210238686467c,0x4710414309922386,0x20c9884710420310,0x4223882169844710,0x23882091]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_2 : LevelN true n3_T 3 n3_d3_2 := n3_g3 (decHints n3_P 9 [0xb8b26f26f0eb1f0d,0x7b0df7b0df8]) (by decide +kernel)
def n3_d3 : List (List Nat) := ((n3_d3_0 ++ n3_d3_1) ++ n3_d3_2)
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := (LevelN_append (LevelN_append n3_l3_0 n3_l3_1) n3_l3_2)
def n3_x3 := toC16 n3_d3
set_option maxHeartbeats 0 in
theorem n3_len3 : 129 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n3_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 129) (nx := n3_x3) hs n3_cfg n3_l3 n3_len3 rfl
def n3_d4_0 := decStates n3_I wBank 10 48 [0x291511ccd174144e,0x356119696b08cb90,0x38292708e1180666,0x8e14998e20a49d1,0x8c226c5c6113515,0x1a44b454c211cca7,0x4847319c46912e2e,0x18414970e317a2a6,0x65d3308b2690525a,0x1361e9663d348c22,0x1b199844d420c22e,0x659348212d184239,0x4725c666912cd22c,0x8a894473905e690,0x5c6ad232d2d69197,0x32cb56931696b498,0x239556b1b8b2d5ad,0x3420b8b59005c5ac,0x5acaa498f54b1ead,0x5a0c5a6ac4729bce,0x79dab29b56a5965a,0x45c2212e2e0d89a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_0 : LevelN true n3_T 4 n3_d4_0 := n3_g4 (decHints n3_P 15 [0xfdc617b7bcccc360,0x3c3c6b70f70]) (by decide +kernel)
def n3_d4_1 := decStates n3_I wBank 10 48 [0x2a239984a1b8942f,0x4cc9208e01999244,0x1c4a00c8e9188e01,0x8e1100666128472,0x70e2110967106c4d,0x24c9188e66498bb2,0x1ccc91a2a5d88e84,0x454470d8ca962462,0x388e5545447110c6,0x5844732a142394cf,0xac259585262e456,0x5844732ac214971b,0x45844708c0542414,0x30abe2399561228b,0x56b9612cac292971,0x30888595844701cc,0x10a4e8f3ac223995,0x221c5e705caaf3ac,0x232b5eb0965e7584,0x41720b17ac22381,0x40dc941ea943d589,0xade823bd02391de,0x52da931720a4989d,0x165ee498acd8a4c5,0x6c96d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_1 : LevelN true n3_T 4 n3_d4_1 := n3_g4 (decHints n3_P 30 [0xefc31b16fec1b33,0xd0e5c4c80f4c80f3,0xf35c90f35c90f5d5,0xdf73f1b63f63f90,0xb]) (by decide +kernel)
def n3_d4_2 := decStates n3_I wBank 10 48 [0x71ee5b4aad8ada59,0x4921ea9a3d5b5082,0x26b688e5579d6d2a,0x2596c5062d3dcd89,0x4729bced894db153,0x65c11c2908cccd88,0x233307a119683308,0x4470d82332896238,0x2e14958471102331,0x21a7b0ad12c2e538,0x4c9187a5a48c332e,0x4bb0a4b90d08e029,0x345d88e65348bb2c,0x47329ac5d88e658,0x2c6549cbb2e1765b,0xb25d84c5c2ec470,0x76592ec442c9765a,0x49b1997623995af2,0x2633498bb364665c,0x8e05196336bcbb3,0x1cde1bc3414958bb,0x4ca721ac47390472,0x3d2311cc6b624623,0x1b83812d263709cd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_2 : LevelN true n3_T 4 n3_d4_2 := n3_g4 (decHints n3_P 29 [0x725ca0fa0fa1fa1f,0x6ffc7090f3b1f0d3,0x8bfc38bfc38b26f2,0x8b38b0df7b0df1b]) (by decide +kernel)
def n3_d4_3 := decStates n3_I wBank 10 48 [0x1ded1ba482380a66,0x4a6f72d855128052,0xa667b1262b3dcd7,0x4caf62da55498470,0xdec6c4a6b688e02,0x6614971b111c053,0x66270ccb21e8525a,0x4b8238664d0f4332,0x38d00f42c1ea3419,0x24b8cc3326a10199,0x2c2c87a10968470f,0xb6156330f4961e8,0x47014caf635e537b,0x44d6bc47014c6b60,0x7d2688e1e12c470c,0x5c7f55b11ccb18b,0x632b5a18165250c,0x44e8c48a2708e180,0x1aad91423998aa22,0x4652a83626c621b1,0x17189344b56c470d,0x55b26847319544d1,0xa2d1141b170ab17,0xef1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_3 : LevelN true n3_T 4 n3_d4_3 := n3_g4 (decHints n3_P 11 [0xf4af93f83f36f36f,0x360b1f0d4a]) (by decide +kernel)
def n3_d4_4 := decStates n3_I wBank 10 48 [0x783e1ec7c4d1145a,0x2332289ca71145c5,0x344d06c592284727,0x44b2682e2c9343d9,0x2c179342392e3326,0x4b624a5c56c4c239,0x564946f2d35a9296,0x51f24a5c1712511c,0x2e29c92970cb1f20,0x4965e7494acb4a4a,0x11ca6d6ad8596b56,0x6a98596b5052d35a,0xc429273ced694da,0x306e260be3111097,0xc655a95b11cca2,0x3ad22380c655a847,0x1944c11c8e2600c4,0x595414938470bc06,0x2116c20cb8550884,0x488e655a55b20c47,0x332e4b488e655b16,0x311c4431ab623852,0x3d4472b2b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_4 : LevelN true n3_T 4 n3_d4_4 := n3_g4 (decHints n3_P 25 [0xf7af6af6af5af5af,0x9af8af8af61c1f7a,0xf35b5c0df5ba3f33,0xc3fd1f3c3f0eb3]) (by decide +kernel)
def n3_d4_5 := decStates n3_I wBank 10 48 [0x311b11ccca808e53,0x3608d9696c46cb91,0x751b11ccc8d86c5c,0x1711b11c3002108f,0x62368c88e6646cc2,0x199ac46cb4b5a365,0x3236221691b11c04,0x79c102b3ce8d88e6,0x58887279d1b0d8e8,0x28ccd7a365a79d1,0x72083e7f85e8d88e,0x3d2375391c2e19a3,0x362c7a48ef488e47,0x4b4b624e5c7f56c2,0x4e566c1272d36693,0x65c3287c838f9ef4,0x472b3ce939594e49,0x6b6155b05b0b2938,0x3041cb4f7b60537b,0x6f3b60536c14c2cb,0x470d83032b602394,0x220060590c0262e0,0x300a4cc2688e1819,0x238]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_5 : LevelN true n3_T 4 n3_d4_5 := n3_g4 (decHints n3_P 28 [0x9b30c6d6d0e9bd1f,0xf1fe1fe1f0c9b30c,0x6f56f46f46f02f5b,0x3c0fb0f3729b5]) (by decide +kernel)
def n3_d4_6 := decStates n3_I wBank 10 48 [0x7c362a88e2206063,0x1061b1722587ca70,0x88311ccc4d1065a,0x8e662788311ccd1,0x3cccb69065c20c7e,0x168830ccb84188e0,0xcb4418885a20c7c,0x13a3320c473335e4,0x5466b61066c8cc81,0x11c0a33466d79066,0x13d4555a4262e106,0x11c0832ad2201662,0x395037888362ac44,0x198ac2788e5608e4,0x7ad22398d6949847,0x2907025ad852135a,0x3bd6375a847020ca,0x14def498ac260104,0x20ccf524e567bdaf,0x195ea5b0aa9388e0,0x1bd4d814d6c11c08,0xd8262e360238106,0x70801316a26098b4,0xf960098b82384c4,0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_6 : LevelN true n3_T 4 n3_d4_6 := n3_g4 (decHints n3_P 19 [0xb3f3d3fababb3f0c,0xbaaf70d3fb3f3d3f,0xe3fd3f312f5]) (by decide +kernel)
def n3_d4_7 := decStates n3_I wBank 10 48 [0x4c4e538262e3463e,0x440258801b166330,0x171644007cb423,0x5ea498ad198804b1,0x4c23810667a9af29,0x4252735e23810634,0x4a61164470fc9623,0xd20d8b261088598,0xe1b1b219110363c,0xd519c321b1b2191,0x64440b8f10c88e22,0x9c4e8ce19110d50,0x3ce50cbceb61d219,0x15a19138ad0cbced,0x508e1480666861e7,0x84440a4f04d0525,0x8526c884470a4d9,0x360881b052788ce2,0x30d8293608e1b052,0x149e047110293546,0x422052099e0440b8,0x29028cd19888149a,0x24e8cc470a4cc238,0x293a3ce139584e0a,0x1e76bc29393ceb60,0xb10525c138292b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_7 : LevelN true n3_T 4 n3_d4_7 := n3_g4 (decHints n3_P 18 [0xfb0f7d6c7d22fe3f,0x8da00df900dfbcc0,0x1c9d1b1c9d1bbc]) (by decide +kernel)
def n3_d4_8 := decStates n3_I wBank 10 48 [0x525a5b0292e04e3e,0x60c2746613939af0,0x526c8cd6c0a4d919,0x466d78526a8cca30,0x248a110b5129145a,0x88109e22111c443,0x389b19c42221a621,0x1c62179d263a4422,0x2c42271562179daf,0x11c36018cb103ce5,0x30427811c440d8d2,0x348881b034781103,0x70d80a32c662206c,0x1b1363311c363288,0x60d8e8f386855138,0x5579daf0d8e2f3a4,0x41ea381b1704e0d8,0x5786c59498362e06,0x48cdff26c661a135,0x6d86c6c8cd260d8d,0x13c466d786c698cc,0x4711021353ce1704,0x171a4471101a350,0x4623888099a44711,0x444028c623888049,0x84b8cc47110c623,0x4e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_8 : LevelN true n3_T 4 n3_d4_8 := n3_g4 (decHints n3_P 37 [0xdf9df3f1b1c9d1b,0xd00dfc00dfbc1cb0,0x2f5b7c32f5bbc04f,0xf66f5b7c32f5b7c3,0xdff00df7ce00df32,0xdb14fcb14f14f010,0x9c8c3b]) (by decide +kernel)
def n3_d4_9 := decStates n3_I wBank 10 48 [0x1d26110e4f388253,0x885379d6c110e2f,0x38212cc1c2212c4e,0x426a8b444084d41,0x5088170427883844,0x1e02e084b0170425,0x52ba109684408413,0xcc44084d41c8425,0x20346a1102e068f1,0x110b28b85c598cc4,0x205c69804442597c,0x2cc022205c698c04,0x18cc440b8d21c85c,0x430885a8cc4404cd,0x216526110b4208ec,0x110d5198824b5b04,0x18ccdb110d519a4c,0x51888698cd6c110d,0x7208acf3974558cc,0x23995e749847333c,0x4f3b5e2398de75b0,0x4d36c4e2724c2713,0x625946271356c138,0xd9384e09c9cd789,0x60509a270684d138,0x9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_9 : LevelN true n3_T 4 n3_d4_9 := n3_g4 (decHints n3_P 48 [0xf86f76f76f9c8c3b,0x6fa6f86fb6fa6f96,0x24fbcbc14fadbafc,0xfd6fc6fb6fbcbcad,0xb9c8c3bad0f0dfba,0x3510df9c410df8c3,0x1c9c5b9d8c32f1b3,0x5b1b3b7c]) (by decide +kernel)
def n3_d4_10 := decStates n3_I wBank 10 48 [0x1d6c498e8270824b,0x24c7279d2628ce8f,0x6ce89309c5679daf,0x79daf36ce4f3ad86,0x3b5eb61c4db138ac,0x6bca338ad827155e,0x789c5328c4e2abce,0x320e4f3b5e831c9a,0x179daf530e2f3b5e,0x2704e5679daf240e,0x5138342a89c0d958,0x3309c2094c4e050a,0x75b1263c24c23806,0x131696c498473a35,0x73a35e93146786c1,0x2f498473924c5188,0x4481e1af531263c3,0x389308e05199af49,0x596bd6d2cac4931,0x5b3c362b61656d1c,0x16c36c473a35eb61,0x186d9e1af36c4739,0x4e2b608e03195af5,0x3d6c418f0d7ad823,0x14656bd6c320f0d,0x1cb4b62385c5b047,0x49c702d35e9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_10 : LevelN true n3_T 4 n3_d4_10 := n3_g4 (decHints n3_P 10 [0xdf42f42f1f0df3b,0xe13f3b5b1b3f]) (by decide +kernel)
def n3_d4_11 := decStates n3_I wBank 10 48 [0x18a33c35e5188e71,0x1ca33531063c35e8,0x7990239c9af41847,0x11ce2d7a98239c5a,0x36bc47024c6d7920,0xab5e536bc47028c,0x56bd063929883166,0x3169af418e73942,0x62c35ea620c78531,0x481e10618cb4a620,0x52ca0c1c969af418,0x641e14c170b2d7aa,0x438c3ad794daf530,0x2f530af38c3ad7a9,0x2d7a1c5a530392cb,0x478cc82274665d13,0x25d08e051944a028,0x3d2c87a921742399,0x211c9a841745c4e0,0x5d08e452e8472a97,0x445847332282391c,0x23814661300a23a4,0x21f2d44108e66208,0x2729c411717e1f0f,0x8211cac4108e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_11 : LevelN true n3_T 4 n3_d4_11 := n3_g4 (decHints n3_P 45 [0xe6f810df710df13f,0xcafcaffbe6febe6f,0xff6f17f07f34ff6f,0x13fe6f42f44fbd07,0xd3344f27fbd17f1e,0xdafdd37fcddafddc,0xf54fd0f47f1b337f,0xe0f54f52f57]) (by decide +kernel)
def n3_d4_12 := decStates n3_I wBank 10 31 [0x155a11c8e4108e46,0x8e139396a570473,0x584710496238684d,0x4a6238685511c272,0x144709c0a3308e20,0x820518c470d00a3,0x28cc2704e0519847,0x13834028ca270360,0x8146313814028ca,0x2389c2384e661384,0x59984709c8c2384e,0x2708e1a1944e11c1,0x511c342288e1a11c,0x238826313847050c,0x70a88e2388243138,0x1b91d6211c0a3288,0x238238146611c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_12 : LevelN true n3_T 4 n3_d4_12 := n3_g4 (decHints n3_P 44 [0xf5b67f3e0f52f57f,0xac3b64f5b77f1bea,0xf87ff0f1bf0bffaf,0xaced97f1b211df2b,0xa7f3bf01fbbfd97f,0xed0bfc7ffaf5bb7f,0x74fd7fc11dfc7ffd,0x5b1bf11df]) (by decide +kernel)
def n3_d4 : List (List Nat) := ((((n3_d4_0 ++ n3_d4_1) ++ (n3_d4_2 ++ n3_d4_3)) ++ ((n3_d4_4 ++ n3_d4_5) ++ n3_d4_6)) ++ (((n3_d4_7 ++ n3_d4_8) ++ n3_d4_9) ++ ((n3_d4_10 ++ n3_d4_11) ++ n3_d4_12)))
theorem n3_l4 : LevelN true n3_T 4 n3_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n3_l4_0 n3_l4_1) (LevelN_append n3_l4_2 n3_l4_3)) (LevelN_append (LevelN_append n3_l4_4 n3_l4_5) n3_l4_6)) (LevelN_append (LevelN_append (LevelN_append n3_l4_7 n3_l4_8) n3_l4_9) (LevelN_append (LevelN_append n3_l4_10 n3_l4_11) n3_l4_12)))
def n3_x4 := toC16 n3_d4
set_option maxHeartbeats 0 in
theorem n3_len4 : 607 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n3_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 607) (nx := n3_x4) hs n3_cfg n3_l4 n3_len4 rfl
def n3_d5_0 := decStates n3_I wBank 10 48 [0x54222f2c28a8467c,0x45c1197a0a454bc8,0x1d1508cec118065e,0x525e4544708cecf,0x54d22da2a6117515,0x2267113e2e44c9e8,0x4c292f22a8988e67,0xb6610f513308ba8,0x266b15cd21da2669,0x51311c9f19a264f4,0x5c91a2a6e8b80327,0x56b454ba9322a5e8,0x5cf3a2a676ad152d,0x62e498bd172465e8,0x2b2dad63d8b96b2e,0x7173ce4f6ac77173,0x578b80a27c5cf395,0x327a488a97a2e11c,0x5e4544700cce7100,0x32f3d80195d2400c,0x193de700cae9180,0x700cae238064f8cc,0x11c032388]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_0 : LevelN true n3_T 5 n3_d5_0 := n3_g5 (decHints n3_P 187 [0xfdc0cc17bcc0e100,0xc06b7b0226b42070,0xc4c80ffc16fec1b3,0x1b090f4c16f3c5d5,0x225d80fec0e35cfc,0xdf63f01b73f863f,0x2b1f0da0ffca1f0b,0xf5ca1f773f88b26f,0x3f36f78b0df77b0d,0x36f26f1d323f23f8,0xc00e383f8bcb093f,0x6af5af414af70fd,0x117afeb19c1f17af,0xdf5b1a3f19af8af,0xc3fb3f15afdc115c,0x6868af6c1fa3fd1f,0xc66af70f666d669b,0xf02ff1f3c9be1f60,0xe356fe1fd1f2d46,0x90fb0f0339ba3feb,0x33c0f446bb0f4af3,0x56f6b346f1e3ab41,0xf0e3c0faafd3f3ab,0xf0e312fc20dfc20d,0x1ec20d]) (by decide +kernel)
def n3_d5_1 := decStates n3_I wBank 10 48 [0x54e233a468a9c46e,0x144f79ce227bce8,0x54bb3e24c91978e2,0x17a1a48d153b2468,0x32468a9ac7686915,0x48d15373ce91a2a7,0x39d9234544737466,0x11a2a23999234544,0x7454442da2a1b175,0xa8527679d1511cc,0x439bce8a86c7579d,0x5b5b1152ebce8a88,0x68a88e0519daf454,0x1511c223b2582395,0x315ac25d584222ea,0x7c829612eac20017,0x21180a7c584f208c,0x233abceb08467558,0x25d5855f2eac2238,0x262eac2039763258,0x6b0955e7584bab09,0x61028bb19ac25d79,0x4b088e55584472ea,0x4f588232ea2c1197,0x22f4141113e2b088,0x8b04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_1 : LevelN true n3_T 5 n3_d5_1 := n3_g5 (decHints n3_P 144 [0xd1393f22fe3f1b00,0x222d40e08d7d06c7,0x6c0e19d0abeb10e0,0xd0f20dff20df00ab,0x1ce3ff1f1ef20df8,0x3f1cec3f3f22f02f,0xbb0f3f3f71c2ec2f,0xf7b0eb332f04f9de,0x4f10f066f227c112,0x76f08c009c28c01,0xf96f86f076f9c7c0,0xc6f20e010fb6f0a6,0xdfadbaf10f448c0,0x130df24f2130df13,0xdf130dfd6f2130df,0xf0df0e066f0ad0f0,0xad42fad42f2010f1,0xdf00230df230df2,0xdfc6f96f230df23,0xe03f0df0e00e23]) (by decide +kernel)
def n3_d5_2 := decStates n3_I wBank 10 48 [0x44575887ab10445d,0x400278440297a1a0,0x46678ac23014dd15,0x49f15bce578ac470,0xe578ac4727c6715,0x232f4562391e2b1,0x621196d6d08cba93,0x526000bd050004f6,0x2dada3d5b4002e,0x6f7000576c476d88,0x5e11c002bbce0015,0x705046029b82908c,0xa0a4bd0508e1199,0x719c144f828052f4,0x760a4052f4142393,0x1180a767b823014,0x23014ecf60465e7b,0x26e8cc23014dcf38,0xe1180a7611c2301,0x232e88e1180a661,0xe1199c4408cb61b,0x4233b42ef395de71,0x4de70d8233abce14,0x2d811975e7110233]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_2 : LevelN true n3_T 5 n3_d5_2 := n3_g5 (decHints n3_P 158 [0xdf220f6fcaf0e6f0,0xdf336b7c34433330,0xf17f07f34f0e3330,0x430df33430df430d,0xf10e430df33430df,0x30dfbd14f600bd66,0xd27f944f113f0df5,0x47f37fdafdd044fc,0x27f52f57f54fd0f1,0x6eaf667fe0f8daf6,0x33e0f37fcd64f77f,0x2feb034f77f57f2d,0x39c7b0ac8c2364f5,0x30df530dfbd1d0ac,0xbffaf42003cb7b5,0xac206bcb0111d0e0,0xdf730df001bf26b,0x21e730df76f0e073,0xac3ad87fbaf7f0f4,0x11dfd6f2bf87ff0f,0xf2d6fac02bf24f32,0x87f70f0dff0]) (by decide +kernel)
def n3_d5_3 := decStates n3_I wBank 10 48 [0x1c23028ced78465b,0x2465e4584708cec2,0x14bc91976029f1ec,0x1ba3348c05374340,0x1976011f12311c05,0x68bb2ea265d9752,0x69ac5d974bb088bb,0x2ec4736c66919766,0x31765d2ecb62ea46,0x500bb2e9760b1760,0x6c665d975e72ecba,0x174bb028bb199764,0x24bc5d88e4d2ec47,0x1a45b48cc22ea461,0xc4733c348995d23,0x3ce57869262f4349,0xd162f4342395e1a,0x1ac1115d6248cba9,0x4cd627a466b08e67,0x1ac2393de7358af1,0x74d611c8e6b08e57,0x4ba918885b48c362,0xe676bd232dad891,0x1199b84f8cd231]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_3 : LevelN true n3_T 5 n3_d5_3 := n3_g5 (decHints n3_P 149 [0xf22042f36b1f0df6,0x1bb097f0e0fded97,0xf20f01f0e0bb0ab1,0xb7f1121a7f7d03b,0xf0c7f118db7fa7f0,0xdf20f74f0d7fc11d,0x21df20f01f2e0f11,0xf20f121df07d4400,0x1e7f930df930df62,0x2f14bf930df930df,0x2f11f162f0930df7,0xdfa30df162f11f6,0xdfa30dfd7fc7fa3,0xf01f20ea30df00a3,0xb30df21f3bf70021,0x2d21f6c3a7fbb84f,0x33bbebb30dfb30df,0xf0e3b7f3ab84f0e0,0x3a21df94f393f323,0x21df7003ec30df1e,0xff7f121df682f410,0xdfe7ff7f82f6c362,0x3e21dfd21]) (by decide +kernel)
def n3_d5_4 := decStates n3_I wBank 10 48 [0x312336c66932466e,0x19e336bd2335c66b,0x1a2c239b92311c0a,0x7b8032ba48029792,0x700a6711c0500cce,0x28af19bdc578cde,0x680a5d498052f3dc,0x7b0002bb620296d6,0x180a5d11c05000ce,0x7b0053387a0296c3,0x60665d7b0292f466,0xedec0f4b6198f5e,0x4dec27bd82393c3d,0x3d80515e337b0af1,0x7444014b61b00a5d,0x4ced780a5b5b0052,0x4d26014dd1988e02,0xa6b8cd6c014db1,0x788e0500a678cdaf,0x11c22014dc2588e4,0x585e5d56d1b0c0f8,0xc4302ebfaad9755,0x3ab6181d430018bb,0x228bcad88e181d5e,0x56c362eab6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_4 : LevelN true n3_T 5 n3_d5_4 := n3_g5 (decHints n3_P 160 [0xf1e7f6c0d21df4bf,0x11f3abf7f672f82,0x8f131df35bf08f0e,0x334f028f18fcdab0,0xfb4f37f00fa4fcd3,0x31df831dfe0f731d,0x35bf831dfb4fa4f9,0xed931df731df00f3,0x2d4f8c4f2131dffd,0xdf2e4f38fc4f22cb,0xdf041dff31df2e31,0x2edfaf22241df141,0x7d4f78e31df341df,0x1df7541df48f7e4f,0x8f6bf7fd0bf1e764,0xf1d348fe31dfcb04,0x7bfa4f46f6bf341d,0x7bf18f3356f941df,0xf358f941df28f8bf,0x8bf100f158f8bf00,0xfc41dfcb08f358f6,0xbb012fcb1bf3d41d,0xdf1f4fe41df110e0,0xf420151df9bf0e41,0x351df31ff4f02231,0xfcbfbbf0551dfabf,0x68]) (by decide +kernel)
def n3_d5_5 := decStates n3_I wBank 10 48 [0x3e315649ead9345b,0x2b6ac88e67564aa2,0x6c5d2287cac9145e,0x49a1dab24d16d590,0x1f19ab24f5649e2b,0x44f56d252f2b2239,0x3b18ad2ad9b63101,0x6676b55b2dad8ad9,0x7d18a4a5e8c5e756,0x2b6176315a4ba928,0x4f6b47718b5a5b8c,0x227c62f395e3179c,0x2d9763111caf1881,0x7018ce5500c4f5a9,0x315d6a018baad88,0x7018aeb480c5d7a8,0x2380c4f8cc0627bc,0x511c062388e0315c,0x2d954675a55b2a8d,0x20289ef39544f79d,0x349756956c833e15,0x32ec44b4ab6755b1,0x5a55b278eb112b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_5 : LevelN true n3_T 5 n3_d5_5 := n3_g5 (decHints n3_P 179 [0xfb51dfa51df951df,0x51df951dfbbf351d,0xf33a51dfcbfabf0c,0x5f0b51df68f3551d,0xdfabff51dfe51df0,0xdf2261df161df061,0x1df0b05f22dbf361,0x61dff51df78cbf56,0x61df7661dfa51df5,0xf33f961df861df77,0xf861df3d361df333,0xbf3961dfdbdbf0eb,0xf0b61df151df0339,0x1e61dfd61df1c61d,0x171df071df1f61df,0xf9bf11371df271df,0x1f61df571df1471d,0x61df0671df4471df,0xd61dffb1a771df1c,0x66871df686771df6,0x1df66a71df6971df,0x1dfb71df6671df15,0xfd71dfbbfc71df87,0xb71df4d571dfe71d,0x1dffbf61df0e315f,0xdf3c51dffbf00387,0x3378f4431ffbfb61,0x1f3e71df1e341f41,0x1df381df341f15f3,0xdf140df378f3348,0x1e140df0e30cf14,0xf03ebf51fcbf1cf0,0x40e02c88f12cf88]) (by decide +kernel)
def n3_d5_6 := decStates n3_I wBank 10 48 [0x255b36bceb4ab675,0x1d56956c4736c66b,0x4ab6239956956c47,0x56c442dab6149796,0x58527679d5b11cce,0x39bcead86c7579d5,0x356d262f3cead888,0x2d88e0519daf56cb,0x311c2f3aae42395d,0x162365e46c2f2f2b,0x47f51b2f2360097a,0x180107c46cf20c0f,0x3b3ce8d8607646c,0x5e46d192f2362386,0x2f2360217a2f46c,0xd959e746cbc8d9c,0x3028bd19a365e79d,0xd88e5646c472f23,0x7570302ea3818179,0x2f3fa1793e2c0bc9,0x605e5d4707c8e05e,0xbc082ec441795d5,0x6060041b62c0049e,0x79caf1608e1819e2,0x8ce2c27c58]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_6 : LevelN true n3_T 5 n3_d5_6 := n3_g5 (decHints n3_P 145 [0x98f41ffb011e04d2,0xdf240df2cf0e00e1,0xf1e240df41f2c240,0xfd71df92f1cfc71d,0xdf68f392fd81df51,0x81df768f292f2d81,0xf98ffbe81dffbf3d,0xf10cff4ffb03f81d,0x1df81fa8f022091d,0x491df2391df029,0x91df00b8f0391df,0xdf691df0b8f491df,0x1f991df0891df791,0x391df0e4a2f20e08,0x440dfb2fb91df81f,0x440dfd91df2440df,0xdf440dfc8f2440df,0x1df0a8f0e0b2ff91,0xfb2f1a1df2081f0a,0xdf540df2b2f1a1d,0xf540dfa2f791df54,0x540df540df00540d,0xf3a1df002a1df1e0,0xdf221e05a1df4a1d,0x31f091df34433640,0x33640df33]) (by decide +kernel)
def n3_d5_7 := decStates n3_I wBank 10 48 [0x1e2c11caf1608e4f,0xba938605e8b0472,0x24f6c0302dad818,0x5271f24e00979fd0,0x76d80025b5b0012e,0x60095def004aed80,0x360c0ba238025779,0x61819dfd0c008368,0x82ebfa1b175fd11,0x22393e337f49efe8,0x30020ea1b0105d7f,0x5d7a830020eaf78,0x5af3860041d5ea0c,0x430020db19860041,0x106511c30020ea23,0xb6180525e11c300,0x5de711c303388818,0x3ce180527687de72,0x103039bce1b06075,0x605b498302f3ce2,0x40ea238600519daf,0x5a483008f8ae08e1,0x49065e5a483020f8,0x20c2f2f444419795,0x9e20cbc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_7 : LevelN true n3_T 5 n3_d5_7 := n3_g5 (decHints n3_P 157 [0x8a1df7a1df6a1df3,0x40df33740df740df,0xdf740df33740df7,0x1df6d8f0a8f10074,0x2a1df840dfd8f29,0x1dfca1dfba1df3cf,0x125ffa1dfea1dfda,0xfe8faa3cf161fc2f,0xff8f8e8fca1df635,0x8b1df67b1df66b1d,0xf8f35fda1df9b1df,0xa1df8b1df4dc2f33,0xdf239b1dffb61f06,0x3f4f491df0d2f391,0xdf840dfd8f3d0d2f,0x9f42003dbf4f840,0xfdb0113d0e0cb1df,0xdb1df231fd2f2031,0xf0e0a40dfa40df00,0xf74cf421ea40dfb8,0x2f4cf3b2f19fb91d,0xdf0c1dfd91df19fd,0xc8f4cf2d91df31c1,0xf7f91dfd2f00c1df,0xdf331f0a1df60019,0xc1df30f5cf3e01a1,0xdf11214c1df88f03,0x5c1]) (by decide +kernel)
def n3_d5_8 := decStates n3_I wBank 10 48 [0xc4737466b49066e,0x1065e20c7e2f2d24,0x18832f10607979f9,0x46641979e720cbcc,0x7883028bd199064e,0x4ba4188e4e20c472,0x106d888082ebd4b4,0x2d2238106d8cd690,0x6d690d8bab49145e,0x4cf112b2575a49a2,0x5e225b0bb112d223,0xbd1108e57889e72,0x5e575a55c2ead28e,0x9eb493c2399c9e0,0xe4f79c9e2bc664f,0x472393c2395c9e1,0x522216d690a4bc4f,0x5af5a4b6b4a4c5e5,0x52931ba335a44733,0x16936c665213e335,0x1e336bd6935c66b6,0x2b8239b56911c0a3,0x3c062bad40417569,0x106711c08018cef,0x8cdef]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_8 : LevelN true n3_T 5 n3_d5_8 := n3_g5 (decHints n3_P 150 [0x12cf5c1df4c1df00,0x8c1df7c1df029f1,0x2e0ac1df30f9c1df,0x8f440bc1df30f5cf,0xdf6cf30fcc1df08,0xdf1ec1dfc40dfc4,0x1df1fc1dfc40dfc4,0xd1df16cf0c40df0d,0xdf16cf1d1df6cf1,0xf8c1df29fd40dfd4,0xd40df00d40dfd40d,0xd1df02d1df2d40df,0x39f03d1df04d1df3,0x5cf20e039f041f11,0x40df7cf3c1df77cf,0xc339f4c1df7d1dfe,0xe40dfe40df4d7cf2,0xf7d1df0e03339ffb,0xf333f0e35c1df341,0x1e39d1df8d1df3eb,0x1bc1df7003ef40df,0xf8cfcc1df6ad1df4,0x1df8cf2c3ad1df6c,0x1dfec1dfad1df1ec,0x1dffc1df3dd1dfcd,0x1f8cf60d1df2c0cd,0x1df9cf0e01d1df34,0x41f9cf0e1df3fd]) (by decide +kernel)
def n3_d5_9 := decStates n3_I wBank 10 48 [0x79ef028af19bde57,0xb6b60105d49c082,0x2677a8012bb6004,0xb6130105e11c080,0x7a337a8083388004,0x362e84c3e7a8262,0x1e200edea100b6f5,0x4578cdea27bd4239,0x82f3d40515e337a,0x40417844020b6148,0x47020ced78105b49,0x6d8cd26020dd198,0x66d78106b8cd6c02,0x4472788e05010678,0x45d11c2f020da26,0x4362ebce6916de73,0x4e1b1f113110b689,0x4443d4321b172197,0x1476864442d432f3,0x432f388e6e865e70,0x65e73b4670cbce6e,0x525b0d8292ec670,0x4c292788e1493c44,0x525e79c2900ced1,0x159]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_9 : LevelN true n3_T 5 n3_d5_9 := n3_g5 (decHints n3_P 185 [0xa1df0acf35f1e1df,0xbcf3e1dfda1df36,0xcff8fccf5e1df35f,0xcf5e1df3e1dfecfd,0xcfccfbcf33fd1dfd,0xe1df4d1df2d1dfe,0x2be1dfae1dfe2f22,0xee1dfde1df2ce1df,0xf09f220f1dffe1df,0x2ce1df1f1df22d1d,0x7dbdb22f1df0be2f,0xffcf72f1df7be1df,0x1df1e75f1df74f1d,0xfcf6f1df74d1dfcb,0xf1df3fcfdbce1df0,0x1dfe71df6f1df3d1,0x315f8f1df5e1df7f,0x9f1df7f1df1e1df3,0xdf3af1df8f1dfacf,0xf1df1af1dfccf9f1,0xf9cf3af1df6ccf19,0xb1df3cf1dfdbbf1d,0x63f0e239f00cfdbd,0xf773f7888b49f45f,0xf1dfbcbc083fff1d,0x2f49f78050dfe3ff,0xdfbc002dff00df02,0x2df221ef00df102,0x2df7050df102df2,0xe787402df302df80,0xdf150df302df55f0,0x3302df102df33150,0x2df1d55f202dfcb,0x802dfa00df702df6,0x2acec3a02df902df,0xfc02dfbcbc0b02df,0x1c]) (by decide +kernel)
def n3_d5_10 := decStates n3_I wBank 10 48 [0x4292e442f38527c,0x6c149f0360a4bd1,0x10293d06c14971e7,0x1476110292d3ce2,0x24dc148145e79c29,0x138470a4bcf388e1,0x3466f38526e11c29,0xa41d2f466f38527,0x705201979600a4bc,0x13a330a4bc148445,0x68b6f39145e8cc29,0x8879564442dbce4,0x28eb1088859885e7,0x85e711cdb10bce0,0xbce758ce2179cdb,0xd89e2206c5b8ce2,0x300c758cc362788e,0x2cbce2206c7979c3,0x579c36028ea2206c,0x7388e1b1b436028b,0x511c362688e1b175,0x7386c758cde70d8d,0x20d8ba1b03a5d8cd,0x1b05e5d0d8062ea3,0x8cc3626c661b174]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_10 : LevelN true n3_T 5 n3_d5_10 := n3_g5 (decHints n3_P 212 [0x2dfbcd02df010df0,0xf02df221e010dfe0,0x12df65fbc22e02df,0x7112df212df1ebc1,0xdf7859f65fd02df8,0x59f612df512df412,0xfe02df275f1d75f2,0xf85f75f59fcb112d,0x85facb02dfcbcb75,0xcbcb4cf92fcbcb1d,0x12df1d212dff02df,0xb12dfa12df912df6,0x3c2d12df85fc12df,0xdf21fe12df2b02df,0x8122df2022df2f12,0x22df222df1d1d85f,0xf522df422df1d1d3,0x5f0e285fcb1d622d,0x88dbf822df722df0,0x61df561df7c02df7,0x1f0b822df7250df9,0xdf0bd02df7010df5,0xdf0e70b7a22df922,0xdf350df922dfb22,0xb3922dfe02df3335,0x2df3db22dff02dfd,0x2df79fd00df69fc2,0xf2d2f68f3032dff2,0xf65f002df0b7132d,0x32df332df70b232d,0xd95f2232df532df4,0xb112df102df295f3,0xb95f89f95f232dfd,0x3d89fd2f132dfdbd,0x2dfdbdbf0f1cdbdb,0xdf532df3d212df20,0x2dfa32df932df832,0xdfbbf2c32df89fb3,0x32df7cfd32df2132,0xf0b042df2f32df2e,0x242df142df3d3d89,0x42df99f342df3d3d,0x89fdb3d5]) (by decide +kernel)
def n3_d5_11 := decStates n3_I wBank 10 48 [0x101a3d3ce220427a,0x1e5e71102e3cbce2,0x3888049cde711013,0x28b6f3888051cde,0x216de711c4435888,0x110d6238884b11c4,0x38cde7110e719bce,0x2d0881096844084b,0x716d17110b622034,0x4cb22205c591102,0x20125b574442d888,0xcc442d8881c96c4,0x1bce0519e3311097,0x490aef388e0519e3,0x388e6779d6a2bbce,0x5b0baf3a4c5e8cde,0x709c3f79daf2dbce,0x79cdb37466f3a4c6,0x19b63379d6c36c66,0x19bced79ae3379ca,0x78cc4e27bce2713e,0x498ecf3a4c571385,0x59d9e7498ad19bce,0x3abceb615e3379cd,0x79d6c2ac66f3ad8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_11 : LevelN true n3_T 5 n3_d5_11 := n3_g5 (decHints n3_P 278 [0x22df88642df450df,0x50df8742df332dfa,0x50df842df432df70,0xf402df0b0b642df5,0x10df0b942df412d,0x42df8a42df512df7,0x302df7a9f2ba9f7b,0xa9f232df922df59f,0x842df742dfa9fa5f,0xfb42dfa42df942df,0x1df87ff3f2ba5f91,0x2df612df55f19fd8,0x42dfe42df532dfb2,0xdfa5f152df052dff,0xdf7352df850df252,0xf652df552df77452,0xdf952df852df752d,0x8c52df88b52dfa52,0xdf7787742dfd52df,0xdf842dff52df7e52,0xf950df162df78062,0x62df0e7852df262d,0x452df752df462df3,0xb062dfe52df952df,0x2dfb9f0b562df0b0,0x2df7a52df770b794,0x2df7b52dfa42df76,0x2df2bb42df2b0b86,0x2df8962df562dfc5,0x52dfa5f7b62df7a6,0xdf762dfb9ff52dfd,0xfe62dfd62df2bc62,0xba5f91f072dff62d,0xdfa9f3b95f375f33,0xb5f85f3272df3172,0xf13bf2fa5fc5f89f,0xa62df9f32df1f12d,0xae32df1022df1b5f,0xf6122df6c5fb62df,0x2dff2f962df9042d,0x3b962df0e32df0f1,0x62df342df222df0e,0x9f322dfb5f672dfd,0x772df410dfe62df9,0xff62df142df422df,0x22df242dfc5f872d,0x972df510df072df5,0xfc62df542df622df,0x12df602dff2fa72d,0x2df3b832dfc22df9,0xdf142df222df3be4,0x2df772df672dfc62,0x3b3ba72df972df87,0xfd72dfc72dfb72df,0x2df4e3bf72dfe72d,0xdf2d282df182df08,0x12dfa02df2d2d382,0xf2da32df69f2d2da,0x482df2debb5f052d,0xf082df682df582df,0x882df4d782df482d,0x4db12df702df4d4d,0xdf4d932df032df4d,0xfbc5f152]) (by decide +kernel)
def n3_d5_12 := decStates n3_I wBank 10 48 [0x1daf39c66f394675,0x9c5779daf29c66f,0x744e1bc662715de7,0x4aed7a4c5b5b1262,0x7a33498033724c23,0x466b624c7c5b1262,0x7126004bcb624c5c,0x24c5197233498a33,0x3d262d466d7a4c7a,0x8e768cd26028dcd,0x1cac9308e5e8cd26,0x1e65e4980a2f24c2,0x18222f24c5c17926,0x466b69752600cbc9,0x6d6c000bb19b625b,0x466b61b67c6bc002,0x4daf36cf4b61b65c,0x1b6051b9af36cb51,0x30b7199b6239da33,0xc6d5b0472bb5eb,0x4c66d7ad8798cd6c,0xcd6c028dad7ad85,0x608e5d8cd6c11ceb,0x5b00a2ead8239556,0x16c3ccba]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_12 : LevelN true n3_T 5 n3_d5_12 := n3_g5 (decHints n3_P 216 [0x82df982df182df4d,0x782df582df282dfa,0xfc82dfb82df982df,0xdfc12df802dfd82d,0xb32df79ff82dfe82,0x2df43ff2ff42df2b,0x2dff42df932dfa1,0xc32dff22dfd12df9,0xdf382df3b252df3b,0x2dfa82df882df682,0x192df092df3b3bb8,0xb492df392df292df,0x1592df100f6c34e3,0x3f792df13f692df1,0x3f0792df082df1e1,0x3f1e1df892df13f1,0x92df810df992df01,0xdf11810df810dfa,0x92df182df810df81,0x2df9992df692df6a,0xdfd92dfc92df69b9,0x2df1c9f1b92df282,0x9febb92dfa92df79,0xebeb2db5fc9fb5fc,0xad1dfebeb592df6c,0x11c9f2debeb9f1df,0xf592dfa4fbdf92df,0xf1a2df0a2df0e144,0x4f8662a2df627f52,0x6918f2a2dfa013f6,0x13f28fb50df0a2df,0xdfd9f710df3a2df0,0xf710df11710df710,0x2df9d9f482df710d,0xf6696e9f410df63a,0xdfe9f582df66a2d,0x9fd9feb33c50dfc5,0xdf7a2df1ccf2c33e,0xf8a2dfa63a2df692,0x782df6aaa2df9a2d,0x92df1ba2df18a2df,0xba2dffb8a2dfd9f7,0xbfb4dc5fba2dfc5f,0x2df2cfbfb8bf82ff,0x1ba2df4dfbfb7a]) (by decide +kernel)
def n3_d5_13 := decStates n3_I wBank 10 48 [0x756c0bcbab61005d,0xb719a4e5e5b0062,0x46796bc012dc66d8,0xdad7946598cdaf2,0x4ca311ceb1994605,0x1907a8cdaf418f51,0x4c66d7a98798cdaf,0x6bc0935c66d79207,0x39ce336bc0a35c66,0x29b5e2396e336bc4,0x316daf028b6d788e,0x170b6d7a0c5a6bd0,0x7a985b6bcc82d35e,0x6bc632db5ea6165a,0x5b5e1c96daf240b2,0xcc47028ced78125,0x3c66b513e334909f,0x2e80a2e88e050066,0x21745d49047028ce,0x15d2411c9e5d0f52,0x18ce9208e4749047,0x19c82028bc238140,0x72d4411796a11c0a,0x8e575a847279043,0x16a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_13 : LevelN true n3_T 5 n3_d5_13 := n3_g5 (decHints n3_P 240 [0xdf5e1dfd8fca2df1,0xdfda2df13cf117a2,0x6e8f6892df61fea2,0xdfada2df69b1df86,0xdf6992dfaacfd50,0xb2df66a6fa2df51,0xe50dffa2df982df6,0xdfa92dffb33e50df,0xdf1b2dff50df3fa2,0x92b2df990b2df9a2,0x3b2df410df6aa2df,0xf6a2dfc92df1b2df,0x92dfa4b2dfaa060d,0x2df95b2df510df6d,0xfe9fb92df6d5f66b,0xff2fd5ffa2df8a2d,0xb2df2b2df2bf2fd5,0xb2df4b2df58ff7f3,0xb2df43faf1df8cf5,0x160df8b2dfd5f2b6,0x2dfab2df669b2df6,0xb2dfdb2dfcb2dfbb,0xc2df90c2dffb2dfe,0xf692b2dfc82df991,0x2df66963c2df2c2d,0x2df3b2dfd82df64c,0x2df6260df5c2dfcb,0xc2dfeb2dfdb2df9b,0xe5f6c2df664c2df3,0x4b2dfe82dfaa03fa,0x66a6fb2dfa9c2df6,0x5b2dff82df60c2df,0xb2df2b03f1c2df2b,0x3bd5f3ba2df3c9f6,0x3cc2df371f3ac2df,0x2dfac2df172dfc0f,0xc2df0dc2df3c0fdc,0x1d2df0d2dffc2dfe,0x2d2dfac2df172df4,0x32d2df4d2df3d2df,0x2df308f33d2dfb0f,0xdf0e3c0f6d2df35d,0xdf360df4d2df3ec2,0xd2df1e360df33360,0x2df71f272df78f37,0xd2df08d2df378f8d,0xcd2dfbd2dfad2df9,0xdfdd2df71f272df4,0xbf3dd2dffd2dfed2,0x9cf3ed2dff]) (by decide +kernel)
def n3_d5_14 := decStates n3_I wBank 10 14 [0x3c4e0289eb508e47,0x4ae2701457138472,0x1c4e11c0a3389c23,0xce2708e471380a2,0x5847028ce2384405,0x146711c2f028ce8,0x1cbcb108e5d57047,0x2382]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5_14 : LevelN true n3_T 5 n3_d5_14 := n3_g5 (decHints n3_P 70 [0xf0e31e2df30e2df3,0x460df33fd2df9d2d,0x2e460df378f460df,0x34e2df3e2df2e2df,0x7e2df6e2df5e2df3,0x2df39e2df38e2df3,0xce2dfbe2df0e3bae,0xbfe2dfee2dfde2df,0x2df1f2df0f2df4e3,0xf2df5d2df3f2df2f,0x7f2df6f2df5f2df4,0xf2df3b8f2df0e2df,0xdf312faf2df3e3b9,0xdf6d2df5d2df3bf2,0x2df3df2df30cfcf2,0xf2dfbf2df1e2df0e,0xd]) (by decide +kernel)
def n3_d5 : List (List Nat) := ((((n3_d5_0 ++ n3_d5_1) ++ (n3_d5_2 ++ n3_d5_3)) ++ ((n3_d5_4 ++ n3_d5_5) ++ (n3_d5_6 ++ n3_d5_7))) ++ (((n3_d5_8 ++ n3_d5_9) ++ (n3_d5_10 ++ n3_d5_11)) ++ ((n3_d5_12 ++ n3_d5_13) ++ n3_d5_14)))
theorem n3_l5 : LevelN true n3_T 5 n3_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n3_l5_0 n3_l5_1) (LevelN_append n3_l5_2 n3_l5_3)) (LevelN_append (LevelN_append n3_l5_4 n3_l5_5) (LevelN_append n3_l5_6 n3_l5_7))) (LevelN_append (LevelN_append (LevelN_append n3_l5_8 n3_l5_9) (LevelN_append n3_l5_10 n3_l5_11)) (LevelN_append (LevelN_append n3_l5_12 n3_l5_13) n3_l5_14)))
def n3_x5 := toC16 n3_d5
set_option maxHeartbeats 0 in
theorem n3_len5 : 686 = n3_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n3_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 686) (nx := n3_x5) hs n3_cfg n3_l5 n3_len5 rfl
def n3_d6_0 := decStates n3_I wBank 10 48 [0x7d1544cbe8a8465e,0x62e1fc5c8a97d131,0x622f8063f454032f,0x691a2a5e3887e8a9,0x5f79d152bbce8a97,0x72fa2a0517e33454,0x119751511cae8a88,0x708c222fac23d584,0xac7f158465f0887,0xcbe000fc23000bf,0x460297a0a1fc141,0x7de708caef38465f,0x4be118145f8cc232,0xa5e11c232b88e11,0x4bb1ea465d975230,0x7f0d2465f48d132f,0x66b17d23088bf0d0,0x5f79d232f9ac3f48,0x22fc669193e3348c,0x2393d2311cbe9181,0x48c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l6_0 : LevelN true n3_T 6 n3_d6_0 := n3_g6 (decHints n3_P 898 [0xc7b0040f40fcc4e5,0x6b70f0040f40f55d,0x6f0ec41b3c40f40f,0x5d5c4c80f4fc40f1,0x20df63f290f2e288,0xb0df420df73f2e4,0xf1e420df04c4a1f,0x26f0b1f80f70f0da,0xf8b0df07b0df08b,0xdf660df110036f4,0x93f0e183f170f166,0xe1660df660df1e19,0xe660df2e15af4af0,0x1f2e660df7af6af0,0x3f02e1a3f9af8afc,0xdfb1f6b25b2b1f4a,0x60df2e4c3fb3f5c0,0xdf441b1f2d1f1e7,0xdf49b6b4760df76,0x1fe1f0c6d760df76,0xc0df4c0e07b102ff,0xe860df5e056f46f5,0xdf860df24c00111,0x860df860df0086,0xc0fb0f860df860df,0x960df557b9b9ab8b,0xf9b83f26f00960df,0xdf960dfd3f1e546,0xf00e3f7b12faaf96,0x6c7d22f960df960d,0xc0b0fc1f44229d8d,0x4ff3f40f1c03c2e,0x2a60dfa60df0e23c,0x56f6d8af36f06d0e,0x2f22a60dfa60df22,0xa60dfa60df222f03,0xf004f66fa60df7c2,0x8c014f08b7d00ca0,0xf9af25b220e4040f,0x1b0e1f0d07b19cc0,0xe086f176f9c04f6c,0xfb60df0e01b204f0,0xff1fb3fa3f5cb60d,0xd0b60dfb60df0002,0xb60dfb60df009d8,0x1e5ccb60dfb60df0,0xb6fa6f96f001e10f,0x5cc10f10f5bafc6f,0xd6f24f10f10fad1e,0x3e10f5e52e10f2e5,0x42f1f0df0f0df1e5,0xcafe6f5e10f3f0df,0xbd117f07f34ff6f,0xdcd27f96f07b144f,0xc60df37f0daf3e0d,0xc60df002cd147f1e,0x60dfd0f007bc60df,0x54f27fa6f4c60dfc,0x30df2252f6b057f2,0xdf330df3e4330df3,0xe0f3e330df1e4330,0xe0f264f77feaf67f,0xffaf0ac054f12e4,0xf1bf54fb6f100bf4,0xdf2bf187f2e199f0,0xfd60df211df2ed60,0x1ed60df454f0ed97,0x1bfcd4c6f2dcbbfd,0xdf22a7f223bf01f0,0xb7f2e2dc530df530,0x30df530dfc7f1e28,0xf44223e530df1e25,0x1f74f0cdd7fc11d,0x6bf5ff5f55d0f6b8,0x5121df021dff11df,0xfd0f00f5ff5fad3e,0x2ff5ff5fc7f3bf57,0x6f211f72f4bfe7f6,0xf40f21f03c01f44e,0xaf224f0e23c94f84,0x21df4f60dff60dfc,0xdff60df22fde0fa,0xdf62f2282f0e2f6,0xf60dff7f2f60dff6,0x67ff6f1094fd21df,0xf0ace7f1100c11df,0x26b2040f08f0e21d,0x7f011005bf34f42,0x4f4bf1bbd0d7feaf,0xf0e01b0bb0e05bf9,0x70df070df17f0d6,0xe0a7fbb64f77f52f,0x70df00294f131df0,0xf11f72f0e0070df0,0x70df00070df070d,0xdf170df2e5070df,0xdf28f3e518f9b17,0xf00d0fa4f170df17,0xb4f00f170df170d,0x8f20f20f5731df0e,0x31df831df1e20f52,0xf20f20f00d4fc4f9,0x5e4f38f028f0e5d3,0x31dfe31df3e20f1e,0xf2e5141df041dff,0x241df5e20f5e52e2,0x1df541df48f341df,0xf941df07bf06bf64,0xf58f831df208bf23,0x7f58f931df1a4fa1,0x1e1c41df0abaaf44,0xe112f1b30dfb30df,0xdfa4f2e19d41df0,0xeb30df1e1b30dfb3,0x411f4fe41df47f03,0xd0f2151df09bf24,0x40e19b131f47fc4f,0x51dfe3f31fa1fd4f,0xbf22a1f1e23f5e43,0x23f4423f23f1e41a,0xcbfbbfabf551df1e,0x1df0022241df268f,0xf022f7bf0551dfe4,0xdf10a51df23f951d,0xb51df0ab00f4341,0xe100f05f23fc51df,0xdf270df48f138f0,0x11e51df4abfa0f27,0x1df17d270df270df,0xf270df270df1e1f5,0x270df161df1061d,0xdf541df4119b105f,0x41df09bf220e0261,0xf05fb4f8dcbff4f6,0x61df0e00d1e0261d,0xf0e4f0e0b4f105f3,0xdf0d370df370df6b,0x68fbbf351dfc41,0x9d6c0370df370df,0xdf00370df370df0,0x370df37]) (by decide +kernel)
def n3_d6_1 := decStates n3_I wBank 10 48 [0x7dee014be028065f,0x52f80a0017dee1,0x3ef380a5f7b07ef6,0x25f8cc0527c66029,0x52788e0297c0a01,0x6ac97d5b0c0ba238,0x3f8c55b2fab23f56,0x70187ead80c5f8c4,0x56cba550fd5b2a8b,0x3ab65779d5b2fad2,0x56c0a2fc66ad97de,0x72b62395d5b11cbe,0x5e5f46c7c8d8605,0x7e2c0c0be178fc30,0x4011f8600097e2c1,0x82ebfa3f7f4302f,0x61815de70c0be180,0x30028bf198605f79,0x4238605711c302f8,0x4174831f2d24197,0x5a4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l6_1 : LevelN true n3_T 6 n3_d6_1 := n3_g6 (decHints n3_P 888 [0xfd1f561df9b1dbf1,0x11df2ed561df661d,0x70df00761dfd0f0f,0xdf470df3e0470df4,0xed13e470df3e0470,0xf400e2961df861df,0xc61dff5fb61df0eb,0x18fe61dfd61dfed4,0x1df74f0d61dfd1f0,0x71dff5ff61df002,0xdf570df22171df00,0xf1e28271df1e2570,0xdf570df218f121d,0x2471df371df2e257,0xdf571df2e570df0e,0xe24d1f0e570df671,0x71df871df0771df2,0xfd6d0771dfa71df9,0xf5fb71df062f74f0,0x971df861df0c71df,0x71df0ebf100f1144,0xf15ff5fe71df0d,0xf0c670df670df0e1,0xc871df171df761d,0x7f1670df670df3e1,0x70df670df0e1fbfe,0x5f0670df41f178f6,0xa71df961df11441,0xfbbf1f2381df1dbf,0x1df15f0b4f72f0d0,0xdf0e0b4f481df238,0xe1f661df770df770,0xcf771dfe61df02f,0xdf770df00115f0e0,0x70df11f4bf0e0770,0xdf770df00770df7,0x2e870df1cf1e577,0x1e870df5588f51f0,0xdf092f98f2c2cf00,0x81df53fe81df4d81,0x2291dfa8f091df4f,0xdf0491df391df2e,0xdf0b0bb8fa70dfa7,0xfa70df691df2ea70,0xdf0a8f4891df791d,0xa2f991dfa70dfa70,0x2f091df2cf0b91df,0xf91df0c8fd91df0b,0x70df11000a1df53f,0xdf1a1df0e1b70dfb,0xb70dfb70df2e12a1,0x1df0e13a1df12cf1,0x1df0eb70df1e1a4a,0xdf2eb70df6a1df5a,0xe13cfd8f8a1df7a1,0x2ba1df2b2f43cf02,0x4da1dfca1dfb2f2c,0xf1ec70df4ea1df1e,0xc70df441b2f2fa1d,0xf61fc2f425f2c41e,0xf0e051f1f8f35fe8,0xb1df6b1dfca1dfa8,0xf00111ed70df5e07,0xf00d70dfd70df2a8,0xd70df00d70dfd70d,0x59b1df8b1dfd70df,0xe70dfe70df0d2f2e,0xdf51f25fa09fc8f,0xdfd91df00e70dfe7,0xe70df6b1df25f3a1,0xfdb1dfcb1dfe70df,0xf0c1df19f004cf51,0x1df03c1df5cf1c1d,0x8b1df7a1df44224c,0x1df53f98f2e81df0,0xdff70df1e229f5c,0x70df298f7c1df2f7,0x1df0c2f0e2f70dff,0xf7b1dfc2f8a1df0a,0x8c1df22f70dff70d,0xf9c1dff70df219f0,0x1f991df0ac1df029,0xbc1df0c8f0c1df06,0xf2ba1df220e4053f,0x51f1cc1df9b1dfd8,0x1c1df92f0e8fa2f0,0xc1df16cfcc1df29f,0x80df1e0229f0e0e,0x80df092f00080df,0x1df3cf291df080df,0xdf080dff8f35fda,0xdf003c1df5cf008,0x1f51cf0e0080df08,0xf0d1dffc1df001e8,0xf53d1df2d1df1d1d,0xf4d1df1e51cf1e81,0x1e53e81f1e57cf39,0xf9d1df8d1df7d1df,0xe81f5e53e81fad1d,0xcfdd1dfcd1df8cf5,0x1df110e1dffd1df9,0xf51ffc1df01acf1e,0x5e1df2e0bcf3e1d,0xcf1e180df0dcfccf,0xf1e180df002bcf1e,0x1df0d1df4e2f0051,0x2c0be1df2ae1df3e,0x40df640df22ce1df,0xe4640df640df1e46,0x1dfde1df3e640df3,0xf1df0f1dffe1dfee,0xae1df12e4de1df21,0xf870dffcf2f1df00,0xae1df1d1df104f1d,0xdf16f1df2e15f1df,0xe280dfaa8f1df7f1,0xaf1df280df9f1df2,0x80df4ae1df0bf1df,0xd1df245fcf1df1e2,0x9f05f1dfbcf488f2,0xf22002df22ff1df4,0x40df1e2840df840d,0x2df2e288f840df8,0x840df202df1e20b1,0x402df302df44223e,0x2f2c0b49f55f0bcf,0x602df2c06f06f55e,0x1df3e5802df702df,0x1dfe2f0006f06f4d,0xf06f202dfff1dfbe,0x2dfa02df902df06,0x48cf2d02dfc02dfb,0xdf98f49f0e02df4,0x239f2265ff02df87,0xdf480df298fcd1df,0xdfde1df112df4480,0x2480df480df22cf1,0x2480df480df212df,0x80df902df2259f0e,0xdd1df1065f412df4,0xdf1100302dfee1df,0x2df0fcfa02df0512,0xcf4222c20870df61,0xdffd1df0110075f9,0xf92facf0402dffe1,0x45f0e075f65fb02d,0x92f0e1df07cf0e0,0xfce1df580df580df,0x2df45f1f1df0f1d,0xdf00265f85f0e00,0xdf580df00580df58,0xd02dfc02df0e0580,0x2df0e0580df580df,0xf5a12df30f30f591,0xdfc12dfb12df1e30,0x30f30f00e12dfd12,0x12df0a12df0e5d2f,0xdf3e30f1e5022dff,0x2df322df222df122,0x30f5e52e30f2e542,0x22df622df522df5e,0xa22df922df822df7,0x25f680df680df2e5,0xdf0a12df2e5b22df,0xf00e2fc22df1e680,0x79f69]) (by decide +kernel)
def n3_d6_2 := decStates n3_I wBank 10 48 [0x7e225a4beb4ab25f,0x49e2fad21797e221,0x3ef3ad25f2787eb4,0x45f8cd6927c66b49,0x4727ad22397d6902,0x60417c08018beb48,0x5f020012fbde3f7b,0x7020bef50fdea020,0x198104f8cc082fbc,0x711c082f8140417e,0x2f3ce8997c470209,0x48fde70a4bf0cbce,0x17c291f3ce149782,0x58bf10bce5d79d59,0x3ce1b174361fbce1,0x83b79c442d86c3d,0x5e7028aef38145f1,0x3ef388e4f79c472f,0x6578cde727c66f39,0x261fc669317e3379,0x8cd262f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l6_2 : LevelN true n3_T 6 n3_d6_2 := n3_g6 (decHints n3_P 993 [0x2df0b12df2f22df0,0x232df0132df33f03,0xc22dfc12df1891df,0x9fcb1df4ecf232df,0xfe40df1e1332df00,0x40dfe40df1e1e40d,0xa432df0e1db1df1e,0x3ee40dfc22df2e1,0xe41195f532dfecf,0xd12df02832df289f,0x125f1932dfecfe2f,0x2df891dfe12df40e,0x33f5e4a32df4cf93,0x41b32df22891df1e,0xf33f33f441e33f1e,0xdfd32dfb32dfc32d,0xf0522df2f32dfe32,0x2df532df0022042d,0xdf33f19f032df0c3,0x4242df622df10142,0x33f342df009f69f4,0x722dff12df0e199f,0x42df780df780df11,0x780df780df169f15,0x642df4b32df991df,0x10c1df780df780df,0xdf842df1e1742df,0x2df41125f199f078,0x32df220e0942df82,0xfe32df95f922df08,0x1e0942df99f79f5c,0x199fa42df0e0a2f,0xdf00a22df022df0e,0xdf079f00880df880,0x332dfa2f880df880,0xff32dfd32dfa32df,0xf1c1df0880df880d,0x880df880df003c1d,0x1dfa9f25f1b42df1,0xdf2bf1dfa9fa5ffa,0xdf00e42dfe2f0602,0x980df3e0980df980,0x13e980df3e0980df,0x2052dff42dfbf1df,0xf252df152df4400e,0x2dfbf1df4352df06,0x1df0b22df552df45,0x5f0652df0452dffa,0x752df06f702df5,0x80dfa80df22852df,0xe2a52df952df2e2a,0xdf1e2a80dfa80df0,0x2df802df1e20bb52,0xfc52df2ea80df2b2,0xfa1df0ea80dfd52d,0xff52df0e52df2e24,0xf0e52df162df062d,0x5f0262df0cf1dfc2,0xf0362df06f902df5,0x2df1144062dff42d,0x2df0252df169f046,0xdf169f11b9f06f56,0xe42df61fb80dfb80,0x3e161ff52df852df,0x1762dfb80dfb80df,0xa02df1b80dfb80df,0xdf962df0e1862df,0xf052df1144b9f0b8,0xa62df1b42df0162d,0xc02df0e2f45f35f2,0x2df2a62dfb9f079f,0xdfc80df079f00b6,0x552dff8fe8fa5fc8,0xb9f0e0c62dfe52df,0xf00c80dfc80df001,0x2df0e0c80dfc80d,0xc80dfc80dfd02dfb,0xdf0e62df8d62df28,0xff62df25d2b0f551,0x450df0d072df420d,0x2df172df2e2450df,0xfb5f2e450df0e227,0x8284f2f2e450dfc5,0x2df772df220672df,0x5d26d0672dff2f87,0xf8972df282f32f22,0xe82e25db72dfa72d,0xec1e82e20e020e41,0xf88274f27bf201f2,0xdf0e288b72dfc72d,0xdf2e72df8882fd72,0x2df182df082dff72,0x2df7c1df2382df28,0x8582df482df2e821,0x82df782df682df0e,0xb82dfa82df982df8,0xf882df682dfc82df,0xdf3e8e82df22d82d,0x92df271df01f2f82,0x4c1df3e8b7f74f20,0x2df2042df2e02df2,0x292df192df6e8226,0x2a82df982df782df,0xf0b0be72df2392df,0x28b1dfc32df0492d,0xa2f592dfa70dfb8f,0x2df2e2550df550df,0xe550df0e2082dff7,0x550df792df692df2,0x2df0b20b4892df2e,0xfb92dfa92df22099,0xf22c2f0992df892d,0x9f8c1df22b8f182d,0x1e2d92dfc92df0b5,0x20e020e41e0b2b8f,0x249f2e81df3e0b2e,0x2dfc9f255f2032df,0x9ff92df0e20b0bd9,0x172df2f62df0b0b5,0xf282df972df272df,0xdf2e0bf7f7c2382d,0xa2df0e0b1a2df0a2,0xa2dfe9fd9f3a2df2,0x2a2df8a2df7a2df6,0xbaa2df229a2dfd9f,0x52df49f2ba2df3e0,0xb102df55f2ca2dfb,0x2951df221f21c3e0,0xfda2df6e0b2b71df,0xa2dfe9f3a2dfea2d,0x1b2df0b2dffa2df6,0x50f3b2df0e82b2df,0x72dfc5fb5f7072df,0xf66f7582df482dfa,0xf692df7592dfd21d,0xdf0a2dfc92df792d,0xdf412df9c1df71a2,0xd5f6b2df5b2df4b2,0xfab2df9b2df8b2df,0xdfbb2df6b2df4b2d,0xfeb2dfdb2df77cb2,0x1c2df770c2dffb2d,0xf0e50f3c2df2c2df,0x7f3f1e70e50f4c2d,0x7c71df7a51df784f,0x42df7f02df75c1df,0x5c2df50f7362df71,0x2dfd5f5b2df6c2df,0x3a2df4782df42b8b,0xd03fe5f4b5b2df4b,0xafac2dfc2f9c2df6,0x2f0af0af2be5f2e0,0x92df0af0af682dff,0x3f4b2df0af2a2df8,0x9f0982df02b4b4b0,0x1f03f71f4bd5f4be,0xd91f91f2b71f0e9,0xf882dfb72df672df,0x91f91f94f04fa82d,0xd9fd92df992dfa2f,0xe91f65f29f6a2df,0x91f91f8b2df6b2df,0x2df192df14b4b03f,0x92dc2dfda2df12cc,0xfc2df8ec2df5c2df,0x2dfa0f2b2b71fe5f,0x92dfb82dfc72df77,0xf2b2b1d2df0d2df2,0xa2dfc9fa92df991d,0x3d2df2d2dfea2df7,0xdf6c2df9b2df0e2b,0x5d2df1afe5f2b4d2,0x71f91f7d2df6d2df,0xdfc82df872df2b2b,0xffdad2df9d2df8d2,0x2dfb92df2b2bbd2d,0xd2dfdd2dfcd2df8a,0x2df2bfd2dfcf1dfe,0x2b1e2df0e2df2bab,0x2df2e2df43f71f2b,0xc1e5f0af4e2df3e,0xdf1f0f1fbff51df0,0xf7e2df96e2df15e2,0x4410e0111e92e1f0,0xf1ab1ac18b1e91e1,0x97e2df8d2df991eb,0x990e18e2dff51df9,0xf9e2df762df542df,0x1ce2df1be2dfae2d,0x2df0e9ee2dfde2df,0xf0d2df2e90f2dffe,0xdf2f2df1f2df9d2d,0x2df4f2df2f2df3f2,0x1f2df5f]) (by decide +kernel)
def n3_d6_3 := decStates n3_I wBank 10 31 [0x365e8cc002fa4c3e,0x56c1fc66b617e333,0x12fad83d8cd6c2e,0x6d796e3328cbb198,0x4f8cc0a2fb5e3b8c,0x72bc662397e33028,0x517c0a00cbf1988,0x7028062fa483f490,0x28beb50fd6a028b,0x38145711c0a2788e,0x11c222f88e0511c4,0x3cbe8b0fd1611cbe,0x2b83f570472f88e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l6_3 : LevelN true n3_T 6 n3_d6_3 := n3_g6 (decHints n3_P 633 [0xb3e97f2df116f2df,0x3fab18f2dfd41df8,0x1ac1df3e919f2df9,0x62df1242df1512df,0x9ad2dfcc2df5e914,0x94f2df3f2df5f2df,0x61dfbf2df9af2df1,0xf1cf2df1f0f067f8,0xf50dfbbd60dfdf2d,0xff50df990e1f50df,0xf2dfef2df0e1f50d,0x3df0ef50df2e1f,0xd2df2ef50df103df,0x303df203dfbd2df1,0xe2df203df4303df0,0x62df742df061f119,0xdfa403df18f1df18,0xea18f1dfaa5e1503,0x1c8f1ea4410e0111,0xdf1252df109f1fcf,0xf061dfaa503dfcd2,0xe2dfae2df5e2df78,0x2dfef2df1cf2df1b,0xe1603df742dfaaff,0xea803df703df0ea0,0x903dfdd2df2d2df2,0xfa03dfb03dfa03df,0xdf903dfd03dfc03d,0x14f3ea1f03df1e03,0x1df1b51df1e21df1,0xdf432dfc8f3ea1d7,0x13df4a1df09f1013,0xaed2dfdc2df5ea11,0x1c03dfb03dfd03df,0x42df313dfaa213df,0x1df1ce2df0ee1dff,0x45f280df413df18f,0xfaa0e1060df060df,0xe2df0e1060df060d,0xe060df2e1ee2dfd,0xe060df613df513df,0x713dffd2df3d2df2,0x13df4813df0813df,0x161dfa13df913df7,0x2dffe2df6e2df41f,0xdf003df6df2df60f,0x2dfc13dfb13df103,0x3df403df962df84,0x3df6413df6803df7,0x9d13df60f613df51,0x13df0e2df4d2df0e,0xf13df023dff13dfe,0x6e13df223df123df,0x3df6423df323df1e,0xf608f68c623df652,0x723df6e71df6c51d,0x23df6923df6823df,0x2df6612df6bc1dfa,0xf60f60f6562df634,0xf9c23df0e60fb23d,0x23df60f1e2dfec2d,0x2df2b123df023df2,0x4b223df4d03df45f,0xfe23df0c4bf9fe5f,0xe5f1af1aff23df61,0x3df1f2df2e1af2b,0x13df903df1af1af2,0x4bf9f4b1afe13df7,0xdf0b03df03f2df2b,0x71f4bf9f71f4b023,0x2df15f05f2e43f2b,0xdfbb4f2df2f2df7e,0xfb9f99f43f43f303,0x5fc03dfa03df503d,0xf13df0e43f813df4,0xf9f4b43f43f123df,0xdc3f49afa71df04b,0x2df4c3f0033df0c6,0x3df133df4e23df9c,0xdf4333df3e4c3f23,0xe40e21e290df433,0x5b290df290df4411,0xf290df290dfdbf44,0xdf533dfe23df9c2d,0x8f162df0733df633,0x3df61fc2fea1df4d,0xdfac2df4ea1df083,0xe4a33df933df4f23,0xdf0e4c33dfb33df2,0xdf4ea1df390df390,0xdf110e40e21e390,0xdf44ba1df390df39,0x3dff23dfac2dfb42,0xc2dff33dfe33dfd3,0x43df043dff9f03ff,0x8f533dfe1f7d2df1,0x91f03f4b4bd33dfe,0x5bf39c4b4b1aff9f,0xb375f3cc1df4b4b3,0x2df343df243df1e4,0x3df35f633dff1f4e,0xf03f43ff9f4b4be3,0x81df3261df4b4b0a,0x62df3942df4b4b33,0x543df443df1e4b3a,0xf3302f033df643df,0x8f833df733df233d,0xe4bf33dfa33df33f,0x3df843df33743df3,0x1e31e4ba43df3394,0x7ff4fb43df009e4b,0x743df0cf86fdd0d,0xdf131df00dbb00dd,0xdf2e0dd843df361,0xdf0e00e211001e49,0xf09bfbd0490df490,0xc43df00490df490d,0xc1dfdcf0402df95f,0xdcf0943dfc62dfe,0xa42df85f0a2f45f0,0xdf590df3e0a43df,0x1001e590df0dcf59,0x590df590df00e21,0x832dfacf]) (by decide +kernel)
def n3_d6 : List (List Nat) := ((n3_d6_0 ++ n3_d6_1) ++ (n3_d6_2 ++ n3_d6_3))
theorem n3_l6 : LevelN true n3_T 6 n3_d6 := (LevelN_append (LevelN_append n3_l6_0 n3_l6_1) (LevelN_append n3_l6_2 n3_l6_3))
def n3_x6 := toC16 n3_d6
set_option maxHeartbeats 0 in
theorem n3_len6 : 175 = n3_d6.length := by decide +kernel
def n3_d7_0 := decStates n3_I wBank 10 12 [0x7e918fc231fa2a3f,0x11f8603f56c7e028,0xcc7ef38fc081fad,0x8e3f0287f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l7_0 : LevelN true n3_T 7 n3_d7_0 := levelStep_fast (nl := 175) (nx := n3_x6) (decHints n3_P 569 [0xe05e690df6e5cc5,0xfec1b3c6b70fdc7b,0xc1e52e690df4e516,0x2e690df2e5fc0e5c,0xc4c80f5e690df5e5,0xf7e5cc563f90f5d5,0x5e790df0b0df573,0x26fb1f0da0fa1f0e,0xf4e58b0df7b0df8b,0x536f6e5cc52e790d,0x790df5e52e790df5,0xaf5af4af93f83f5e,0xf58af7e5c1f57af6,0x5bdca3f5e890df9a,0x1fc3fa0fb3f5c0df,0xe5fc52e890df7e5d,0xe52e890df0e5c1f5,0x1f0c6d9b5e890df5,0xdf6e5c1f502ff1fe,0xb0f56f1b46f5e990,0xdf7e5d3fab8bc0f,0x5c1f5536f1e52e99,0x90df5e52e990df3e,0xd22fe3f12faaf5e9,0x8d6e52e53fce56c7,0xf3f1c9d0e05e53f5,0x3f14f66f7c32f04f,0x1e58c0e58d1e53e5,0x96f86f76f9c5e53f,0xbaf5c6f6e5b6fa6f,0xad0e05ea90df58d5,0x1f0df0f0dfd6f24f,0xdf4e5e6f3f0df42f,0x52ea90df6e52ea90,0x5ea90df0caf6e58d,0x4fbd17f07f34ff6f,0x90df6e5cd27f5e54,0x5eb90df5dd6e52eb,0x4fd0f47f37f1cdaf,0xeb90df1e557f54f2,0xb90df00dd5e58c52,0x7feaf67fe0f52f5e,0xec90df5dd6e564f7,0x2f1bf0bffaf7cac5,0xec90df7e587ff0f4,0xaf1e52ec90df6e52,0xf5ec90df2e5dd55c,0xbbfded97f211df2b,0xf22dc01f3e50f1e2,0x11dfc7fb7fa7f53b,0x293f83f24c80f22c,0xcd7f3e50f2aaf29b,0x21dff11df574f221,0x76f9c2262f121df0,0x22bf252f234ff6f2,0x9e50f4bfe7f5e50f,0xf84f21f2af11f72f,0x72f82fa21df94f3a,0xe60f1e184f21f11f,0x12f10c6d14af15c3,0x21dfd21dff7f1e3f,0x1df118b5bf1108fe,0x107f186f3e60f513,0x197f211df167fe0f,0x4f1100fa4f28f18f,0xe60f5731df1142fb,0x5e60f931df831df9,0x4fc4f82fa21df94f,0xe4f3af38fe4f38fd,0x1be31dfd4f2afc4f,0x1df041dff31df1e4,0x41df241df1e47c14,0xf50f11f72f5e2af3,0x3e2af1e460fd4fc4,0xf422f4e1f45af45d,0x4eaf417f496f3e2a,0x4f11f72f5e2af4ed,0x41df541df48fd4fc,0x1df1e0a0f7bf6bf6,0xdf1e024f58f8bf94,0x38f5e3afd41dfc41,0x50f84f21f60fe4f,0xaf063f90f3e3af1e,0x6c7d002ff1f07af6,0xfbd0b6fa6f3e3af0,0xf0bbfd064f77f044,0xe4f38f84f21f9e3a,0x6bf641df541df48f]) n3_cfg n3_l6 n3_len6 rfl (by decide +kernel)
def n3_d7 : List (List Nat) := n3_d7_0
theorem n3_l7 : LevelN true n3_T 7 n3_d7 := n3_l7_0
def n3_x7 := toC16 n3_d7
set_option maxHeartbeats 0 in
theorem n3_len7 : 12 = n3_d7.length := by decide +kernel
def n3_d8_0 := decStates n3_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l8_0 : LevelN true n3_T 8 n3_d8_0 := levelStep_fast (nl := 12) (nx := n3_x7) (decHints n3_P 28 [0x57b5cc3e320df1e5,0x6b3e320df570f5dc,0xe320df5ec51b53c5,0x4c80ffc16f5]) n3_cfg n3_l7 n3_len7 rfl (by decide +kernel)
def n3_d8 : List (List Nat) := n3_d8_0
theorem n3_l8 : LevelN true n3_T 8 n3_d8 := n3_l8_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 9 := lowSearch n3_B n3_l8 (by decide +kernel)

def n4_T : Nat := 0x5400000044ee0eee
def n4_R : List Nat := [0,1,2,3,4,5]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,9,25),(5,1,33)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0x3333333333333333,9,[2,4,3,5,0],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n4_B n3_B n3_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[1,2,3,5,6,7,9,10,11,17,18,19,21,22,23,26,30,58,60,62],[0,4,8,12,13,14,15,16,20,24,25,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x4000000,0x40000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n4_QM : List Nat := [1,0x10,0x100,0x1000,0x2000,0x4000,0x8000,0x10000,0x100000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 0xfffffffffff 20 44 0x100000000000 0x100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
def n4_d9_0 := decStates n4_I wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l9_0 : LevelN true n4_T 9 n4_d9_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x30fe0]) n4_cfg (LevelN_nil true n4_T 8) rfl rfl (by decide +kernel)
def n4_d9 : List (List Nat) := n4_d9_0
theorem n4_l9 : LevelN true n4_T 9 n4_d9 := n4_l9_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 10 := lowSearch n4_B n4_l9 (by decide +kernel)

def raw : Nat := 12393906173367152913
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [9]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n4_T) (V := 12) (p0 := 0) (p1 := 2) (p2 := 14) (p3 := 30)
    (by decide +kernel) (by decide +kernel) n4_B n4_L h hlt

end PEqualNP.Outside.V_meta_132926__k12

theorem PEqualNP.Outside.V_meta_132926__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12393906173367152913 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12393906173367152913 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_132926__k12.upper, PEqualNP.Outside.V_meta_132926__k12.lower⟩
