import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128894__k12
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 18446744069414584320
def w2 : Nat := 14757395258967641292
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18446462603027742720
def w6 : Nat := 18446727516610621680
def w7 : Nat := 18442521884633399280
def w8 : Nat := 187647121205930
def w9 : Nat := 18085043209519168250
def w10 : Nat := 12297818344407081120
def w11 : Nat := 723401728380766730
def w12 : Nat := 9838263505978427528
def w13 : Nat := 12297829379609722880
def w14 : Nat := 4919131752989213764
def w15 : Nat := 4919131755279862988
def w16 : Nat := 17361652519204354810
def w17 : Nat := 18422818335600213760
def w18 : Nat := 11038065953290
def w19 : Nat := 1085102592318504960
def w20 : Nat := 6148914689804861440
def w21 : Nat := 13527612317570695168
def w22 : Nat := 17216961134889585868
def w23 : Nat := 3689348813882916864
def w24 : Nat := 5787213827046133840
def w25 : Nat := 868082074056920076
def w26 : Nat := 18085043209350738160
def w27 : Nat := 13889313185112837324
def w28 : Nat := 2459565876494606882
def w29 : Nat := 275951648832250
def w30 : Nat := 11574427654092267680
def w31 : Nat := 14974415777431342284
def w32 : Nat := 18446537661876225092
def w33 : Nat := 18229723555195321596
def w34 : Nat := 17216961135462248174
def w35 : Nat := 6147507294877799760
def w36 : Nat := 14757395255531667456
def w37 : Nat := 1083695196211777280
def w38 : Nat := 17651002172490708212
def w39 : Nat := 18446639212082995360
def w40 : Nat := 18446556426588323840
def w41 : Nat := 18420003542893920160
def w42 : Nat := 12295014589755599520
def w43 : Nat := 13527600178847789232
def w44 : Nat := 18384537154654240546
def w45 : Nat := 18446744070559908932
def w46 : Nat := 17506321826814554866
def w47 : Nat := 17940362863843014904
def w48 : Nat := 18422818292661682080
def w49 : Nat := 13889313184910721216
def w50 : Nat := 17723342345244569840
def w51 : Nat := 12731870419501494448
def w52 : Nat := 4268070196452786176
def w53 : Nat := 14178673876397771980
def w54 : Nat := 5787213829741015280
def w55 : Nat := 4557430887737720832
def w56 : Nat := 6148909172203540560
def w57 : Nat := 18085043205308416000
def w58 : Nat := 14754017507706719424
def w59 : Nat := 14757382013288497344
def w60 : Nat := 5787224865112087130
def w61 : Nat := 18446550907555369040
def w62 : Nat := 14178673876263027908
def w63 : Nat := 11574427654260697770
def w64 : Nat := 1085086035472220160
def w65 : Nat := 723401728212336640
def w66 : Nat := 17723342341202247680
def w67 : Nat := 18397485201154441040
def w68 : Nat := 18085032171453214960
def w69 : Nat := 12659530246579202730
def w70 : Nat := 18446727512315658240
def w71 : Nat := 14757245141270676548
def w72 : Nat := 14468034567615334600
def w73 : Nat := 11719107999768421026
def w74 : Nat := 1085090450698601476
def w75 : Nat := 12153149036796881064
def w76 : Nat := 9838263506551089834
def w77 : Nat := 3689362059562057728
def w78 : Nat := 6147507297740455920
def w79 : Nat := 578721382704613384
def w80 : Nat := 17361641477096079360
def w81 : Nat := 12249977906276641280
def w82 : Nat := 12297641735351828480
def w83 : Nat := 8246779703540740722
def w84 : Nat := 1012762419733073422
def w85 : Nat := 1080880403494997760
def w86 : Nat := 6510615555426900570
def w87 : Nat := 361700864106168320
def w88 : Nat := 12587190073825341102
def w89 : Nat := 18442521880339415040
def w90 : Nat := 8608480565726806016
def w91 : Nat := 3689345503322124336
def w92 : Nat := 9838263507123752140
def w93 : Nat := 17578661995559780352
def w94 : Nat := 9982943851654580874
def w95 : Nat := 3472328296227680304
def w96 : Nat := 12297783022596030592
def w97 : Nat := 18446744072850558156
def w98 : Nat := 262705969688302
def w99 : Nat := 18446731931837002996
def w100 : Nat := 18157383378129649664
def w101 : Nat := 18442521884617670400
def w102 : Nat := 14468034567682706636
def w103 : Nat := 3689498931579846656
def w104 : Nat := 3692726565143052288
def w105 : Nat := 18445336677350178800
def w106 : Nat := 1085091554505195520
def w107 : Nat := 18429010879589711808
def w108 : Nat := 6076574518398440532
def w109 : Nat := 723401731075648170
def w110 : Nat := 18446556422293422080
def w111 : Nat := 8102099357864587376
def w112 : Nat := 4629771063994928332
def w113 : Nat := 7378697629483820646
def w114 : Nat := 15983518966682279376
def w115 : Nat := 18424507211241815984
def w116 : Nat := 13889359544787725034
def w117 : Nat := 18446550907555410160
def w118 : Nat := 18446674533894045888
def w119 : Nat := 12297818345838735600
def w120 : Nat := 9838263503687778304
def w121 : Nat := 14902075604643794638
def w122 : Nat := 14757432788391882478
def w123 : Nat := 13527612320434006698
def w124 : Nat := 868082073854803968
def w125 : Nat := 13455272147882261178
def w126 : Nat := 17578661999602102512
def w127 : Nat := 3688504376926679856
def w128 : Nat := 3526372316402430192
def w129 : Nat := 3674993371882992384
def w130 : Nat := 8608489396179566592
def w131 : Nat := 4919140585732623564
def w132 : Nat := 9838254675525664896
def w133 : Nat := 17216945682169913568
def w134 : Nat := 18446656872988520624
def w135 : Nat := 3435973836
def w136 : Nat := 18389040823002136370
def w137 : Nat := 4919140583441976396
def w138 : Nat := 9838265713591618186
def w139 : Nat := 18445336677334449920
def w140 : Nat := 723390690314813440
def w141 : Nat := 18229714724742558964
def w142 : Nat := 18397485201164926960
def w143 : Nat := 281105609588480
def w144 : Nat := 6148925727870812160
def w145 : Nat := 11574427655439708400
def w146 : Nat := 193166154181290
def w147 : Nat := 18446727516610560000
def w148 : Nat := 5642533481369980494
def w149 : Nat := 5497853135693827148
def w150 : Nat := 289360691352306692
def w151 : Nat := 4919131751843889152
def w152 : Nat := 3617008641903833650
def w153 : Nat := 144680345676153346
def w154 : Nat := 10127624197330734220
def w155 : Nat := 3038287259199220266
def w156 : Nat := 16204198715729174752
def w157 : Nat := 13474975696904305408
def w158 : Nat := 14699973487531969536
def w159 : Nat := 11596945995831746800
def w160 : Nat := 16927600444109941482
def w161 : Nat := 71776995251257548
def w162 : Nat := 281251638476748
def w163 : Nat := 18446687779573189836
def w164 : Nat := 18432388630850633676
def w165 : Nat := 6124999948254600960
def w166 : Nat := 18446744072849771712
def w167 : Nat := 17940362863708270832
def w168 : Nat := 8608472841084956784
def w169 : Nat := 15625477333024561368
def w170 : Nat := 4919142791055167054
def w171 : Nat := 18443084843176886258
def w172 : Nat := 17651002172423336176
def w173 : Nat := 9838267921204808844
def w174 : Nat := 18375529817958448898
def w175 : Nat := 14902075604610108620
def w176 : Nat := 18377781652131741440
def w177 : Nat := 868084281670110734
def w178 : Nat := 17578670826012540928
def w179 : Nat := 18446733035390955760
def w180 : Nat := 13889322015565597900
def w181 : Nat := 18442334280461866320
def w182 : Nat := 18420003542899163120
def w183 : Nat := 795741901202000394
def w184 : Nat := 17940362863876700922
def w185 : Nat := 2459574706947369514
def w186 : Nat := 11040929262250
def w187 : Nat := 12297818344407040000
def w188 : Nat := 18085043208171727530
def w189 : Nat := 18157383382171971824
def w190 : Nat := 6872316418017198080
def w191 : Nat := 17361464872083148880
def w192 : Nat := 12659530243715891200
def w193 : Nat := 868073243604157444
def w194 : Nat := 13889322015363483848
def w195 : Nat := 17361652515162030080
def w196 : Nat := 1085091554252554240
def w197 : Nat := 3472480621537835706
def w198 : Nat := 18388477864458649392
def w199 : Nat := 17361652515162073770
def w200 : Nat := 868082077290777804
def w201 : Nat := 17651002172625452284
def w202 : Nat := 12297818341543772160
def w203 : Nat := 18446733035643597040
def w204 : Nat := 9259542123981220522
def w205 : Nat := 18420566501437407138
def w206 : Nat := 152325310155402
def w207 : Nat := 18446556405113509200
def w208 : Nat := 3038287259064476194
def w209 : Nat := 47851476196393130
def w210 : Nat := 15914838024376868060
def w211 : Nat := 2373433219341099248
def w212 : Nat := 14916149568230969088
def w213 : Nat := 6124988953138320640
def w214 : Nat := 12610271374108307200
def w215 : Nat := 4539697694678990592
def w216 : Nat := 17294086455919964160
def w217 : Nat := 280375465148160
def w218 : Nat := 12614488001201809920
def w219 : Nat := 18446649520004508160
def w220 : Nat := 18379188984066604800
def w221 : Nat := 18446742978492890880
def w222 : Nat := 360304505897619200
def w223 : Nat := 18085043208677017800
def w224 : Nat := 12297818344407081130
def w225 : Nat := 8606510215119044592
def w226 : Nat := 8610732399900229632
def w227 : Nat := 17216950097396294884
def w228 : Nat := 1085090454740878404
def w229 : Nat := 13527600179993112816
def w230 : Nat := 18392981532818079728
def w231 : Nat := 18446533246649889008
def w232 : Nat := 13528738234657406976
def w233 : Nat := 13527616732797075456
def w234 : Nat := 13527600178847744000
def w235 : Nat := 6510516212833320960
def w236 : Nat := 99342593579610
def w237 : Nat := 14323354221939181254
def w238 : Nat := 18388477873048583986
def w239 : Nat := 18442521927567343360
def w240 : Nat := 14974413569818152140
def w241 : Nat := 13889171897868668108
def w242 : Nat := 4293984240
def w243 : Nat := 18424507211233427248
def w244 : Nat := 18446656872988487728
def w245 : Nat := 4551519824089464576
def w246 : Nat := 16535624093440
def w247 : Nat := 6143003629390462912
def w248 : Nat := 4921383589453286604
def w249 : Nat := 4557384528921821184
def w250 : Nat := 12297783024027680960
def w251 : Nat := 18446733034211942560
def w252 : Nat := 18422818155222728576
def w253 : Nat := 210827059702442
def w254 : Nat := 13527600178561458336
def w255 : Nat := 4918005838193151180
def w256 : Nat := 6147518289994080080
def w257 : Nat := 18413248006012338048
def w258 : Nat := 18384537146064305952
def w259 : Nat := 17216958927276395724
def w260 : Nat := 18422818292650540800
def w261 : Nat := 4919127340053482700
def w262 : Nat := 18422818292661681920
def w263 : Nat := 258290743308014
def w264 : Nat := 18386788988827664162
def w265 : Nat := 18406492537850232688
def w266 : Nat := 18446586229366419568
def w267 : Nat := 17868022690887037168
def w268 : Nat := 9836011671804479616
def w269 : Nat := 8606510212828919664
def w270 : Nat := 17940362861956597896
def w271 : Nat := 10344644715727063176
def w272 : Nat := 16493559407081481444
def w273 : Nat := 15453292334606
def w274 : Nat := 17213020425657839328
def w275 : Nat := 15987163847729205456
def w276 : Nat := 4629771064601276656
def w277 : Nat := 4918005835902239808
def w278 : Nat := 13524516048731159472
def w279 : Nat := 4919127337762832448
def w280 : Nat := 17651002169526338628
def w281 : Nat := 5714873654022784068
def w282 : Nat := 12948890937695707296
def w283 : Nat := 14468034568457485050
def w284 : Nat := 227384158637774
def w285 : Nat := 18446678949120427204
def w286 : Nat := 18446733035643535360
def w287 : Nat := 4268070196621216266
def w288 : Nat := 578721382738299402
def w289 : Nat := 8319119875789312080
def w290 : Nat := 14757245137834737664
def w291 : Nat := 18446744072850523204
def w292 : Nat := 18229725762808512254
def w293 : Nat := 3472330503840870962
def w294 : Nat := 868223361301122188
def w295 : Nat := 18442521197438631760
def w296 : Nat := 1085279201373716480
def w297 : Nat := 150121132903628
def w298 : Nat := 18229538115687306324
def w299 : Nat := 868260890725363374
def w300 : Nat := 3689498931579890346
def w301 : Nat := 1085279201373760170
def w302 : Nat := 12731870417345589296
def w303 : Nat := 16927600443402535104
def w304 : Nat := 12587190071096773644
def w305 : Nat := 12295014586892943360
def w306 : Nat := 6148909175066849520
def w307 : Nat := 17940362863910386940
def w308 : Nat := 18446639212083015920
def w309 : Nat := 15408456814156628160
def w310 : Nat := 6727636072576846860
def w311 : Nat := 6147507293446471680
def w312 : Nat := 12295014591186927600
def w313 : Nat := 6148909170771886080
def w314 : Nat := 46359877003818
def w315 : Nat := 13816973011718941354
def w316 : Nat := 192062347587246
def w317 : Nat := 11719107999903165098
def w318 : Nat := 578721385433180842
def w319 : Nat := 205308026731194
def w320 : Nat := 14754017504271532032
def w321 : Nat := 14757382009852526592
def w322 : Nat := 11719107999734735008
def w323 : Nat := 14754017508565516272
def w324 : Nat := 14757382014147490032
def w325 : Nat := 4921383587163161676
def w326 : Nat := 6151729482521640960
def w327 : Nat := 9839389423065401484
def w328 : Nat := 12299236775968112640
def w329 : Nat := 17215835218375274218
def w330 : Nat := 2461817710668554794
def w331 : Nat := 13527330841448594362
def w332 : Nat := 9838826464521914506
def w333 : Nat := 18445336675919506090
def w334 : Nat := 2814795580091050
def w335 : Nat := 3377754696109260
def w336 : Nat := 17216958927849057516
def w337 : Nat := 2459563668881416224
def w338 : Nat := 12297834898642698240
def w339 : Nat := 17216956720235866858
def w340 : Nat := 18446744072850555072
def w341 : Nat := 13527611216913742522
def w342 : Nat := 18446738553244920490
def w343 : Nat := 13249115114700
def w344 : Nat := 11038065994410
def w345 : Nat := 11719107997612515874
def w346 : Nat := 16927600444177313518
def w347 : Nat := 18446515585744318512

def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 255020220199601034
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,128,256,512]
def s2_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,3,1]]
def s2_d_3 : List (List Nat) := [[w209,w2,w3,w4],[w0,w2,w33,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 4 [12816]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 12299269888734644428
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,10,14),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,11,14,16,21],[0,5,9,10,12,20,24,30])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,2048,16384,65536,2097152]
def s3_QM : List Nat := [1,32,512,1024,4096,1048576,16777216,1073741824]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 255 5 8 256 4311810305 1099511627775 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [1504]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 3182967604875373612
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32]
def s4_QM : List Nat := [1,2,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w2,w156],[w210,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w2,w34,w3],[w28,w2,w3],[w30,w2,w3],[w24,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 11227645191304289232
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (3689348814741910323,3,[3,2,0],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(18374966859414961920,4,[2,1,0],true),(6148914691236517205,3,[2,3,1],false),(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,4,[3,0,1],true),(3689348814741910323,3,[3,2,0],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_5
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,1)]),(4,[]),(0,[(0,0,2)]),(5,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0,2]],[4,6,7,8,9,11,12,15],[0,1,2,3,5,10,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,64,128,256,512,2048,4096,32768]
def s5_QM : List Nat := [1,2,4,8,32,1024,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[1,5,0,2,3,7,8,4,10,11,6,9,12,13,14,15],[21,19,25,26,27,28,29,30,16,34,35,33,36,37,39,38],[40,41,32,18,20,22]]
def s5_d_3 : List (List Nat) := [[w28,w157,w3,w4],[w211,w0,w2,w4],[w128,w0,w2,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 3 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w111,w0,w2,w3,w4],[w129,w12,w0,w3,w4],[w81,w2,w34,w3,w4],[w0,w2,w156,w3,w4],[w0,w157,w2,w3,w4],[w0,w51,w2,w3,w4],[w28,w14,w3,w4],[w28,w213,w2,w3,w4],[w28,w0,w158,w3,w4],[w128,w0,w2,w3,w4],[w128,w0,w2,w4],[w95,w0,w158,w3,w4],[w0,w214,w2,w3,w4],[w129,w0,w49,w3,w4],[w215,w0,w2,w3,w4],[w159,w0,w2,w3,w4],[w159,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 22 [9760482795132558118,732563218]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 17 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w12,w0,w2,w3,w4],[w0,w2,w34,w3,w4],[w28,w0,w2,w3,w4],[w30,w0,w2,w3,w4],[w129,w0,w2,w3,w4],[w81,w0,w2,w3,w4],[w95,w0,w2,w3,w4],[w0,w2,w216,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 17) (nx := s5_x_4) (decHints s5_P 163 [362454147163762688,253102100642630400,882543588624816,13042438480057798915,73469371612875523,76855930405265952,3175391918335594944,5782672659161811749,153768902349013264,6647913675758830384,3490648912502965356,19989084325168]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 8 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 8) (nx := s5_x_5) (decHints s5_P 24 [13988947631574646966,1491168830929573306,18]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 12154274953883855020
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s6_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 17213020434247773922
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,4,[3,0,1,4],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,4,[3,0,1,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,7,9,11,21,22,25],[0,3,17,20])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,128,512,2048,2097152,4194304,33554432]
def s7_QM : List Nat := [1,8,131072,1048576]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 15 7 4 16 17895697 268435455 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 4485090715960753726
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32]
def s8_QM : List Nat := [1,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3]]
def s8_d_1 : List (List Nat) := [[w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w2,w34,w3],[w11,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12321]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12948046500200494
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32]
def s9_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 786453085251308266
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512,2048]
def s10_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9262356915991249034
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,128,32768]
def s11_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 9836068227933846512
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1085102592571150095,4,[3,0,1,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[2,3,1,4],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[4,3,1,0],true),(1085102592571150095,4,[3,0,1,4],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[4,5,6,7,8,11,23,27],[0,3,10,14,19,20,21,22,24])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,256,2048,8388608,134217728]
def s12_QM : List Nat := [1,8,1024,16384,524288,1048576,2097152,4194304,16777216]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_5 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 4 [12816]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 9845019008500271264
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [32,128,2048,32768]
def s13_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12306273760625339080
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 12172289627275438316
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12153223082033081344
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[1,0,3,4],false),(17361641481138401520,4,[0,3,1,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[10,13,14,19,21,27,29],[2,5,8,9,12,17,18,25,26])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [1024,8192,16384,524288,2097152,134217728,536870912]
def s16_QM : List Nat := [4,32,256,512,4096,131072,262144,33554432,67108864]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_4 : List (List Nat) := [[w217,w0,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 1 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 1) (nx := s16_x_4) (decHints s16_P 6 [3277072]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 1880844493789993498
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16]
def s17_QM : List Nat := [1,4,32,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_1 : List (List Nat) := [[w0,w51],[w160,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w0,w34,w3],[w14,w0,w3],[w0,w49,w3],[w95,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [16]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 4 [12816]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 201539158568338124
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,64,128,512]
def s18_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2784]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 4216601323698938
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,4,11,14,17,18,19],[0,10,16,20,23,25,26,27])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,16,2048,16384,131072,262144,524288]
def s19_QM : List Nat := [1,1024,65536,1048576,8388608,33554432,67108864,134217728]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 7 8 256 282578800148737 72057594037927935 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [3040]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 12307484305747933124
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,7,[0,4,1,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,7,[0,4,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,7,8,9,12,13,15,18,19,25,29],[0,3,5,11,16,24,26,28])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,128,256,512,4096,8192,32768,262144,524288,33554432,536870912]
def s20_QM : List Nat := [1,8,32,2048,65536,16777216,67108864,268435456]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 11 8 256 (ofL [72340172838076673,1052688]) (ofL [1152921504606846975,268435455]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_7 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [118752]) s20_cfg (LevelN_nil true s20_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 9843673412425990352
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[4,7,14,16,17,19,31],[0,3,5,10,12,18,21,24,25,30])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,128,16384,65536,131072,524288,2147483648]
def s21_QM : List Nat := [1,8,32,1024,4096,262144,2097152,16777216,33554432,1073741824]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 7 10 1024 (ofL [1127000493261825,1]) (ofL [1152921504606846975,1023]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [102368]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 283168147373949934
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s17_B s17_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,256,512]
def s22_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 254457261656114056
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s17_B s17_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,128,256,512]
def s23_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 4095 4 12 4096 68736258049 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 48414434739880108
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,128]
def s24_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 4095 4 12 4096 68736258049 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 791519712142691068
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,32,64,128,512,2048]
def s25_QM : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [1504]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 4409917801736908
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,4,2,3],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,4,2,3],false),(2459565876494606882,4,[3,2,4],false),(723401728380766730,4,[1,3,4],false),(12297829382473034410,5,[1,3,2,4],false),(23925738098196565,3,[1,4,2],false),(16557098929935,3,[0,1,3],false),(14757395258967641292,4,[4,3,2,0],true),(217020518514230019,4,[0,4,3],false),(3689348814741910323,5,[0,3,2,4],false),(264913582878960,3,[0,1,3],false),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,5,[0,1,4,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_11
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,6,9,11,13,15,17,18,19],[0,1,4,5,8,14,21,22,24,25,26,29,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,64,512,2048,8192,32768,131072,262144,524288]
def s26_QM : List Nat := [1,2,16,32,256,16384,2097152,4194304,16777216,33554432,67108864,536870912,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 12 12 8191 9 13 8192 (ofL [4504149450301441,17594333790240]) (ofL [1152921504606846975,144115188075855871]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[3,8,4,11,2,1,7,5,0,10,14,6,12,13,9,15],[16,17,18]]
def s26_d_3 : List (List Nat) := [[w161,w81,w3,w5],[w218,w2,w4,w5],[w162,w64,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 3 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w2,w3,w4,w5,w219],[w81,w3,w4,w5,w163],[w64,w81,w2,w4,w5],[w64,w0,w4,w164,w5],[w162,w0,w3,w4,w5],[w161,w0,w3,w4,w5],[w0,w2,w4,w220,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 3) (nx := s26_x_3) (decHints s26_P 5 [464136987]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 7 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w81,w2,w3,w4,w5],[w8,w2,w3,w4,w5],[w0,w3,w4,w164,w5],[w0,w3,w4,w5,w163],[w0,w2,w4,w7,w5],[w64,w0,w2,w4,w5],[w0,w2,w3,w4,w5,w221]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 7) (nx := s26_x_4) (decHints s26_P 100 [4779081338449840216,8377354266564118692,1246202019539800610,13147805801213811467,13124127667112030384,10932093686216602467,794927623744801331,603057]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 7 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 7) (nx := s26_x_5) (decHints s26_P 26 [1890966671988995808,7736680253607725870,468914]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 9836011852193106090
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,19,23),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[1,5,11,31],[0,9,13,17,19,21,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [2,32,2048,2147483648]
def s27_QM : List Nat := [1,512,8192,131072,524288,2097152,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 255 4 8 256 16843009 4294967295 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_4 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 12144141846129977514
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[1,5,11,13,19,29],[0,2,9,10,17,21])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [2,32,2048,8192,524288,536870912]
def s28_QM : List Nat := [1,4,512,1024,131072,2097152]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 63 6 6 64 1090785345 68719476735 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_4 : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 13456668505332809868
def s29_R : List Nat := [0,1,2,3,4,5]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,11,27),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (18446462603027742720,6,[0,5,2,3,1],false) := mkSlice (w := 16) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (1095216660735,7,[0,2,5,1],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (876173328588,4,[5,2,0],true) := mkSlice (w := 2) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (12297829382473034410,5,[1,5,2,4,3],false) := mkSlice (w := 1) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (225176545394688,4,[3,0,2],true) := mkSlice (w := 34) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (1085102592571150095,6,[4,0,1,5,3],false) := mkSlice (w := 0) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (1095216660480,4,[1,0,2],true) := mkSlice (w := 32) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (18374966859414961920,6,[0,2,4,5,1],false) := mkSlice (w := 8) s29_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (14757395258967641292,6,[3,5,2,4,0],true) := mkSlice (w := 2) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (71777214294589695,8,[0,5,4,1,2],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (281470681808895,8,[0,2,5,3,1],false) := mkSlice (w := 0) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (18446744069414584320,7,[1,3,4,2,0],true) := mkSlice (w := 32) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (57421771422302208,4,[2,4,0],true) := mkSlice (w := 34) s29_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_13 : SliceProp true s29_R s29_T (4294967295,5,[1,0,4,2,3],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_14 : SliceProp true s29_R s29_T (3689348814741910323,5,[5,2,4,0,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(18446462603027742720,6,[0,5,2,3,1],false),(1095216660735,7,[0,2,5,1],false),(876173328588,4,[5,2,0],true),(12297829382473034410,5,[1,5,2,4,3],false),(225176545394688,4,[3,0,2],true),(1085102592571150095,6,[4,0,1,5,3],false),(1095216660480,4,[1,0,2],true),(18374966859414961920,6,[0,2,4,5,1],false),(14757395258967641292,6,[3,5,2,4,0],true),(71777214294589695,8,[0,5,4,1,2],false),(281470681808895,8,[0,2,5,3,1],false),(18446744069414584320,7,[1,3,4,2,0],true),(57421771422302208,4,[2,4,0],true),(4294967295,5,[1,0,4,2,3],false),(3689348814741910323,5,[5,2,4,0,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_14
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,0,3)]),(1,[]),(2,[]),(3,[(1,2,3)]),(4,[]),(5,[]),(1,[(0,0,1),(0,0,2)]),(6,[]),(5,[(3,0,1)]),(1,[(3,0,1),(1,0,1)]),(7,[(1,1,2),(0,5,0)]),(1,[(0,0,1)]),(1,[(1,0,1),(0,4,2)]),(1,[(2,0,1),(3,0,1)]),(0,[(3,2,3)]),(7,[(3,1,2)]),(1,[(0,0,2),(2,4,1)]),(0,[(3,0,3)]),(1,[(0,0,1),(0,4,3)]),(1,[(3,0,1)]),(1,[(0,0,2),(0,4,1)]),(8,[]),(9,[]),(10,[]),(10,[(0,0,4),(1,0,1)]),(1,[(0,0,3),(1,4,1)]),(10,[(0,0,4),(1,5,1)]),(7,[]),(11,[(3,2,4),(2,0,4)]),(7,[(2,0,2)]),(11,[(2,0,4),(1,1,3)]),(11,[(2,0,4),(1,2,3)]),(7,[(1,1,2)]),(3,[]),(1,[(0,0,3),(1,0,1)]),(12,[]),(13,[]),(4,[(1,0,1)]),(5,[(0,0,1)]),(0,[]),(10,[(0,0,1)]),(10,[(3,1,4),(2,5,0)]),(1,[(3,0,3)]),(0,[(1,2,3)]),(9,[(0,0,4),(0,5,3)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(9,[(3,0,4)]),(1,[(3,0,3),(1,4,1)]),(10,[(3,0,4),(3,5,1)]),(9,[(3,0,3),(1,5,4)]),(1,[(1,0,1),(3,4,3)]),(1,[(3,0,3),(3,4,1)]),(12,[(3,1,2)]),(14,[]),(11,[(2,0,4),(1,5,2)]),(1,[(3,0,3),(3,4,2)]),(9,[(3,0,3),(3,5,1)]),(10,[(3,0,4),(3,5,2)]),(11,[]),(11,[(0,3,4),(1,5,1)]),(11,[(0,3,4),(1,5,2)]),(1,[(3,0,3),(1,0,1)]),(11,[(1,2,3),(3,5,4)]),(11,[(3,2,4),(1,5,3)]),(11,[(1,1,3),(3,2,4)]),(11,[(2,0,4),(1,1,4)]),(11,[(1,1,3),(1,2,3)]),(11,[(1,2,3),(0,5,4)]),(11,[(2,0,4),(3,5,3)]),(10,[(0,0,1),(0,0,2)]),(10,[(3,0,2),(0,0,1)]),(0,[(3,0,2)]),(10,[(2,0,1),(1,0,1)]),(9,[(2,1,4),(0,5,0)]),(1,[(2,0,1),(1,0,1)]),(10,[(2,0,1)]),(0,[(1,0,2)]),(10,[(1,0,1)]),(11,[(2,3,4),(1,2,3)]),(10,[(1,0,1),(0,5,4)]),(1,[(1,0,1),(0,4,3)]),(1,[(0,0,1),(1,0,1)]),(11,[(1,3,4),(1,2,3)]),(10,[(1,0,1),(0,5,2)]),(10,[(2,0,1),(3,5,4)]),(1,[(0,0,1),(2,0,1)]),(1,[(2,0,1),(3,1,3)]),(9,[(2,0,4),(3,0,4)]),(5,[(1,2,3)]),(5,[(2,2,3)]),(1,[(3,0,1),(0,0,2)]),(10,[(3,0,1)]),(1,[(3,0,1),(0,0,1)]),(11,[(3,2,4),(3,5,0)]),(0,[(2,1,4)]),(1,[(3,1,2),(1,0,1)]),(1,[(0,0,2),(3,4,3)]),(1,[(0,0,2)]),(11,[(3,2,4),(1,1,4)]),(11,[(3,2,4),(0,0,3)]),(7,[(0,0,2)]),(0,[(1,2,3),(2,5,0)]),(1,[(3,1,2),(3,4,3)]),(11,[(3,3,4),(2,0,4)]),(1,[(0,0,2),(1,4,1)]),(9,[(0,0,1),(3,5,4)]),(7,[(2,3,4)]),(1,[(0,0,2),(3,4,1)]),(11,[(0,0,3),(1,1,4)]),(11,[(1,1,4),(2,5,3)]),(11,[(1,1,4),(1,2,3)]),(11,[(0,0,3),(1,5,4)]),(10,[(3,0,2),(3,5,1)]),(1,[(3,0,2),(3,4,1)]),(1,[(1,0,1),(3,4,2)]),(1,[(0,0,1),(3,0,2)]),(10,[(0,0,1),(0,5,4)]),(12,[(1,0,1)]),(1,[(3,1,3),(1,4,0)]),(9,[(2,1,4),(3,5,3)]),(10,[(3,1,2),(3,5,4)]),(1,[(3,1,3),(0,0,1)]),(1,[(3,1,3),(0,1,3)]),(9,[(0,3,4),(3,5,1)]),(11,[(1,1,3),(2,5,4)]),(11,[(1,1,3),(0,5,0)]),(1,[(0,1,3),(3,4,2)]),(9,[(2,0,4)]),(11,[(0,0,3),(1,1,3)]),(0,[(1,0,3)]),(10,[(0,0,1),(3,5,4)]),(10,[(0,0,1),(0,5,2)]),(10,[(0,0,1),(3,5,2)]),(1,[(0,0,1),(3,4,2)]),(11,[(1,2,3),(0,5,0)]),(11,[(0,0,3),(1,2,3)]),(9,[(3,0,3),(0,0,3)]),(10,[(3,0,4),(0,0,4)]),(9,[(0,0,3),(1,0,4)]),(9,[(0,0,3),(1,5,4)]),(9,[(2,3,4),(3,5,0)]),(10,[(3,1,4),(0,5,0)]),(9,[(0,0,3),(2,5,4)]),(11,[(2,0,4)]),(9,[(0,0,3),(2,0,4)]),(10,[(2,0,1),(0,0,4)]),(9,[(2,0,4),(3,0,3)]),(1,[(0,0,3)]),(9,[(3,0,3)]),(10,[(3,0,4)]),(9,[(0,0,4)]),(9,[(1,0,4)]),(10,[(0,0,4)]),(9,[(0,0,3)]),(10,[(3,0,4),(1,5,1)]),(9,[(1,0,4),(3,5,3)]),(11,[(0,3,4)]),(11,[(2,0,4),(1,3,4)]),(9,[(3,0,3),(1,0,4)]),(10,[(3,0,4),(1,0,1)]),(11,[(3,3,4)]),(10,[(2,0,1),(3,0,4)]),(11,[(3,2,4)]),(11,[(1,1,3)]),(11,[(1,2,3)]),(11,[(0,3,4),(3,5,0)]),(9,[(2,0,4),(1,0,4)]),(11,[(2,3,4)]),(9,[(1,0,4),(0,5,3)]),(11,[(1,3,4),(0,5,0)]),(9,[(2,1,4),(1,0,4)]),(11,[(1,3,4),(2,5,2)]),(11,[(1,3,4)]),(9,[(1,0,4),(0,5,1)]),(9,[(1,0,4),(3,5,1)]),(10,[(3,1,2),(2,5,0)]),(11,[(3,3,4),(3,5,0)]),(9,[(2,0,4),(3,5,3)]),(10,[(3,1,2),(0,5,0)]),(10,[(2,0,1),(3,5,2)]),(9,[(2,0,4),(3,5,1)]),(10,[(3,0,1),(2,0,1)]),(9,[(2,0,4),(2,3,4)]),(10,[(3,0,1),(3,5,4)]),(11,[(2,3,4),(1,5,1)]),(11,[(2,3,4),(1,5,2)]),(10,[(3,0,1),(3,5,2)]),(10,[(3,0,1),(0,0,2)]),(1,[(3,0,2)]),(10,[(3,1,4)]),(1,[(0,1,3)]),(10,[(0,1,4)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(1,[(3,1,2)]),(9,[(0,0,1),(3,5,3)]),(10,[(0,0,2),(3,5,4)]),(9,[(0,0,1),(1,5,4)]),(10,[(0,0,2),(1,5,1)]),(11,[(1,1,4)]),(9,[(3,0,1),(0,0,1)]),(10,[(3,0,2),(0,0,2)]),(11,[(0,0,3)]),(9,[(3,0,1)]),(10,[(3,0,2)]),(10,[(3,0,2),(1,5,1)]),(9,[(3,0,1),(1,5,4)]),(9,[(0,0,1)]),(10,[(0,0,2)]),(10,[(0,1,4),(3,5,0)]),(10,[(0,1,4),(3,5,2)]),(9,[(2,3,4),(1,5,0)]),(10,[(3,1,4),(1,5,0)]),(10,[(3,1,4),(3,5,0)]),(1,[(0,1,2)]),(10,[(0,1,2),(3,5,0)]),(9,[(2,1,4),(1,5,0)]),(10,[(3,1,2),(1,5,0)]),(10,[(3,1,2),(3,5,0)]),(9,[(2,1,4),(3,5,0)]),(9,[(0,3,4)]),(9,[(2,3,4)]),(9,[(0,1,4)]),(10,[(0,1,2)]),(9,[(2,1,4)]),(10,[(3,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,7,15,18,19,23,27,32,34,36,37,39,44,45,48,49,50,51,53,57,59,60,61,63],[0,1,4,5,6,10,11,12,13,14,16,17,21,22,25,26,28,33,35,38,40,41,42,43,46,56,58,62])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,128,32768,262144,524288,8388608,134217728,4294967296,17179869184,68719476736,137438953472,549755813888,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,9223372036854775808]
def s29_QM : List Nat := [1,2,16,32,64,1024,2048,4096,8192,16384,65536,131072,2097152,4194304,33554432,67108864,268435456,8589934592,34359738368,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,70368744177664,72057594037927936,288230376151711744,4611686018427387904]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 227 227 268435455 25 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[2,5,35,21,39,33,4,59,27,23,1,22,36,8,54,3],[11,45,19,7,78,76,43,40,38,46,128,29,152,98,77,92],[32,42,47,144,189,151,163,236,57,161,58,90,191,203,228,240],[24,68,165,227,26,164,230,72,173,10,239,67,83,121,157,229],[241,244,247,249,63,64,346,120,150,153,215,6,235,243,253,262],[270,274,65,71,381,408,484,489,148,154,196,197,233,234,237,242],[245,248,254,28,30,31,303,305,347,82,418,95,97,100,486,139],[147,149,155,193,231,232,238,246,260,50,282,286,290,294,302,307],[350,363,366,367,403,404,413,415,416,417,419,430,485,190,205,208],[209,250,251,252,256,37,257,258,263,264,268,269,272,49,273,275],[279,281,289,291,292,56,299,304,308,312,318,323,326,328,330,337],[348,349,352,357,359,360,361,372,373,402,405,412,414,420,89,435],[438,439,440,441,442,446,447,452,479,107,531,538,124,577,579,580],[581,582,141,194,222,261,265,267,271,283,284,285,287,288,296,297],[298,301,310,316,321,322,336,338,339,340,341,70,73,345,351,353],[354,79,355,358,362,364,365,368,374,380,382,383,384,395,397,407],[426,427,428,431,434,443,444,445,448,449,491]]
def s29_d_3 : List (List Nat) := [[w222,w24,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w15,w0,w21,w68,w4],[w43,w2,w9,w7,w1],[w14,w223,w4,w6,w1],[w43,w2,w26,w4,w1],[w60,w2,w68,w4,w1],[w60,w165,w2,w3,w1],[w60,w0,w2,w48,w1],[w60,w165,w0,w2,w1],[w52,w0,w2,w68,w4],[w18,w0,w31,w7,w1],[w0,w53,w68,w4,w1],[w112,w0,w68,w4,w1],[w37,w24,w82,w2,w1],[w24,w10,w2,w17,w1],[w37,w0,w2,w16,w1],[w8,w35,w2,w3,w166],[w10,w22,w26,w4,w1],[w10,w22,w3,w17,w1],[w15,w10,w3,w17,w1],[w54,w10,w2,w17,w1],[w96,w2,w3,w17,w1],[w37,w0,w49,w5,w97],[w23,w10,w2,w3,w17],[w37,w224,w2,w3,w1],[w37,w10,w2,w3,w1],[w10,w2,w3,w17,w97],[w55,w0,w27,w68,w4],[w10,w0,w31,w7,w1],[w130,w0,w2,w68,w4],[w131,w0,w68,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 2 [57229]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 30 = s29_d_4.length := rfl
def s29_d_5_0 : List (List Nat) := [[w0,w2,w47,w4,w39,w1],[w18,w0,w2,w47,w4,w1],[w0,w2,w47,w7,w6,w1],[w10,w0,w2,w47,w4,w1],[w0,w2,w167,w4,w6,w1],[w225,w0,w2,w3,w5,w1],[w113,w0,w3,w7,w5,w1],[w113,w0,w3,w4,w6,w1],[w83,w0,w2,w4,w6,w1],[w18,w12,w2,w9,w4,w1],[w83,w12,w2,w4,w6,w1],[w83,w2,w9,w4,w6,w1],[w12,w2,w9,w7,w6,w1],[w132,w2,w9,w4,w6,w1],[w168,w2,w9,w4,w6,w1],[w11,w12,w2,w16,w4,w1],[w0,w2,w169,w4,w6,w1],[w12,w2,w26,w4,w6,w1],[w226,w0,w2,w3,w7,w5],[w130,w0,w2,w3,w4,w6],[w98,w0,w2,w3,w41,w1],[w0,w2,w227,w3,w4,w1],[w84,w0,w2,w16,w4,w1],[w0,w2,w133,w3,w7,w1],[w170,w0,w2,w3,w4,w1],[w0,w2,w46,w4,w39,w1],[w18,w0,w2,w46,w4,w1],[w0,w2,w46,w7,w6,w1],[w10,w0,w2,w46,w4,w1],[w0,w2,w46,w171,w6,w1],[w0,w2,w3,w44,w39,w1],[w0,w2,w9,w44,w6,w1],[w29,w0,w2,w3,w44,w1],[w18,w0,w2,w3,w44,w1],[w0,w2,w3,w44,w61,w1],[w24,w0,w2,w44,w6,w1],[w0,w2,w3,w16,w44,w1],[w10,w0,w2,w3,w44,w1],[w8,w0,w2,w114,w3,w1],[w0,w2,w114,w3,w6,w1],[w0,w2,w38,w7,w32,w1],[w74,w0,w2,w38,w4,w1],[w0,w2,w38,w7,w5,w45],[w0,w2,w3,w4,w99,w45],[w0,w21,w2,w38,w7,w5],[w0,w21,w2,w3,w4,w99],[w0,w2,w16,w38,w4,w1],[w8,w0,w2,w38,w7,w1],[w0,w2,w38,w7,w6,w1],[w0,w2,w38,w7,w99,w1],[w0,w2,w3,w100,w7,w5],[w85,w0,w2,w3,w100,w5],[w0,w2,w3,w100,w4,w6],[w64,w0,w2,w3,w100,w4],[w0,w2,w3,w115,w32,w1],[w0,w51,w2,w7,w32,w1],[w74,w0,w51,w2,w4,w1],[w0,w2,w3,w115,w5,w45],[w0,w2,w3,w4,w134,w45],[w0,w51,w2,w7,w5,w45],[w0,w21,w2,w3,w115,w5],[w0,w21,w2,w3,w4,w134],[w0,w51,w21,w2,w7,w5],[w0,w2,w3,w7,w32,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_0 : LevelN true s29_T 5 s29_d_5_0 := levelStep_fast (nl := 30) (nx := s29_x_4) (decHints s29_P 3 [10]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_1 : List (List Nat) := [[w74,w0,w2,w3,w4,w45],[w0,w21,w2,w3,w7,w32],[w74,w0,w21,w2,w3,w4],[w0,w2,w3,w41,w32,w1],[w0,w2,w3,w17,w32,w1],[w74,w0,w2,w3,w7,w1],[w0,w2,w3,w101,w32,w1],[w228,w0,w2,w3,w4,w1],[w0,w2,w172,w7,w5,w1],[w0,w229,w2,w3,w4,w1],[w0,w43,w2,w3,w4,w45],[w0,w43,w21,w2,w3,w4],[w0,w21,w2,w3,w41,w5],[w0,w21,w2,w3,w4,w39],[w18,w0,w21,w2,w3,w4],[w0,w21,w2,w3,w16,w4],[w8,w15,w0,w21,w3,w4],[w8,w0,w21,w2,w3,w7],[w15,w82,w0,w21,w3,w4],[w15,w0,w21,w3,w7,w5],[w85,w15,w0,w21,w3,w5],[w15,w0,w21,w3,w4,w6],[w64,w15,w0,w21,w3,w4],[w0,w21,w2,w3,w230,w5],[w0,w21,w2,w3,w4,w231],[w0,w21,w2,w3,w7,w6],[w10,w0,w21,w2,w3,w4],[w14,w2,w9,w7,w6,w1],[w43,w2,w3,w9,w4,w1],[w43,w2,w9,w4,w6,w1],[w14,w9,w4,w6,w1,w97],[w135,w14,w9,w4,w6,w1],[w11,w14,w2,w16,w4,w1],[w11,w170,w2,w3,w4,w1],[w11,w43,w2,w3,w4,w1],[w14,w2,w26,w4,w6,w1],[w13,w43,w2,w3,w4,w1],[w20,w43,w2,w3,w4,w1],[w0,w232,w2,w3,w7,w5],[w0,w43,w2,w3,w7,w1],[w0,w233,w2,w3,w4,w6],[w0,w43,w3,w4,w1,w97],[w135,w0,w43,w3,w4,w1],[w0,w234,w2,w3,w4,w1],[w0,w22,w3,w41,w5,w1],[w15,w0,w3,w41,w5,w1],[w0,w2,w3,w41,w40,w1],[w0,w22,w3,w4,w39,w1],[w15,w0,w3,w4,w39,w1],[w0,w2,w26,w4,w39,w1],[w0,w2,w3,w17,w39,w1],[w235,w86,w0,w2,w4,w1],[w236,w86,w0,w2,w4,w1],[w60,w0,w2,w16,w4,w1],[w60,w0,w2,w4,w1],[w18,w0,w2,w9,w7,w1],[w11,w10,w2,w9,w4,w1],[w0,w22,w9,w4,w6,w1],[w29,w0,w22,w3,w4,w1],[w15,w0,w9,w4,w6,w1],[w29,w15,w0,w3,w4,w1],[w37,w0,w2,w9,w5,w1],[w0,w2,w9,w17,w6,w1],[w29,w0,w2,w3,w17,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_1 : LevelN true s29_T 5 s29_d_5_1 := levelStep_fast (nl := 30) (nx := s29_x_4) (decHints s29_P 15 [15840302545061186891,9577944970203]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_2 : List (List Nat) := [[w75,w2,w9,w4,w6,w1],[w0,w2,w9,w136,w6,w1],[w29,w0,w2,w3,w136,w1],[w76,w2,w9,w4,w6,w1],[w42,w2,w9,w7,w6,w1],[w29,w42,w2,w3,w7,w1],[w35,w2,w9,w7,w6,w1],[w29,w35,w2,w3,w7,w1],[w10,w0,w2,w9,w7,w1],[w10,w2,w9,w7,w6,w1],[w56,w2,w9,w7,w6,w1],[w0,w2,w57,w7,w6,w1],[w87,w0,w2,w7,w6,w1],[w0,w102,w3,w7,w5,w1],[w60,w10,w2,w3,w4,w1],[w10,w2,w3,w9,w48,w1],[w10,w2,w3,w57,w4,w1],[w87,w10,w2,w3,w4,w1],[w0,w31,w9,w4,w6,w1],[w0,w27,w9,w4,w6,w1],[w0,w102,w3,w4,w6,w1],[w0,w2,w9,w48,w6,w1],[w60,w10,w0,w2,w4,w1],[w10,w0,w2,w9,w48,w1],[w137,w2,w9,w4,w6,w1],[w60,w2,w9,w4,w6,w1],[w10,w2,w9,w48,w6,w1],[w173,w2,w9,w4,w6,w1],[w77,w0,w2,w9,w4,w6],[w138,w2,w9,w4,w6,w1],[w0,w2,w9,w139,w6,w1],[w29,w0,w31,w3,w4,w1],[w29,w0,w27,w3,w4,w1],[w29,w0,w2,w3,w139,w1],[w85,w0,w102,w3,w5,w1],[w64,w0,w102,w3,w4,w1],[w0,w237,w3,w4,w5,w1],[w18,w0,w2,w3,w174,w1],[w18,w52,w0,w2,w3,w4],[w140,w52,w0,w2,w3,w4],[w8,w52,w0,w2,w3,w4],[w52,w82,w0,w2,w3,w4],[w52,w0,w2,w3,w7,w5],[w85,w52,w0,w2,w3,w5],[w52,w0,w2,w3,w4,w6],[w64,w52,w0,w2,w3,w4],[w11,w10,w2,w16,w4,w1],[w65,w10,w2,w3,w4,w1],[w10,w2,w3,w66,w4,w1],[w11,w10,w2,w3,w48,w1],[w11,w0,w2,w16,w7,w1],[w18,w0,w175,w3,w4,w1],[w18,w0,w53,w3,w4,w1],[w18,w0,w2,w26,w4,w1],[w18,w0,w2,w3,w176,w1],[w11,w60,w0,w2,w4,w1],[w18,w86,w0,w2,w4,w1],[w18,w0,w22,w3,w4,w1],[w18,w15,w0,w3,w4,w1],[w18,w0,w2,w3,w17,w1],[w18,w0,w2,w33,w7,w1],[w18,w42,w2,w3,w7,w1],[w18,w35,w2,w3,w7,w1],[w18,w19,w0,w2,w7,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_2 : LevelN true s29_T 5 s29_d_5_2 := levelStep_fast (nl := 30) (nx := s29_x_4) (decHints s29_P 26 [11815545056227357360,17379147906323013869,15068782652249015955,922394460434857694]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_3 : List (List Nat) := [[w18,w0,w31,w3,w4,w1],[w18,w0,w27,w3,w4,w1],[w140,w0,w53,w3,w4,w1],[w82,w0,w53,w3,w4,w1],[w8,w0,w53,w3,w4,w1],[w0,w53,w3,w7,w5,w1],[w85,w0,w53,w3,w5,w1],[w0,w53,w3,w4,w6,w1],[w64,w0,w53,w3,w4,w1],[w140,w86,w0,w2,w4,w1],[w11,w85,w88,w2,w5,w1],[w11,w0,w31,w7,w5,w1],[w0,w22,w3,w67,w5,w1],[w15,w0,w3,w67,w5,w1],[w0,w22,w3,w4,w61,w1],[w15,w0,w3,w4,w61,w1],[w0,w2,w3,w17,w61,w1],[w8,w112,w0,w3,w4,w1],[w112,w82,w0,w3,w4,w1],[w24,w0,w22,w4,w6,w1],[w15,w24,w0,w4,w6,w1],[w37,w24,w0,w2,w5,w1],[w24,w0,w2,w17,w6,w1],[w24,w10,w13,w2,w4,w1],[w24,w0,w2,w48,w6,w1],[w24,w10,w0,w2,w48,w1],[w77,w24,w0,w2,w4,w6],[w177,w0,w2,w16,w4,w1],[w0,w2,w16,w141,w4,w1],[w103,w0,w2,w3,w16,w4],[w8,w0,w2,w141,w7,w1],[w8,w0,w2,w3,w178,w4],[w8,w103,w0,w2,w3,w7],[w0,w2,w16,w4,w179,w1],[w8,w0,w180,w3,w4,w1],[w0,w22,w3,w16,w4,w1],[w15,w0,w3,w16,w4,w1],[w0,w2,w3,w16,w17,w1],[w0,w2,w16,w50,w4,w1],[w0,w2,w3,w16,w178,w4],[w0,w2,w3,w16,w238,w1],[w42,w2,w3,w16,w7,w1],[w35,w2,w3,w16,w7,w1],[w0,w31,w3,w16,w4,w1],[w0,w27,w3,w16,w4,w1],[w0,w2,w3,w16,w239,w1],[w0,w240,w3,w16,w4,w1],[w0,w180,w3,w16,w4,w1],[w8,w0,w241,w3,w4,w1],[w8,w0,w22,w3,w17,w1],[w8,w0,w22,w3,w7,w1],[w8,w15,w0,w3,w17,w1],[w8,w15,w0,w3,w7,w1],[w8,w23,w0,w2,w3,w17],[w8,w37,w0,w2,w3,w1],[w8,w78,w0,w2,w3,w1],[w0,w116,w3,w4,w1,w97],[w135,w0,w116,w3,w4,w1],[w8,w55,w0,w27,w3,w4],[w8,w42,w2,w3,w181,w1],[w8,w35,w42,w2,w3,w1],[w8,w35,w58,w2,w3,w1],[w242,w8,w35,w2,w3,w1],[w8,w104,w0,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_3 : LevelN true s29_T 5 s29_d_5_3 := levelStep_fast (nl := 30) (nx := s29_x_4) (decHints s29_P 14 [15798570503749447628,18302874424446342367,274256]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_4 : List (List Nat) := [[w8,w0,w31,w3,w7,w1],[w8,w0,w27,w3,w7,w1],[w0,w22,w26,w4,w6,w1],[w0,w22,w3,w105,w5,w1],[w0,w22,w3,w142,w5,w1],[w0,w22,w3,w4,w117,w1],[w54,w0,w22,w4,w6,w1],[w37,w0,w22,w3,w5,w1],[w0,w22,w3,w17,w6,w1],[w143,w0,w22,w3,w17,w1],[w78,w0,w22,w3,w5,w1],[w10,w13,w22,w3,w4,w1],[w0,w22,w3,w7,w6,w1],[w10,w0,w22,w3,w4,w1],[w15,w0,w26,w4,w6,w1],[w15,w0,w3,w105,w5,w1],[w15,w0,w3,w142,w5,w1],[w15,w0,w3,w4,w117,w1],[w15,w54,w0,w4,w6,w1],[w37,w15,w0,w3,w5,w1],[w15,w0,w3,w17,w6,w1],[w143,w15,w0,w3,w17,w1],[w15,w78,w0,w3,w5,w1],[w15,w10,w13,w3,w4,w1],[w15,w0,w3,w243,w5,w1],[w15,w0,w3,w4,w244,w1],[w15,w0,w3,w7,w6,w1],[w15,w10,w0,w3,w4,w1],[w37,w0,w2,w26,w5,w1],[w0,w2,w26,w17,w6,w1],[w10,w13,w2,w26,w4,w1],[w23,w0,w2,w26,w4,w6],[w0,w2,w26,w7,w6,w1],[w10,w2,w3,w26,w4,w1],[w10,w0,w2,w26,w4,w1],[w10,w2,w26,w4,w6,w1],[w56,w2,w26,w4,w6,w1],[w0,w2,w26,w105,w6,w1],[w0,w2,w3,w17,w117,w1],[w37,w54,w0,w2,w5,w1],[w54,w0,w2,w17,w6,w1],[w54,w10,w13,w2,w4,w1],[w10,w13,w2,w3,w17,w1],[w245,w0,w2,w3,w5,w1],[w0,w2,w3,w17,w118,w1],[w37,w0,w49,w2,w5,w1],[w25,w37,w0,w2,w5,w1],[w37,w23,w0,w2,w3,w5],[w23,w0,w2,w3,w17,w6],[w246,w37,w0,w2,w3,w1],[w37,w0,w2,w3,w6,w1],[w10,w0,w2,w3,w17,w1],[w10,w2,w3,w17,w6,w1],[w10,w2,w3,w17,w1],[w56,w2,w3,w17,w6,w1],[w20,w10,w13,w2,w3,w4],[w247,w0,w2,w3,w5,w1],[w96,w13,w2,w3,w4,w1],[w23,w10,w13,w2,w3,w4],[w248,w0,w3,w7,w5,w1],[w78,w0,w2,w3,w6,w1],[w10,w13,w2,w3,w7,w1],[w131,w0,w3,w4,w6,w1],[w10,w13,w2,w3,w48,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_4 : LevelN true s29_T 5 s29_d_5_4 := levelStep_fast (nl := 30) (nx := s29_x_4) (decHints s29_P 38 [17321110383451316172,4594796223271350098,7131185869271032060,10049218522760214543,16135637710735937759,2266998191377740048,16350270419184]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_5 : List (List Nat) := [[w144,w10,w13,w2,w3,w4],[w106,w0,w2,w50,w4,w1],[w10,w2,w3,w50,w4,w1],[w0,w2,w3,w182,w40,w1],[w106,w145,w0,w2,w4,w1],[w0,w2,w3,w107,w40,w1],[w249,w0,w2,w3,w4,w1],[w42,w2,w3,w7,w40,w1],[w35,w2,w3,w7,w40,w1],[w106,w0,w2,w3,w7,w1],[w250,w0,w2,w3,w4,w1],[w20,w96,w2,w3,w4,w1],[w119,w0,w2,w3,w7,w1],[w20,w10,w2,w3,w7,w1],[w10,w2,w3,w4,w251,w1],[w20,w10,w2,w3,w48,w1],[w96,w0,w2,w3,w252,w1],[w253,w55,w0,w2,w3,w4],[w55,w82,w0,w27,w3,w4],[w108,w0,w2,w7,w6,w1],[w0,w58,w33,w7,w6,w1],[w10,w0,w2,w33,w7,w1],[w0,w59,w33,w7,w6,w1],[w183,w0,w2,w7,w5,w1],[w0,w254,w2,w3,w4,w1],[w0,w2,w184,w4,w6,w1],[w19,w23,w0,w2,w7,w6],[w255,w0,w3,w7,w5,w1],[w104,w0,w2,w3,w7,w6],[w256,w10,w0,w2,w3,w1],[w19,w10,w0,w2,w7,w1],[w77,w0,w2,w3,w7,w6],[w0,w69,w2,w7,w6,w1],[w19,w0,w31,w7,w6,w1],[w0,w31,w7,w6,w1],[w19,w0,w27,w7,w6,w1],[w19,w0,w2,w89,w7,w6],[w19,w0,w2,w7,w70,w6],[w185,w10,w2,w3,w4,w1],[w77,w10,w0,w2,w3,w4],[w138,w10,w2,w3,w4,w1],[w186,w10,w2,w3,w4,w1],[w10,w0,w2,w3,w257,w1],[w130,w10,w0,w2,w3,w4],[w10,w0,w2,w3,w258,w1],[w10,w0,w259,w3,w4,w1],[w131,w10,w0,w3,w4,w1],[w10,w0,w2,w3,w260,w1],[w10,w0,w31,w3,w4,w1],[w10,w0,w27,w3,w4,w1],[w261,w0,w3,w4,w6,w1],[w187,w0,w2,w3,w262,w1],[w146,w0,w31,w3,w4,w1],[w146,w0,w27,w3,w4,w1],[w263,w0,w27,w3,w4,w1],[w0,w27,w3,w264,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_5 : LevelN true s29_T 5 s29_d_5_5 := levelStep_fast (nl := 30) (nx := s29_x_4) (decHints s29_P 24 [8921646199671426554,17321654285526632239,16111047193244147981,1144451601728528]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5 : List (List Nat) := ((s29_d_5_0 ++ (s29_d_5_1 ++ s29_d_5_2)) ++ (s29_d_5_3 ++ (s29_d_5_4 ++ s29_d_5_5)))
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := (LevelN_append (LevelN_append s29_l_5_0 (LevelN_append s29_l_5_1 s29_l_5_2)) (LevelN_append s29_l_5_3 (LevelN_append s29_l_5_4 s29_l_5_5)))
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_5 : 376 = s29_d_5.length := by decide +kernel
def s29_d_6_0 : List (List Nat) := [[w11,w14,w12,w3,w4,w5,w1],[w14,w12,w13,w3,w4,w5,w1],[w14,w12,w0,w3,w7,w5,w1],[w14,w12,w0,w3,w4,w6,w1],[w11,w12,w2,w47,w4,w5,w1],[w12,w0,w2,w47,w4,w6,w1],[w30,w0,w2,w47,w4,w5,w1],[w11,w0,w2,w47,w4,w5,w1],[w8,w0,w2,w3,w47,w4,w1],[w0,w2,w3,w47,w7,w5,w1],[w0,w2,w3,w47,w4,w6,w1],[w0,w2,w47,w4,w6,w1],[w8,w79,w0,w2,w3,w4,w1],[w79,w0,w2,w3,w7,w5,w1],[w79,w0,w2,w3,w4,w6,w1],[w12,w0,w2,w3,w265,w5,w1],[w12,w0,w2,w3,w4,w266,w1],[w11,w111,w12,w2,w4,w5,w1],[w111,w12,w0,w2,w4,w6,w1],[w0,w2,w3,w167,w4,w5,w1],[w8,w120,w0,w2,w3,w4,w1],[w120,w0,w2,w3,w7,w5,w1],[w120,w0,w2,w3,w4,w6,w1],[w90,w12,w13,w2,w3,w4,w5],[w0,w2,w3,w267,w4,w5,w1],[w8,w90,w0,w2,w3,w4,w1],[w90,w0,w2,w3,w7,w5,w1],[w90,w0,w2,w3,w4,w6,w1],[w113,w12,w0,w3,w4,w5,w1],[w113,w0,w3,w4,w5,w1],[w12,w0,w34,w3,w7,w5,w1],[w12,w0,w34,w3,w4,w6,w1],[w12,w0,w2,w3,w41,w5,w1],[w12,w0,w2,w3,w4,w39,w1],[w83,w0,w2,w3,w4,w5,w1],[w11,w12,w2,w9,w4,w5,w1],[w8,w12,w2,w3,w9,w4,w1],[w12,w0,w2,w9,w4,w6,w1],[w29,w12,w0,w2,w3,w4,w1],[w83,w12,w2,w3,w4,w5,w1],[w83,w2,w3,w9,w4,w5,w1],[w12,w2,w3,w9,w7,w5,w1],[w12,w2,w3,w9,w4,w6,w1],[w12,w2,w9,w4,w6,w1],[w29,w12,w2,w3,w9,w4,w1],[w12,w2,w3,w57,w4,w5,w1],[w87,w12,w2,w3,w4,w5,w1],[w18,w12,w0,w2,w3,w4,w1],[w8,w11,w12,w2,w3,w4,w1],[w11,w12,w121,w3,w4,w5,w1],[w11,w12,w62,w3,w4,w5,w1],[w18,w11,w12,w2,w3,w4,w1],[w65,w12,w2,w3,w4,w5,w1],[w12,w2,w3,w66,w4,w5,w1],[w11,w12,w2,w3,w7,w5,w1],[w11,w12,w2,w3,w4,w6,w1],[w0,w2,w169,w3,w4,w5,w1],[w12,w0,w2,w3,w67,w5,w1],[w12,w0,w2,w3,w4,w61,w1],[w24,w12,w0,w2,w4,w6,w1],[w8,w12,w0,w122,w3,w4,w1],[w8,w12,w0,w71,w3,w4,w1],[w12,w0,w2,w3,w16,w4,w1],[w8,w12,w13,w2,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 90 [15262902365637546163,13623829836887703795,831265277535426877,11743768836764125231,2517533035350202687,1292735509800358640,17523238714046663884,5425467619619765683,14755434015854162735,12983600854067789116,6710911136278068418,17145]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_1 : List (List Nat) := [[w8,w20,w12,w2,w3,w4,w1],[w8,w12,w0,w2,w3,w7,w1],[w12,w0,w2,w3,w17,w5,w1],[w20,w12,w13,w2,w3,w4,w5],[w15,w12,w13,w3,w4,w5,w1],[w12,w2,w3,w26,w4,w5,w1],[w12,w13,w2,w3,w17,w5,w1],[w12,w13,w2,w3,w7,w5,w1],[w12,w13,w2,w3,w4,w6,w1],[w12,w0,w2,w3,w4,w40,w1],[w12,w2,w3,w50,w4,w5,w1],[w20,w12,w2,w3,w4,w40,w1],[w20,w12,w2,w3,w7,w5,w1],[w20,w12,w2,w3,w4,w6,w1],[w268,w0,w2,w3,w7,w5,w1],[w269,w0,w2,w3,w7,w5,w1],[w12,w0,w2,w3,w7,w6,w1],[w132,w0,w2,w3,w4,w6,w1],[w168,w0,w2,w3,w4,w6,w1],[w12,w10,w0,w2,w3,w4,w1],[w0,w2,w3,w270,w4,w5,w1],[w12,w2,w3,w188,w4,w5,w1],[w109,w12,w2,w3,w4,w5,w1],[w12,w0,w2,w3,w101,w5,w1],[w12,w0,w2,w3,w4,w147,w1],[w271,w0,w2,w3,w4,w5,w1],[w148,w0,w2,w3,w4,w5,w1],[w0,w2,w34,w3,w41,w5,w1],[w0,w2,w34,w3,w4,w39,w1],[w98,w30,w0,w2,w3,w4,w1],[w0,w2,w272,w3,w4,w5,w1],[w18,w0,w2,w34,w3,w4,w1],[w98,w11,w0,w2,w3,w4,w1],[w0,w2,w34,w3,w16,w4,w1],[w8,w84,w0,w2,w3,w4,w1],[w8,w0,w2,w34,w3,w7,w1],[w273,w84,w0,w2,w3,w4,w1],[w84,w0,w2,w3,w7,w5,w1],[w84,w0,w2,w3,w4,w6,w1],[w98,w0,w2,w3,w7,w1],[w0,w2,w274,w3,w7,w5,w1],[w0,w2,w34,w3,w7,w6,w1],[w10,w0,w2,w34,w3,w4,w1],[w0,w2,w133,w3,w4,w6,w1],[w0,w2,w133,w3,w4,w1],[w30,w0,w2,w46,w4,w5,w1],[w11,w0,w2,w46,w4,w5,w1],[w8,w0,w2,w3,w46,w4,w1],[w0,w2,w3,w46,w7,w5,w1],[w0,w2,w3,w46,w4,w6,w1],[w0,w2,w46,w4,w6,w1],[w0,w2,w3,w46,w171,w5,w1],[w30,w0,w2,w3,w44,w5,w1],[w0,w2,w3,w9,w44,w5,w1],[w11,w0,w2,w3,w44,w5,w1],[w24,w0,w2,w3,w44,w5,w1],[w8,w0,w2,w3,w44,w1],[w0,w2,w3,w44,w6,w1],[w28,w14,w0,w3,w7,w5,w1],[w28,w14,w0,w3,w4,w6,w1],[w28,w149,w0,w3,w4,w5,w1],[w28,w0,w2,w3,w41,w5,w1],[w28,w0,w2,w3,w4,w39,w1],[w28,w0,w2,w9,w4,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 153 [6985085637462716850,7664029240631710450,3520615689194101823,4633279393241319731,9291692692315834127,9293495449432416043,765692251367052992,4644895351400161467,9651326124093125812,13290960380608323339,17356610183387706096,834837846024991231,216699501317676808,6845543935502224703,16569903863999288317,17880118654780427583,17714270726436930061,113008417]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_2 : List (List Nat) := [[w29,w28,w0,w2,w3,w4,w1],[w28,w0,w62,w3,w4,w5,w1],[w18,w28,w0,w2,w3,w4,w1],[w28,w0,w2,w3,w67,w5,w1],[w28,w0,w2,w3,w4,w61,w1],[w28,w24,w0,w2,w4,w6,w1],[w8,w28,w0,w71,w3,w4,w1],[w28,w0,w2,w3,w16,w4,w1],[w8,w28,w0,w2,w3,w7,w1],[w0,w2,w114,w3,w7,w5,w1],[w0,w2,w114,w3,w5,w1],[w28,w0,w2,w3,w7,w6,w1],[w0,w2,w275,w3,w4,w6,w1],[w28,w10,w0,w2,w3,w4,w1],[w0,w2,w3,w38,w4,w32,w1],[w0,w2,w3,w38,w4,w5,w45],[w0,w21,w2,w3,w38,w4,w5],[w14,w0,w2,w38,w7,w5,w1],[w14,w0,w2,w3,w4,w99,w1],[w8,w0,w2,w3,w38,w4,w1],[w0,w2,w3,w38,w7,w5,w1],[w0,w2,w38,w7,w5,w1],[w0,w2,w3,w38,w4,w6,w1],[w0,w2,w3,w38,w4,w99,w1],[w0,w2,w3,w100,w4,w5],[w150,w0,w2,w3,w7,w5,w1],[w150,w0,w2,w3,w4,w6,w1],[w0,w51,w2,w3,w4,w32,w1],[w0,w51,w2,w3,w4,w5,w45],[w0,w51,w21,w2,w3,w4,w5],[w14,w0,w2,w3,w115,w5,w1],[w14,w0,w2,w3,w4,w134,w1],[w14,w0,w51,w2,w7,w5,w1],[w0,w2,w3,w4,w32,w45],[w0,w21,w2,w3,w4,w32,w1],[w0,w21,w2,w3,w4,w32],[w11,w14,w2,w3,w4,w32,w1],[w14,w13,w2,w3,w4,w32,w1],[w14,w0,w2,w3,w7,w32,w1],[w74,w14,w0,w2,w3,w4,w1],[w30,w0,w2,w3,w4,w32,w1],[w11,w0,w2,w3,w4,w32,w1],[w13,w0,w2,w3,w4,w32,w1],[w0,w2,w3,w7,w32,w1],[w74,w0,w2,w3,w4,w1],[w0,w2,w80,w3,w4,w32,w1],[w19,w0,w2,w3,w4,w32,w1],[w0,w2,w3,w172,w4,w5,w1],[w151,w0,w2,w3,w7,w5,w1],[w151,w0,w2,w3,w4,w6,w1],[w11,w14,w2,w3,w4,w5,w45],[w14,w0,w2,w3,w7,w5,w45],[w14,w0,w2,w3,w4,w6,w45],[w14,w13,w21,w2,w3,w4,w5],[w11,w14,w21,w2,w3,w4,w5],[w14,w0,w21,w2,w3,w7,w5],[w14,w0,w21,w2,w3,w4,w6],[w8,w0,w21,w2,w3,w4,w1],[w0,w2,w3,w189,w4,w5,w1],[w0,w21,w2,w3,w7,w5,w1],[w0,w21,w2,w3,w4,w6,w1],[w30,w0,w21,w2,w3,w4,w5],[w11,w0,w21,w2,w3,w4,w5],[w8,w0,w21,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_2 : LevelN true s29_T 6 s29_d_6_2 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 232 [13636665690293469663,12979112406790667406,13519537384125617655,17708561587601535152,16572613245057212445,2235748384340832347,1007855333847965541,8021458973535268611,16088817332909438129,820200699859808304,4931163475458252555,1287842161437515257,4575971636357963253,6266359007648328638,18392423828883189983,17439334183971975913,1006114123490718234,17343123519893905219,17595809983172135722,5984704801960062724,17683156197228082463,17397307475798749965,1511788891261522461,16106841080317151599,16085455511681824033,5301774404050093857,12628175763504315124,12371870833192155909,355907501941454044,13818925273317945679,8040886244486555428,9437345019212164970,12896672859940688629,2530449510164252402,752056007588510767]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_3 : List (List Nat) := [[w15,w0,w21,w3,w4,w5],[w0,w21,w2,w3,w189,w4,w5],[w276,w0,w21,w2,w3,w4,w5],[w0,w21,w2,w3,w7,w5],[w0,w21,w2,w3,w4,w6],[w14,w0,w2,w3,w41,w5,w1],[w14,w0,w2,w3,w4,w39,w1],[w14,w2,w3,w9,w7,w5,w1],[w14,w2,w3,w9,w4,w6,w1],[w14,w2,w9,w4,w6,w1],[w14,w2,w3,w57,w4,w5,w1],[w18,w14,w0,w2,w3,w4,w1],[w8,w11,w14,w2,w3,w4,w1],[w11,w148,w2,w3,w4,w5,w1],[w14,w148,w2,w3,w4,w5,w1],[w18,w11,w14,w2,w3,w4,w1],[w65,w14,w2,w3,w4,w5,w1],[w14,w2,w3,w66,w4,w5,w1],[w11,w14,w2,w3,w7,w5,w1],[w11,w14,w2,w3,w4,w6,w1],[w14,w0,w2,w3,w16,w4,w1],[w8,w14,w13,w2,w3,w4,w1],[w8,w14,w0,w2,w3,w7,w1],[w14,w0,w2,w3,w17,w5,w1],[w14,w2,w3,w26,w4,w5,w1],[w14,w13,w2,w3,w17,w5,w1],[w14,w13,w2,w3,w7,w5,w1],[w14,w13,w2,w3,w4,w6,w1],[w14,w2,w3,w50,w4,w5,w1],[w14,w20,w2,w3,w7,w5,w1],[w14,w20,w2,w3,w4,w6,w1],[w277,w0,w2,w3,w7,w5,w1],[w0,w278,w2,w3,w7,w5,w1],[w14,w0,w2,w3,w7,w6,w1],[w279,w0,w2,w3,w4,w6,w1],[w14,w0,w43,w2,w3,w4,w1],[w0,w43,w2,w3,w4,w6,w1],[w0,w43,w2,w3,w4,w1],[w14,w10,w0,w2,w3,w4,w1],[w0,w2,w3,w280,w4,w5,w1],[w109,w14,w2,w3,w4,w5,w1],[w14,w0,w2,w3,w101,w5,w1],[w14,w0,w2,w3,w4,w147,w1],[w281,w0,w2,w3,w4,w5,w1],[w8,w149,w0,w2,w3,w4,w1],[w8,w0,w2,w3,w41,w1],[w13,w0,w2,w3,w41,w5,w1],[w20,w0,w2,w3,w41,w5,w1],[w0,w36,w2,w3,w41,w5,w1],[w23,w0,w2,w3,w41,w5,w1],[w0,w2,w9,w4,w39,w1],[w13,w0,w2,w3,w4,w39,w1],[w20,w0,w2,w3,w4,w39,w1],[w0,w36,w2,w3,w4,w39,w1],[w23,w0,w2,w3,w4,w39,w1],[w8,w190,w0,w2,w3,w4,w1],[w86,w0,w2,w4,w5,w1],[w8,w30,w0,w2,w16,w4,w1],[w30,w0,w2,w16,w4,w1],[w30,w0,w22,w3,w4,w5,w1],[w15,w30,w0,w3,w4,w5,w1],[w30,w0,w2,w26,w4,w5,w1],[w30,w0,w2,w3,w17,w5,w1],[w30,w0,w2,w3,w4,w40,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_3 : LevelN true s29_T 6 s29_d_6_3 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 223 [2159387257053765410,3040457046408195955,17955806610448921055,16090037274220110458,17919795404548013361,3441609889150887590,17794222393466538827,13704699918024826641,5405478373217605076,8499219710141378334,4908343598426290447,8022069773035942015,572574939177026227,18261940301262159878,4674637395735048733,17322886917773203442,16080871099868315671,17545948369695480129,4746620765296176896,4746595223120856251,13060966629623772224,14131725613357342196,7130377845309522399,5400299274698350445,3682658349503066763,6569392152824253943,9162779047369878107,18280052552792872372,2290996026074132970,14791324560320175608,12880159822975188779,1954785374515360434,4674611822344481711,7244963522202565370]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_4 : List (List Nat) := [[w0,w282,w2,w3,w4,w5,w1],[w18,w0,w2,w3,w9,w4,w1],[w11,w0,w2,w9,w7,w5,w1],[w11,w0,w2,w9,w4,w6,w1],[w29,w11,w0,w2,w3,w4,w1],[w18,w11,w0,w2,w9,w4,w1],[w18,w0,w2,w9,w4,w1],[w8,w0,w72,w2,w3,w4,w1],[w8,w0,w2,w3,w9,w7,w1],[w8,w0,w2,w3,w57,w4,w1],[w0,w22,w3,w9,w4,w5,w1],[w15,w0,w3,w9,w4,w5,w1],[w0,w2,w3,w9,w17,w5,w1],[w13,w0,w2,w9,w4,w6,w1],[w29,w13,w0,w2,w3,w4,w1],[w75,w2,w3,w9,w4,w5,w1],[w0,w72,w3,w33,w4,w5,w1],[w0,w2,w9,w33,w4,w6,w1],[w29,w0,w2,w3,w33,w4,w1],[w73,w2,w3,w9,w4,w5,w1],[w25,w0,w2,w9,w4,w6,w1],[w29,w25,w0,w2,w3,w4,w1],[w0,w72,w2,w9,w4,w6,w1],[w29,w0,w72,w2,w3,w4,w1],[w0,w72,w2,w3,w7,w5,w1],[w0,w72,w2,w3,w4,w6,w1],[w0,w2,w3,w9,w136,w5,w1],[w152,w0,w2,w9,w4,w6,w1],[w29,w152,w0,w2,w3,w4,w1],[w0,w36,w2,w9,w4,w6,w1],[w29,w0,w36,w2,w3,w4,w1],[w76,w2,w3,w9,w4,w5,w1],[w0,w283,w2,w3,w4,w5,w1],[w23,w0,w2,w9,w4,w6,w1],[w29,w23,w0,w2,w3,w4,w1],[w42,w2,w3,w9,w7,w5,w1],[w35,w2,w3,w9,w7,w5,w1],[w0,w2,w9,w7,w6,w1],[w29,w0,w2,w3,w9,w7,w1],[w29,w0,w2,w3,w7,w1],[w0,w2,w3,w57,w7,w5,w1],[w87,w0,w2,w3,w7,w5,w1],[w10,w0,w2,w3,w9,w4,w1],[w10,w2,w3,w9,w4,w6,w1],[w10,w2,w3,w9,w4,w1],[w56,w2,w3,w9,w4,w6,w1],[w19,w0,w2,w9,w4,w6,w1],[w0,w2,w3,w57,w4,w6,w1],[w87,w0,w2,w3,w4,w6,w1],[w10,w0,w2,w9,w4,w6,w1],[w10,w0,w2,w9,w4,w1],[w10,w2,w9,w4,w6,w1],[w56,w2,w9,w4,w6,w1],[w0,w59,w2,w9,w4,w6,w1],[w91,w0,w2,w9,w4,w6,w1],[w0,w2,w57,w9,w4,w6,w1],[w0,w2,w9,w4,w70,w6,w1],[w63,w2,w3,w9,w4,w5,w1],[w0,w31,w3,w9,w4,w5,w1],[w0,w27,w3,w9,w4,w5,w1],[w29,w19,w0,w2,w3,w4,w1],[w29,w0,w2,w3,w57,w4,w1],[w0,w2,w3,w9,w139,w5,w1],[w0,w102,w3,w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_4 : LevelN true s29_T 6 s29_d_6_4 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 237 [17346529719238179291,17419805349391940016,14743020140446919634,9196570045317851979,17834038978583887621,7779211170556119883,13096252171302122687,21121432473795574,5827549087875248477,2158861978175938033,13764892168051977030,17346317205323379896,17978107990038396855,52911865373020087,9581214328374848426,11239435643449420559,12374975893688249131,17748488025877887055,17635585203683193314,15844493009932195613,2161217523150601519,62975618213248823,3971601397641114809,5148141084655022351,7748194655712299001,13362707083620469564,5425679741378046964,17951326110968045389,18155333695975410658,1102059519602346769,1737809038389808369,9358213391494209387,2158211443059532210,9181511558801514280,5196586625728519671,17830277969289723733,26653]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_5 : List (List Nat) := [[w11,w73,w2,w3,w4,w5,w1],[w79,w0,w121,w3,w4,w5,w1],[w18,w79,w0,w2,w3,w4,w1],[w18,w0,w2,w121,w3,w4,w1],[w284,w11,w0,w2,w3,w4,w1],[w11,w75,w2,w3,w4,w5,w1],[w11,w0,w2,w3,w174,w5,w1],[w153,w0,w62,w3,w4,w5,w1],[w18,w153,w0,w2,w3,w4,w1],[w18,w0,w62,w2,w3,w4,w1],[w11,w0,w2,w3,w4,w285,w1],[w11,w52,w0,w2,w3,w4,w5],[w8,w0,w62,w2,w3,w4,w1],[w52,w0,w2,w3,w4,w5],[w0,w62,w3,w33,w4,w5,w1],[w0,w62,w2,w3,w7,w5,w1],[w0,w62,w2,w3,w4,w6,w1],[w18,w11,w10,w2,w3,w4,w1],[w11,w10,w0,w2,w3,w4,w1],[w11,w10,w2,w3,w4,w1],[w18,w11,w0,w2,w16,w4,w1],[w11,w0,w2,w3,w16,w4,w1],[w11,w0,w2,w16,w4,w1],[w18,w65,w0,w2,w3,w4,w1],[w18,w0,w2,w3,w66,w4,w1],[w18,w11,w24,w0,w2,w4,w1],[w18,w11,w0,w2,w3,w7,w1],[w18,w24,w0,w2,w4,w1],[w18,w13,w0,w2,w3,w4,w1],[w18,w20,w0,w2,w3,w4,w1],[w18,w0,w2,w3,w33,w4,w1],[w18,w25,w0,w2,w3,w4,w1],[w18,w0,w36,w2,w3,w4,w1],[w18,w23,w0,w2,w3,w4,w1],[w18,w0,w2,w3,w7,w1],[w18,w19,w0,w2,w3,w4,w1],[w11,w63,w2,w3,w4,w5,w1],[w11,w0,w175,w3,w4,w5,w1],[w11,w0,w53,w3,w4,w5,w1],[w11,w0,w2,w26,w4,w5,w1],[w11,w0,w2,w3,w176,w5,w1],[w0,w53,w3,w4,w5,w1],[w8,w65,w0,w2,w3,w4,w1],[w65,w0,w2,w3,w7,w5,w1],[w65,w0,w2,w3,w4,w6,w1],[w11,w0,w2,w3,w4,w286,w1],[w8,w0,w2,w3,w66,w4,w1],[w0,w2,w3,w66,w7,w5,w1],[w0,w2,w3,w66,w4,w6,w1],[w11,w86,w0,w2,w4,w5,w1],[w8,w11,w0,w2,w16,w4,w1],[w8,w11,w0,w2,w191,w4,w1],[w8,w11,w0,w2,w3,w7,w1],[w11,w0,w22,w3,w4,w5,w1],[w11,w15,w0,w3,w4,w5,w1],[w11,w0,w2,w3,w17,w5,w1],[w11,w0,w2,w3,w4,w40,w1],[w11,w108,w2,w3,w4,w5,w1],[w11,w0,w2,w33,w7,w5,w1],[w11,w88,w2,w3,w4,w5,w1],[w287,w0,w2,w3,w4,w5,w1],[w288,w0,w2,w3,w4,w5,w1],[w11,w123,w2,w3,w4,w5,w1],[w11,w76,w2,w3,w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_5 : LevelN true s29_T 6 s29_d_6_5 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 203 [3122417257595133707,17834781775074691988,2159774052200341297,10961192503803070872,18195069414505510464,18411242939695222572,305385694199482653,5277164958155021814,15839991454139132747,10736158633700511967,13137246012763951327,12878399698777275837,4806109639667612338,18338423606674932468,13371714655329675549,10511361574704682238,13775330045327301547,1005062156019088594,11672009759078173648,18180893118016098091,13479040293441074445,16945686147991852274,861017178885795627,814295708233965040,2159917883282291231,9952378704764198762,11664049047600734687,14916124869198389447,13494554594148880629,10716629738478408954,644287400553225204,5756713654725358838,3553176985084]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_6 : List (List Nat) := [[w11,w42,w2,w3,w7,w5,w1],[w11,w35,w2,w3,w7,w5,w1],[w11,w19,w0,w2,w7,w5,w1],[w11,w10,w2,w3,w4,w6,w1],[w11,w56,w2,w3,w4,w6,w1],[w11,w69,w2,w3,w4,w5,w1],[w11,w0,w31,w3,w4,w5,w1],[w11,w0,w27,w3,w4,w5,w1],[w8,w154,w0,w2,w3,w4,w1],[w23,w154,w0,w3,w4,w5,w1],[w8,w0,w2,w3,w67,w1],[w13,w0,w2,w3,w67,w5,w1],[w0,w36,w2,w3,w67,w5,w1],[w23,w0,w2,w3,w67,w5,w1],[w13,w0,w2,w3,w4,w61,w1],[w0,w36,w2,w3,w4,w61,w1],[w23,w0,w2,w3,w4,w61,w1],[w8,w0,w192,w2,w3,w4,w1],[w112,w0,w3,w4,w5,w1],[w24,w0,w22,w3,w4,w5,w1],[w15,w24,w0,w3,w4,w5,w1],[w24,w0,w2,w3,w17,w5,w1],[w24,w13,w0,w2,w4,w6,w1],[w24,w0,w36,w2,w4,w6,w1],[w289,w0,w2,w3,w4,w5,w1],[w23,w24,w0,w2,w4,w6,w1],[w24,w10,w0,w2,w4,w6,w1],[w24,w10,w0,w2,w4,w1],[w24,w0,w59,w2,w4,w6,w1],[w91,w24,w0,w2,w4,w6,w1],[w24,w0,w2,w4,w70,w6,w1],[w0,w2,w122,w3,w16,w4,w1],[w8,w177,w0,w2,w3,w4,w1],[w8,w0,w2,w122,w3,w7,w1],[w0,w71,w2,w3,w16,w4,w1],[w0,w71,w2,w3,w4,w110,w1],[w8,w0,w2,w3,w141,w4,w1],[w8,w193,w0,w2,w3,w4,w1],[w8,w0,w290,w2,w3,w4,w1],[w8,w0,w71,w2,w3,w4,w291],[w8,w103,w0,w71,w2,w3,w4],[w8,w103,w0,w2,w3,w4,w1],[w8,w103,w0,w2,w3,w4],[w8,w0,w71,w2,w3,w7,w1],[w0,w2,w3,w16,w4,w110,w1],[w8,w0,w194,w2,w3,w4,w1],[w8,w0,w2,w3,w16,w7,w1],[w8,w0,w2,w3,w195,w4,w1],[w8,w196,w0,w2,w3,w4,w1],[w13,w0,w2,w3,w16,w4,w1],[w20,w0,w2,w3,w16,w4,w1],[w0,w2,w3,w16,w33,w4,w1],[w25,w0,w2,w3,w16,w4,w1],[w0,w194,w2,w3,w16,w4,w1],[w0,w2,w3,w16,w292,w4,w1],[w193,w0,w2,w3,w16,w4,w1],[w293,w0,w2,w3,w16,w4,w1],[w0,w36,w2,w3,w16,w4,w1],[w23,w0,w2,w3,w16,w4,w1],[w0,w2,w3,w16,w7,w1],[w19,w0,w2,w3,w16,w4,w1],[w0,w2,w3,w195,w16,w4,w1],[w196,w0,w2,w3,w16,w4,w1],[w8,w294,w0,w2,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_6 : LevelN true s29_T 6 s29_d_6_6 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 160 [3398054841400774411,17649848055971251711,12877334194053668959,14414647986802546610,17328524228996832759,2158827168723585821,122123893843299659,7563405187597858191,17838675720649609000,8901635759030734728,13028025019416746383,1007626728679295900,13784279298248494037,10307208213951401206,17074475431907430155,5827454495217163766,4604101519570957934,2246149399526514160,3151160109535337975,16099275709299493388,13385225220527093697,13970061571434018402,9163536322516079290,12879663676295871151,18429257355384763067,2098104240720250381,3371356639]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_7 : List (List Nat) := [[w8,w0,w2,w3,w295,w1],[w8,w296,w0,w2,w3,w4,w1],[w8,w13,w0,w2,w3,w4,w110],[w297,w8,w0,w2,w3,w4,w1],[w8,w0,w2,w3,w7,w110,w1],[w8,w0,w2,w3,w4,w179,w1],[w8,w13,w0,w22,w3,w4,w1],[w8,w0,w22,w3,w4,w1],[w8,w15,w13,w0,w3,w4,w1],[w8,w15,w0,w2,w3,w4,w1],[w8,w15,w0,w3,w4,w1],[w8,w0,w2,w3,w26,w4,w1],[w8,w13,w0,w2,w3,w17,w1],[w8,w0,w2,w3,w17,w1],[w8,w23,w13,w0,w2,w3,w4],[w8,w13,w0,w2,w3,w7,w1],[w8,w92,w0,w2,w3,w4,w1],[w8,w0,w2,w3,w50,w4,w1],[w8,w20,w0,w2,w3,w7,w1],[w8,w0,w116,w2,w3,w4,w1],[w0,w116,w2,w3,w4,w1],[w8,w155,w0,w2,w3,w4,w1],[w8,w0,w2,w3,w107,w1],[w8,w55,w0,w2,w3,w4,w1],[w8,w55,w0,w2,w3,w4],[w8,w19,w0,w49,w2,w4,w1],[w8,w0,w2,w3,w298,w4,w1],[w8,w75,w0,w2,w3,w4,w1],[w8,w0,w2,w3,w33,w7,w1],[w8,w299,w0,w2,w3,w4,w1],[w8,w73,w0,w2,w3,w4,w1],[w8,w124,w0,w2,w3,w4,w1],[w8,w0,w2,w3,w93,w4,w1],[w8,w25,w0,w2,w3,w7,w1],[w8,w25,w0,w2,w80,w4,w1],[w8,w25,w19,w0,w2,w4,w1],[w8,w197,w0,w2,w3,w4,w1],[w197,w0,w2,w3,w4,w1],[w8,w125,w2,w3,w4,w1],[w8,w94,w0,w2,w3,w4,w1],[w8,w94,w2,w3,w4,w1],[w8,w0,w2,w3,w198,w1],[w8,w0,w36,w2,w3,w7,w1],[w8,w300,w0,w2,w3,w4,w1],[w8,w76,w0,w2,w3,w4,w1],[w8,w0,w2,w3,w126,w4,w1],[w8,w23,w0,w2,w3,w7,w1],[w8,w19,w23,w0,w2,w3,w4],[w8,w0,w2,w3,w181,w7,w1],[w8,w42,w0,w2,w3,w7,w1],[w8,w42,w2,w3,w7,w1],[w8,w35,w0,w2,w3,w7,w1],[w8,w35,w2,w3,w7,w1],[w8,w0,w58,w2,w3,w7,w1],[w8,w127,w0,w2,w3,w7,w1],[w8,w19,w0,w2,w3,w7,w1],[w8,w0,w2,w3,w89,w7,w1],[w8,w0,w2,w3,w199,w4,w1],[w0,w2,w3,w199,w4,w1],[w8,w109,w0,w2,w3,w4,w1],[w8,w200,w0,w2,w3,w4,w1],[w8,w0,w2,w3,w101,w1],[w8,w301,w0,w2,w3,w4,w1],[w8,w63,w0,w2,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_7 : LevelN true s29_T 6 s29_d_6_7 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 187 [17341809084078979963,15122950061588823325,16068853326365535748,3409576130782430673,5729417994772018792,18017954266726866420,16108122040822615325,17537262737813993665,15122904831658593565,2157443925719981560,17602768519190142893,667292218848951581,4549755616910029488,13677958888789554786,10126556935881394,12682184243142461840,12725202857812689586,3169595340143722722,2160229804947666874,13659396907687825356,16098975418957542839,7353813385514710368,8866477288225345292,2237758989563530363,2251269845577244151,13310592394810640795,697010]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_8 : List (List Nat) := [[w8,w19,w0,w31,w3,w4,w1],[w8,w0,w31,w3,w4,w1],[w8,w19,w0,w27,w3,w4,w1],[w8,w0,w27,w2,w3,w4,w1],[w8,w0,w27,w3,w4,w1],[w0,w22,w3,w26,w4,w5,w1],[w54,w0,w22,w3,w4,w5,w1],[w0,w22,w3,w17,w5,w1],[w13,w0,w22,w3,w7,w5,w1],[w13,w0,w22,w3,w4,w6,w1],[w0,w22,w3,w7,w5,w1],[w0,w22,w3,w4,w6,w1],[w15,w0,w2,w3,w17,w5,w1],[w15,w0,w3,w26,w4,w5,w1],[w15,w54,w0,w3,w4,w5,w1],[w15,w0,w3,w17,w5,w1],[w15,w13,w0,w3,w7,w5,w1],[w15,w13,w0,w3,w4,w6,w1],[w0,w2,w3,w201,w4,w5,w1],[w15,w0,w2,w3,w7,w5,w1],[w15,w0,w2,w3,w4,w6,w1],[w15,w0,w3,w201,w4,w5,w1],[w15,w0,w302,w3,w4,w5,w1],[w15,w0,w3,w7,w5,w1],[w15,w0,w3,w4,w6,w1],[w0,w2,w3,w26,w17,w5,w1],[w13,w0,w2,w26,w4,w6,w1],[w13,w0,w2,w3,w105,w5,w1],[w23,w0,w2,w3,w26,w4,w5],[w0,w2,w3,w26,w7,w5,w1],[w0,w2,w3,w26,w4,w6,w1],[w0,w2,w26,w4,w6,w1],[w0,w2,w3,w26,w105,w5,w1],[w13,w0,w2,w3,w142,w5,w1],[w13,w0,w2,w3,w4,w117,w1],[w54,w0,w2,w3,w17,w5,w1],[w54,w13,w0,w2,w4,w6,w1],[w37,w13,w0,w2,w3,w5,w1],[w13,w0,w2,w3,w17,w6,w1],[w143,w13,w0,w2,w3,w17,w1],[w0,w49,w2,w3,w17,w5,w1],[w25,w0,w2,w3,w17,w5,w1],[w23,w0,w2,w3,w17,w5],[w37,w0,w2,w3,w5,w1],[w0,w2,w3,w17,w6,w1],[w20,w13,w0,w2,w3,w7,w5],[w20,w13,w0,w2,w3,w4,w6],[w0,w2,w303,w3,w4,w5,w1],[w13,w0,w2,w3,w107,w5,w1],[w13,w0,w2,w3,w4,w118,w1],[w0,w304,w2,w3,w4,w5,w1],[w23,w13,w0,w2,w3,w7,w5],[w23,w13,w0,w2,w3,w4,w6],[w305,w0,w2,w3,w7,w5,w1],[w78,w13,w0,w2,w3,w5,w1],[w78,w0,w2,w3,w7,w5,w1],[w78,w0,w2,w3,w5,w1],[w42,w13,w2,w3,w7,w5,w1],[w35,w13,w2,w3,w7,w5,w1],[w13,w0,w2,w3,w7,w6,w1],[w202,w0,w2,w3,w4,w6,w1],[w306,w0,w2,w3,w4,w6,w1],[w10,w13,w0,w2,w3,w4,w1],[w10,w13,w2,w3,w4,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_8 : LevelN true s29_T 6 s29_d_6_8 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 324 [16209861067438686783,17753822134968131059,18289644907214666781,16069757258965245873,17450356779163518945,3743021371531321253,16115562131788325343,3449227295193234657,17158135124703778298,18311057605895516160,10308491012583452672,16076478483464581120,16078679560268149312,17722191633327268849,16099557164902458381,1438884547912397553,16082105713393791295,16095616518227692017,18285664460046858225,2159582532925914258,17847645437027021503,4602430270083292947,2159070666579485425,17753541433584472047,17392632930360098589,17969607705072049949,6980349753129111597,13272158673207045626,10812565474047438320,5777538954440014428,1222448983372595935,11052079227186840287,2157426543997951481,2160145484385214334,6980456474504978318,11542154893521266796,6853911418286834399,3171343129353323231,17428771257500950283,16104623777037430271,16127440820334620674,16153840716733086945,18257838197100708575,6855060471837491501,10313575193008479738,1215840958697940479,1215823428800556528,1237909436448447984,17659422422471696607,17731480462225768717,1359833066236768557,5849601762846445049,17512802453196409739,1359950406317770509,4328767447422155531,10313293723383880777,6980545534877576703,795904710323330954,18379998963877830879,16077287590365545997,3314388601299731167,7573466986125848578,13043233688910885343,17584860614153547261,305259307053]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_9 : List (List Nat) := [[w10,w13,w2,w3,w4,w1],[w56,w13,w2,w3,w4,w6,w1],[w92,w0,w2,w3,w4,w40,w1],[w0,w2,w3,w307,w4,w5,w1],[w92,w0,w2,w3,w7,w5,w1],[w92,w0,w2,w3,w4,w6,w1],[w0,w2,w3,w50,w4,w40,w1],[w20,w0,w2,w3,w4,w203,w1],[w0,w2,w3,w50,w7,w5,w1],[w0,w2,w3,w50,w4,w6,w1],[w0,w2,w3,w50,w4,w203,w1],[w145,w0,w2,w3,w4,w40,w1],[w20,w0,w2,w3,w182,w5,w1],[w20,w0,w2,w3,w4,w308,w1],[w20,w0,w2,w3,w7,w40,w1],[w106,w20,w0,w2,w3,w4,w1],[w0,w49,w2,w3,w4,w40,w1],[w25,w0,w2,w3,w4,w40,w1],[w0,w2,w3,w7,w40,w1],[w106,w0,w2,w3,w4,w1],[w0,w2,w309,w3,w4,w5,w1],[w20,w0,w2,w3,w107,w5,w1],[w20,w0,w2,w3,w4,w118,w1],[w310,w0,w2,w3,w4,w5,w1],[w311,w0,w2,w3,w7,w5,w1],[w312,w0,w2,w3,w7,w5,w1],[w20,w42,w2,w3,w7,w5,w1],[w35,w20,w2,w3,w7,w5,w1],[w20,w0,w2,w3,w7,w6,w1],[w313,w0,w2,w3,w4,w6,w1],[w20,w119,w0,w2,w3,w4,w1],[w119,w0,w2,w3,w4,w6,w1],[w119,w0,w2,w3,w4,w1],[w20,w10,w0,w2,w3,w4,w1],[w20,w10,w2,w3,w4,w6,w1],[w20,w10,w2,w3,w4,w1],[w56,w20,w2,w3,w4,w6,w1],[w314,w155,w0,w2,w3,w4,w1],[w96,w0,w2,w3,w4,w1],[w204,w0,w2,w3,w4,w5,w1],[w55,w0,w315,w2,w3,w4,w5],[w55,w204,w0,w2,w3,w4,w5],[w55,w0,w27,w3,w4,w5],[w75,w0,w2,w3,w7,w5,w1],[w75,w0,w2,w3,w4,w6,w1],[w108,w0,w2,w3,w7,w5,w1],[w108,w0,w2,w3,w4,w6,w1],[w0,w58,w3,w33,w7,w5,w1],[w0,w2,w33,w7,w6,w1],[w10,w0,w2,w3,w33,w4,w1],[w0,w59,w3,w33,w4,w6,w1],[w316,w25,w0,w2,w3,w4,w1],[w0,w88,w2,w3,w7,w5,w1],[w0,w88,w2,w3,w4,w6,w1],[w25,w0,w2,w3,w205,w5,w1],[w73,w0,w2,w3,w205,w5,w1],[w73,w0,w2,w3,w7,w5,w1],[w73,w0,w2,w3,w4,w6,w1],[w317,w0,w2,w3,w4,w5,w1],[w124,w0,w2,w3,w7,w5,w1],[w124,w0,w2,w3,w4,w6,w1],[w25,w19,w0,w2,w93,w4,w5],[w318,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w93,w7,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_9 : LevelN true s29_T 6 s29_d_6_9 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 204 [140212882140872516,17428910895347720045,16134132483247582714,9308360024272010242,16099667113379229727,16072203711172967698,10683151798802183938,5921664768307982559,3312751766061375380,7074582318817774434,7674680707100340447,9380425328029216249,11686262374535132299,3313445054406402783,3967104073488177602,18240386908958881684,9953764055062405677,17450880900150272735,4936495046430044895,2814185867416652697,3312695771132553487,17613824192550199059,17633878477111248653,16069738423277003565,8133295161995117680,2381827177778485653,16078147478005734363,16096388280637848594,15983802100860724274,18067284983329444320,17740487398791406381,17884602687307150125,662837317188129220,17884602263063622122,1005651906719814445,13905528025337868407,527]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_10 : List (List Nat) := [[w0,w2,w3,w93,w4,w6,w1],[w25,w0,w58,w3,w7,w5,w1],[w25,w127,w0,w3,w7,w5,w1],[w25,w19,w0,w2,w7,w5,w1],[w25,w10,w0,w2,w3,w4,w1],[w25,w0,w59,w3,w4,w6,w1],[w25,w91,w0,w3,w4,w6,w1],[w25,w19,w0,w2,w4,w6,w1],[w25,w19,w0,w27,w4,w5,w1],[w319,w125,w2,w3,w4,w1],[w206,w94,w0,w2,w3,w4,w1],[w206,w94,w2,w3,w4,w1],[w0,w320,w2,w3,w7,w5,w1],[w0,w36,w2,w3,w7,w6,w1],[w10,w0,w36,w2,w3,w4,w1],[w0,w321,w2,w3,w4,w6,w1],[w183,w0,w2,w3,w4,w5,w1],[w0,w123,w2,w3,w7,w5,w1],[w0,w123,w2,w3,w4,w6,w1],[w0,w2,w3,w184,w4,w5,w1],[w76,w0,w2,w3,w7,w5,w1],[w76,w0,w2,w3,w4,w6,w1],[w322,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w126,w7,w5,w1],[w0,w2,w3,w126,w4,w6,w1],[w0,w323,w2,w3,w7,w5,w1],[w23,w0,w2,w3,w7,w6,w1],[w19,w23,w0,w2,w3,w7,w5],[w0,w324,w2,w3,w4,w6,w1],[w23,w10,w0,w2,w3,w4,w1],[w19,w23,w0,w2,w3,w4,w6],[w23,w63,w0,w2,w3,w4,w5],[w325,w0,w2,w3,w7,w5,w1],[w35,w42,w0,w2,w3,w5,w1],[w326,w0,w2,w3,w7,w5,w1],[w42,w0,w2,w3,w7,w6,w1],[w327,w0,w2,w3,w7,w5,w1],[w35,w0,w2,w3,w7,w207,w1],[w0,w2,w3,w7,w207,w1],[w0,w328,w2,w3,w7,w5,w1],[w35,w0,w58,w2,w3,w5,w1],[w35,w0,w2,w3,w7,w6,w1],[w0,w2,w329,w3,w7,w5,w1],[w330,w0,w2,w3,w7,w5,w1],[w0,w58,w2,w3,w7,w5,w166],[w104,w0,w58,w2,w3,w7,w5],[w104,w0,w2,w3,w7,w5,w1],[w104,w0,w2,w3,w7,w5],[w0,w58,w2,w3,w7,w6,w1],[w0,w58,w2,w3,w89,w5,w1],[w0,w331,w2,w3,w7,w5,w1],[w332,w0,w2,w3,w7,w5,w1],[w127,w0,w2,w3,w7,w6,w1],[w10,w0,w2,w3,w7,w6,w1],[w10,w0,w2,w3,w7,w1],[w56,w0,w2,w3,w7,w6,w1],[w0,w59,w2,w3,w7,w6,w1],[w91,w0,w2,w3,w7,w6,w1],[w19,w0,w2,w7,w6,w1],[w0,w2,w3,w89,w7,w6,w1],[w0,w2,w3,w7,w70,w6,w1],[w0,w69,w2,w3,w7,w5,w1],[w63,w0,w2,w3,w7,w5,w1],[w19,w0,w31,w3,w7,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_10 : LevelN true s29_T 6 s29_d_6_10 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 190 [824404586220421131,40580088687427616,101064848045040304,11758319885287198783,18430052585067891642,831124259083371309,3665680726029834736,15217084596675937277,12488367355976420112,16370004835568429691,15496306745752051935,13521985655801232033,16649243158198229488,17447756258425568911,16069109206273225517,13473380304327409458,13527334968474247435,4818671125328671419,2512988719508317424,13095825820092673520,17414222784424967605,17339301865900400384,7633700256961023801,16069124048490140138,9524532736122813746,4818747646669361167,20824815627385384]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_11 : List (List Nat) := [[w0,w31,w3,w7,w5,w1],[w19,w0,w27,w3,w7,w5,w1],[w0,w27,w2,w3,w7,w5,w1],[w0,w27,w3,w7,w5,w1],[w19,w0,w2,w3,w89,w7,w5],[w0,w2,w3,w7,w333,w5,w1],[w334,w0,w2,w3,w7,w5,w1],[w335,w0,w2,w3,w7,w5,w1],[w137,w0,w2,w3,w4,w6,w1],[w10,w0,w2,w3,w48,w6,w1],[w0,w2,w3,w48,w6,w1],[w56,w10,w0,w2,w3,w4,w1],[w144,w0,w2,w3,w4,w6,w1],[w10,w0,w59,w2,w3,w4,w1],[w91,w10,w0,w2,w3,w4,w1],[w10,w0,w2,w3,w4,w70,w1],[w132,w10,w0,w2,w3,w4,w1],[w10,w0,w2,w336,w3,w4,w1],[w337,w10,w0,w2,w3,w4,w1],[w137,w10,w0,w2,w3,w4,w1],[w10,w0,w2,w3,w48,w1],[w202,w10,w0,w2,w3,w4,w1],[w144,w10,w0,w2,w3,w4,w1],[w19,w10,w0,w2,w3,w4,w1],[w173,w0,w2,w3,w4,w6,w1],[w0,w338,w2,w3,w4,w6,w1],[w0,w2,w339,w3,w4,w6,w1],[w185,w0,w2,w3,w4,w6,w1],[w0,w59,w2,w3,w4,w6,w340],[w77,w0,w59,w2,w3,w4,w6],[w77,w0,w2,w3,w4,w6,w1],[w77,w0,w2,w3,w4,w6],[w0,w59,w2,w3,w4,w70,w1],[w0,w341,w2,w3,w4,w6,w1],[w138,w0,w2,w3,w4,w6,w1],[w0,w69,w2,w3,w4,w6,w1],[w63,w0,w2,w3,w4,w6,w1],[w19,w0,w31,w3,w4,w6,w1],[w0,w31,w3,w4,w6,w1],[w19,w0,w27,w3,w4,w6,w1],[w0,w27,w2,w3,w4,w6,w1],[w0,w27,w3,w4,w6,w1],[w19,w0,w2,w3,w4,w70,w6],[w0,w2,w3,w4,w6,w342,w1],[w186,w0,w2,w3,w4,w6,w1],[w343,w0,w2,w3,w4,w6,w1],[w344,w109,w0,w2,w3,w4,w1],[w345,w0,w2,w3,w4,w5,w1],[w187,w0,w2,w3,w4,w1],[w0,w69,w31,w3,w4,w5,w1],[w0,w69,w27,w3,w4,w5,w1],[w146,w19,w0,w2,w3,w4,w1],[w63,w0,w31,w3,w4,w5,w1],[w63,w0,w27,w3,w4,w5,w1],[w208,w0,w2,w3,w4,w5,w1],[w0,w27,w346,w3,w4,w5,w1],[w208,w0,w27,w3,w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_11 : LevelN true s29_T 6 s29_d_6_11 := levelStep_fast (nl := 376) (nx := s29_x_5) (decHints s29_P 223 [16158385429781122816,17395698919994833141,9286336632701523981,8371611924559962321,6608783905283354545,8205321086571621071,16553722054740520184,17294228148422724497,16079814684696220717,3313596953139743554,17786330398290856852,13493592648016978989,4039148718550547900,14924466442743218399,17469990338402039227,16078464192196890532,5971707332591465010,12849578821939441136,17879083884940365301,9165438728399706125,17745640429814007806,100577684681068585,17609144448677321140,17352092250835744781,17456760313818046412,1852148179129530125,17639215160040037620,18266318931231708729,4103871028123590456,9803757401204087280,1005023194143317439,5081236828763065736,829185270596190619,5971733083584520004,8443669703456525814,9596598316305821174,11902443524540381243,2]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6 : List (List Nat) := (((s29_d_6_0 ++ (s29_d_6_1 ++ s29_d_6_2)) ++ (s29_d_6_3 ++ (s29_d_6_4 ++ s29_d_6_5))) ++ ((s29_d_6_6 ++ (s29_d_6_7 ++ s29_d_6_8)) ++ (s29_d_6_9 ++ (s29_d_6_10 ++ s29_d_6_11))))
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append (LevelN_append (LevelN_append s29_l_6_0 (LevelN_append s29_l_6_1 s29_l_6_2)) (LevelN_append s29_l_6_3 (LevelN_append s29_l_6_4 s29_l_6_5))) (LevelN_append (LevelN_append s29_l_6_6 (LevelN_append s29_l_6_7 s29_l_6_8)) (LevelN_append s29_l_6_9 (LevelN_append s29_l_6_10 s29_l_6_11))))
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 761 = s29_d_6.length := by decide +kernel
def s29_d_7_0 : List (List Nat) := [[w14,w12,w0,w3,w4,w5,w1],[w12,w0,w2,w3,w47,w4,w5,w1],[w0,w2,w3,w47,w4,w5,w1],[w79,w0,w2,w3,w4,w5,w1],[w111,w12,w0,w2,w3,w4,w5,w1],[w120,w0,w2,w3,w4,w5,w1],[w90,w12,w0,w2,w3,w4,w5,w1],[w90,w0,w2,w3,w4,w5,w1],[w12,w0,w34,w3,w4,w5,w1],[w12,w30,w0,w2,w3,w4,w5,w1],[w12,w0,w2,w3,w9,w4,w5,w1],[w12,w2,w3,w9,w4,w5,w1],[w11,w12,w0,w2,w3,w4,w5,w1],[w11,w12,w2,w3,w4,w5,w1],[w24,w12,w0,w2,w3,w4,w5,w1],[w8,w12,w0,w2,w3,w4,w1],[w12,w13,w0,w2,w3,w4,w5,w1],[w12,w13,w2,w3,w4,w5,w1],[w20,w12,w0,w2,w3,w4,w5,w1],[w20,w12,w2,w3,w4,w5,w1],[w12,w0,w2,w3,w7,w5,w1],[w12,w0,w2,w3,w4,w6,w1],[w12,w0,w2,w80,w3,w4,w5,w1],[w19,w12,w0,w2,w3,w4,w5,w1],[w30,w0,w2,w34,w3,w4,w5,w1],[w11,w0,w2,w34,w3,w4,w5,w1],[w8,w0,w2,w34,w3,w4,w1],[w84,w0,w2,w3,w4,w5,w1],[w98,w0,w2,w3,w4,w1],[w0,w2,w34,w3,w7,w5,w1],[w0,w2,w34,w3,w4,w6,w1],[w0,w2,w3,w46,w4,w5,w1],[w0,w2,w3,w44,w5,w1],[w28,w14,w0,w3,w4,w5,w1],[w28,w30,w0,w2,w3,w4,w5,w1],[w28,w0,w2,w3,w9,w4,w5,w1],[w11,w28,w0,w2,w3,w4,w5,w1],[w28,w24,w0,w2,w3,w4,w5,w1],[w8,w28,w0,w2,w3,w4,w1],[w28,w0,w2,w3,w7,w5,w1],[w28,w0,w2,w3,w4,w6,w1],[w14,w0,w2,w3,w38,w4,w5,w1],[w0,w2,w3,w38,w4,w5,w1],[w150,w0,w2,w3,w4,w5,w1],[w14,w0,w51,w2,w3,w4,w5,w1],[w14,w0,w2,w3,w4,w32,w1],[w0,w2,w3,w4,w32,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_0 : LevelN true s29_T 7 s29_d_7_0 := levelStep_fast (nl := 761) (nx := s29_x_6) (decHints s29_P 1096 [10183240404643810099,18147677869822000469,3764890477795190797,18001223277184481855,18213598900790377233,11357431720869611533,1979080884947224587,13294830406822502203,16721286761719350416,9286230014970252797,1162474349178124766,1784053420998922043,804042320655924287,17448932195851061515,7345998965692756578,12761923647693797235,9652942129941493888,1956377472684663323,2981171782111945250,1208636739278930770,4265349609836983219,2259293042320277983,1538998581763372500,1805366467347095025,2259970234124727327,4266863159680230869,10165239406617375027,1383471978195579935,17590867858608624095,17685461042958753603,6987685657335136541,10439330680111326961,17296902275205163506,8010480621163156484,13821863002346906103,6874306103794802594,1508710753546600536,1978055697033001071,17388226432682816435,7347466815275496228,12634553739493897010,7741447718595350308,2472343112924667378,2663374449787204402,17295730164649914962,9854704251078852416,7132243844982256095,17722806929336770338,805962885691995759,17424703829288371440,1248329494527422371,2158435263458562554,14991462206974463827,360076116371695099,17604508251622340527,16641147463720304849,12906736690486915551,3960193746998064048,17363343804011869107,697780994105733917,15055534102634822319,1595340937482480,722055741341834757,16363073887988483744,8367112620703514803,4746518387158886724,667059410962416437,16430329786255316002,16163559045311962680,2305904513311252001,28129908537548830,2157549608534802815,3042163958954887348,55715295518523424,12669784588540760304,45480327553351690,4901310704142901002,17523506992414482528,14623209643048206266,70633636031559139,12731826257056959266,5899467238975030416,137554345276546551,209661688500006686,16167502519969611520,374698390028940593,8787373134899531858,13779545164342865683,18347458106275952627,12769885299834389789,10439211927306367795,12752681195975821297,5281173191808040828,1083256018298667017,15199659922388090894,454587586562796032,9799851321690481136,2315026176432324360,526640114949324544,70648771767230704,17600254262215969297,17707878096710951044,6124903531389173671,16079853942302252529,5825402266826527601,3522867963515573013,2161234652020691771,8356835789979402119,17601376990844913675,6031820852383422835,10755798297940637503,6176438337930753369,10524341819147157183,14919566228354045759,9358200208008494897,2158696811236286210,6165428262475134231,2158774392619277814,16091493538654913896,10961185036214163585,17654176132536041324,10666429396096513324,265777620242614596,9358317299572007982,16138682193733748430,432877835732279441,124012]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_1 : List (List Nat) := [[w151,w0,w2,w3,w4,w5,w1],[w14,w0,w2,w3,w4,w5,w45],[w14,w0,w21,w2,w3,w4,w5,w1],[w14,w0,w21,w2,w3,w4,w5],[w0,w21,w2,w3,w4,w5,w1],[w0,w21,w2,w3,w4,w5],[w14,w30,w0,w2,w3,w4,w5,w1],[w14,w2,w3,w9,w4,w5,w1],[w11,w14,w0,w2,w3,w4,w5,w1],[w11,w14,w2,w3,w4,w5,w1],[w8,w14,w0,w2,w3,w4,w1],[w14,w13,w0,w2,w3,w4,w5,w1],[w14,w13,w2,w3,w4,w5,w1],[w14,w20,w2,w3,w4,w5,w1],[w14,w0,w2,w3,w7,w5,w1],[w14,w0,w2,w3,w4,w6,w1],[w14,w0,w2,w80,w3,w4,w5,w1],[w19,w14,w0,w2,w3,w4,w5,w1],[w149,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w41,w5,w1],[w0,w2,w3,w4,w39,w1],[w190,w0,w2,w3,w4,w5,w1],[w30,w0,w2,w9,w4,w5,w1],[w8,w30,w0,w2,w3,w4,w1],[w30,w13,w0,w2,w3,w4,w5,w1],[w20,w30,w0,w2,w3,w4,w5,w1],[w30,w0,w36,w2,w3,w4,w5,w1],[w23,w30,w0,w2,w3,w4,w5,w1],[w11,w0,w2,w3,w9,w4,w5,w1],[w11,w0,w2,w9,w4,w5,w1],[w8,w0,w2,w3,w9,w4,w1],[w13,w0,w2,w3,w9,w4,w5,w1],[w0,w2,w3,w9,w33,w4,w5,w1],[w25,w0,w2,w3,w9,w4,w5,w1],[w0,w72,w2,w3,w9,w4,w5,w1],[w0,w72,w2,w3,w4,w5,w1],[w152,w0,w2,w3,w9,w4,w5,w1],[w0,w36,w2,w3,w9,w4,w5,w1],[w23,w0,w2,w3,w9,w4,w5,w1],[w0,w2,w3,w9,w7,w5,w1],[w0,w2,w3,w9,w4,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_1 : LevelN true s29_T 7 s29_d_7_1 := levelStep_fast (nl := 761) (nx := s29_x_6) (decHints s29_P 1039 [830926319963415842,2474407099332052057,2158672426136709455,9358310021777913127,17867224642664865380,8524454727993385558,3864637283242443231,16092405394256399419,18182762172945224561,2677988097317568991,16085604793352844581,3978926667807443601,2429536027801225462,10428226435338793356,2418189083368118596,2477509876194700367,17714052761724801462,3457743918689756644,17419728999197850479,7069486094275779368,7089477507064667132,14329378445528652834,7123621242279173631,4599568368610900399,4562315875906625013,5995106053456483604,14939917609066205407,14918752069320510965,2158720248260988407,9358205082591426010,3030348114071308988,5994768150529177807,12817043302279417333,17834781263891658964,6980466301567183373,10327868514798800376,26855515139739125,6253858714199920464,428669412979795290,17883608917012706565,3582441769956577154,2937887330910441275,2267406730585383890,13615665546518541098,8590239100029821522,10327653721653454135,7984651032005535067,8205496887784247040,1240774677312773623,2160105070698611167,18061341945860418712,12186162992224788372,468097350521188751,14769712673509471695,7838779073681882575,10518563607796497664,5584283346787921057,13970021037262364484,13339088689763951864,12706045145307282511,13969967414613339380,11743751673184454137,17391426074835340431,12951259566975617309,16091603489746853363,2158265822203723457,1702135515016033817,13349954317540471569,9286159905850505075,1420499612421856755,2159335244963110686,15122839450436100490,1007734151448491440,16551265321425690563,14055167298927140337,9083955133654815199,18388724854919902696,1251189192833228619,7862706489423685041,1716399030570660063,16108564366925650718,4474838464018119984,2187375312324806980,4265818353545884132,1266717709073848177,17514247906213069023,2004628849565965104,4748234461196270609,2160809425105099961,13452501391853431757,17704417963611648002,16097601927951093021,12877398499253770961,15122843259008415506,2161041644780107622,18356882827122700558,15122844358531558941,275246497045946215,16074259793367847391,11173913403286553809,4573983701881395999,801104042606140403,18167306002921406911,14534177692473955649,6728180295400403443,12323267920596456117,14852302485123235061,1008491718198031718,17730423182392942474,3743018312659836701,6853898448170971615,16083395864330968565,6003654514750457841,12618505961101794805,12546448367059014419,5263450171206390613,17560645312588495764,2158273846543358477,5827604170489782207,3827179103093800720,5925610238797356533,3311570890486984178,289038724127478560,1251155581896819423,8083387398392713567,1219332827766574955,1261058433220350303,207002487566862347,2499548347643066041,3742797843752813279,3314089536084898529,5700977690689609712,657258303588921823,12760952702751552497,1237910527671998134,4950006406035453626,17108568190457]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_2 : List (List Nat) := [[w0,w2,w9,w4,w6,w1],[w19,w0,w2,w3,w9,w4,w5,w1],[w29,w0,w2,w3,w9,w4,w1],[w29,w0,w2,w3,w4,w1],[w0,w2,w3,w57,w9,w4,w5,w1],[w0,w2,w3,w57,w4,w5,w1],[w87,w0,w2,w3,w4,w5,w1],[w79,w11,w0,w2,w3,w4,w5,w1],[w11,w0,w2,w121,w3,w4,w5,w1],[w153,w11,w0,w2,w3,w4,w5,w1],[w11,w0,w62,w2,w3,w4,w5,w1],[w0,w62,w2,w3,w4,w5,w1],[w18,w11,w0,w2,w3,w4,w1],[w18,w0,w2,w3,w4,w1],[w65,w11,w0,w2,w3,w4,w5,w1],[w65,w0,w2,w3,w4,w5,w1],[w11,w0,w2,w3,w66,w4,w5,w1],[w0,w2,w3,w66,w4,w5,w1],[w11,w24,w0,w2,w4,w5,w1],[w8,w11,w0,w2,w3,w4,w1],[w11,w13,w0,w2,w3,w4,w5,w1],[w11,w20,w0,w2,w3,w4,w5,w1],[w11,w0,w2,w3,w33,w4,w5,w1],[w11,w25,w0,w2,w3,w4,w5,w1],[w11,w0,w36,w2,w3,w4,w5,w1],[w11,w23,w0,w2,w3,w4,w5,w1],[w11,w0,w2,w3,w7,w5,w1],[w11,w0,w2,w3,w4,w6,w1],[w11,w19,w0,w2,w3,w4,w5,w1],[w154,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w67,w5,w1],[w0,w2,w3,w4,w61,w1],[w0,w192,w2,w3,w4,w5,w1],[w8,w24,w0,w2,w3,w4,w1],[w24,w13,w0,w2,w3,w4,w5,w1],[w24,w0,w36,w2,w3,w4,w5,w1],[w23,w24,w0,w2,w3,w4,w5,w1],[w24,w0,w2,w4,w6,w1],[w8,w0,w2,w122,w3,w4,w1],[w8,w0,w71,w2,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_2 : LevelN true s29_T 7 s29_d_7_2 := levelStep_fast (nl := 761) (nx := s29_x_6) (decHints s29_P 1044 [9004021388227509855,4696679051970392337,2250844755463574239,17631858483134330044,2158548832137202448,17565102955053345775,17370120910817693997,11212638621467885613,12727060105229278105,3344833378448511220,3311619144508183263,6276858093306568641,1359912346179997175,18095248466821607871,2185008182942079937,16276008082475774431,17684323704588394327,4920540801998848557,8932249914597654089,6248018083242267317,16081048740467700191,16077405554588120561,3313700308865904898,13164789182258424656,13768312389991527094,16076744758433280486,2157628107386647632,14852295774315157466,9067747011602889557,1360062958255922971,9807444827833699826,13678937594227896760,5918538306210176593,11048530935082912748,16122937197706277301,2512780653326040992,16721288946501231347,16069884992208315103,16117067987120158242,3311411823117580066,12839182692049484690,3311642022429717427,15145030579026915778,17560400392202742955,4319565524248774173,13333900703483294523,13220100358329287747,17559872355506713011,3102402018635619085,17990661518256190175,16096760024296014637,12878380545002567474,12839188742339177970,13977800563723346655,17946722444364422891,16081119475132248877,13633204401055070433,7058799346389398606,2283873325384465071,16077547080720235196,3099652991269011250,11465860271854973599,11523351668268699891,11469420248285754037,9524540653547155126,13493593329794368223,12807896710130634239,17560013454175842545,13296907637579564077,6264983965926469809,13748718763967902863,17594994475747519985,12911244747241402591,9303868040428907547,16089969448606544351,17038026908702454098,5971591746374786903,830926345806220787,16076473639230521785,7714086838542996562,17775953758614106335,6162346997644911405,18066957001733483333,12363275946090779949,3310163166682829535,7873101040214234610,6137153898686000630,17732767121728003883,5971638063291953965,1151695746469473785,17558326781143080803,17482700246499398445,4311402780022506029,5971531410639107379,12836305333222780414,445292669576650499,3310535912918916867,1581382352524611878,3314291635243221169,17450959134431112147,1581145128430413101,16135067253155749649,17370941291754288978,3687867574404601389,11073136243018240831,3311956908987140788,16073685656735268661,18065682890316707122,17750781502952666669,17817048843220531049,6005037706569029165,5263450170660557109,12744924527712484244,2045442625572843000,2198285864417599262,3311788593918606203,12819529417454646758,1007030467648418279,1202760928155852699,10949670103112083582,5279507767612874261,12817625730180543199,12325774330366411239,10683630368163803359,2180278445846436164,6144930775597799255,6281944999792941883,1266717709073848177,14534694063295733983,6787732967619504980,8888640407930339413,8277447179637711583,18289877529230267732,7434869139274130989,12745042390515413727,16085507329949642236,4211673803154984802,3313632136581051103,8277364808906305543,356314110186074396,17633761567096602443,3313757340273989421,5434706452685999331,3313766278100885115,3312045046461816584,7781324616212839367,4792638161820058829,17306031839769067951,3310251734510614573,6354003206082674760,9163406393187950404,13295434757211075659,9430423467979467938,18195351426668346474,16133316626054371373,446082]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_3 : List (List Nat) := [[w8,w0,w2,w3,w16,w4,w1],[w0,w2,w3,w16,w4,w1],[w8,w0,w2,w191,w3,w4,w1],[w8,w0,w2,w3,w4,w110,w1],[w8,w13,w0,w2,w3,w4,w1],[w8,w20,w0,w2,w3,w4,w1],[w8,w0,w49,w2,w3,w4,w1],[w8,w0,w2,w3,w33,w4,w1],[w8,w25,w0,w2,w3,w4,w1],[w8,w95,w0,w2,w3,w4,w1],[w8,w0,w36,w2,w3,w4,w1],[w8,w23,w0,w2,w3,w4,w1],[w8,w0,w2,w3,w7,w1],[w8,w0,w2,w80,w3,w4,w1],[w8,w19,w0,w2,w3,w4,w1],[w13,w0,w22,w3,w4,w5,w1],[w0,w22,w3,w4,w5,w1],[w15,w13,w0,w2,w3,w4,w5,w1],[w15,w13,w0,w3,w4,w5,w1],[w15,w0,w2,w3,w4,w5,w1],[w15,w0,w3,w4,w5,w1],[w13,w0,w2,w3,w26,w4,w5,w1],[w0,w2,w3,w26,w4,w5,w1],[w54,w13,w0,w2,w3,w4,w5,w1],[w13,w0,w2,w3,w17,w5,w1],[w0,w2,w3,w17,w5,w1],[w20,w13,w0,w2,w3,w4,w5],[w13,w0,w49,w2,w3,w4,w5,w1],[w25,w13,w0,w2,w3,w4,w5,w1],[w23,w13,w0,w2,w3,w4,w5],[w13,w0,w2,w3,w7,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_3 : LevelN true s29_T 7 s29_d_7_3 := levelStep_fast (nl := 761) (nx := s29_x_6) (decHints s29_P 1104 [5008811212345919924,1100765531712269102,5971717159641079626,9812763085326620053,12012994025204085824,17829532319353049823,15122853803600069661,12878380545002568125,3310680856386575257,17489046217139294025,9884823627405158701,13516111349406077663,16114154412438319590,13732283865186454930,10583225619610777266,11599600326641051327,12877001080486077151,3310908330112985929,3144708989714967397,7114177449786793851,3311381762596810230,5063814770289991528,9430463240241256084,13386847496154832649,11287026578326433266,5273141670781929930,1109673511738094303,3310332840404200951,16081186785503403962,18027339949584285346,17679622244536606508,1958498238220177172,17695451276210516703,17670768071824245805,18142088766095182637,44010349331371398,3118657938553253364,6857672382875820724,12878521280779493378,3310909596296723106,2589617249617895339,16069066868633285183,16130537016422692498,170888307760172722,17583749079548015327,10583178234230475821,12809045850607332855,12123553831670517234,12169592103420639,17708962442614333227,10100993955399494701,3311553286405882884,52967850656071836,57471404232936944,195346588781011114,18199854888856609792,3311882294513831737,17322533061991507500,22169312435362861,361981169238617584,3098708398851474143,6917636448520806410,12249840661871842015,13727780609641544634,6483985626547432946,18137071982708833067,17401793475516545905,13209866934528020324,17348083274111331826,2245939381592354093,18099389339675881975,868224056660640479,8212067476058002143,17489481950323397343,896762559030340909,5607789865248617574,3125167048035054635,7375820810100747760,12261941750346597050,17594269327617145899,10583290045114097197,3327585480599366143,5633422858759881439,9092194677001432560,12889227554124253798,3310940534451482108,12837154919974756269,3310630485639269409,610103847923870,2493355878860828774,16347833425784086962,18294149370858431340,11736202535740867885,16347785176642871818,135671002710355469,16347822809637090206,3612371548601704239,1093796031893129410,3314402052162117403,1946389507986889519,2939622260500181430,5705496812617331122,6858402943254884399,8226181582730342715,3311899594196788151,2172465849862077386,9164247376094962316,4291699494707507750,213397336115245791,10373181590898718267,8587794198804962813,16072787376507711986,16136945138195459490,16069677939434846962,1955154887763491826,3311872379782885874,17500726131860627342,17234710568589069820,4818585648234445554,13736787537336299898,1953435436392332083,17366970243254059999,16103761700668275725,9813411692022970304,1987293647362330104,5782043854345459063,16076463029660560886,12837233521941411331,16347815043387040177,17419064498809941503,10023654371342049341,11736148344021392155,13312885806143901183,10393736210566557169,2473072105023810604,3314616199167211919,1021344178760769445,4463544563603124959,14018331812040667824,15005415790316823074,278990681194492648,9115762978577756879,6134596533565989515,1431957018530159479,12397830416879062512,279006784014859761,13214709055699017483,13194204753429770961,3297112166886226737,3310738509424370978,7359673705550257151,16079561368527566370,17347353350053717779,17794530540140944941,2180550361732984621,4465469591387640799,14036226068400299921,17703593020451184546,16081458433585569740,16117540006996398770,49345918543379]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_4 : List (List Nat) := [[w13,w0,w2,w3,w4,w6,w1],[w20,w92,w0,w2,w3,w4,w5,w1],[w92,w0,w2,w3,w4,w5,w1],[w20,w0,w2,w3,w50,w4,w5,w1],[w0,w2,w3,w50,w4,w5,w1],[w20,w145,w0,w2,w3,w4,w5,w1],[w20,w0,w2,w3,w4,w40,w1],[w0,w2,w3,w4,w40,w1],[w20,w0,w49,w2,w3,w4,w5,w1],[w25,w20,w0,w2,w3,w4,w5,w1],[w20,w0,w2,w3,w7,w5,w1],[w20,w0,w2,w3,w4,w6,w1],[w0,w2,w160,w3,w4,w5,w1],[w155,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w107,w5,w1],[w0,w2,w3,w4,w118,w1],[w55,w0,w2,w3,w4,w5,w1],[w55,w0,w2,w3,w4,w5],[w19,w0,w49,w2,w4,w5,w1],[w75,w0,w2,w3,w4,w5,w1],[w108,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w33,w7,w5,w1],[w0,w2,w3,w33,w4,w6,w1],[w25,w0,w88,w2,w3,w4,w5,w1],[w0,w88,w2,w3,w4,w5,w1],[w25,w73,w0,w2,w3,w4,w5,w1],[w73,w0,w2,w3,w4,w5,w1],[w124,w0,w2,w3,w4,w5,w1],[w25,w0,w2,w3,w93,w4,w5,w1],[w0,w2,w3,w93,w4,w5,w1],[w25,w0,w2,w3,w7,w5,w1],[w25,w0,w2,w3,w4,w6,w1],[w25,w0,w2,w80,w4,w5,w1],[w25,w19,w0,w2,w3,w4,w5,w1],[w25,w19,w0,w2,w4,w5,w1],[w0,w125,w2,w3,w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_4 : LevelN true s29_T 7 s29_d_7_4 := levelStep_fast (nl := 761) (nx := s29_x_6) (decHints s29_P 1047 [17162638523303989094,13775939457696869872,2323277981736185329,4465901154265416415,18060211650088086672,1242413109084483901,16073098557098750815,4463669621668313458,7385131797999443762,1431987717491725279,8243034134280561358,1420362173474109237,5919826216408025099,8232001922739678710,17952437822367612402,13328033017652833293,5417266031132504405,1007438383761568571,1953414408204181500,17601424407283861515,5903123409954008077,3396803834079486943,5926163600059151327,11280358447420423669,6153382678609946805,18024495995097577046,16275822600764990269,5240436843745566546,7148302595666515017,7053879217832080351,14463808504862640926,4735079493408861769,3737725889029770014,3737709737064214871,3737796063926673192,670792270946980794,207080086995877360,18069354267637178140,12234526689314214717,18289033374410554874,6570182095432307517,17527431555543208927,17402540011287439004,16116634611472122429,1458590429954830403,17371473603168715743,4890710509818244949,301167521473773044,16098070762601530335,13065471743637442355,1371079937894593843,10684026595498789681,1385757639884240667,5301529367758244657,4259128832944522207,16252134201206182203,2090206917953586097,17447811230024785678,2315378105077826365,425728774941749520,2090199345599814914,1431896506547257373,16437577758298469988,16254697512534827105,6132528585612729921,8299326760091796447,17731116249381342007,2509105442330487597,16076551210683195682,2509133656437668675,1952858124595748667,4261033488260587362,15050856343262929377,7053233049394082019,3608054115061338722,16222470731027524915,4295611485765334898,3636420598587490481,12889029604423966195,3527512512968651310,6416371675305341246,3311609345520239684,6043549585180348613,17297837847409979649,1229502468777313597,6043550328778019807,2317665648525750547,16069112017336606192,1225281048892272979,3836486409373695473,434197458026365201,4275434737960088891,3679778537408225109,13349888212893991089,16090532399579879281,4464109247185942611,12768568279597035669,795863867512405488,16085515483232310345,3312064233015736049,18182121835625439004,2575306780598562061,4293136658666824237,17502463637019877218,449782797439530301,12953161103528817947,7196531439501930785,13294821479727488802,4464428555567711376,797156604171435893,6043734215705103240,5489316470942724654,96332561891922177,9601099427112415505,9509931231655885087,17757504075475822655,17826337043997734461,4465428840251991085,7196488425883636118,1384226725255258394,16074388425498108462,3996717527326467683,4463966658045112849,1433026954456863158,2170906741512200222,5300749440345051619,529016078636101]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_5 : List (List Nat) := [[w125,w2,w3,w4,w5,w1],[w94,w0,w2,w3,w4,w5,w1],[w94,w2,w3,w4,w5,w1],[w0,w2,w3,w198,w5,w1],[w0,w2,w3,w4,w347,w1],[w0,w36,w2,w3,w7,w5,w1],[w0,w36,w2,w3,w4,w6,w1],[w0,w123,w2,w3,w4,w5,w1],[w76,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w126,w4,w5,w1],[w23,w0,w2,w3,w7,w5,w1],[w23,w0,w2,w3,w4,w6,w1],[w19,w23,w0,w2,w3,w4,w5],[w42,w0,w2,w3,w7,w5,w1],[w35,w0,w2,w3,w7,w5,w1],[w0,w58,w2,w3,w7,w5,w1],[w127,w0,w2,w3,w7,w5,w1],[w0,w2,w3,w7,w6,w1],[w19,w0,w2,w3,w7,w5,w1],[w0,w2,w3,w89,w7,w5,w1],[w10,w0,w2,w3,w4,w6,w1],[w10,w0,w2,w3,w4,w1],[w56,w0,w2,w3,w4,w6,w1],[w0,w59,w2,w3,w4,w6,w1],[w91,w0,w2,w3,w4,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_5 : LevelN true s29_T 7 s29_d_7_5 := levelStep_fast (nl := 761) (nx := s29_x_6) (decHints s29_P 941 [2361643180838752739,4483862148433175326,4464361359005495777,135422665894216918,16288326740529569630,4464721025361452561,4170577474890899686,14712681502576075038,1202760928381312544,16149364980956129406,4891434976129466433,16437577769218032788,14042093867032011505,17743604073798701613,9570194472215176,5721402181929090544,1674770007726239226,17771755251051160479,7349881481654565513,17662607602179587568,5852272831283336749,5300749440344355807,16078738146793460805,3995593392919610483,9802947030742941169,206940352401393931,16078690893898853874,6445740719094040435,8300993029130445535,825248392725607283,2842497356271192866,17366011271048543728,776657598254458685,2743781914416521376,4463644971991310336,17318378993093243623,725281016670881597,206990722894938272,16089655592943562228,3786577922778899,2387193632581500406,2842364148342190513,2509313550675572322,17908027622632668658,17368988566329163970,9312874874758776893,7124518886032269090,3311752887912073347,16123236266977221453,17907920170816032051,795755614310509597,17850162119707213297,3113077690752276541,5056969548321275378,15194999438272922591,4466748256020199350,14428961994965245923,16123728277168175227,16105648384848559491,12732107761495694211,18402798388469465104,4463229817429620797,7196511677554351897,1040577697386891396,17331139852505791992,12732107607145208125,3310181050613399568,9232529320893608093,5747751959566717919,16073654945673496823,10655455411823822467,4464650234262797816,4463083727661293481,10655254018091061747,13516392618492544451,67681399401741243,16081813218741055503,69188503792954771,16121480372353752924,4466448087417486914,4463113676472442650,4464654785026322490,12374688959820403306,3311202216503537937,2194343379297235373,2382924537961438994,16105221890022563601,17364529823715555491,12267225900419633887,17879485181871078896,9401895319782811965,15489084328908667834,3312848098528845568,11808257672170050007,4464450682550072765,16087189919933359857,3311943287525211650,16134776728430795735,17600265115536323107,6578832960040934205,17430176591083690820,16094525814537665341,16130658811171878579,1034556045457210994,12653775708403315679,14671634657453546999,18375494969381946079,16658249555692704557,7868419604867923547,16130596707611434861,16077388717898986579,6582864342559412595,17786647530184479711,414858124354890557,1843319223640342000,16126069356469139386,1359888948779180099,13237424432218189296,16087488938258349559,15489089112438077251,17708681411247846367,4903080786676121901,4464204250798463252,882132120639889191,17677718343470138335,9286145647254013501,17582575848386989559,14114004996509154365,433482461961851973,1962989457490652662,17727368800185343748,67160381]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_6 : List (List Nat) := [[w19,w0,w2,w3,w4,w6,w1],[w0,w2,w3,w4,w70,w6,w1],[w0,w2,w3,w188,w4,w5,w1],[w109,w0,w2,w3,w4,w5,w1],[w200,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w101,w5,w1],[w0,w2,w3,w4,w147,w1],[w19,w0,w69,w2,w3,w4,w5,w1],[w0,w69,w2,w3,w4,w5,w1],[w19,w63,w0,w2,w3,w4,w5,w1],[w63,w0,w2,w3,w4,w5,w1],[w19,w0,w31,w3,w4,w5,w1],[w0,w31,w3,w4,w5,w1],[w19,w0,w27,w2,w3,w4,w5,w1],[w19,w0,w27,w3,w4,w5,w1],[w0,w27,w2,w3,w4,w5,w1],[w0,w27,w3,w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_6 : LevelN true s29_T 7 s29_d_7_6 := levelStep_fast (nl := 761) (nx := s29_x_6) (decHints s29_P 570 [4467447050434200287,4463221428628742012,4466378820902842524,11799676472736224972,12961097025345131593,9502451891732310522,6994610556388826897,12767133050511233377,18357762733311623903,17594224471393172541,4340889555519416125,15305792429798014452,15315436824946294263,16239539653559382263,16244892132216780113,13349888212893991090,8149047141970564977,16089559166620502027,3593621226042704339,3312627182424825337,4464566629058681837,5263450172271563053,2293140779568689812,2157833565148942881,17361112178723250636,9358791333957537325,1202763341398969118,17920430629015392433,10024482539087246109,16446369534756060943,17363218374635970993,10685146624292167238,12818523711940215265,7337453740761485137,13067303030164476895,13294821225012607825,4463479656105154896,15050867493135507210,10177563222280444762,799231957958073115,1359831389075737480,3327592574217367036,11808200994524699419,13622816868511059441,1980807519443083035,2427552349909295826,3043859275226936866,17573927699121716722,256588828046974776,359779867050565470,703651355522490112,8579959494451257856,16076473177974108881,2459847811499406803,12805452418856893455,1958259715005686001,2376427119173739487,13086684215676949019,8296676024073302563,8584305406191864631,2748935353405215035,4463729402779413790,13534407240340190908,2367313267831730387,3310394281826515983,2459761106648938110,2573309249843346447,16123153659372614189,16078121978279556771,1955155016614476995,1726653665558770]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7 : List (List Nat) := ((s29_d_7_0 ++ (s29_d_7_1 ++ s29_d_7_2)) ++ ((s29_d_7_3 ++ s29_d_7_4) ++ (s29_d_7_5 ++ s29_d_7_6)))
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := (LevelN_append (LevelN_append s29_l_7_0 (LevelN_append s29_l_7_1 s29_l_7_2)) (LevelN_append (LevelN_append s29_l_7_3 s29_l_7_4) (LevelN_append s29_l_7_5 s29_l_7_6)))
def s29_x_7 := toC16 s29_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_7 : 237 = s29_d_7.length := by decide +kernel
def s29_d_8_0 : List (List Nat) := [[w12,w0,w2,w3,w4,w5,w1],[w0,w2,w34,w3,w4,w5,w1],[w28,w0,w2,w3,w4,w5,w1],[w14,w0,w2,w3,w4,w5,w1],[w30,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w9,w4,w5,w1],[w11,w0,w2,w3,w4,w5,w1],[w24,w0,w2,w3,w4,w5,w1],[w8,w0,w2,w3,w4,w1],[w13,w0,w2,w3,w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8_0 : LevelN true s29_T 8 s29_d_8_0 := levelStep_fast (nl := 237) (nx := s29_x_7) (decHints s29_P 869 [17568888921911440179,16280706275434380096,4878771656412136376,3392045216947977104,3444283100433030962,18311360173202846707,2445528200215724257,4265960252210554383,2234668473387254531,18306866536828072190,6855183411473944418,3539607214388030982,16165775691310579518,3683979555512529397,9453912357377880881,18378614065021006003,675258690109121427,3719412412429590318,806482142664998431,3508499699044579379,3618421518757999673,18257383959052500782,1000676668114067685,2306065054201552368,6782294849245274142,133407178826446321,15058067587244375819,6457333951973245295,4692178135619151391,15255221775692534239,8023182386663469880,17295581033380443126,355976852202911184,3472332157586437410,7201318212392333360,8057204045391327919,9723871172137898231,1295648422352659168,9300128812978221361,1265805112645067231,8174334147771311348,16116684732346015217,14636325152899405841,3527179816622403358,16077511052356361071,14835256239699590177,2259469126096172522,12894737104052318036,11194182536321417953,3593615068143508591,6004760515622028530,17431659415919588639,18101372558725968669,2025521634397133615,1959593172432452017,5814649248357093019,12995587222566961608,3593755915566915065,14532931131210472959,18148010136292668897,9174991271517614855,10353986313663755505,5384504956118087931,16112386876597460907,4746651929398475073,15418178112877501947,17416250229923643199,2157763746438698013,13474434524697832420,2209894106022234097,18086370251398630831,12328131051063852977,13109898602562372011,16074212459048669674,16225334834616997969,1448768477397561521,5835872468359780753,8943376861834372597,17678867990491977669,2196663796109276519,11592135758429757004,14258809788424076280,17603432508922578407,17473760266372772955,17595436152406534791,16124844552497110833,13599912040026603073,12303663730825624191,5740529299841859358,1665764289928997544,8205323496624452074,18266538460723666738,17902335260959563739,2424939856009074461,2011975123916316427,12994566493524221736,2742448045281482305,2160653988856269554,6873132897191493620,18156577725858967781,14928995581671116018,6855709089951145761,6874005032156880740,103861581913717]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
def s29_d_8_1 : List (List Nat) := [[w20,w0,w2,w3,w4,w5,w1],[w0,w49,w2,w3,w4,w5,w1],[w0,w2,w3,w33,w4,w5,w1],[w25,w0,w2,w3,w4,w5,w1],[w95,w0,w2,w3,w4,w5,w1],[w0,w36,w2,w3,w4,w5,w1],[w23,w0,w2,w3,w4,w5,w1],[w0,w2,w3,w7,w5,w1],[w0,w2,w3,w4,w6,w1],[w0,w2,w80,w3,w4,w5,w1],[w19,w0,w2,w3,w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8_1 : LevelN true s29_T 8 s29_d_8_1 := levelStep_fast (nl := 237) (nx := s29_x_7) (decHints s29_P 873 [4043655372737566583,9358295436325323231,16071976494984441686,16084035837930867904,10619316781956679809,17663896146331377529,13897917528826146586,17828201944623478316,16297667955417868177,16126279699250963042,17783604365035961473,2442980654455181109,2198283357608436363,2167272880291676639,1004317907663785456,2157839669042023948,9300128064088248744,1265805112644768223,8206008295431413236,1230390138558813975,15144816304465129523,2314888556704620850,3551073127214736224,13789466332639412095,11092418534539649545,117639016820305939,3509292789906149904,231714594680484665,12186170571653725086,1229640723506470715,794950796495749939,13038968773992931216,4265818989102330482,693442124190794993,17447172582436382192,3472328295719309612,11092398109935874610,17505814939796710897,2314888554624274194,3936673127440966496,1361083373709287198,801141151120961715,4148346720158454539,6773942834349684531,3647406891411311295,7057952759820979681,12642481547696350002,846507817507509501,792962628268926183,8720134537019949698,16658868005168624243,7480303197292011571,16083257961027331936,17524481899545968033,807050540043416460,12618583917771047827,8427888825974384374,3347152964441722736,122124053588860672,8083523590696396544,12655147909796393006,9820365047706279698,9358383608469172703,5714207869025049297,17431843132109086493,11592459718860057964,16895519727859427578,6873321970974886129,2160093805518244347,10312864361002164147,9358406300402494713,2184142401780045778,9042377645094662634,11144835653545615229,5606804152032678297,14920726072034129021,18234496814709595934,13766956564045877471,1423664230209546092,8242257891855113747,801109186389782862,1243376255849566475,2932428192882300825,16099275699589439094,2159689187445553089,16085382183355620252,18285142029869722561,17344056505554431005,1006942311490788877,2478658850614522926,16078260916276107375,16348312259858919904,17484364766491647472,3346845645633916916,16078265124944550351,16096349896493175264,6806672632565560032]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
def s29_d_8 : List (List Nat) := (s29_d_8_0 ++ s29_d_8_1)
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := (LevelN_append s29_l_8_0 s29_l_8_1)
def s29_x_8 := toC16 s29_d_8
theorem s29_n_8 : 21 = s29_d_8.length := rfl
def s29_d_9 : List (List Nat) := [[w0,w2,w3,w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_9 : LevelN true s29_T 9 s29_d_9 := levelStep_fast (nl := 21) (nx := s29_x_8) (decHints s29_P 49 [18032294142818598285,10457110471666446098,1102816433096587212,2447552668224315573,5978969275112557323,10799833183496173977,30]) s29_cfg s29_l_8 s29_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 10 := lowSearch s29_B s29_l_9 (by decide +kernel)

def T_raw : Nat := 13456668505332809868
def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s29_T) (V := 12) (p0 := 32) (p1 := 40) (p2 := 44) (p3 := 46) (by decide +kernel) (by decide +kernel) s29_B (by change LowN true s29_R s29_T 10; exact s29_L) h hlt

end PEqualNP.Outside.V_meta_128894__k12

theorem PEqualNP.Outside.V_meta_128894__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13456668505332809868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13456668505332809868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128894__k12.upper, PEqualNP.Outside.V_meta_128894__k12.lower⟩
