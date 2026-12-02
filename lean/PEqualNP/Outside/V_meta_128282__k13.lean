import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128282__k13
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 18446462603027742720
def w3 : Nat := 18374966859414961920
def w4 : Nat := 12297829382473034410
def w5 : Nat := 11574427654092267680
def w6 : Nat := 5787213827046133840
def w7 : Nat := 71776119077928960
def w8 : Nat := 3472328296227680304
def w9 : Nat := 3689292520605548544
def w10 : Nat := 18374686483949813760
def w11 : Nat := 13889313184910721216
def w12 : Nat := 5497853135693827148
def w13 : Nat := 1085086035472220160
def w14 : Nat := 4557361348983324672
def w15 : Nat := 14974412466062085324
def w16 : Nat := 18446687779573189836
def w17 : Nat := 17072280789786094828
def w18 : Nat := 18446727516610621680
def w19 : Nat := 13889366167627297008
def w20 : Nat := 18229723555195321596
def w21 : Nat := 18420003542893920160
def w22 : Nat := 4919131752989213764
def w23 : Nat := 9838263505978427528
def w24 : Nat := 264913582878960
def w25 : Nat := 6872211557990727680
def w26 : Nat := 17216961135462248174
def w27 : Nat := 10127624197330734220
def w28 : Nat := 8102099357864587376
def w29 : Nat := 18419722480234004480
def w30 : Nat := 17361376567555522560
def w31 : Nat := 18419899089289257120
def w32 : Nat := 2459565876494606882
def w33 : Nat := 16204198715729174752
def w34 : Nat := 17578658688232845552
def w35 : Nat := 14757170082422194176
def w36 : Nat := 13889326430589865164
def w37 : Nat := 14757448241684217084
def w38 : Nat := 6872299862518354000
def w39 : Nat := 12731870419501494448
def w40 : Nat := 12659337080509235200
def w41 : Nat := 18429010879589711808
def w42 : Nat := 12948869965690413216
def w43 : Nat := 17732923536900096
def w44 : Nat := 868082074056920076
def w45 : Nat := 15914838024376868060
def w46 : Nat := 6872295447291972684
def w47 : Nat := 11574438692158220970
def w48 : Nat := 18446674533894045888
def w49 : Nat := 18389041707765399552
def w50 : Nat := 12659524727630441130
def w51 : Nat := 12297641735351828480
def w52 : Nat := 3689345503322124336
def w53 : Nat := 8319081243147980880
def w54 : Nat := 4340410370284600380
def w55 : Nat := 14771750482783227084
def w56 : Nat := 225176545447116
def w57 : Nat := 723401728380766730
def w58 : Nat := 14974187289516638208
def w59 : Nat := 47851476196393130
def w60 : Nat := 18432388630850633676
def w61 : Nat := 11574515958619894000
def w62 : Nat := 12659513689564487840
def w63 : Nat := 16131837570565786828
def w64 : Nat := 3674993371882992384
def w65 : Nat := 12153149036796881064
def w66 : Nat := 6148820867675914240
def w67 : Nat := 13907046108447621312
def w68 : Nat := 12659491613432581260
def w69 : Nat := 17289262675069488332
def w70 : Nat := 18428994593073721584
def w71 : Nat := 11601167776886005920
def w72 : Nat := 26740122793738240
def w73 : Nat := 18422818335611355050
def w74 : Nat := 6845575888801652480
def w75 : Nat := 57421771435671756
def w76 : Nat := 14699974363705298124
def w77 : Nat := 18085043209519168250
def w78 : Nat := 12176793295623334140
def w79 : Nat := 17216923606038006988
def w80 : Nat := 10344636989198796936
def w81 : Nat := 5714861512335508548
def w82 : Nat := 17294087486712115440
def w83 : Nat := 67555025218437360
def w84 : Nat := 6124988953138320640
def w85 : Nat := 1085099281151364108
def w86 : Nat := 5787390436101386480
def w87 : Nat := 4557414331699900464
def w88 : Nat := 6076574518398440532
def w89 : Nat := 9982943851654580874
def w90 : Nat := 9187145656299375692
def w91 : Nat := 5714870342788271180
def w92 : Nat := 13527593556008217258
def w93 : Nat := 8608349214746279936
def w94 : Nat := 13527405908887011328
def w95 : Nat := 3472540227093983472
def w96 : Nat := 11719107999768421026
def w97 : Nat := 13889379413306440956
def w98 : Nat := 12948693356635160576
def w99 : Nat := 6845471435196989440
def w100 : Nat := 9259626012575059148
def w101 : Nat := 3689517697150995660
def w102 : Nat := 26740466391122000
def w103 : Nat := 10137475821517900940
def w104 : Nat := 15987159432502824140
def w105 : Nat := 4991470822020695108
def w106 : Nat := 4539697694678990592
def w107 : Nat := 13902823983795978432
def w108 : Nat := 9838301035402668714
def w109 : Nat := 9982941644041390216
def w110 : Nat := 18397485201154441040
def w111 : Nat := 18398611856975790080
def w112 : Nat := 13455272147882261178
def w113 : Nat := 18437984131425034464
def w114 : Nat := 4539628425446424576
def w115 : Nat := 5503201160252574796
def w116 : Nat := 18229445395933298688
def w117 : Nat := 15046755950319947984
def w118 : Nat := 9838338564826909900
def w119 : Nat := 54308109123907824
def w120 : Nat := 17316604797659443280
def w121 : Nat := 71777149870080240
def w122 : Nat := 3472275313511104512
def w123 : Nat := 12587190073825341102
def w124 : Nat := 13527600178847789232
def w125 : Nat := 13808213069788127392
def w126 : Nat := 4629965331597684976
def w127 : Nat := 16131855231471312092
def w128 : Nat := 26740449211252812
def w129 : Nat := 12297783022596030592
def w130 : Nat := 9271364072298414208
def w131 : Nat := 17216698429492559872
def w132 : Nat := 16204214169021509358
def w133 : Nat := 17072298450691620092
def w134 : Nat := 18428941610357145792
def w135 : Nat := 12442509728149187756
def w136 : Nat := 4557374594662468620
def w137 : Nat := 18446515585744318512
def w138 : Nat := 17361588498421825728
def w139 : Nat := 17361654726817545468
def w140 : Nat := 18388477864458649392
def w141 : Nat := 17307597460963651632
def w142 : Nat := 71776995251257548
def w143 : Nat := 18374967890207113200
def w144 : Nat := 18422537230001766400
def w145 : Nat := 187647121205930
def w146 : Nat := 12249978636421081770
def w147 : Nat := 18442521884633399280
def w148 : Nat := 18446742978492890880
def w149 : Nat := 12948887626595938480
def w150 : Nat := 13816938794068189344
def w151 : Nat := 18446546492328987724
def w152 : Nat := 6004231034140577872
def w153 : Nat := 2531867416101847040
def w154 : Nat := 8102064036053536848
def w155 : Nat := 10344641404425178252
def w156 : Nat := 7378697629483820646
def w157 : Nat := 17289300204493729518
def w158 : Nat := 1374442311598145536
def w159 : Nat := 18446639212082995360
def w160 : Nat := 17072196900484849824
def w161 : Nat := 3526371491768709168
def w162 : Nat := 15914873346187918588
def w163 : Nat := 2314887738431644194
def w164 : Nat := 4919281870686178508
def w165 : Nat := 14974399220382941376
def w166 : Nat := 12297791853048793224
def w167 : Nat := 12297818344407081120
def w168 : Nat := 11574445314997792944
def w169 : Nat := 17072282997399285486
def w170 : Nat := 2531904945526088226
def w171 : Nat := 10127619782104352904
def w172 : Nat := 5497844305241064516
def w173 : Nat := 3617008641903833650
def w174 : Nat := 18446463479201071308
def w175 : Nat := 18374967735588290508
def w176 : Nat := 14902075604643794638
def w177 : Nat := 18374967589559402410
def w178 : Nat := 12249977906276641280
def w179 : Nat := 11583153378372329632
def w180 : Nat := 18437948809613983936
def w181 : Nat := 4629788722542432336
def w182 : Nat := 18419987393816883440
def w183 : Nat := 18437736878747680768
def w184 : Nat := 18446709855705096416
def w185 : Nat := 13808247154648596384
def w186 : Nat := 10127747823669411068
def w187 : Nat := 4543850550098067456
def w188 : Nat := 8608472841084956784
def w189 : Nat := 8391460049216894068
def w190 : Nat := 13310591802206107832
def w191 : Nat := 8608424273594762308
def w192 : Nat := 13527556026583976072
def w193 : Nat := 18438018216285503456
def w194 : Nat := 6845554998080719872
def w195 : Nat := 1374459972503670800
def w196 : Nat := 6655295901103053916
def w197 : Nat := 11600991167830753280
def w198 : Nat := 18428729679490842624
def w199 : Nat := 57685860384829692
def w200 : Nat := 4539644918120845056
def w201 : Nat := 14757434996005073136
def w202 : Nat := 2531902737912897568
def w203 : Nat := 14468089757945101050
def w204 : Nat := 4268016110923352586
def w205 : Nat := 8318992938620354560
def w206 : Nat := 16204163393918124224
def w207 : Nat := 8463724059399893040
def w208 : Nat := 9847833655188818056
def w209 : Nat := 5787249148857184368
def w210 : Nat := 12731852758595969184
def w211 : Nat := 217017207094444032
def w212 : Nat := 18229670572478745804
def w213 : Nat := 14468034567615334600
def w214 : Nat := 71776849222369450
def w215 : Nat := 1157442765409226768
def w216 : Nat := 17348130476094714048
def w217 : Nat := 18432107379212156928
def w218 : Nat := 3688504376926679856
def w219 : Nat := 14757183328101338124
def w220 : Nat := 3689348595698578176
def w221 : Nat := 18446550907555369040
def w222 : Nat := 14738254668489084040
def w223 : Nat := 14719114078010526788
def w224 : Nat := 12295014589755599520
def w225 : Nat := 12321754755499010730
def w226 : Nat := 18229710309516177648
def w227 : Nat := 18446650250148948650
def w228 : Nat := 17506321826814554866
def w229 : Nat := 17294086455919964160
def w230 : Nat := 13898038909190783168
def w231 : Nat := 9286366135368797388
def w232 : Nat := 4638496785916969024
def w233 : Nat := 27005036376617200
def w234 : Nat := 6944656592455360608
def w235 : Nat := 62769795994419404
def w236 : Nat := 16204216376634700016
def w237 : Nat := 13907099091164197104
def w238 : Nat := 5497839890014683200
def w239 : Nat := 9259555368952958092
def w240 : Nat := 49258722231255180
def w241 : Nat := 4340344141888880640
def w242 : Nat := 9268549322530652288
def w243 : Nat := 4634274661265326144
def w244 : Nat := 8319116564959031408
def w245 : Nat := 10055280713072871560
def w246 : Nat := 5136148960083657796
def w247 : Nat := 2233819500556328704
def w248 : Nat := 3399973773903864354
def w249 : Nat := 5498047405654605052
def w250 : Nat := 9187114749714706480
def w251 : Nat := 17289297996880538860
def w252 : Nat := 3689327842416599072
def w253 : Nat := 13906834177581318144
def w254 : Nat := 18443349816889307376
def w255 : Nat := 18429011085748142064
def w256 : Nat := 18429010931129319372
def w257 : Nat := 3689310181511073808
def w258 : Nat := 18437117630362799308
def w259 : Nat := 45300909867069680
def w260 : Nat := 12731729132257292336
def w261 : Nat := 8102028714242486320
def w262 : Nat := 6845487927871409920
def w263 : Nat := 17732975076507660
def w264 : Nat := 18388197282835070976
def w265 : Nat := 11719105792155230368
def w266 : Nat := 5859552896077615184
def w267 : Nat := 1012762419733073422
def w268 : Nat := 14757320200119158920
def w269 : Nat := 3689330050029789730
def w270 : Nat := 11574511543393512684
def w271 : Nat := 13889101254044418048
def w272 : Nat := 14754017507706719424
def w273 : Nat := 14757382013288497344
def w274 : Nat := 14757394382794312704
def w275 : Nat := 14178673876263027908
def w276 : Nat := 14757432788391882478
def w277 : Nat := 17365019232399323388
def w278 : Nat := 17361429550272098352
def w279 : Nat := 17339123139398922400
def w280 : Nat := 17364456273855836410
def w281 : Nat := 17361652519204354810
def w282 : Nat := 17361464872083148880
def w283 : Nat := 71776943711649984
def w284 : Nat := 3472553472773127420
def w285 : Nat := 17578393774649966592
def w286 : Nat := 2314885530818453536
def w287 : Nat := 52982716575792
def w288 : Nat := 6148895926524396612
def w289 : Nat := 6147507294877799760
def w290 : Nat := 6148909172203540560
def w291 : Nat := 18378908608601456640
def w292 : Nat := 3473172721158008880
def w293 : Nat := 18216212756310064380
def w294 : Nat := 17365863605790044400
def w295 : Nat := 16927600444109941482
def w296 : Nat := 13522827173100698538
def w297 : Nat := 14699973487531969536
def w298 : Nat := 6052930259571987456
def w299 : Nat := 18301782248761654780
def w300 : Nat := 18437825183275307088
def w301 : Nat := 18441375076825492716
def w302 : Nat := 12295003594639319200
def w303 : Nat := 62994096366537932
def w304 : Nat := 11601216344376200396
def w305 : Nat := 6845736348779868400
def w306 : Nat := 18419947656779451596
def w307 : Nat := 13808229562462547872
def w308 : Nat := 49412653859179660
def w309 : Nat := 9187185393336807536
def w310 : Nat := 2242524385655065612
def w311 : Nat := 16212677187331883008
def w312 : Nat := 16212924440009236704
def w313 : Nat := 13889330845816246480
def w314 : Nat := 16069067774571367424
def w315 : Nat := 16131824324886642880
def w316 : Nat := 17289214107579293856
def w317 : Nat := 18401707308626214732
def w318 : Nat := 10127610951651590272
def w319 : Nat := 16131700698547966032
def w320 : Nat := 10127659519141784748
def w321 : Nat := 18434852584869445824
def w322 : Nat := 47565955360423164
def w323 : Nat := 18400876902469143564
def w324 : Nat := 18407672038949204016
def w325 : Nat := 11601256081413632240
def w326 : Nat := 14106118461138862080
def w327 : Nat := 17733129695330352
def w328 : Nat := 57699054524366076
def w329 : Nat := 4340357387568024588
def w330 : Nat := 11140386617063807642
def w331 : Nat := 14974240272233214000
def w332 : Nat := 14974452203099517168
def w333 : Nat := 18389094690481975344
def w334 : Nat := 13889154236760993840
def w335 : Nat := 18420003611613396912
def w336 : Nat := 6845558296615603968
def w337 : Nat := 13907059354126765260
def w338 : Nat := 8093092158607749232
def w339 : Nat := 12727366819873075376
def w340 : Nat := 18446586229366419568
def w341 : Nat := 10344486871501832192
def w342 : Nat := 9259665749612490992
def w343 : Nat := 9838387132317104376
def w344 : Nat := 2242511139975921664
def w345 : Nat := 1157690018086580464
def w346 : Nat := 17216945682169913568
def w347 : Nat := 17216713882784894478
def w348 : Nat := 2315115122590281968
def w349 : Nat := 18446656872988520624
def w350 : Nat := 5714786453487026176
def w351 : Nat := 4919326022949991668
def w352 : Nat := 6510615555426900570
def w353 : Nat := 17072020291429597184
def w354 : Nat := 18446723101384240364
def w355 : Nat := 5497769246392582144
def w356 : Nat := 14757311369666396288
def w357 : Nat := 71776806272696480
def w358 : Nat := 14612714913291487946
def w359 : Nat := 14901859258551110154
def w360 : Nat := 71776462675312720
def w361 : Nat := 3490342969619263600
def w362 : Nat := 18225219886847425772
def w363 : Nat := 14974134298210127822
def w364 : Nat := 18441902704967994572
def w365 : Nat := 22782911724974320
def w366 : Nat := 13898320521606512864
def w367 : Nat := 3508357643010846896
def w368 : Nat := 3472891254771167282
def w369 : Nat := 18220716218499529948
def w370 : Nat := 1157478087220277296
def w371 : Nat := 3617006434290642992
def w372 : Nat := 10127482910086532108
def w373 : Nat := 16927554084232937664
def w374 : Nat := 6076759957906455804
def w375 : Nat := 12587011257156897804
def w376 : Nat := 13455119822572105776
def w377 : Nat := 3472310635322155040
def w378 : Nat := 14974339614826793610
def w379 : Nat := 3472398939849781360
def w380 : Nat := 14974414673675275982
def w381 : Nat := 13889348506721771744
def w382 : Nat := 3472292974416629776
def w383 : Nat := 3472469583471882416
def w384 : Nat := 3472330503840870962
def w385 : Nat := 13889359544787725034
def w386 : Nat := 3472480621537835706
def w387 : Nat := 2314903191723978800
def w388 : Nat := 3544667365259161648
def w389 : Nat := 18420003886491303920
def w390 : Nat := 12153241756550888700
def w391 : Nat := 9259588483150817962
def w392 : Nat := 18383974196110753568
def w393 : Nat := 71776325236359216
def w394 : Nat := 12297847043378559674
def w395 : Nat := 12297794060661983882
def w396 : Nat := 18374967065573392176
def w397 : Nat := 13775712468136176
def w398 : Nat := 18389305796714557488
def w399 : Nat := 12153140206344118432
def w400 : Nat := 18433176980687932620
def w401 : Nat := 1085350949055099120
def w402 : Nat := 13527611216913742522
def w403 : Nat := 9838265713591618186
def w404 : Nat := 9838298827789478056
def w405 : Nat := 4919149413894739028
def w406 : Nat := 9259550953726576776
def w407 : Nat := 16927604859336322798
def w408 : Nat := 3038278428746457634
def w409 : Nat := 4629775476863288388
def w410 : Nat := 4539684500539454208
def w411 : Nat := 3472329120861401328
def w412 : Nat := 13889313391069151472
def w413 : Nat := 14974415764596969420
def w414 : Nat := 4923916827594409028
def w415 : Nat := 11577242403860029600
def w416 : Nat := 5788621201930014800
def w417 : Nat := 13892690884632035520
def w418 : Nat := 922125269597948940
def w419 : Nat := 17940362863843014904
def w420 : Nat := 15986934255957377024
def w421 : Nat := 17651002172490708212
def w422 : Nat := 18084767257870336000
def w423 : Nat := 17723071912712929280
def w424 : Nat := 3684563667122271010
def w425 : Nat := 1083695196212432650
def w426 : Nat := 14766965554206919918
def w427 : Nat := 18085032171453214960
def w428 : Nat := 17361553176610775200
def w429 : Nat := 1085097073538173450
def w430 : Nat := 14757245141270676548
def w431 : Nat := 17723336826295808240
def w432 : Nat := 868068828377776128
def w433 : Nat := 13511005043687472
def w434 : Nat := 1084258154755919628
def w435 : Nat := 18442240478376099840
def w436 : Nat := 14770906264011328764
def w437 : Nat := 14703351238792891404
def w438 : Nat := 868294004923223244
def w439 : Nat := 17361640450346250240
def w440 : Nat := 1085102528146640640
def w441 : Nat := 18446744069414584320

def s0_T : Nat := 13599952493558414524
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,16,32,128]
def s0_QM : List Nat := [1,2,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,3,1]]
def s0_d_1 : List (List Nat) := [[w12,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w23,w1,w0],[w22,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w1,w0]]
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
def s1_d_1 : List (List Nat) := [[w22,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w1,w77],[w22,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_1 : List (List Nat) := [[w1,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w26,w0],[w57,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16]
def s3_QM : List Nat := [1,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w4,w39],[w295,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w4,w26,w0],[w22,w4,w0],[w4,w11,w0],[w8,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 434041037028460038
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8,16,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w77,w20],[w57,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w4,w0,w20],[w57,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12306]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_d_1 : List (List Nat) := [[w96,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w5,w4,w1],[w57,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 10272304543006887566
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,128]
def s7_QM : List Nat := [1,16,32,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 2893606913523066920
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [8,32]
def s8_QM : List Nat := [1,2,4,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,2]]
def s8_d_1 : List (List Nat) := [[w23,w5],[w57,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w23,w4,w0],[w57,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [4896]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3182967604875373612
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32]
def s9_QM : List Nat := [1,2,16,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w1,w33],[w45,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w1,w26,w0],[w32,w1,w0],[w5,w1,w0],[w6,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 465566715463730806
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(1,[]),(2,[]),(1,[(2,0,2)]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16,32,64,512,1024]
def s10_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,0,5,6,3,7,1,4,11,10,8]]
def s10_d_2 : List (List Nat) := [[w4,w45,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w4,w45,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 1 [3]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w4,w1,w26,w0,w3],[w4,w1,w0,w77,w3],[w8,w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 7 [118833249]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 18 [732153662550384945,1118]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 790393795055717112
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,64,128,512,2048]
def s11_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 552262331160725418
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,128,256,512,1024]
def s12_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1504]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 10083150472395262958
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[0,1,3],false),(3689348814741910323,3,[0,3,2],false),(18374966859414961920,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,8,9,11,15],[0,4,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,256,512,2048,32768]
def s13_QM : List Nat := [1,16,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 5 5 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,5,4]]
def s13_d_3 : List (List Nat) := [[w296,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w64,w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 5 [205060]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decHints s13_P 15 [3320337310135949792,2]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 3380566053639302890
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s14_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,2,0,4,3]]
def s14_d_4 : List (List Nat) := [[w4,w1,w229,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [2]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 1) (nx := s14_x_4) (decHints s14_P 8 [155216386528]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 646276407923050744
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,64,128,2048]
def s15_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 11240030279261002748
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,4,[3,0,1],true),(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[2,3,0],false),(18374966859414961920,4,[2,1,0],true),(1085102592571150095,4,[0,1,3],false),(12297829382473034410,4,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(1,0,1)]),(2,[(2,1,2)]),(2,[(0,1,2)]),(3,[(1,0,1)]),(4,[(0,0,2)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(5,[(1,0,1)]),(5,[(3,0,1)]),(4,[(3,0,2)]),(1,[]),(3,[]),(5,[(3,0,2)]),(4,[]),(2,[]),(0,[(2,0,2)]),(5,[]),(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12,15],[0,1,10,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,64,128,256,512,2048,4096,32768]
def s16_QM : List Nat := [1,2,1024,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 19 19 31 11 5 32 1162219258676257 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[15,12,11,17,14,2,18,19,3,20,7,21,22,23,0,4],[6,16,1,13,24,5,8,9,10,25,26,27,28,29]]
def s16_d_1 : List (List Nat) := [[w64,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 1 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w78,w297,w3],[w78,w1,w60],[w64,w78,w1],[w64,w78,w3],[w64,w78],[w64,w298,w20],[w64,w84,w299],[w64,w84,w78],[w64,w78,w20],[w64,w78,w0],[w64,w78,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 1) (nx := s16_x_1) (decHints s16_P 2 [487]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 11 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w78,w1,w3],[w64,w84,w20],[w64,w84,w0,w20],[w64,w84,w4,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 11) (nx := s16_x_2) (decHints s16_P 12 [935600399285160855,2890795]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 4 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w178,w1,w20,w3],[w8,w178,w1,w3],[w84,w1,w20,w3],[w8,w84,w1,w3],[w64,w84,w1,w0],[w64,w4,w20,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 4) (nx := s16_x_3) (decHints s16_P 64 [9490412880558504763,8843849578414058411,12519084797388806267,13309697179470103989,13165904093054045016,118109800346804]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 6 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w178,w1,w0,w3],[w84,w1,w0,w3],[w4,w1,w20,w3],[w8,w4,w1,w3],[w64,w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 6) (nx := s16_x_4) (decHints s16_P 88 [3882554470776190946,16220799622674784894,13221229721169040050,7616396485331761083,6565687385584165918,2536122532972838073,194089164088960001,268475243]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 5 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 5) (nx := s16_x_5) (decHints s16_P 28 [6958944822592942642,452122136549212171]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 9276430879578423484
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true),(17361641481138401520,3,[3,1,0],true)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,7,15],[0,1,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,128,32768]
def s17_QM : List Nat := [1,2,64,256,512,1024,2048,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,2,1,3,5,4]]
def s17_d_3 : List (List Nat) := [[w4,w1,w0,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w4,w11,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 5 [201760]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 1 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 1) (nx := s17_x_4) (decHints s17_P 14 [1392529140701209312,94]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 9268334075949595836
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (17361376567555522560,4,[3,0,1],true) := mkSlice (w := 20) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (14355442858917939,4,[2,4,0],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (14699973487531969536,3,[4,2,0],true) := mkSlice (w := 10) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (23925738098196565,4,[4,1,2],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_13 : SliceProp true s18_R s18_T (71776119077928960,4,[2,0,1],true) := mkSlice (w := 16) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_14 : SliceProp true s18_R s18_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_15 : SliceProp true s18_R s18_T (67555025218437360,4,[4,1,0],true) := mkSlice (w := 4) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_16 : SliceProp true s18_R s18_T (6148914691236517205,6,[1,2,4,3],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_17 : SliceProp true s18_R s18_T (17361641481138401520,5,[4,3,1,0],true) := mkSlice (w := 4) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_18 : SliceProp true s18_R s18_T (3689348814741910323,5,[2,0,3,4],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_19 : SliceProp true s18_R s18_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_20 : SliceProp true s18_R s18_T (18446462603027742720,6,[3,2,0,1],true) := mkSlice (w := 16) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_21 : SliceProp true s18_R s18_T (14757395258967641292,4,[3,4,2,0],true) := mkSlice (w := 2) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_22 : SliceProp true s18_R s18_T (71777214294589695,7,[0,1,4,2],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_23 : SliceProp true s18_R s18_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_24 : SliceProp true s18_R s18_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_25 : SliceProp true s18_R s18_T (14757170082422194176,3,[3,2,0],true) := mkSlice (w := 18) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(280375465148160,4,[0,1,2],false),(47851476196393130,4,[1,2,4],false),(17361376567555522560,4,[3,0,1],true),(2459565876494606882,4,[2,3,4],false),(6124988953138320640,4,[1,2,4],false),(14355442858917939,4,[2,4,0],false),(1229782938247303441,3,[2,4,3],false),(12297641735351828480,3,[3,2,1],true),(14699973487531969536,3,[4,2,0],true),(361700864190383365,3,[1,4,3],false),(12249977906276641280,4,[1,2,4],false),(23925738098196565,4,[4,1,2],false),(17294086455919964160,3,[4,1,0],true),(71776119077928960,4,[2,0,1],true),(1095216660735,4,[0,1,2],false),(67555025218437360,4,[4,1,0],true),(6148914691236517205,6,[1,2,4,3],false),(17361641481138401520,5,[4,3,1,0],true),(3689348814741910323,5,[2,0,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(18446462603027742720,6,[3,2,0,1],true),(14757395258967641292,4,[3,4,2,0],true),(71777214294589695,7,[0,1,4,2],false),(18374966859414961920,6,[0,1,2,4],false),(723401728380766730,3,[1,4,3],false),(14757170082422194176,3,[3,2,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_25
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(3,3,1)]),(1,[(3,0,2),(1,0,1)]),(2,[]),(3,[(0,1,2)]),(4,[(1,0,2),(1,1,2)]),(2,[(2,0,2),(1,3,1)]),(2,[(2,0,2)]),(0,[(0,0,1),(3,3,2)]),(5,[(0,0,2)]),(6,[]),(1,[(3,0,2)]),(7,[]),(0,[(0,0,1)]),(8,[]),(9,[]),(10,[]),(11,[(2,0,1),(1,3,2)]),(3,[(0,1,2),(1,3,0)]),(2,[(1,0,1)]),(11,[(2,0,1)]),(11,[]),(11,[(1,0,1)]),(3,[]),(12,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(11,[(2,0,2),(1,3,1)]),(13,[(0,0,1)]),(14,[(0,0,2)]),(2,[(1,0,2)]),(14,[(3,0,2)]),(1,[]),(1,[(1,0,2)]),(5,[(2,0,2),(3,3,1)]),(15,[(1,0,1),(0,3,2)]),(13,[(2,0,1)]),(16,[]),(16,[(1,1,2)]),(17,[]),(16,[(3,1,2),(1,4,0)]),(5,[]),(18,[]),(19,[]),(16,[(3,0,2),(1,4,1)]),(20,[]),(16,[(3,1,2)]),(21,[]),(4,[]),(3,[(3,1,2)]),(11,[(1,0,2)]),(15,[]),(14,[]),(19,[(3,1,3)]),(22,[]),(23,[]),(0,[]),(13,[]),(19,[(3,1,3),(1,4,0)]),(0,[(3,0,1)]),(24,[]),(11,[(2,0,2)]),(2,[(2,0,1)]),(4,[(1,1,2)]),(16,[(1,0,2)]),(16,[(3,0,2)]),(16,[(1,0,1)]),(3,[(1,0,1)]),(22,[(3,1,3),(3,0,3)]),(15,[(1,0,1)]),(4,[(2,1,2)]),(5,[(2,0,2)]),(23,[(0,1,2),(1,4,3)]),(3,[(3,0,1)]),(5,[(0,1,2)]),(13,[(0,0,2)]),(25,[]),(13,[(2,0,2)]),(20,[(0,2,3)]),(23,[(0,1,2)]),(22,[(3,1,2),(3,0,3)]),(22,[(3,0,3)]),(22,[(0,0,3),(1,1,2)]),(22,[(3,1,2),(0,0,3)]),(15,[(2,0,1)]),(22,[(0,0,3)]),(1,[(3,0,1)]),(22,[(3,0,3),(1,1,2)]),(22,[(3,1,3)]),(22,[(3,1,3),(1,1,2)]),(4,[(1,0,2)]),(22,[(1,1,2)]),(22,[(3,1,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,7,10,11,12,13,15,16,17,18,19,20,23,31],[0,1,6,8,9,14,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,128,1024,2048,4096,8192,32768,65536,131072,262144,524288,1048576,8388608,2147483648]
def s18_QM : List Nat := [1,2,64,256,512,16384,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 92 92 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[2,22,38,36,41,42,20,44,40,47,50,54,31,51,14,15],[53,9,46,24,55,13,11,56,75,59,25,64,23,27,48,18],[19,10,3,8,45,52,63,0,77,39,87,21,28,29,57,37],[35,84,80,58,78,12,65,6,32,43,92,82,61,93,91,102],[74,79,94,96,109,159,95,113,122,99,101,106,108,111,114,119],[120,30,126,160,97,98,104,105,112,117,118,123,145,166,191,266],[283,287,512,100,115,116,121,49,124,125,127,144,161,164,167,188],[192,197,198,225,228,265,269,270,271,275,278,286,288,506,16,103],[107,110,128,129,133,142,143,149,168,200,209,216,217,227,229,259],[262,263,264,268,276,279,498,130,131,132,137,146,150,152,158,162],[165,171,173,174,179,185,187,190,195,202,205,223,226,238,255,258],[272,273,274,277,280,281,282,291,292,293,330,345,347,364,448,90],[17,134,138,140,141,62,147,153,155,157,163,169,170,172,175,178],[180,181,182,183,184,186,194,196,212,218,221,222,230,235,236,237],[239,241,246,247,249,250,261,267,284,319,321,346,348,349,350,351],[352,353,354,355,356,358,360,369,376,447,449,493,497,521,754,135],[136,148,154,176,177,189,193,199,201,203,204]]
def s18_d_2 : List (List Nat) := [[w90,w19,w31],[w42,w1,w300]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [204]) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 2 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w28,w69,w0,w10],[w124,w1,w0,w29],[w53,w17,w0,w10],[w53,w1,w0,w31],[w14,w38,w17,w3],[w14,w125,w17,w0],[w14,w179,w17,w0],[w42,w19,w17,w10],[w9,w5,w17,w70],[w12,w1,w34,w29],[w12,w11,w29,w18],[w12,w230,w0,w2],[w149,w1,w0,w29],[w52,w12,w0,w29],[w91,w1,w0,w29],[w12,w15,w0,w29],[w12,w231,w0,w2],[w90,w5,w19,w10],[w9,w90,w0,w31],[w9,w12,w34,w31],[w9,w12,w19,w31],[w9,w12,w5,w70],[w12,w19,w31,w2],[w5,w1,w180,w18],[w181,w42,w1,w29],[w91,w15,w0,w29],[w14,w232,w1,w0],[w43,w5,w11,w97],[w43,w54,w14,w5],[w14,w125,w0,w301],[w42,w19,w1,w31],[w233,w6,w38,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 2) (nx := s18_x_2) (decHints s18_P 13 [15276456215840882911,17442384457313865695,13455373]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 32 = s18_d_3.length := rfl
def s18_d_4_0 : List (List Nat) := [[w28,w69,w0,w3,w2],[w28,w40,w1,w0,w10],[w7,w234,w1,w0,w2],[w28,w33,w3,w2,w16],[w13,w28,w26,w3,w16],[w7,w28,w1,w33,w2],[w28,w61,w1,w10,w2],[w7,w28,w61,w1,w2],[w23,w69,w0,w10],[w23,w1,w0,w182,w2],[w5,w1,w0,w113,w2],[w4,w1,w0,w113,w16],[w9,w4,w1,w0,w113],[w4,w1,w0,w183,w184],[w4,w1,w33,w183,w18],[w302,w1,w0,w113,w2],[w39,w1,w0,w29,w2],[w39,w1,w0,w31,w2],[w124,w1,w0,w21,w2],[w22,w1,w0,w29,w18],[w53,w17,w0,w3,w2],[w13,w9,w6,w17,w3],[w9,w6,w17,w0,w10],[w14,w4,w17,w0,w10],[w7,w14,w4,w17,w0],[w114,w14,w4,w17,w0],[w43,w14,w4,w17,w0],[w27,w1,w0,w29,w2],[w4,w11,w1,w29,w18],[w4,w1,w0,w180,w2],[w24,w25,w27,w1,w3],[w6,w25,w1,w37,w3],[w52,w27,w5,w3,w2],[w5,w1,w69,w0,w10],[w8,w6,w71,w1,w2],[w53,w5,w1,w0,w10],[w9,w6,w1,w0,w31],[w9,w53,w5,w1,w10],[w53,w5,w1,w10,w2],[w53,w5,w1,w10],[w7,w53,w5,w1,w2],[w14,w4,w1,w0,w31],[w14,w71,w4,w1,w0],[w14,w4,w125,w1,w0],[w14,w179,w4,w1,w0],[w9,w92,w1,w0,w31],[w9,w4,w1,w34,w31],[w9,w4,w19,w1,w31],[w9,w5,w4,w1,w70],[w4,w19,w1,w31,w2],[w12,w19,w17,w3,w2],[w14,w5,w17,w3,w18],[w14,w5,w17,w0,w10],[w7,w14,w5,w17,w0],[w14,w150,w17,w0,w3],[w114,w14,w5,w17,w0],[w43,w14,w5,w17,w0],[w38,w11,w17,w3,w2],[w42,w19,w17,w3,w2],[w9,w42,w17,w0,w10],[w9,w5,w17,w34,w10],[w9,w5,w19,w17,w10],[w5,w19,w17,w10,w2],[w7,w5,w19,w17,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 32) (nx := s18_x_3) (decHints s18_P 46 [13170417325144276477,1090144659977525195,8140190058198036722,17853200532637809423,14073565172247456820,17874683537404261572,9435288541627027424,0]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w9,w38,w17,w0,w3],[w9,w62,w17,w0,w3],[w12,w1,w0,w29,w151],[w12,w1,w34,w21,w2],[w126,w12,w1,w21,w2],[w12,w98,w1,w0,w29],[w126,w12,w25,w1,w3],[w14,w12,w0,w21],[w12,w11,w21,w2,w18],[w12,w11,w0,w29,w2],[w72,w12,w11,w0,w2],[w8,w12,w0,w29,w2],[w72,w8,w12,w0,w2],[w12,w1,w0,w29,w16],[w12,w19,w1,w21,w2],[w9,w12,w1,w0,w29],[w12,w19,w21,w2],[w9,w12,w0,w21,w18],[w9,w12,w0,w29],[w149,w1,w0,w21,w2],[w52,w12,w0,w21,w2],[w12,w1,w0,w29,w18],[w12,w37,w0,w21,w2],[w91,w1,w0,w21,w2],[w12,w15,w0,w21,w2],[w13,w12,w1,w0,w29],[w12,w99,w63,w0,w2],[w72,w12,w100,w0,w2],[w12,w25,w19,w1,w3],[w12,w25,w19,w3],[w12,w25,w37,w0,w3],[w14,w12,w5,w3,w18],[w7,w14,w12,w5,w0],[w14,w90,w5,w0,w3],[w43,w14,w12,w5,w0],[w8,w12,w0,w31,w2],[w90,w5,w19,w3,w2],[w9,w90,w5,w0,w10],[w9,w12,w5,w34,w10],[w9,w12,w5,w19,w10],[w12,w5,w19,w10,w2],[w7,w12,w5,w19,w2],[w9,w12,w38,w0,w3],[w9,w12,w62,w0,w3],[w9,w12,w0,w31,w2],[w9,w12,w0,w31],[w5,w11,w1,w29,w18],[w5,w1,w0,w180,w2],[w5,w230,w1,w0,w2],[w46,w1,w0,w29],[w181,w42,w1,w21,w2],[w42,w1,w0,w29],[w5,w1,w34,w29],[w38,w1,w0,w29],[w52,w5,w1,w0,w29],[w62,w1,w0,w29],[w5,w1,w15,w0,w29],[w91,w15,w0,w21,w2],[w5,w15,w0,w29],[w231,w5,w1,w0,w2],[w235,w46,w1,w0,w2],[w303,w5,w1,w0,w2],[w25,w5,w304,w1,w0],[w305,w25,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 32) (nx := s18_x_3) (decHints s18_P 126 [14730092341533544284,17586499800026500155,13767237276239973444,13897199994635338211,12825160688037383372,2257693330156680207,12947855602819749104,14700009501230943427,17334632906232697036,18239434233920757604,14060021496415383744,6655425187180012789,4968799900890493967,11743340739613772876,13962091166071491467,14708506458839959729,18311356763026296305,2025671013880013069,67391004555]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_2 : List (List Nat) := [[w25,w5,w1,w0,w306],[w233,w25,w5,w1,w0],[w54,w5,w41,w2],[w185,w1,w0,w48],[w14,w185,w1,w0],[w14,w5,w67,w1,w0],[w43,w14,w5,w11,w20],[w14,w5,w11,w97,w3],[w54,w14,w5,w3],[w14,w38,w5,w1,w3],[w14,w5,w1,w0,w31],[w14,w5,w71,w1,w0],[w14,w5,w125,w1,w0],[w14,w125,w1,w0],[w14,w5,w179,w1,w0],[w5,w11,w127,w3,w2],[w115,w11,w0,w3,w2],[w232,w11,w1,w0,w2],[w7,w115,w11,w0,w2],[w8,w115,w0,w3,w2],[w7,w8,w115,w0,w2],[w46,w1,w0,w3,w49],[w46,w1,w236,w3,w2],[w128,w46,w1,w0,w29],[w101,w5,w19,w1,w3],[w152,w42,w1,w3,w2],[w5,w42,w19,w1,w10],[w9,w42,w1,w0,w31],[w42,w1,w0,w31,w2],[w9,w152,w5,w1,w10],[w9,w5,w1,w34,w31],[w9,w5,w1,w0,w70],[w9,w5,w19,w1,w31],[w9,w5,w19,w1,w70],[w9,w5,w1,w70],[w38,w19,w1,w3],[w307,w19,w1,w2],[w5,w19,w1,w31,w2],[w5,w19,w1,w70,w2],[w5,w1,w70,w2],[w5,w71,w19,w1,w2],[w5,w19,w237,w1,w2],[w102,w238,w1,w0,w2],[w102,w239,w1,w0,w2],[w57,w9,w4,w1,w70],[w27,w69,w0,w10],[w8,w27,w40,w0,w10],[w13,w6,w186,w1,w3],[w24,w38,w27,w1,w3],[w8,w6,w69,w0,w10],[w103,w11,w0,w3,w2],[w7,w103,w11,w0,w2],[w8,w103,w0,w3,w2],[w7,w8,w103,w0,w2],[w153,w68,w1,w0,w10],[w240,w68,w1,w0,w10],[w308,w68,w1,w0,w10],[w9,w6,w1,w0,w70],[w6,w38,w1,w37,w3],[w24,w102,w6,w38,w1],[w6,w38,w1,w0,w29],[w103,w1,w0,w10],[w43,w14,w129,w1,w0],[w7,w14,w130,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_2 : LevelN true s18_T 4 s18_d_4_2 := levelStep_fast (nl := 32) (nx := s18_x_3) (decHints s18_P 108 [2102103627201735675,4754918157456186731,2273210603682071839,10517470338415507125,12894343062707605388,2246395310132661132,16212049366164180479,3816458417398025487,10075103002963866447,7821557350034934573,3598888276645099039,3250221438502443915,8987896827952728971,17375132621417069565,10025591054064882189,15407413417640587311,5]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_3 : List (List Nat) := [[w14,w130,w67,w1,w0],[w43,w14,w130,w1,w0],[w43,w4,w11,w97,w0],[w43,w54,w14,w4,w0],[w43,w4,w97,w1,w0],[w43,w14,w65,w1,w0],[w7,w241,w54,w4,w1],[w154,w4,w1,w34,w10],[w7,w187,w242,w1,w0],[w7,w187,w243,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_3 : LevelN true s18_T 4 s18_d_4_3 := levelStep_fast (nl := 32) (nx := s18_x_3) (decHints s18_P 6 [12487958090489805]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := ((s18_d_4_0 ++ s18_d_4_1) ++ (s18_d_4_2 ++ s18_d_4_3))
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append (LevelN_append s18_l_4_0 s18_l_4_1) (LevelN_append s18_l_4_2 s18_l_4_3))
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 202 = s18_d_4.length := by decide +kernel
def s18_d_5_0 : List (List Nat) := [[w28,w40,w1,w0,w3,w2],[w13,w6,w28,w1,w3,w2],[w6,w28,w1,w0,w10,w2],[w7,w6,w28,w1,w0,w2],[w28,w4,w15,w0,w3,w2],[w234,w1,w0,w3,w2],[w28,w26,w0,w3,w2,w16],[w28,w1,w33,w3,w2],[w28,w1,w131,w0,w3,w2],[w13,w28,w1,w26,w3,w2],[w7,w28,w1,w26,w0,w2],[w28,w61,w1,w3,w2],[w66,w28,w1,w0,w10,w2],[w7,w66,w28,w1,w0,w2],[w155,w4,w1,w0,w3,w2],[w13,w28,w4,w1,w3,w16],[w85,w28,w4,w1,w3,w2],[w244,w4,w1,w0,w3,w2],[w28,w4,w1,w34,w3,w2],[w13,w9,w28,w4,w1,w3],[w28,w4,w1,w30,w10,w2],[w7,w28,w4,w1,w30,w2],[w13,w309,w4,w1,w3,w2],[w13,w28,w50,w1,w3,w2],[w13,w28,w4,w15,w3,w2],[w13,w28,w4,w36,w3,w2],[w13,w28,w4,w1,w10,w2],[w7,w13,w28,w4,w1,w2],[w6,w93,w1,w0,w3,w18],[w6,w93,w1,w0,w10],[w156,w1,w30,w0,w3,w2],[w13,w156,w1,w0,w3,w2],[w7,w156,w1,w0,w2],[w23,w33,w0,w3,w2,w16],[w13,w23,w26,w0,w3,w16],[w7,w23,w1,w33,w0,w2],[w80,w1,w26,w0,w3,w2],[w23,w69,w0,w3,w2],[w23,w40,w1,w0,w10],[w6,w188,w1,w0,w3,w2],[w6,w80,w1,w0,w3,w2],[w6,w23,w15,w0,w3,w2],[w188,w1,w0,w3,w73,w2],[w23,w61,w1,w0,w10,w2],[w7,w23,w61,w1,w0,w2],[w7,w189,w4,w1,w0,w2],[w7,w23,w4,w1,w0,w116],[w245,w4,w1,w0,w3,w2],[w7,w4,w190,w1,w0,w2],[w85,w8,w23,w4,w3,w2],[w13,w191,w4,w1,w0,w3],[w13,w4,w192,w1,w0,w3],[w80,w50,w1,w0,w3,w2],[w80,w4,w15,w0,w3,w2],[w80,w4,w36,w0,w3,w2],[w80,w4,w1,w0,w10,w2],[w7,w80,w4,w1,w0,w2],[w23,w50,w15,w0,w3,w2],[w246,w4,w1,w0,w3,w2],[w246,w4,w15,w0,w3,w2],[w23,w4,w15,w0,w10,w2],[w7,w23,w4,w15,w0,w2],[w46,w1,w26,w0,w3,w2],[w5,w1,w26,w0,w10,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 159 [1107908400764370899,8140474814430102114,1038953892560190223,7730063249953456351,3725520711149746191,4782277042740634099,13922445539704911887,11278825522100351310,7715200524846810822,13479058665611302011,8140679598599551706,18139021355622250783,12806777190892682114,3435044865893791681,11672256156805085880,2172464671921467632,12691770590432467780,141245138]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w42,w1,w26,w0,w3,w2],[w5,w1,w26,w34,w3,w2],[w9,w5,w1,w26,w0,w10],[w5,w1,w33,w3,w2,w18],[w5,w1,w33,w0,w10,w2],[w7,w5,w1,w33,w0,w2],[w5,w15,w26,w0,w3,w2],[w310,w4,w1,w0,w3,w2],[w4,w1,w33,w0,w10,w16],[w4,w1,w33,w34,w3,w2],[w9,w4,w1,w33,w0,w10],[w4,w1,w0,w193,w2,w184],[w4,w1,w33,w193,w2,w18],[w4,w1,w33,w0,w183,w2],[w4,w1,w33,w311,w0,w2],[w247,w4,w1,w33,w2,w18],[w4,w63,w33,w0,w3,w2],[w4,w37,w33,w3,w2],[w4,w15,w33,w0,w3,w2],[w4,w1,w33,w0,w113,w2],[w4,w1,w0,w113,w2],[w4,w1,w33,w312,w0,w2],[w47,w15,w26,w0,w3,w2],[w4,w15,w132,w0,w3,w2],[w4,w1,w132,w0,w10,w2],[w7,w4,w1,w132,w0,w2],[w4,w15,w117,w0,w3,w2],[w7,w32,w39,w1,w0,w2],[w32,w81,w1,w0,w3,w2],[w32,w6,w15,w0,w3,w2],[w248,w4,w15,w0,w3,w2],[w32,w50,w15,w0,w3,w2],[w39,w1,w17,w0,w3,w2],[w39,w1,w0,w21,w2],[w25,w39,w1,w0,w3,w2],[w5,w39,w1,w0,w10,w2],[w7,w5,w39,w1,w0,w2],[w39,w1,w79,w0,w3,w2],[w86,w39,w1,w3,w2],[w51,w39,w1,w0,w10,w2],[w7,w51,w39,w1,w0,w2],[w4,w39,w15,w0,w3,w2],[w91,w4,w1,w0,w3,w2],[w85,w4,w39,w1,w3,w2],[w4,w149,w1,w0,w3,w2],[w4,w39,w1,w34,w3,w2],[w126,w5,w1,w3,w2],[w5,w94,w1,w0,w3,w18],[w5,w94,w1,w0,w10],[w22,w1,w0,w21,w2,w18],[w22,w1,w0,w29,w2],[w22,w25,w1,w0,w3,w16],[w22,w46,w1,w0,w3,w2],[w22,w5,w1,w34,w3,w2],[w5,w124,w1,w0,w3,w2],[w81,w5,w1,w0,w3,w2],[w22,w5,w15,w0,w3,w2],[w22,w1,w0,w31,w2],[w59,w124,w1,w0,w3,w2],[w7,w22,w4,w1,w0,w116],[w81,w47,w1,w0,w3,w2],[w81,w4,w15,w0,w3,w2],[w81,w4,w36,w0,w3,w2],[w81,w4,w1,w0,w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 205 [13343149812034088067,12361167717780902705,18066953793506018383,12808432761775560881,13976272408298455537,3155628381112901419,13492286935189372187,12804213194955674299,17416914112397555909,3509626550296977220,6967549886311603010,5851656207508237352,12763037978010000179,1383085267494849364,5923308964354407275,13460058301210645795,13524310650410557875,13144144874434650555,15141009224433865204,12361578675825203560,14461306577049557862,15539180280453097672,8]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w7,w81,w4,w1,w0,w2],[w22,w47,w15,w0,w3,w2],[w245,w4,w15,w0,w3,w2],[w22,w4,w15,w0,w10,w2],[w7,w22,w4,w15,w0,w2],[w9,w6,w17,w0,w3,w2],[w6,w1,w17,w30,w3,w2],[w13,w6,w1,w17,w3,w2],[w6,w1,w17,w0,w10,w2],[w7,w6,w1,w17,w0,w2],[w14,w4,w17,w0,w3,w2],[w14,w4,w17,w0,w3],[w4,w11,w17,w0,w10,w2],[w7,w4,w11,w17,w0,w2],[w13,w9,w4,w17,w0,w3],[w9,w4,w17,w0,w10],[w12,w4,w58,w0,w3,w2],[w7,w8,w12,w4,w0,w2],[w9,w90,w4,w0,w3,w2],[w9,w12,w4,w0,w3,w18],[w13,w9,w12,w4,w0,w3],[w7,w9,w12,w4,w0,w2],[w52,w12,w4,w0,w3,w2],[w249,w4,w1,w0,w3,w2],[w12,w4,w37,w0,w3,w2],[w12,w4,w15,w0,w3,w2],[w27,w1,w0,w21,w2],[w6,w1,w0,w29,w2],[w4,w1,w0,w21,w48],[w4,w11,w20,w21,w2],[w4,w11,w1,w21,w2,w18],[w4,w11,w1,w0,w29,w2],[w8,w4,w1,w0,w29,w2],[w4,w1,w0,w29,w16],[w4,w1,w0,w29,w18],[w6,w1,w63,w0,w3,w2],[w4,w11,w63,w0,w3,w2],[w25,w27,w1,w0,w3,w2],[w8,w6,w25,w1,w3,w2],[w24,w6,w25,w1,w3],[w250,w4,w1,w0,w3,w2],[w25,w4,w1,w37,w0,w3],[w5,w1,w45,w0,w10,w2],[w7,w5,w1,w45,w0,w2],[w27,w5,w1,w3,w2,w18],[w24,w27,w5,w1,w3,w2],[w7,w27,w5,w1,w0,w2],[w5,w1,w69,w0,w3,w2],[w5,w40,w1,w0,w10],[w6,w5,w1,w58,w3,w2],[w8,w6,w5,w1,w10,w2],[w7,w8,w6,w5,w1,w2],[w53,w5,w1,w0,w3,w2],[w6,w42,w1,w0,w3,w2],[w9,w6,w5,w1,w3,w18],[w13,w9,w6,w5,w1,w3],[w9,w6,w5,w1,w0,w10],[w52,w6,w5,w1,w3,w2],[w6,w5,w1,w37,w3,w2],[w6,w5,w1,w15,w3,w2],[w6,w5,w15,w3,w2],[w6,w1,w0,w31,w2],[w6,w71,w1,w0,w2],[w6,w5,w1,w10,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 287 [1098068575320714150,13410367268474401276,17295706732486393905,3428067708627787745,13973182531617165082,12863556039532556789,5422883392400339377,14966803742092173131,13742368885334172097,7718790115006664374,5520194112464217786,14030057211078005242,16911778314489820356,12878804867228156112,13988113349631658674,1021098491932439009,1081791154174387484,832125000093757,818524816258871840,12711350760298970803,5463136634567802024,12805923693136916842,629992735520263665,7430669022911142843,14208628107982811675,17853148033764298517,2319164405137108084,16263033218835066562,5505216189222680752,7041827394292390250,13478429660789469455,14318360910768]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_3 : List (List Nat) := [[w9,w53,w5,w1,w3,w2],[w53,w5,w1,w3,w2],[w9,w6,w5,w1,w10,w2],[w9,w6,w5,w1,w10],[w7,w9,w6,w5,w1,w2],[w46,w1,w0,w3,w73,w2],[w5,w1,w104,w0,w10,w2],[w7,w5,w1,w104,w0,w2],[w7,w118,w5,w1,w0,w2],[w5,w1,w133,w0,w3,w2],[w66,w1,w0,w31,w2],[w14,w5,w4,w1,w3,w18],[w14,w5,w4,w1,w0,w10],[w7,w14,w5,w4,w1,w0],[w14,w4,w150,w1,w0,w3],[w114,w14,w5,w4,w1,w0],[w43,w14,w5,w4,w1,w0],[w4,w11,w1,w0,w31,w2],[w5,w4,w1,w0,w134,w2],[w71,w4,w11,w1,w0,w2],[w5,w4,w67,w1,w0,w2],[w8,w4,w1,w0,w31,w2],[w8,w71,w4,w1,w0,w2],[w4,w35,w1,w0,w31,w2],[w194,w46,w4,w1,w0,w2],[w128,w46,w4,w1,w0,w2],[w4,w1,w0,w31,w16],[w9,w4,w42,w1,w0,w10],[w4,w42,w1,w0,w10,w2],[w7,w4,w42,w1,w0,w2],[w5,w92,w1,w34,w3,w2],[w9,w5,w92,w1,w0,w10],[w9,w5,w4,w1,w34,w10],[w9,w5,w4,w19,w1,w10],[w5,w4,w19,w1,w10,w2],[w7,w5,w4,w19,w1,w2],[w9,w38,w4,w1,w0,w3],[w9,w4,w62,w1,w0,w3],[w9,w4,w1,w0,w31,w2],[w9,w4,w1,w0,w31],[w102,w38,w4,w1,w0,w2],[w91,w4,w15,w0,w3,w2],[w5,w15,w157,w0,w3,w2],[w105,w5,w15,w0,w3,w2],[w8,w12,w17,w0,w3,w2],[w9,w12,w17,w0,w3,w2],[w158,w12,w1,w0,w3,w2],[w7,w12,w1,w17,w0,w2],[w14,w5,w17,w0,w3,w2],[w14,w5,w17,w0,w3],[w5,w11,w17,w3,w2,w18],[w5,w11,w17,w0,w10,w2],[w7,w5,w11,w17,w0,w2],[w5,w58,w17,w0,w3,w2],[w8,w5,w17,w0,w10,w2],[w7,w8,w5,w17,w0,w2],[w5,w35,w17,w0,w10,w2],[w7,w5,w35,w17,w0,w2],[w46,w1,w17,w0,w3,w2],[w5,w1,w17,w0,w10,w16],[w42,w1,w17,w0,w3,w2],[w5,w1,w17,w34,w3,w2],[w5,w19,w1,w17,w3,w2],[w9,w5,w1,w17,w0,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_3 : LevelN true s18_T 5 s18_d_5_3 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 230 [17780755389229466869,125080330952335301,11024931102504962127,965373126343810048,7260287216403876016,10734491278231948318,17040433799034824,14950981128986532740,13082705557921591989,8942771501146262625,1962526324882717003,7039326061174322374,15330491454360063323,13894948182607057600,12347100551707035828,10352426411196075871,14663966312972334791,12173707777798801654,11969305233897665200,5502543267503847823,6668807093806927629,14048334473732671311,10118362389010917707,3387827661495612944,13327201670303254257,13041385943735342799,7725298894711161842,604062833677]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_4 : List (List Nat) := [[w9,w42,w17,w0,w3,w2],[w9,w5,w17,w34,w3,w2],[w9,w5,w19,w17,w3,w2],[w5,w19,w17,w3,w2],[w9,w5,w17,w0,w3,w18],[w13,w9,w5,w17,w0,w3],[w9,w5,w17,w0,w10,w2],[w9,w5,w17,w0,w10],[w7,w9,w5,w17,w0,w2],[w5,w1,w236,w17,w3,w2],[w38,w1,w17,w0,w3,w2],[w52,w5,w17,w0,w3,w2],[w195,w5,w1,w0,w3,w2],[w5,w37,w17,w0,w3,w2],[w62,w1,w17,w0,w3,w2],[w5,w15,w17,w0,w3,w2],[w5,w1,w251,w0,w3,w2],[w12,w1,w0,w20,w21,w2],[w12,w39,w1,w0,w21,w2],[w12,w1,w0,w21,w2,w151],[w12,w25,w1,w0,w3,w151],[w12,w46,w1,w0,w3,w2],[w12,w98,w1,w0,w21,w2],[w12,w25,w98,w1,w0,w3],[w12,w5,w1,w34,w3,w2],[w126,w12,w5,w1,w3,w2],[w5,w98,w1,w0,w3,w18],[w5,w98,w1,w0,w10],[w8,w12,w0,w3,w21,w2],[w12,w11,w0,w21,w2],[w8,w12,w1,w0,w21,w2],[w8,w12,w0,w21,w2],[w12,w35,w0,w21,w2],[w12,w1,w0,w21,w2,w16],[w9,w12,w1,w0,w21,w2],[w9,w12,w0,w21,w2],[w12,w1,w30,w0,w21,w2],[w12,w1,w0,w21,w2,w18],[w24,w12,w1,w0,w21,w2],[w13,w12,w1,w0,w21,w2],[w12,w1,w0,w29,w2],[w72,w12,w1,w0,w2],[w12,w25,w63,w0,w3,w2],[w12,w1,w63,w0,w3,w2],[w12,w25,w100,w0,w3,w2],[w12,w99,w25,w1,w0,w2],[w72,w12,w25,w1,w0,w2],[w12,w25,w11,w0,w3,w2],[w8,w12,w25,w0,w3,w2],[w12,w25,w1,w0,w3,w16],[w9,w12,w25,w1,w0,w3],[w9,w12,w25,w0,w3],[w12,w25,w1,w30,w0,w3],[w24,w12,w25,w1,w0,w3],[w12,w25,w1,w0,w10,w2],[w7,w12,w25,w1,w0,w2],[w14,w12,w5,w0,w3,w2],[w14,w12,w5,w0,w3],[w12,w5,w11,w3,w2,w18],[w7,w12,w5,w11,w0,w2],[w12,w5,w58,w0,w3,w2],[w8,w12,w5,w0,w10,w2],[w7,w8,w12,w5,w0,w2],[w7,w12,w5,w35,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_4 : LevelN true s18_T 5 s18_d_5_4 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 316 [8015016280847226611,4297827935596844786,10439128264324612190,9004503320562677196,14479757799291686384,17754568257208880220,2570650549226512856,7731341969811813170,880091660123052859,2279086134187877231,17411184917195519672,14967082051834244993,13310838092664465589,7401303402391221016,17560168235695924918,13167350717336399702,12915566391071061606,14757382038682317030,1871825897771364544,14754843292372790123,14370738382586901436,4281740568519558604,10157507697553153899,8015115871359429071,13143368262850574009,3744020796707639796,7525458244855123046,5412872556734553334,4008147373501067083,14734082064660429068,13601485573809894598,11095674041268110259,8015225139374570700,4268191936173359114,14320532278190132368,14317414855425701628,1255128186572486396,2590140117659126891,17351248135768439663,1825394482]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_5 : List (List Nat) := [[w12,w5,w19,w1,w3,w2],[w9,w90,w5,w0,w3,w2],[w9,w12,w5,w34,w3,w2],[w9,w12,w5,w19,w3,w2],[w12,w5,w19,w3,w2],[w9,w12,w5,w0,w3,w18],[w13,w9,w12,w5,w0,w3],[w9,w12,w5,w0,w10,w2],[w9,w12,w5,w0,w10],[w7,w9,w12,w5,w0,w2],[w5,w149,w1,w0,w3,w2],[w12,w38,w1,w0,w3,w2],[w52,w12,w5,w0,w3,w2],[w249,w5,w1,w0,w3,w2],[w12,w5,w37,w0,w3,w2],[w91,w5,w1,w0,w3,w2],[w12,w62,w1,w0,w3,w2],[w12,w5,w15,w0,w3,w2],[w12,w1,w0,w31,w2],[w5,w1,w0,w3,w21,w48],[w46,w1,w0,w3,w21,w2],[w5,w1,w0,w21,w48],[w14,w5,w1,w0,w21],[w5,w11,w20,w21,w2],[w5,w11,w1,w21,w2,w18],[w5,w11,w1,w0,w29,w2],[w72,w5,w11,w1,w0,w2],[w196,w1,w0,w21,w2],[w135,w1,w0,w21,w2],[w8,w5,w1,w0,w29,w2],[w72,w8,w5,w1,w0,w2],[w46,w1,w0,w21,w2],[w5,w1,w0,w29,w16],[w42,w1,w0,w21,w2],[w5,w1,w34,w21,w2],[w5,w19,w1,w21,w2],[w9,w5,w1,w0,w21,w18],[w9,w5,w1,w0,w29],[w38,w1,w0,w21,w2],[w52,w5,w1,w0,w21,w2],[w5,w1,w0,w29,w18],[w5,w1,w37,w0,w21,w2],[w62,w1,w0,w21,w2],[w5,w1,w15,w0,w21,w2],[w5,w15,w0,w21,w2],[w5,w36,w0,w21,w2],[w13,w5,w1,w0,w29],[w5,w197,w11,w1,w0,w2],[w8,w5,w197,w1,w0,w2],[w74,w5,w1,w0,w48],[w14,w74,w5,w1,w0],[w74,w46,w1,w0,w2],[w74,w5,w19,w1,w2],[w74,w5,w1,w37,w0,w2],[w9,w5,w19,w1,w3,w159],[w5,w19,w1,w3,w159],[w252,w5,w313,w1,w3,w2],[w99,w5,w1,w63,w0,w2],[w72,w5,w1,w63,w0,w2],[w46,w1,w63,w0,w3,w2],[w5,w11,w63,w0,w3,w2],[w8,w5,w63,w0,w3,w2],[w5,w1,w314,w63,w0,w2],[w235,w5,w1,w63,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_5 : LevelN true s18_T 5 s18_d_5_5 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 490 [4597218582676088049,18216149804219419653,8056038257373560761,11514593993849283837,11465667289723102130,17391903367558292476,18214191106879376588,10148575474072948156,16559119400506760796,154142512459926721,11461163578253638139,14955049834946210292,14462862766952045052,1048325182378784968,965508194600025679,1030316253282766443,10055196063025556363,13310023346219327083,5521948306477588710,8044775500184230988,14462403024425798510,2518838889111024836,14180329316081765196,17421272074553504945,17747362542683211281,5504742538094523348,17353707330042858782,5480332279409282313,13893843138256359279,1006753198494503361,13817289447204854764,12811240027593824440,1966730654193094136,4290588121333964347,13100891529405172542,10019680740361237960,16557933394215886620,16768537167242684144,12660962871450449586,3719722727926378954,11311968234602401018,16645109732732947503,2072484597574081564,2598000058977496860,10037510040533547835,13961655621696298154,1008469451893594622,7858210367324482653,11666217124298955804,1007734151431621515,2169729027342801981,14713505628915031961,1007270490228175297,7726887423152172084,10032644940792302380,2174196940868886123,10028438921522649883,4484207659096673851,208205515694218525,15050750807629642555,14271216917148367351,13979780967003714244,1603327634]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_6 : List (List Nat) := [[w5,w1,w63,w0,w10,w2],[w7,w5,w1,w63,w0,w2],[w72,w100,w5,w1,w0,w2],[w8,w100,w5,w0,w3,w2],[w7,w100,w5,w1,w0,w2],[w99,w5,w61,w1,w0,w2],[w72,w5,w61,w1,w0,w2],[w25,w1,w0,w31,w2],[w99,w25,w5,w1,w0,w16],[w24,w99,w25,w5,w1,w0],[w25,w71,w1,w0,w2],[w72,w25,w5,w1,w0,w16],[w24,w72,w25,w5,w1,w0],[w5,w1,w315,w0,w3,w2],[w250,w5,w1,w0,w3,w2],[w25,w5,w19,w1,w3],[w25,w5,w1,w37,w0,w3],[w7,w8,w5,w11,w1,w2],[w5,w1,w0,w41,w48],[w14,w5,w1,w0,w41],[w5,w11,w20,w41,w2],[w5,w11,w1,w41,w2,w18],[w43,w5,w11,w1,w0,w2],[w5,w1,w41,w2,w18],[w24,w5,w1,w41,w2],[w5,w1,w0,w198,w2],[w185,w11,w1,w0,w2],[w5,w11,w253,w1,w0,w2],[w106,w5,w1,w0,w48],[w106,w14,w5,w1,w0],[w14,w5,w1,w0,w3],[w14,w5,w11,w1,w3,w18],[w7,w14,w5,w11,w1,w0],[w43,w14,w5,w11,w1,w0],[w14,w5,w11,w20,w3],[w5,w150,w1,w0,w3,w2],[w5,w19,w1,w3,w2],[w14,w5,w1,w3,w18],[w14,w5,w1,w0,w10],[w7,w14,w5,w1,w0],[w14,w5,w150,w1,w0,w3],[w14,w5,w36,w0,w3],[w14,w5,w19,w1,w3],[w114,w14,w5,w1,w0],[w43,w14,w5,w1,w0],[w54,w5,w1,w3,w2],[w54,w5,w11,w3,w2],[w9,w5,w11,w1,w3,w18],[w38,w5,w11,w1,w3,w2],[w87,w5,w11,w1,w3,w2],[w52,w5,w11,w1,w3,w2],[w5,w11,w1,w37,w3,w2],[w5,w11,w37,w3,w2],[w5,w11,w1,w0,w31,w2],[w5,w1,w0,w134,w2],[w5,w11,w55,w0,w3,w2],[w5,w71,w11,w1,w0,w2],[w5,w11,w67,w1,w0,w2],[w5,w67,w1,w0,w2],[w7,w5,w11,w55,w0,w2],[w7,w5,w11,w76,w0,w2],[w7,w5,w11,w1,w82,w2],[w8,w54,w5,w1,w3,w2],[w5,w1,w316,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_6 : LevelN true s18_T 5 s18_d_5_6 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 503 [15050751529145297072,12809581367604672103,16594669017399796417,17637895803859678401,11508047453245798121,14463506769296671926,18099115840892694754,16767943406186273120,17429979971340919729,16623096715119964073,1779723137795035856,13164322339381001099,1270308639134363926,3216371346431328986,15756118788914580269,4256363144815360178,10716750217928747579,1973903305722268699,7712399822178380714,16098994969282289003,12155999536042915072,1351861326112058156,1006187111133660849,1635846601365482254,1231374651560562705,628321425181141867,14005914472085816304,17300215890208036856,2178428687207829907,13310586474337461168,242945390808878851,14465631928294542174,7389152449651650311,39126021280161675,8015004103242610864,10016296606057433264,12948155377577454350,10033521964272517123,5659791139568410382,13814731158587345708,17784554999709038776,12011499475236043974,12784312113536041242,762216842594853286,18054866012438760192,1419671968164225077,12698808446477382577,4680805219638968867,12974773515123881158,14468145480872135841,3211850222159507352,4552176802989596895,14106596490713681112,12862153875409087587,594335857424808]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_7 : List (List Nat) := [[w8,w5,w1,w0,w3,w49],[w8,w9,w5,w1,w0,w10],[w8,w5,w1,w0,w31,w2],[w8,w5,w55,w0,w3,w2],[w8,w5,w76,w0,w3,w2],[w8,w5,w71,w1,w0,w2],[w7,w8,w5,w55,w0,w2],[w7,w8,w5,w76,w0,w2],[w46,w1,w0,w3,w60,w2],[w5,w1,w0,w3,w49,w16],[w119,w5,w1,w3,w2],[w24,w5,w1,w0,w3,w49],[w5,w1,w3,w49,w254],[w119,w5,w1,w0,w3,w49],[w119,w5,w1,w3,w49],[w75,w46,w1,w0,w3,w2],[w199,w5,w1,w0,w3,w2],[w5,w1,w160,w0,w10,w2],[w7,w5,w1,w160,w0,w2],[w101,w5,w1,w0,w3],[w5,w35,w1,w0,w31,w2],[w5,w71,w35,w1,w0,w2],[w194,w46,w5,w1,w0,w2],[w128,w46,w5,w1,w0,w2],[w158,w46,w1,w0,w3,w2],[w194,w46,w1,w0,w2],[w46,w1,w0,w3,w317,w2],[w128,w46,w1,w0,w3,w2],[w128,w46,w1,w0,w2],[w5,w1,w0,w31,w16],[w9,w101,w5,w1,w0,w3],[w56,w9,w5,w19,w1,w3],[w5,w42,w1,w34,w3,w2],[w5,w42,w19,w1,w3,w2],[w9,w5,w42,w1,w0,w10],[w181,w5,w42,w1,w3,w2],[w5,w42,w1,w0,w10,w2],[w7,w5,w42,w1,w0,w2],[w9,w152,w5,w1,w3,w2],[w9,w5,w1,w34,w10],[w152,w5,w1,w3,w2],[w9,w5,w19,w1,w3,w18],[w9,w5,w19,w1,w0,w10],[w9,w5,w19,w1,w10],[w5,w19,w1,w3,w18],[w5,w19,w1,w37,w3,w2],[w5,w19,w1,w255,w2],[w200,w5,w19,w1,w2],[w5,w19,w1,w10,w2],[w7,w5,w19,w1,w2],[w9,w5,w1,w201,w0,w3],[w9,w38,w5,w1,w0,w3],[w9,w38,w1,w0,w3],[w9,w5,w62,w1,w0,w3],[w9,w62,w1,w0,w3],[w9,w5,w1,w0,w31,w2],[w9,w5,w1,w0,w31],[w9,w5,w71,w1,w0,w2],[w5,w1,w127,w0,w3,w2],[w102,w38,w5,w1,w0,w2],[w238,w38,w1,w0,w3,w2],[w38,w1,w127,w0,w3,w2],[w195,w38,w1,w0,w3,w2],[w38,w239,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_7 : LevelN true s18_T 5 s18_d_5_7 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 355 [6553384189546262529,17961496568893017586,6165938091981410061,2097588744680595003,16269447175736511119,2128814061315541168,13309615600780909596,1253045984220983768,7262437632815576753,5488879895699262764,3175302784477765164,17637434120819723308,14174158021660000013,15186917225996014052,342520776135599296,1004334942277398751,5948000663651060575,10439197669920277424,1005018962926275319,10055161004506013676,13380174010452873658,2806244703400375544,12686230766646655903,133066951821808168,3317103090150084080,17356827869135507083,13758742653452548284,64092177804014056,2034372824806411038,134891510096935739,12806188622465446832,9003172507377984433,5186089082234469535,16144994583744634763,13472716205408696497,450317020390497931,16077071244963917963,18094907087253666960,13605349184279361520,7561789771746247128,17921169536909843962,14919856770297650314,10048926932869582428,10034052890959436939,703399822365487755,15160799432223842299,80781764]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_8 : List (List Nat) := [[w102,w38,w1,w0,w2],[w202,w5,w1,w0,w3,w2],[w318,w62,w1,w0,w3,w2],[w202,w62,w1,w0,w3,w2],[w5,w15,w251,w0,w3,w2],[w91,w5,w15,w0,w3,w2],[w5,w36,w0,w256,w2],[w115,w1,w0,w3,w2],[w7,w115,w1,w0,w2],[w7,w5,w107,w1,w0,w2],[w7,w161,w5,w1,w0,w2],[w9,w4,w203,w1,w0,w10],[w43,w57,w14,w4,w1,w0],[w9,w204,w4,w1,w0,w10],[w57,w9,w4,w19,w1,w10],[w27,w79,w0,w3,w2],[w86,w27,w1,w0,w3,w2],[w7,w27,w51,w1,w0,w2],[w13,w8,w27,w4,w3,w2],[w7,w8,w27,w4,w0,w2],[w52,w27,w4,w0,w3,w2],[w186,w4,w1,w0,w3,w2],[w27,w4,w15,w0,w3,w2],[w4,w1,w69,w0,w10],[w8,w4,w40,w1,w0,w10],[w4,w40,w1,w37,w0,w3],[w59,w68,w1,w0,w3,w2],[w6,w1,w162,w0,w3,w2],[w4,w68,w1,w0,w10],[w9,w53,w4,w1,w0,w10],[w53,w4,w1,w0,w10,w2],[w53,w4,w1,w0,w10],[w7,w53,w4,w1,w0,w2],[w9,w6,w108,w1,w0,w10],[w13,w6,w4,w1,w37,w3],[w155,w4,w15,w0,w3,w2],[w6,w109,w15,w0,w3,w2],[w163,w6,w15,w0,w3,w2],[w13,w8,w6,w45,w3,w2],[w8,w6,w45,w0,w10,w2],[w7,w8,w6,w45,w0,w2],[w153,w6,w1,w0,w10],[w62,w1,w45,w0,w3,w2],[w52,w6,w45,w0,w3,w2],[w202,w6,w1,w0,w3,w2],[w24,w13,w6,w1,w45,w3],[w38,w1,w45,w0,w3,w2],[w6,w15,w45,w0,w3,w2],[w6,w1,w127,w0,w3,w2],[w8,w27,w0,w3,w110,w2],[w27,w69,w0,w3,w2],[w8,w27,w40,w0,w3,w2],[w27,w40,w1,w30,w0,w3],[w24,w27,w40,w1,w0,w3],[w27,w40,w1,w0,w10,w2],[w27,w40,w1,w0,w10],[w7,w27,w40,w1,w0,w2],[w6,w205,w1,w0,w3,w18],[w6,w205,w1,w0,w10],[w13,w8,w6,w27,w3,w2],[w8,w6,w27,w0,w10,w2],[w7,w8,w6,w27,w0,w2],[w27,w62,w1,w0,w3,w2],[w6,w244,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_8 : LevelN true s18_T 5 s18_d_5_8 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 241 [6869677525603065002,17919878076225079702,13407675048388549901,6553774927664761016,3213648379057981740,2879121443240723145,12727202649884127455,13164926271549901576,12885638218186996659,13528302139708996283,1004780672586859186,2165630881726442435,15831790828239240060,1130418743717051325,7853147202930194511,18388035085225642871,13741254728750099669,13505445476062338094,14323899584001690555,15112694637202187046,13527586207354304191,7664950083563579,17852745800631745723,13243467459183975200,12686107174787723707,12684043965816031419,10016573121159261332,237]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_9 : List (List Nat) := [[w52,w6,w27,w0,w3,w2],[w6,w186,w1,w0,w3,w2],[w24,w13,w6,w27,w1,w3],[w38,w27,w1,w0,w3,w2],[w6,w155,w1,w0,w3,w2],[w6,w27,w15,w0,w3,w2],[w68,w1,w0,w3,w110,w2],[w257,w6,w1,w0,w10],[w8,w6,w69,w0,w3,w2],[w6,w1,w69,w0,w10],[w8,w6,w40,w1,w0,w10],[w6,w40,w1,w37,w0,w3],[w6,w1,w0,w198,w2],[w14,w6,w1,w0,w10],[w7,w14,w6,w1,w0],[w114,w14,w6,w1,w0],[w43,w14,w6,w1,w0],[w6,w1,w0,w134,w2],[w6,w11,w55,w0,w3,w2],[w6,w67,w1,w0,w2],[w7,w6,w11,w55,w0,w2],[w6,w1,w319,w0,w3,w2],[w13,w8,w9,w6,w1,w3],[w8,w9,w6,w1,w0,w10],[w8,w87,w6,w1,w3,w2],[w8,w6,w38,w1,w3,w2],[w8,w6,w55,w0,w3,w2],[w7,w8,w6,w55,w0,w2],[w7,w8,w6,w76,w0,w2],[w7,w8,w6,w1,w82,w2],[w68,w1,w0,w3,w60,w2],[w24,w6,w1,w0,w3,w49],[w119,w6,w1,w0,w3,w49],[w199,w6,w1,w0,w3,w2],[w6,w68,w1,w0,w10],[w153,w68,w1,w0,w3,w2],[w240,w68,w1,w0,w3,w2],[w68,w1,w0,w10,w3],[w68,w1,w0,w10],[w9,w6,w53,w1,w0,w10],[w6,w53,w1,w0,w10,w2],[w6,w53,w1,w0,w10],[w7,w6,w53,w1,w0,w2],[w9,w6,w19,w1,w0,w10],[w13,w6,w19,w1,w3],[w9,w6,w1,w201,w0,w3],[w9,w6,w62,w1,w0,w3],[w9,w6,w38,w1,w0,w3],[w6,w320,w1,w0,w3,w2],[w13,w6,w1,w37,w3],[w24,w6,w38,w1,w3],[w195,w6,w1,w0,w3,w2],[w102,w6,w38,w1,w0,w2],[w6,w15,w127,w0,w3,w2],[w6,w155,w15,w0,w3,w2],[w103,w1,w0,w3,w2],[w7,w103,w1,w0,w2],[w7,w6,w107,w1,w0,w2],[w7,w161,w6,w1,w0,w2],[w56,w8,w4,w120,w3,w2],[w4,w1,w0,w3,w321,w2],[w4,w11,w0,w3,w258,w2],[w4,w11,w0,w3,w111,w16],[w322,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_9 : LevelN true s18_T 5 s18_d_5_9 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 330 [5415683060006583599,13897507440359878733,253732519413446,13901410554116664428,16355860788943758327,2377297775591996268,13022598383615094555,18094917634857351108,1134827666512886859,13836130902513237243,13241690884962238467,14395958311642324927,14462118125258207159,8956285804580684739,4674731586734145759,7337421191449531334,8051661407772032060,2351165772302123033,4674680630410007935,2368631780251434900,1594776430450231553,12734909516013568028,998592728438390235,18137647440178151184,15546743532369787875,2165025805115866629,16095088863367641949,17892795950931886368,7817399494943505349,5404438767547133804,9797774565115325515,4259846352926912620,4259859060850650126,17560144080652197947,17985114471759784581,15327297386400828069,17972317300623910901,17705233851565375443,3014551691293709]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_10 : List (List Nat) := [[w4,w1,w0,w3,w323,w2],[w259,w44,w4,w1,w3,w2],[w4,w1,w0,w3,w324,w2],[w4,w11,w79,w0,w10,w2],[w7,w4,w11,w79,w0,w2],[w4,w1,w206,w0,w10,w2],[w7,w4,w1,w206,w0,w2],[w7,w4,w260,w1,w0,w2],[w7,w8,w164,w4,w0,w2],[w51,w4,w1,w0,w134,w2],[w7,w261,w4,w1,w0,w2],[w7,w8,w118,w4,w0,w2],[w262,w4,w1,w133,w0,w2],[w61,w4,w1,w0,w182,w2],[w4,w1,w0,w182,w2],[w61,w325,w4,w1,w0,w2],[w207,w4,w1,w0,w10,w2],[w7,w207,w4,w1,w0,w2],[w7,w8,w14,w4,w1,w0],[w14,w87,w4,w1,w0,w3],[w43,w8,w14,w4,w1,w0],[w8,w4,w67,w1,w0,w2],[w43,w4,w1,w0,w48],[w129,w1,w0,w41,w48],[w54,w4,w0,w41,w2],[w87,w4,w1,w0,w41,w2],[w4,w1,w165,w0,w41,w2],[w4,w11,w15,w0,w41,w2],[w14,w129,w1,w0,w3],[w43,w14,w4,w1,w0,w48],[w14,w4,w67,w1,w0,w2],[w43,w14,w4,w11,w0,w16],[w121,w14,w4,w11,w1,w0],[w14,w4,w1,w165,w0,w3],[w14,w4,w11,w15,w0,w3],[w7,w14,w4,w67,w1,w0],[w14,w4,w67,w1,w0],[w7,w14,w4,w11,w55,w0],[w43,w14,w4,w67,w1,w0],[w43,w14,w4,w11,w55,w0],[w43,w14,w4,w11,w0,w20],[w14,w4,w11,w97,w0,w3],[w54,w14,w4,w0,w3],[w14,w166,w1,w0,w3],[w14,w167,w1,w0,w3],[w52,w14,w4,w1,w0,w3],[w14,w4,w1,w37,w0,w3],[w14,w4,w19,w1,w20,w3],[w43,w14,w4,w1,w0,w20],[w14,w4,w97,w1,w0,w3],[w14,w65,w1,w0,w3],[w54,w65,w1,w3,w2],[w241,w54,w4,w1,w3,w2],[w54,w4,w326,w1,w3,w2],[w7,w54,w4,w1,w2],[w263,w136,w4,w1,w0,w2],[w263,w136,w4,w11,w0,w2],[w9,w87,w4,w1,w0,w3],[w327,w87,w4,w1,w0,w2],[w7,w130,w11,w1,w0,w2],[w130,w11,w67,w1,w0,w2],[w7,w208,w11,w1,w0,w2],[w65,w19,w1,w3,w2],[w9,w65,w1,w0,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_10 : LevelN true s18_T 5 s18_d_5_10 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 251 [13488107945014483803,4674573373579770741,2025477378359280056,16335894802633268251,14535438425049325744,15258996568058885059,18019696854483514306,11733015415780544778,4674472606037812269,14663588995102652409,14810313360850072243,9419753611555615416,9418088052950585592,17566359877162945822,17882475773781968976,17882453614253344848,17401632969172508496,3422740125032181858,7759048017555222550,4256301232488652289,17310730987558227755,2159691182283273236,2157400219118037778,14810187439324235810,13387844463812412120,15904967700438930172,13374198719562625978,24875369930]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_11 : List (List Nat) := [[w9,w88,w1,w0,w10],[w328,w4,w1,w0,w3,w49],[w329,w4,w19,w1,w3,w2],[w200,w4,w19,w1,w20,w2],[w7,w44,w208,w1,w0,w2],[w330,w1,w0,w3,w2],[w8,w4,w112,w0,w10,w16],[w8,w89,w4,w0,w10,w16],[w4,w1,w0,w3,w264,w137],[w4,w1,w331,w0,w3],[w4,w1,w332,w0,w3],[w4,w1,w0,w3,w49,w333],[w4,w1,w138,w0,w3,w49],[w101,w4,w334,w1,w0,w3],[w209,w1,w162,w0,w3,w2],[w209,w27,w1,w0,w3,w2],[w168,w1,w133,w0,w3,w2],[w168,w1,w0,w335,w2],[w336,w168,w1,w0,w2],[w9,w4,w19,w1,w139,w3],[w9,w4,w97,w1,w0,w3],[w101,w4,w19,w1,w0,w3],[w4,w210,w1,w34,w3,w2],[w9,w4,w210,w1,w0,w10],[w154,w4,w1,w34,w3,w2],[w108,w4,w1,w0,w34,w10],[w9,w154,w4,w1,w0,w10],[w9,w265,w1,w0,w10],[w9,w266,w1,w0,w10],[w9,w4,w19,w1,w0,w70],[w9,w4,w1,w0,w70],[w4,w19,w1,w0,w70,w2],[w4,w1,w0,w70,w2],[w4,w19,w237,w1,w0,w2],[w50,w1,w169,w0,w3,w2],[w170,w47,w1,w0,w3,w2],[w171,w4,w15,w0,w3,w2],[w109,w50,w15,w0,w3,w2],[w163,w50,w15,w0,w3,w2],[w171,w50,w15,w0,w3,w2],[w170,w50,w15,w0,w3,w2],[w80,w50,w15,w0,w3,w2],[w172,w4,w15,w0,w3,w2],[w47,w15,w157,w0,w3,w2],[w105,w47,w15,w0,w3,w2],[w47,w15,w169,w0,w3,w2],[w172,w47,w15,w0,w3,w2],[w81,w47,w15,w0,w3,w2],[w109,w4,w15,w0,w10,w2],[w7,w109,w4,w15,w0,w2],[w105,w4,w15,w0,w10,w2],[w7,w105,w4,w15,w0,w2],[w4,w36,w337,w0,w2],[w7,w338,w1,w0,w2],[w7,w339,w1,w0,w2],[w7,w242,w107,w1,w0,w2],[w7,w243,w107,w1,w0,w2],[w7,w187,w4,w107,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_11 : LevelN true s18_T 5 s18_d_5_11 := levelStep_fast (nl := 202) (nx := s18_x_4) (decHints s18_P 185 [7830352700494621548,12383510724595070987,9922583416218323883,14178371634931519803,12804211760621008052,2926019304312803571,17783729525339745285,6672364718272769076,488298270197219420,3273109805438645424,1006711940884328671,5186035115682226111,2037300258742807387,13524040348127145244,4229542622393447088,1120599207769574797,14127220471909635013,16630996408990873736,16263820712224347601,15560717166956495809,17855620215862610748,950231]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := (((s18_d_5_0 ++ (s18_d_5_1 ++ s18_d_5_2)) ++ (s18_d_5_3 ++ (s18_d_5_4 ++ s18_d_5_5))) ++ ((s18_d_5_6 ++ (s18_d_5_7 ++ s18_d_5_8)) ++ (s18_d_5_9 ++ (s18_d_5_10 ++ s18_d_5_11))))
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append (LevelN_append (LevelN_append s18_l_5_0 (LevelN_append s18_l_5_1 s18_l_5_2)) (LevelN_append s18_l_5_3 (LevelN_append s18_l_5_4 s18_l_5_5))) (LevelN_append (LevelN_append s18_l_5_6 (LevelN_append s18_l_5_7 s18_l_5_8)) (LevelN_append s18_l_5_9 (LevelN_append s18_l_5_10 s18_l_5_11))))
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 762 = s18_d_5.length := by decide +kernel
def s18_d_6_0 : List (List Nat) := [[w6,w28,w1,w0,w3,w2],[w28,w4,w1,w0,w20,w3,w2],[w28,w4,w1,w0,w3,w2,w340],[w28,w341,w4,w1,w0,w3,w2],[w28,w1,w26,w0,w3,w2],[w28,w1,w0,w3,w73,w2],[w66,w28,w1,w0,w3,w2],[w28,w4,w1,w0,w3,w2,w16],[w9,w28,w4,w1,w0,w3,w2],[w28,w4,w1,w30,w3,w2],[w28,w4,w1,w0,w3,w2,w18],[w13,w28,w4,w1,w0,w3,w2],[w13,w28,w4,w1,w3,w2],[w28,w4,w1,w0,w10,w2],[w7,w28,w4,w1,w0,w2],[w342,w4,w1,w0,w3,w2],[w6,w93,w1,w0,w3,w2],[w93,w4,w1,w0,w20,w3,w2],[w8,w93,w4,w1,w0,w3,w2],[w93,w4,w1,w0,w3,w18],[w93,w4,w1,w0,w10],[w156,w1,w0,w3,w2],[w23,w26,w0,w3,w2,w16],[w23,w1,w33,w0,w3,w2],[w23,w1,w131,w0,w3,w2],[w23,w1,w26,w30,w0,w3,w2],[w13,w23,w1,w26,w0,w3,w2],[w7,w23,w1,w26,w0,w2],[w23,w40,w1,w0,w3,w2],[w6,w23,w1,w0,w3,w2,w18],[w13,w6,w23,w1,w0,w3,w2],[w6,w23,w1,w0,w10,w2],[w7,w6,w23,w1,w0,w2],[w23,w1,w0,w3,w73,w2,w18],[w24,w23,w1,w0,w3,w73,w2],[w23,w61,w1,w0,w3,w2],[w66,w23,w1,w0,w10,w2],[w7,w66,w23,w1,w0,w2],[w189,w4,w1,w0,w20,w3,w2],[w189,w4,w1,w0,w3,w2],[w23,w4,w1,w0,w116,w3,w2],[w211,w23,w4,w1,w0,w3,w2],[w7,w23,w4,w1,w0,w20,w2],[w4,w190,w1,w0,w3,w2],[w23,w4,w1,w58,w0,w3,w2],[w8,w23,w4,w0,w3,w2,w16],[w7,w8,w23,w4,w1,w0,w2],[w191,w4,w1,w0,w3,w2],[w13,w23,w4,w1,w0,w3,w16],[w85,w23,w4,w1,w0,w3,w2],[w9,w4,w192,w1,w0,w3,w2],[w4,w192,w1,w0,w3,w2],[w23,w4,w1,w0,w34,w3,w2],[w9,w23,w4,w1,w0,w3,w18],[w13,w9,w23,w4,w1,w0,w3],[w7,w9,w23,w4,w1,w0,w2],[w23,w4,w1,w0,w212,w3,w2],[w23,w4,w1,w30,w0,w10,w2],[w7,w23,w4,w1,w30,w0,w2],[w188,w4,w1,w0,w3,w2],[w52,w23,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1084 [5919415537174253875,7354935644888077875,13642013566578069307,4256830921815114771,1094721244516411843,2239332810937189192,17559897920241545497,1147122784159207904,7329210040518446991,16135009198804657377,3320192931996055296,1689752916624428859,13977800434606061153,14564361882249115393,677811482335854907,13192088184239630607,3978705642786517186,12912861626532329275,14102569572342415027,3808293948155220473,3108751424307685825,3806420449313749447,4963523345237264687,4283963450674854758,17999136192328429815,4755553962236538893,1983865742343337574,7506224232043797350,9685143965638528814,833369817989903976,5412113929412698857,17489573805615522230,9854431998110165312,3118589039356279823,6582902619656379179,16335597855634322355,5842067366965588912,1384462588932502801,13814425718361903601,15855164566494102130,4263632881101685431,15867268032872921899,2191483228771789636,13117690619412055944,9106815276303744608,11054618128035025379,10851529060817555702,2175092703325408559,18136333778595590529,1248979769080539249,3738255632547051185,13166723671862947601,1249171621914983126,1995430220904104689,15059401315586389681,6087520135217970155,7358485004612022123,7368163674822351643,1153286384827693243,9579643564115957073,1962227008286569233,3827788974995038125,17523047880735940402,13122147888531448212,7809150554979852733,13141508000939681307,7371995101459297023,12806782370220521803,7562664797780548241,4256207683971723158,6129698456160244053,13021227118665242939,2007305492418591443,7399966259349344027,10851822277874841462,7336165106383107689,13633002436062982582,3694134034871858241,13218827626769396565,6882698412699857986,16102890065715998783,10341591812006960000,1419831608663031239,13093427924368964481,10341464000020459696,17014251202162667576,1528889294590613745,13093004408100696917,9303245248735326384,5603015206755385820,3603428847729464560,4834536749138111541,1208162426185005175,12948451132349463425,18137197686111121589,1094997373067847860,2445653560071110361,13116262756456819640,3125605576436686754,3845446525659824368,6560349768506365813,7565307737057998707,359623744589]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w343,w4,w1,w0,w3,w2],[w23,w4,w1,w37,w0,w3,w2],[w13,w80,w4,w1,w0,w3,w2],[w80,w4,w1,w0,w3,w2],[w13,w23,w50,w1,w0,w3,w2],[w13,w23,w4,w15,w0,w3,w2],[w23,w4,w1,w15,w0,w3,w2],[w23,w4,w15,w0,w3,w2],[w13,w23,w4,w36,w0,w3,w2],[w13,w23,w4,w1,w0,w10,w2],[w7,w13,w23,w4,w1,w0,w2],[w5,w1,w26,w0,w20,w3,w2],[w5,w1,w26,w0,w3,w2,w16],[w9,w5,w1,w26,w0,w3,w2],[w5,w1,w33,w0,w3,w2],[w5,w1,w131,w0,w3,w2],[w5,w1,w26,w0,w3,w2,w18],[w13,w5,w1,w26,w0,w3,w2],[w5,w1,w26,w0,w10,w2],[w7,w5,w1,w26,w0,w2],[w4,w1,w33,w0,w20,w3,w2],[w4,w1,w33,w20,w3,w2],[w8,w4,w1,w33,w3,w2],[w267,w8,w4,w1,w3,w2],[w4,w1,w33,w0,w3,w2,w16],[w4,w1,w131,w0,w3,w16],[w13,w4,w1,w26,w0,w3,w16],[w85,w4,w1,w26,w0,w3,w2],[w4,w1,w26,w0,w10,w16],[w4,w1,w26,w0,w34,w3,w2],[w9,w4,w1,w33,w0,w3,w2],[w13,w9,w4,w1,w26,w0,w3],[w9,w4,w1,w26,w0,w10],[w4,w1,w33,w0,w193,w2],[w247,w4,w1,w33,w0,w2],[w4,w1,w33,w0,w3,w2,w184],[w344,w4,w1,w33,w0,w3,w2],[w4,w1,w33,w0,w3,w2,w18],[w4,w1,w33,w3,w2,w18],[w24,w4,w1,w33,w3,w2],[w13,w4,w1,w33,w0,w3,w2],[w4,w1,w33,w0,w10,w2],[w7,w4,w1,w33,w0,w2],[w345,w4,w1,w0,w3,w2],[w4,w1,w26,w30,w0,w10,w2],[w7,w4,w1,w26,w30,w0,w2],[w4,w1,w346,w0,w3,w2],[w4,w37,w26,w0,w3,w2],[w4,w1,w347,w0,w3,w2],[w13,w47,w1,w26,w0,w3,w2],[w13,w4,w15,w26,w0,w3,w2],[w4,w15,w26,w0,w3,w2],[w13,w4,w36,w26,w0,w3,w2],[w13,w4,w1,w132,w0,w3,w2],[w4,w1,w132,w0,w3,w2],[w13,w4,w1,w26,w0,w10,w2],[w7,w13,w4,w1,w26,w0,w2],[w4,w1,w117,w0,w3,w2,w18],[w13,w4,w1,w117,w0,w3,w2],[w4,w1,w117,w0,w10,w2],[w7,w4,w1,w117,w0,w2],[w348,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1119 [6569400742693909843,15874690845872163595,3430621359266065166,284619003486406385,6039927515076216149,3687140822926178163,12530686425090202667,17515066240542674718,13984506059590410692,4407627857911399678,18358844386897801583,11212740480232880397,18358215225644155578,14479758543683300244,16281127033810061044,9398838384535757488,13161435018745606650,12759462188298309476,5982671255572271910,6139471778892582739,5842135216225511667,6155131179070352174,10016123658908047030,7723973800377956879,16623651617160648371,14463509586845610528,8051194039240925434,7040845202654056980,1991074954480553758,5662825847644008934,1438444546860616038,1635452098339715659,7718633934475576683,1707281254012245937,12383697739142861179,13494292275218855249,12788838086459724155,2689847587665458870,8882623560329240578,13528689273828243611,12784330981496846263,1263259880554566999,2860725980761463595,13659286328515783509,162054316087804139,18138295292475116464,7734129077198476264,8897723335848241923,13164094484111915163,9893127137484585658,12370128975451163320,13164559006920013960,7731355767092636564,7752587678285765403,13164936072215272299,12745667091113956601,7401133184440709300,9692276047859529243,13599941451012552374,12916137620437427954,6102858785819948732,10037146275252707179,17454662613963877548,1962351907543169952,13068245151547906891,7421175152754015067,6141567588752960299,6148174042952071995,2178593486537636651,17777321516673481515,13315626412044693894,9363460495981944673,17455912416107306523,10156096131706854178,1957789491122608923,14937045006320122651,12803985188211178681,1973061607152677617,9909243755405328203,12877887767005805238,12877897429635382203,12949387513494025650,3106078235821323198,3941612208109236251,13164993110917690677,8598973336543109718,13240221936010378165,13217848831748832958,13167324363465652151,5959233720009700662,13076014260460827317,15470616952210152379,8877323783692896755,12912450456637396915,13383144630908058407,13164492143588289449,6249148466198159655,6010952994699027131,12917245898029493075,12745387837008335078,18139288416011269558,1953340523585904473,1991658356606154143,3573214961077755675,16608259175324784543,1982068154244904898,7375601499598412763,7111948828902435675,10825692982201596262,9495445522148865563,13218828425800824907,13381796580436432178,12759673241836105952,506138899]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_2 : List (List Nat) := [[w32,w39,w1,w0,w3,w2],[w32,w22,w1,w30,w0,w3,w2],[w13,w32,w22,w1,w0,w3,w2],[w7,w32,w22,w1,w0,w2],[w32,w6,w1,w0,w3,w2,w18],[w13,w32,w6,w1,w0,w3,w2],[w32,w6,w1,w0,w10,w2],[w7,w32,w6,w1,w0,w2],[w13,w32,w4,w1,w0,w3,w16],[w85,w32,w4,w1,w0,w3,w2],[w32,w4,w1,w0,w10,w16],[w32,w4,w1,w0,w34,w3,w2],[w13,w32,w9,w4,w1,w0,w3],[w32,w9,w4,w1,w0,w10],[w32,w4,w1,w30,w0,w10,w2],[w7,w32,w4,w1,w30,w0,w2],[w13,w248,w4,w1,w0,w3,w2],[w13,w32,w50,w1,w0,w3,w2],[w13,w32,w4,w15,w0,w3,w2],[w32,w4,w15,w0,w3,w2],[w13,w32,w4,w36,w0,w3,w2],[w13,w32,w4,w1,w0,w10,w2],[w7,w13,w32,w4,w1,w0,w2],[w5,w39,w1,w0,w3,w2],[w59,w39,w1,w0,w3,w2],[w51,w39,w1,w0,w3,w2],[w4,w39,w1,w0,w20,w3,w2],[w4,w39,w1,w0,w3,w2,w349],[w350,w4,w39,w1,w0,w3,w2],[w4,w39,w1,w0,w3,w2,w16],[w9,w4,w39,w1,w0,w3,w2],[w4,w39,w1,w0,w3,w2,w18],[w13,w4,w39,w1,w0,w3,w2],[w4,w39,w1,w0,w10,w2],[w7,w4,w39,w1,w0,w2],[w5,w94,w1,w0,w3,w2],[w126,w4,w1,w0,w3,w2],[w4,w94,w1,w0,w20,w3,w2],[w8,w4,w94,w1,w0,w3,w2],[w4,w94,w1,w0,w3,w18],[w4,w94,w1,w0,w10],[w22,w1,w17,w0,w3,w2],[w22,w1,w0,w21,w2],[w22,w25,w1,w0,w3,w2],[w22,w5,w1,w0,w20,w3,w2],[w22,w5,w1,w0,w3,w2,w16],[w9,w22,w5,w1,w0,w3,w2],[w22,w5,w1,w0,w3,w2,w18],[w13,w22,w5,w1,w0,w3,w2],[w22,w5,w1,w0,w10,w2],[w7,w22,w5,w1,w0,w2],[w59,w22,w1,w0,w3,w2,w18],[w24,w59,w22,w1,w0,w3,w2],[w22,w1,w79,w0,w3,w2],[w22,w86,w1,w0,w3,w2],[w22,w51,w1,w0,w20,w3,w2],[w8,w22,w51,w1,w0,w3,w2],[w22,w51,w1,w0,w10,w2],[w7,w22,w51,w1,w0,w2],[w4,w190,w1,w0,w20,w3,w2],[w22,w65,w1,w0,w20,w3,w2],[w9,w22,w4,w0,w20,w3,w2],[w22,w4,w1,w0,w116,w3,w2],[w211,w22,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_2 : LevelN true s18_T 6 s18_d_6_2 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 946 [4272559333672345915,1427914445879071537,7055173540317339441,13347703588188539798,10852570245415351917,13131260775879225875,18113528724533418849,7478163829167646747,14531175476733829865,1387414797401493651,772573530955658546,10067985495299622848,13297066512137830616,1530890936878082954,772555937427172161,12360577841062905792,6945313714534636680,2459433761674278699,8875080982839139361,13237538114950318959,11212739999189127767,18358841794263777978,8893226843246418854,14299695019231455174,12988193569421702819,12949180228080194899,4281118213449959155,1966757966209190656,1966759250072652574,4272538432852153651,5425634628951854878,14554911691538510677,13059237171471661842,5061891728674073459,13188012024722599051,13316286154592973746,15921265804039140529,6033612406527365179,4592329479979452203,7040871101508534854,13650197282123419163,12804214990386399329,5408290020374573749,17733797966827424526,17915120628657142099,7258851845145828179,4072018716331718922,12898364174241940236,7608522554989489075,18228514898815422805,3110658532065905435,13068138984222989147,4316405246047991667,8265526014822263611,13487009507279289266,13498901873921900587,12877003763985069941,17789704175931797938,2173980261316697084,12819526073822419739,1707202100652291553,3723310840084518267,7398557331941011891,13165343000344551865,13167037355945539258,7556687712185596266,13835247495931674847,10208535197414769466,5447342950353566587,15627137458259418931,13898015043564419864,8879912542039760703,844645771843125071,12463415997708263119,2134630710282941846,17418264635348932784,12804208736913712690,15050860747571330296,7968669344518202981,4560920151000311371,10498376352804832437,3583008025835844493,12768757112842391979,13527500023426415383,16999746309674756923,4519282780714803003,13489319835468126611,8006105332461319101,13503686259359463021,16818934395421439590,8979979085953786289,2394544674119982007,13043973521015126851,3825517409969842946,61]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_3 : List (List Nat) := [[w7,w22,w4,w1,w0,w20,w2],[w22,w4,w1,w58,w0,w3,w2],[w8,w22,w4,w0,w3,w2,w16],[w7,w8,w22,w4,w1,w0,w2],[w13,w22,w4,w1,w0,w3,w16],[w85,w22,w4,w1,w0,w3,w2],[w9,w191,w4,w1,w0,w3,w2],[w22,w4,w1,w0,w34,w3,w2],[w9,w22,w4,w1,w0,w3,w18],[w13,w9,w22,w4,w1,w0,w3],[w7,w9,w22,w4,w1,w0,w2],[w22,w4,w1,w0,w212,w3,w2],[w22,w4,w1,w30,w0,w10,w2],[w7,w22,w4,w1,w30,w0,w2],[w4,w124,w1,w0,w3,w2],[w52,w22,w4,w1,w0,w3,w2],[w351,w4,w1,w0,w3,w2],[w22,w4,w1,w37,w0,w3,w2],[w22,w4,w37,w0,w3,w2],[w13,w81,w4,w1,w0,w3,w2],[w81,w4,w1,w0,w3,w2],[w13,w22,w47,w1,w0,w3,w2],[w13,w22,w4,w15,w0,w3,w2],[w22,w4,w1,w15,w0,w3,w2],[w22,w4,w15,w0,w3,w2],[w13,w22,w4,w36,w0,w3,w2],[w13,w22,w4,w1,w0,w10,w2],[w7,w13,w22,w4,w1,w0,w2],[w6,w1,w17,w0,w3,w2],[w4,w11,w17,w0,w3,w2],[w8,w4,w17,w0,w3,w2],[w4,w35,w17,w0,w3,w2],[w9,w4,w17,w0,w3,w2],[w4,w1,w17,w30,w0,w3,w2],[w13,w4,w1,w17,w0,w3,w2],[w4,w1,w17,w0,w10,w2],[w7,w4,w1,w17,w0,w2],[w8,w12,w4,w0,w3,w2],[w9,w12,w4,w0,w3,w2],[w12,w4,w1,w30,w0,w3,w2],[w12,w4,w1,w0,w3,w2,w18],[w24,w12,w4,w1,w0,w3,w2],[w13,w12,w4,w1,w0,w3,w2],[w7,w12,w4,w1,w0,w2],[w6,w1,w0,w21,w2],[w4,w11,w1,w0,w21,w2],[w4,w1,w0,w20,w21,w2],[w44,w4,w1,w0,w21,w2],[w8,w4,w1,w0,w21,w2],[w4,w1,w0,w21,w2,w16],[w56,w4,w1,w0,w21,w2],[w4,w1,w0,w21,w2,w18],[w24,w4,w1,w0,w21,w2],[w4,w1,w0,w29,w2],[w4,w1,w63,w0,w3,w2],[w6,w25,w1,w0,w3,w2],[w25,w4,w11,w1,w0,w3,w2],[w8,w25,w4,w1,w0,w3,w2],[w25,w4,w1,w0,w3,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_3 : LevelN true s18_T 6 s18_d_6_3 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1134 [5790423853639112847,6882542377917132843,3842260931240532895,17476064524184121917,10215640942136075740,13056982173427999988,12689766485840304897,13525775586401424049,15050954892284657083,13093409233527618486,4452859044651446448,12877289640288277813,12821384713313759413,13238246819004398523,12749329576626713059,6893985991282834362,6540118853280536048,4522214453503264245,6137099020215736181,12411091513869511723,1007628600738680236,486282479482041037,18010972234049555755,6320726764224785156,4549265690847590323,8877351341267852198,10199997483029493683,12773028727593234559,13455926593389077462,17417903244432073137,9286668248483024141,16367965961336001207,2388404804519661841,1726690309111716197,1635142236428825183,17415188963360706923,1006801765104123405,1250650647388730270,1331723241478937467,1255121880193282052,12960193658901213547,4255474158885091255,8896782169825573649,12875751390081580471,1513538757347715770,1004970262861715379,10661950229021353646,13455275459270991718,6586051678881655549,7390610447930193707,11146890782372968086,12383680295712744287,12987021741277284939,298437895205957939,2879119031380546484,8391019998791938244,1084793217515786508,12975762506645172712,6553087443824981795,5133837448663469556,2828052110907596593,1005067033698497300,1983385495647357711,8612211392128837915,5402134358470854187,12631219590087273208,13020388528543380279,14967319065224524977,13419431783354578116,12928485126241449635,7726785439673817905,7714115767594564266,13166538352468138854,5506681541272123830,12366250218473828203,11869829668169558699,13162512883049801402,11793604319857303728,13162451209742404379,16891713143612006576,1962216783834949299,13144718316159048523,16950312301529620656,17639115862071447099,11212640067852685069,13025741294639200947,13381532502850124218,11231711331834543011,12734403717288867371,12013837659892561593,7738990717751223226,5506666060688812955,8020113977710963611,17634437191203757743,11216983047162612394,3142368008206922218,12946072916954494630,11212673601292153265,12950846621261806006,12293503426971808702,16639690060121975707,5497979311793539826,17356638953103225055,17356638953102435005,13530985575769760446,12934263739719711543,8151000182870110898,795900232240671511,369336036783256411,1927540859828304578,18110570738655146879,5183699678813458870,13669867447100772272,11151930280749686594,12772241482316786438,9199592328189917890,13270850447243214852,229736425214426114,48245504]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_4 : List (List Nat) := [[w24,w25,w4,w1,w0,w3],[w352,w1,w0,w3,w2],[w5,w213,w1,w0,w3,w2],[w173,w5,w1,w0,w3,w2],[w5,w1,w45,w0,w3,w2],[w27,w5,w1,w0,w3,w2],[w5,w40,w1,w0,w3,w2],[w6,w5,w1,w20,w3,w2],[w8,w6,w5,w1,w3,w2],[w9,w6,w5,w1,w0,w3,w2],[w6,w5,w1,w30,w3,w2],[w6,w5,w1,w3,w2,w18],[w24,w6,w5,w1,w3,w2],[w13,w6,w5,w1,w3,w2],[w6,w5,w1,w0,w10,w2],[w7,w6,w5,w1,w0,w2],[w6,w5,w1,w3,w2,w16],[w9,w6,w5,w1,w3,w2],[w6,w5,w1,w10,w2],[w7,w6,w5,w1,w2],[w5,w1,w0,w3,w73,w2,w16],[w5,w268,w1,w0,w3,w2],[w269,w5,w1,w0,w3,w2],[w214,w5,w1,w0,w2],[w5,w1,w104,w0,w3,w2],[w118,w5,w1,w0,w3,w2],[w5,w61,w1,w0,w3,w2],[w66,w5,w1,w0,w10,w2],[w7,w66,w5,w1,w0,w2],[w5,w4,w1,w0,w3,w48],[w14,w5,w4,w1,w0,w3,w2],[w14,w5,w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_4 : LevelN true s18_T 6 s18_d_6_4 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1073 [8265478309677302448,17310430603038632816,16362631539307068229,1592323606116211043,3941504448246718480,1311432986772969137,12767881974095287833,1157452687104693555,15062869644655546683,13672177644578353435,10462444894918140245,2393205074843205985,1806841897928700194,13165518220948082710,1225506226076089076,3760378849735424785,44081985540338178,13484343639080376768,1954008841765623347,1230064417771324912,185318355713572258,5851604401597227522,4539693749065888085,11795976432183546411,18176264522307944671,4590996738098591187,18424652654681203259,2492177517369077857,12790006337992208437,12682201676610078003,2449996034176913427,742297548678979515,758841287795287248,230533643382171174,437117381078503477,10062153937808918937,265716448305545275,11957668005420205151,153164345420949887,12555754331709384176,12804268705019457968,7583895054774808577,6945032652402878076,136961699994052544,16810699049474288138,338947872839218786,4325999072841273419,1519139145804234496,77049583988948156,10850866950657019137,1283840293375119760,1254698967480976213,13911638905956602113,7040838113264862453,71604465121500699,10837401251572019324,7358483899281545499,12805055030155103126,272865153893314996,15663749447403705584,6131282791206639104,7030402835485322091,383663669001585457,870092037315170849,11032517269598029137,13371672296697213289,1831106139628070497,1374086150579294224,16939546504170901808,3898168608253743435,5985350421506290448,7723958553500394005,10020874118946534737,4268098878602837900,11041530311000715520,339090567696114617,10095700501685738270,7357588511609960987,10837502417481114079,13351878331001824921,6938820784685828084,4689391215741451414,13326396986932770833,1229550938709591734,13525154174913130859,12977959482808423218,17298351118916529033,3139604841788043805,482191609043755487,2160357688913042929,4690464785692889282,16251356965847662868,1559453831427]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_5 : List (List Nat) := [[w5,w4,w11,w20,w3,w2],[w5,w4,w11,w1,w3,w2,w18],[w5,w4,w11,w1,w0,w10,w2],[w7,w5,w4,w11,w1,w0,w2],[w4,w135,w1,w0,w3,w2],[w5,w4,w1,w58,w0,w3,w2],[w8,w5,w4,w1,w0,w10,w2],[w7,w8,w5,w4,w1,w0,w2],[w4,w1,w160,w0,w3,w2],[w5,w4,w35,w1,w0,w10,w2],[w7,w5,w4,w35,w1,w0,w2],[w46,w4,w1,w0,w3,w2],[w5,w4,w1,w0,w10,w16],[w270,w4,w1,w0,w3,w2],[w9,w4,w42,w1,w0,w3,w2],[w4,w42,w1,w0,w3,w2],[w9,w5,w92,w1,w0,w3,w2],[w9,w5,w4,w1,w34,w3,w2],[w5,w4,w1,w34,w3,w2],[w9,w5,w4,w19,w1,w3,w2],[w5,w4,w19,w1,w3,w2],[w9,w5,w4,w1,w0,w3,w18],[w13,w9,w5,w4,w1,w0,w3],[w9,w5,w4,w1,w0,w10,w2],[w9,w5,w4,w1,w0,w10],[w7,w9,w5,w4,w1,w0,w2],[w38,w4,w1,w0,w3,w2],[w52,w5,w4,w1,w0,w3,w2],[w5,w4,w1,w37,w0,w3,w2],[w4,w62,w1,w0,w3,w2],[w5,w4,w1,w15,w0,w3,w2],[w5,w4,w15,w0,w3,w2],[w5,w4,w36,w0,w3,w2],[w4,w1,w0,w31,w2],[w71,w4,w1,w0,w2],[w12,w1,w17,w0,w3,w2],[w5,w11,w17,w0,w3,w2],[w5,w1,w17,w0,w20,w3,w2],[w8,w5,w1,w17,w0,w3,w2],[w8,w5,w17,w0,w3,w2],[w5,w35,w17,w0,w3,w2],[w5,w1,w17,w0,w3,w2,w16],[w9,w5,w1,w17,w0,w3,w2],[w9,w5,w17,w0,w3,w2],[w215,w5,w1,w17,w0,w3,w2],[w5,w1,w353,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_5 : LevelN true s18_T 6 s18_d_6_5 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1069 [48021146370642210,2382421907172368865,17418703981762322913,17417138716742377384,13122197190929321485,12115209693259757505,13155069348046577136,5432667753815153508,3829522242339729468,72516785670066770,12731875928124502865,12914913816514426629,3116301083842652987,17932033757202723254,12331733124587721501,12658321904971658422,7716132045618009076,6580960895738255025,15842303612976565003,13151410173077122486,7905554348325477217,5778184616426245560,6301998996666910032,5989207742700859871,14397933480071334667,1305476277113523707,844613683372895420,9803506683210682584,2463857633986416,16153300313700495547,5860080320200574403,16192329301252911939,16213261536233633456,255310998033989890,6004156159414454087,10045262204729614219,6580362925633637388,17884321074999134987,16979447950355436317,3110776908811049851,13237133567818063755,15544088541777564345,16789085205099638062,138013251352874989,4317803307124591134,950786267870114050,4286154965094050640,3115148624117275451,12949321534257052459,269850659329586110,12674006693011766960,4746560478518293438,18077695173149358064,3593712245258522381,16365511918434542264,17489573813122103515,8295052928746556164,416788788410014763,9226078149178236400,14251788126441679708,9639325265144077446,6629400409401652680,6668525225797417311,3139886309152901918,7708683371132177254,3685442383053648567,13093576238969632692,3842515010068946416,16149523308722629709,8927527586201083378,12300158374936532275,12768044627718252671,17669097701971557562,2676073120615054323,16149523308979469212,12733280846022933313,13880709430262322608,4555306768946149310,6042140494739057079,2159396576276668243,16149531934096288852,2828788247350345409,729022296763853858,12293602917600007202,1878583932309594248,17502688006301028378,2159729630333263117,16578627615764635490,17637839825769012721,14577059505547191325,10817248330696930980,11054482645930564462,2440893370737590166,6830591871342809343,1747923403970384611,10157858761421177311,12891187663657976287,13637427180063614643,16085701311315649062,2788773465683787585,13277138622340088821,12912421786589798630,4746577494154655414,2157226880744416184,3344800216066940709,2158440139637680955,3488895964762324053,9592097003519544368,4746525660094185523,3513299403899201209,4268271975009550387,906382344971531455,6624912728360273983,11238109169916954303,12928544893523711039,12903677040103174454,12738069365982896358,2232]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_6 : List (List Nat) := [[w5,w1,w17,w0,w3,w2,w354],[w158,w5,w1,w17,w0,w3,w2],[w158,w5,w1,w0,w3,w2],[w5,w1,w17,w30,w0,w3,w2],[w5,w1,w17,w0,w3,w2,w18],[w24,w5,w1,w17,w0,w3,w2],[w13,w5,w1,w17,w0,w3,w2],[w5,w1,w17,w0,w10,w2],[w7,w5,w1,w17,w0,w2],[w12,w5,w1,w0,w20,w3,w2],[w12,w5,w39,w1,w0,w3,w2],[w355,w5,w1,w0,w3,w2],[w12,w5,w1,w0,w3,w2,w151],[w12,w5,w98,w1,w0,w3,w2],[w5,w98,w1,w0,w3,w2],[w12,w1,w0,w3,w21,w2],[w12,w1,w0,w21,w2],[w12,w25,w1,w0,w3,w2],[w12,w5,w11,w0,w3,w2],[w8,w12,w5,w1,w0,w3,w2],[w8,w12,w5,w0,w3,w2],[w12,w5,w35,w0,w3,w2],[w12,w5,w1,w0,w3,w2,w16],[w9,w12,w5,w1,w0,w3,w2],[w9,w12,w5,w0,w3,w2],[w12,w5,w1,w30,w0,w3,w2],[w12,w5,w1,w0,w3,w2,w18],[w24,w12,w5,w1,w0,w3,w2],[w13,w12,w5,w1,w0,w3,w2],[w12,w5,w1,w0,w10,w2],[w7,w12,w5,w1,w0,w2],[w8,w6,w1,w0,w3,w2],[w9,w6,w1,w0,w3,w2],[w7,w6,w1,w0,w2],[w5,w11,w1,w0,w3,w21,w2],[w8,w5,w1,w0,w3,w21,w2],[w5,w1,w0,w3,w21,w2,w16],[w56,w5,w1,w0,w3,w21,w2],[w24,w5,w1,w0,w3,w21,w2],[w5,w11,w1,w0,w21,w2],[w5,w1,w0,w20,w21,w2],[w44,w5,w1,w0,w21,w2],[w8,w5,w1,w0,w21,w2],[w5,w35,w1,w0,w21,w2],[w5,w1,w0,w21,w2,w16],[w56,w5,w1,w0,w21,w2],[w9,w5,w1,w0,w21,w2],[w5,w1,w30,w0,w21,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_6 : LevelN true s18_T 6 s18_d_6_6 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1117 [16111077939839652319,9175554209843234897,10041840455759869631,14318832835217633826,10055143842925836272,18068248219748839807,1114110903269188637,10817076121177320234,2572600570571911275,2950539135812264415,14306922707728856754,2161518772704853864,17406259856323764005,12818963808495648635,7594868775215214600,7160612639769051615,6133325800508038646,10016158728364227007,4896452753065317665,12759739970196934994,1228381095349866774,16072240461209758571,878707646970855265,2818689863552898700,2158475324213653983,16195244164910727511,4290560628209418289,13146534107592355439,1960063693951463656,10116889501513442891,14739268283355721151,3717324114286963094,7052474108855236275,7052473629889965310,17974393239123130047,13194977850252056093,2160727125624527206,10878196403606088663,9358225067567341417,17971975081520799218,14069103399119312925,3971594331111802618,2161586500036624863,11133425604238446984,9358400989473112543,18216640341163769036,16075913263952427037,3617013585527304849,14317243593360744993,1982110564047330808,17695169916043452731,4312075557546977565,12042046216580493841,17559837395421838097,149203419756726557,16409834873536360720,12186170571654438384,1374461008096081585,13900004497193462545,1277084923559230236,14696327632357809932,8205549672305429516,17350471465753452020,2159688358096267037,10511185187462495449,17370561742923963902,14703145579468067869,17878724009656283615,11664142895873630687,1177024858325392883,12756760338311877435,2157823898231516083,10511254324330487658,17696483647002648054,7573543703349860893,2571997249842049595,11664263789861904863,14024736146722435101,10024558876941837928,14300932095826985100,7381014820176029288,1048381167277085151,7968669059194790367,13144235028238402015,2159065905824529060,2158229035883796148,11664245098321928057,2163585317488374613,729629388414460177,1254698907071435029,6985201769592721665,10716679877555854080,10714543664580049227,4470561824559537049,6419487001759398410,7608326596306017782,801063681960928662,7595707858014309645,6442004966509450905,3941611968657066918,13362706891127089995,11067233500626068406,12804260734903740011,2160156804208178870,4272541616923130427,7052563809247277535,7758148676790103005,11054835408570097146,16099139159545653430,11874419463340927153,14180329664090631051,3725808190956974532,13025455317255109283,8205460793129679027,14180264740569461691,12928491690932248052,10046399834100724454,894925044930186859,16121914196998458219,4308751648945851761,14677758181245699004,14461279090595247300,2158562164953298116,10721216269476695499,12253849518859316075,13577058113962817083,7731672498811178603,2157444893915253518,10032819900940815579,10875053699951697402,18334680809432902505,868221716043462429,17359322192800353131,4265051642896550907,14317985254532691123,10064039494998537908,146324027]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_7 : List (List Nat) := [[w5,w1,w0,w21,w2,w18],[w24,w5,w1,w0,w21,w2],[w13,w5,w1,w0,w21,w2],[w5,w1,w0,w29,w2],[w72,w5,w1,w0,w2],[w5,w197,w1,w0,w2],[w74,w5,w11,w1,w0,w2],[w8,w74,w5,w1,w0,w2],[w74,w5,w35,w1,w0,w2],[w74,w5,w1,w0,w2,w16],[w56,w74,w5,w1,w0,w2],[w9,w74,w5,w1,w0,w2],[w74,w5,w1,w30,w0,w2],[w24,w74,w5,w1,w0,w2],[w9,w5,w1,w0,w3,w159],[w5,w356,w1,w0,w3,w2],[w252,w5,w1,w0,w3,w2],[w357,w5,w1,w0,w2],[w25,w5,w1,w63,w0,w3,w2],[w5,w1,w63,w0,w3,w2],[w25,w100,w5,w1,w0,w3,w2],[w100,w5,w1,w0,w3,w2],[w25,w5,w61,w1,w0,w3,w2],[w99,w25,w5,w1,w0,w2],[w72,w25,w5,w1,w0,w2],[w25,w5,w11,w1,w0,w3,w2],[w8,w25,w5,w1,w0,w3,w2],[w25,w5,w1,w0,w3,w16],[w9,w25,w5,w1,w0,w3],[w25,w5,w1,w30,w0,w3],[w24,w25,w5,w1,w0,w3],[w25,w5,w1,w0,w10,w2],[w7,w25,w5,w1,w0,w2],[w8,w5,w11,w1,w3,w2],[w8,w5,w1,w0,w3,w2],[w5,w11,w1,w0,w41,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_7 : LevelN true s18_T 6 s18_d_6_7 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1070 [18036259707555012429,12938644524701264925,16900779916601981606,11969473022889607617,12919485077336528534,13131154470272245238,9358264153744841107,13309474883108058034,16112934731913012147,12160246193048954561,13432433023117031098,13027412460055689667,14610204454738963112,10013301330462794177,12817046955349637606,13027983394696011369,5484809064056028152,16617885060307061580,10829918332681546129,12330277169374814102,2039036116955057291,10843992349828802966,18062743895739459945,14594912039266405405,18056802922274405026,12253849400747736093,13673455325547308730,17776247504043628214,1962222095081040656,13410940326544587427,4674631838218706851,7749306211357075123,2191905788414105238,12738066210208790047,17429717545295196870,14513239877462267149,13563649918137908370,1220774549502741443,1093297240340638827,11055042645305566129,11594151564653520569,14317724636589503418,1038942790837777090,13559266182576051756,945179442021014843,14992354641420446571,7713553876571441329,4296947863783238444,11795405965996234390,11795972720597613371,12927206256005495598,13165061650688717235,4297475052950724259,2157752208997988878,63261961602592813,1081374084233694732,13164322337365635072,3537042114427817990,3513022114401681715,11052137852168184288,16144291962126676742,11054400196298533217,17405158695782409401,245479125611928861,3999723198461548171,4034029534846136508,2159706779364932796,12474394489271520157,17514558984774613350,10127218757876043037,9808262772998197727,10453895015149142923,1255153069280616729,2168694128690771633,2157314385253469323,4252358660671528734,13372003398081472918,11653284719056882536,13157299255475314170,17922273599329569647,7380869797114175005,2159677033839040694,10836472001772407789,2159872631415407071,16275825305481612158,2160058869087148217,626116587702371179,14337407028968772528,18085644637394895795,1153000654443096861,17388643542659624961,15572879890367413789,864694634151657660,219703525262803680,53513178188395440,12686512104444311729,9358453765992138936,3617006230524899535,656949095364276768,16611093916615427,13033643949636650192,4291400436824350755,64093139890180575,10127413715683115952,16077403619961383451,461124310260540049,2189568967489138790,17922363242670317465,766932320724442397,12724364433864653158,1634809010628661256,10092599828245033323,475519065706016975,153714178546940702,13164322337466290336,2158017066588377366,2160074026256110062,6884942925834031375,11]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_8 : List (List Nat) := [[w5,w1,w0,w41,w2],[w106,w5,w11,w1,w0,w2],[w5,w271,w1,w0,w3,w2],[w5,w11,w1,w0,w3,w48],[w5,w1,w0,w3,w48],[w14,w5,w11,w1,w0,w3,w2],[w14,w5,w11,w1,w0,w3],[w14,w5,w1,w0,w3,w2],[w14,w5,w1,w0,w3],[w5,w11,w1,w20,w3,w2],[w5,w11,w20,w3,w2],[w9,w5,w11,w1,w0,w3,w2],[w5,w11,w1,w3,w2,w18],[w24,w5,w11,w1,w3,w2],[w5,w11,w1,w0,w10,w2],[w7,w5,w11,w1,w0,w3,w2],[w7,w5,w11,w1,w0,w2],[w196,w5,w1,w0,w3,w2],[w196,w1,w0,w3,w2],[w5,w135,w1,w0,w3,w2],[w135,w1,w0,w3,w2],[w5,w11,w1,w0,w3,w2],[w44,w8,w5,w1,w3,w2],[w8,w5,w1,w0,w3,w140,w2],[w122,w5,w1,w0,w3,w2],[w8,w5,w1,w58,w0,w3,w2],[w5,w1,w58,w0,w3,w2],[w8,w5,w1,w0,w3,w60,w2],[w75,w8,w5,w1,w0,w3,w2],[w8,w5,w35,w1,w0,w3,w2],[w8,w9,w5,w1,w0,w3,w2],[w8,w5,w1,w0,w10,w2],[w7,w8,w5,w1,w0,w3,w2],[w7,w8,w5,w1,w0,w2],[w5,w1,w0,w3,w60,w2,w16],[w5,w1,w216,w0,w3,w2],[w24,w5,w1,w0,w3,w60,w2],[w5,w1,w0,w3,w217,w2],[w5,w1,w141,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_8 : LevelN true s18_T 6 s18_d_6_8 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1018 [10464986849123113361,16114919508280529297,17428818747542713329,1921470365511065237,16243101130260864937,17424735860383551907,3727323326023048989,76960776234382645,72707411417340177,13164322337420914974,17158143663433388038,82454683127327761,2168121142454321424,3200681775833669483,1783708032263111135,13112858286250590508,13542850814309113227,2157505768681502915,7740313309241162687,1418934510653871793,17428681046062135473,18383116512347942937,626598491688280971,17372241437431215919,12815187441587569693,2445382581268486,2318773862956860127,207001962555673344,5777539476290451636,6930463339104301115,9236311883034845067,2157624255267123595,7722298940110999897,1779268268209594141,7740299535887383325,3319943616547697169,7714842221255203346,12295866981841707371,17428826284755984864,16352321688903461392,2128860257490739717,13520079632176449712,11867512135665730015,17428826993950720735,1165852582190516899,16334606365344203487,12686956955862838769,1360069692579934963,12836297144262598144,4251463174154221747,14934463148141273824,7677699073542957000,14042336519028341388,16188905873731673864,16075928794802333889,12288923264082907922,3310930137971954399,16081399204275216209,12290655369053468434,10511125681523790838,17428717256152056775,16144553685123522316,1806544003292017185,2160247475532730390,1198556876955052667,16230451756228817438,1636690274231672357,16149530795712100897,475520298341708625,7740298664524587550,4477105926773547809,3471894752847307169,1302149881868498229,5692849000829491601,1359841484609756706,12682735858176109818,6010511787054230294,4281118341193203765,5621530528327984048,9880318491456708667,15614177788841504243,2456907111315145233,2965173051021760864,72088461414900666,15072967664618635778,7685015402477990646,14121478494183354848,17428981860416957946,16085611886248907053,3213997377084849938,3313156047525245641,7256776101813477154,2158158665431961514,17726344745859235753,4136943889653973549,10644928844861773109,11032693441260263721,10055580321637972649,1809764887414149691,2572183335484311062,3833664493471754422,11034348094448275733,10623899403186]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_9 : List (List Nat) := [[w5,w1,w0,w3,w174],[w5,w1,w0,w3,w49,w2],[w5,w1,w0,w3,w49],[w75,w5,w1,w0,w3,w2,w16],[w24,w75,w5,w1,w0,w3,w2],[w5,w1,w160,w0,w3,w2],[w95,w5,w35,w1,w0,w3,w2],[w95,w5,w1,w0,w3,w2],[w9,w5,w35,w1,w0,w3],[w9,w5,w1,w0,w3,w2],[w5,w35,w1,w0,w3,w16],[w5,w35,w1,w0,w10,w2],[w7,w5,w35,w1,w0,w2],[w46,w5,w1,w0,w3,w2],[w46,w1,w0,w3,w2],[w5,w1,w0,w10,w16],[w142,w5,w1,w0,w2],[w5,w270,w1,w0,w3,w2],[w5,w35,w1,w0,w3,w2],[w5,w1,w0,w175,w2],[w56,w9,w5,w1,w0,w3],[w9,w5,w42,w1,w0,w3,w2],[w5,w42,w1,w0,w3,w2],[w9,w5,w1,w34,w3,w2],[w5,w1,w34,w3,w2],[w9,w5,w19,w1,w0,w3,w2],[w9,w5,w19,w1,w3,w2],[w5,w19,w1,w0,w3,w2],[w5,w19,w1,w3,w2],[w9,w5,w1,w0,w3,w18],[w13,w9,w5,w1,w0,w3],[w9,w5,w1,w0,w10,w2],[w9,w5,w1,w0,w10],[w7,w9,w5,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_9 : LevelN true s18_T 6 s18_d_6_9 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 950 [1805961145456925073,2202420609555632153,72371223615740177,12865416036669861361,3310647869570939059,17922524870104980594,9120318767934662912,1121846128046707137,14461596662027706128,11686270536270360049,15358082878583929116,2512755054971379553,16245097315293368588,6248378427623138995,3310360365876471074,1393073605304311762,12947886340428599586,16157508092747297043,1255121903781217042,13890098580889712305,10840991733397970992,13838449022358786409,12682153080662265872,13911637942447313174,3311834584335642642,17328879694698297042,11003994421846541101,10016015160592763062,7897256778642536624,10047006161494772585,11664389800658817503,14682612232850803466,16111172687599117616,5899640955575309106,2160544474915929030,2158011247620120331,3312346810084221180,3665697343817169987,9452482990788783605,2512799882210172972,15515427438245839563,3665663104419563712,14035996094709809369,5827427020627429576,6935518143034899969,7732146060618150889,10859957870639775851,482413131925449625,7740299173726434048,1225262092177776913,1157451394234028288,10849699399182850329,1639067133296898334,16069125010347659281,10019501378584886066,10023883790587473395,928636461295648907,893947761841528715,15957078265945995,6859790520302100307,17312645191081302373,1069811838185313325,628846007361145008,10016642050681598655,3310298755948392477,5124532122738819124,12315970568276159986,6782948935966268938,12690452158106174186,17561297324860517880,10016007771294257965,17426889391346544974,13061247187316059421,16108121372435089592,64094059902842690,13115522253501512507,17310466982134126995,265777250190768932,13059096613384019742,16085533991456428979,13744857673447111825,4403940147052016083,667341142489954480,16077071821114487728,16107977575523138370,2164175165321238018,3312591092639042443,9524533031297212628,9158665733520900831,1099686677992148743,10016305395119706847,2664072693651873024,5157667667308545,17779939413951447041,3311867059054258717,16071300510082566916,16103729374155205698,10055189064451421089,10024459389225569024,12682238306556967088,3311908101577432840,6668591555194620788,17627616210445922703,5971593384613523349,1359806213800900036,13308153992865958077,3312000434744332040,1454088738599504725,4818579721436399243,94393201988667581,772323504]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_10 : List (List Nat) := [[w5,w272,w1,w0,w3,w2],[w218,w5,w1,w0,w3,w2],[w24,w83,w5,w1,w3,w2],[w38,w5,w1,w0,w3,w2],[w38,w1,w0,w3,w2],[w5,w273,w1,w0,w3,w2],[w52,w5,w1,w0,w3,w2],[w121,w5,w1,w0,w2],[w5,w1,w37,w0,w3,w2],[w5,w219,w1,w0,w3,w2],[w5,w1,w0,w143,w2],[w5,w62,w1,w0,w3,w2],[w62,w1,w0,w3,w2],[w5,w1,w15,w0,w3,w2],[w5,w15,w0,w3,w2],[w5,w36,w1,w0,w3,w2],[w5,w36,w0,w3,w2],[w5,w1,w0,w31,w2],[w7,w5,w1,w0,w2],[w5,w274,w1,w0,w3,w2],[w220,w5,w1,w0,w3,w2],[w5,w1,w55,w0,w3,w2],[w5,w76,w1,w0,w3,w2],[w5,w1,w82,w0,w3,w2],[w5,w71,w1,w0,w2],[w7,w5,w1,w55,w0,w2],[w7,w5,w76,w1,w0,w2],[w7,w5,w1,w82,w0,w2],[w4,w358,w1,w0,w3,w2],[w7,w4,w213,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_10 : LevelN true s18_T 6 s18_d_6_10 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 945 [10453948307370218387,1157866154442711321,1843729417962232322,11531909028109717984,2479801259113473705,737370568757851066,1999428007569263163,8443679095591678797,16090706111670597273,11727900803776960417,4818573150737522718,16106330153895864879,2534210335828474194,2441140469965431586,9088355166536722974,7719476186672464618,2310628158469127722,13544190909328986130,29719996915469859,2918202944868441872,8494839178183135,2443593026198038794,16077324966221179177,4545231482664122721,2157256236024848143,5311805146464462,6926579309868146462,7715628452868658841,1805980907366428945,5421929335371080214,2202788114641586153,2159970947206586528,12234639426875006118,17478208333132775903,7608325499313575213,721176364693082933,3655785100387177183,2207293910897275426,13848190493939069664,10321583904124182014,8943571229732888370,11052363579052932650,17007331614987915270,13970071664329843423,2162266711252839080,13164324536871462370,1268063728778813718,11609754612123308390,7714842221270274465,12297573423888015723,12254966248648876512,11674986443023847425,12102982690117935150,18059736730761557478,16090239064554791213,7229085771380345138,2204110586949291070,10829918600914427542,10464459024837025942,1592321681754001681,690063638026883094,5447545091580846114,14499683394697298409,1359839236600507890,13310592766228639219,6991383125209362979,4123486710362051273,11029661979908870417,1805981792118773265,11046086566881299217,11666902052075409857,7055357253755740770,2159873592353462633,1221622149629405550,14033553847527272719,1221252583412542962,16081396784438625001,5056964903480942928,12836067565154964665,30729882563377336,10821192860383877526,7362816542894242198,12908125227912187910,7596052610811533496,1359854111732550553,5919195773587069193,410021860549543219,12732996319145238647,63532098479304932,9946050271788079947,128]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_11 : List (List Nat) := [[w173,w4,w1,w0,w10,w2],[w7,w173,w4,w1,w0,w2],[w9,w4,w203,w1,w0,w3,w2],[w4,w203,w1,w0,w3,w2],[w9,w4,w1,w0,w77,w10],[w6,w1,w176,w0,w3,w2],[w4,w1,w176,w0,w10,w2],[w7,w4,w1,w176,w0,w2],[w7,w4,w275,w1,w0,w2],[w57,w14,w4,w1,w0,w3],[w4,w1,w359,w0,w3,w2],[w9,w204,w4,w1,w0,w3,w2],[w204,w4,w1,w0,w3,w2],[w57,w9,w4,w19,w1,w3,w2],[w57,w4,w19,w1,w3,w2],[w57,w9,w4,w1,w0,w10],[w8,w4,w45,w0,w3,w2],[w4,w1,w45,w30,w0,w3,w2],[w13,w4,w1,w45,w0,w3,w2],[w4,w1,w45,w0,w10,w2],[w7,w4,w1,w45,w0,w2],[w27,w51,w1,w0,w3,w2],[w8,w27,w4,w0,w3,w2],[w27,w4,w1,w30,w0,w3,w2],[w27,w4,w1,w0,w3,w2,w18],[w24,w27,w4,w1,w0,w3,w2],[w13,w27,w4,w1,w0,w3,w2],[w7,w27,w4,w1,w0,w2],[w4,w1,w69,w0,w3,w2],[w8,w4,w40,w1,w0,w3,w2],[w4,w40,w1,w0,w3,w16],[w24,w4,w40,w1,w0,w3],[w4,w40,w1,w0,w10],[w59,w6,w1,w0,w3,w2,w16],[w6,w1,w79,w0,w3,w2],[w6,w86,w1,w0,w3,w2],[w6,w51,w1,w0,w10,w2],[w7,w6,w51,w1,w0,w2],[w6,w1,w276,w0,w3,w2],[w6,w1,w0,w177,w2],[w6,w4,w1,w58,w0,w3,w2],[w13,w8,w6,w4,w1,w3,w2],[w8,w6,w4,w1,w0,w10,w2],[w7,w8,w6,w4,w1,w0,w2],[w4,w68,w1,w0,w3,w2],[w6,w4,w1,w0,w10,w16],[w9,w53,w4,w1,w0,w3,w2],[w53,w4,w1,w0,w3,w2],[w9,w6,w108,w1,w0,w3,w2],[w9,w6,w4,w1,w0,w3,w18],[w13,w9,w6,w4,w1,w0,w3],[w9,w6,w4,w1,w0,w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_11 : LevelN true s18_T 6 s18_d_6_11 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1100 [6595073169963463094,13410342034189523739,5412107522581576353,13122111687476595467,536076309145280945,3310233732760214299,3483381552691499894,1172436028003932931,14504816964549129184,14607434603819696133,1519139719760316102,475519353429828067,16169798869950269982,411628257354156721,3344216914516336759,1981595545744029211,7609125761482948683,5442143398724508518,12748292003347267611,700328713264623874,9668651503702442248,1168463171582890256,229783683989194068,8589302619285947136,3694553342336324867,748405690114731524,2727318108188475,7124463728899865429,579477816333052681,11071587242760756352,13065325173840829440,1301886767686042199,13534778136213696772,13118453392544871447,13898589344905257405,13152880061813210551,12355479010685333941,5407498289465207595,13454023516616334107,12805060160922524513,1348672741755761601,3310545360800518400,6103710527835017654,4311684241812306709,1419764326139515828,3312650610967395201,2573080663984976630,5002221523691848375,8174841691043295967,140917748590668628,13230489556001142082,1029929356734377458,13150991062232603419,5411967169624433073,9564909894784709048,4013570955595965151,12788836118748402997,6174629383642773170,3110640638114313591,8872138731679332805,6125178136774762244,282649792300113,17487565657635663899,122072186209982253,1946084691976041392,9087003951365906203,12682667286006278955,558922105990787506,1962954115206557168,2168885463373271475,2175356358249636575,7608333638706074545,7124478228902400277,3547560170684953404,13122114946673842531,1979175570144234993,122413056133917622,5433059804028731643,11221131230134006969,1519139257422817723,1628438439433142755,3689769384356610389,2163049110678412182,13122933620046064022,3833326186469614001,3310317920276624373,13122112045759705318,7573660664270286989,18402516955366013211,1165892457529017299,5836948134712925456,6174629383571453201,2164105923286537591,629340117920365240,13509821613586741104,13100971672246926204,13046312858878197211,4591827600857657631,13092846154726724885,17689876640362246320,16099277676112630045,2049946438429702770,8646823148298351915,17419429931420348780,3125975012069844781,1900023475284855]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_12 : List (List Nat) := [[w9,w6,w4,w1,w0,w10],[w7,w9,w6,w4,w1,w0,w2],[w52,w6,w4,w1,w0,w3,w2],[w6,w4,w1,w37,w0,w3,w2],[w24,w13,w6,w4,w1,w3],[w6,w4,w1,w15,w0,w3,w2],[w6,w4,w15,w0,w3,w2],[w8,w6,w45,w0,w3,w2],[w153,w6,w1,w0,w3,w2],[w6,w1,w45,w30,w0,w3,w2],[w6,w1,w45,w0,w3,w2,w18],[w24,w6,w1,w45,w0,w3,w2],[w13,w6,w1,w45,w0,w3,w2],[w6,w1,w45,w0,w10,w2],[w7,w6,w1,w45,w0,w2],[w27,w1,w0,w3,w110,w2],[w27,w40,w1,w0,w3,w2],[w6,w205,w1,w0,w3,w2],[w8,w6,w27,w0,w3,w2],[w6,w27,w1,w30,w0,w3,w2],[w6,w27,w1,w0,w3,w2,w18],[w24,w6,w27,w1,w0,w3,w2],[w13,w6,w27,w1,w0,w3,w2],[w6,w27,w1,w0,w10,w2],[w7,w6,w27,w1,w0,w2],[w8,w6,w1,w0,w3,w110,w2],[w6,w1,w0,w3,w110,w2,w16],[w24,w6,w1,w0,w3,w110,w2],[w9,w6,w1,w0,w3,w221],[w257,w6,w1,w0,w3,w2],[w6,w1,w0,w10,w221],[w360,w6,w1,w0,w2],[w6,w1,w69,w0,w3,w2],[w8,w6,w40,w1,w0,w3,w2],[w6,w40,w1,w0,w3,w16],[w9,w6,w40,w1,w0,w3],[w6,w40,w1,w30,w0,w3],[w24,w6,w40,w1,w0,w3],[w6,w40,w1,w0,w10,w2],[w6,w40,w1,w0,w10],[w7,w6,w40,w1,w0,w2],[w6,w1,w0,w41,w2],[w6,w1,w0,w3,w48],[w14,w6,w1,w0,w3,w2],[w14,w6,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_12 : LevelN true s18_T 6 s18_d_6_12 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 989 [3150037002333904683,8277453855460698988,6668347497721933837,7817242335301257308,5650897956295499612,1953315060247093019,6005472103561636729,8879840557080214325,16999777073376221109,16150162448492483411,13106102917191380467,8897772690789875379,15658736583238120159,15144021508470187763,2207587313737250739,15096874354122551776,2162266728560537283,12889642030083585290,4275338761556070931,13007204106181444319,3321010426286816031,13814446072899792011,16075179815227035667,1491175823865157506,10965686426086634207,9430293219666199263,10965695280010096940,13069194863503478299,8942771413177582049,562868705984686606,10714544562199297024,12952832675088218443,16085761773549171652,6195545972670710914,16073823919120912785,5412001957007990146,5841170138791615317,16730293976497782037,1537052094045842193,10583187742267507423,17416425671138079153,1247805720600332589,16077312567817675701,7811825604957812114,16085518748449722875,1162247528644681090,16102952467382198075,661455980112771218,3312220758954193155,13343587496012673193,6657128712888724977,18032161442233921011,17508075597788551469,2373979344802548269,13960757383403536304,17501472765498606007,12277289444010043693,2198705882752783,9884829189387844476,13334678128115325723,4331121759921851284,5273139793445473051,18086522834337209115,4115042893684727612,3311592355886456603,10500453752482028842,1177032358802600377,4786178697665280,2310435759483580524,72090670946948610,279698181537597121,16081793388266929691,5411949192910320546,5446181583616297755,1966716356016182457,11386421147533416779,842543759826481633,13480578663752780529,15947551298731844155,12925291054829330363,3314511745120187323,101944466224689482,13100972485679317265,1953156718822166811,12948131869615061840,1995529015302140339,661452657646813185,12835349314053801221,360764814700591875,7599857168530181,266155340456794907,2967293468178776635,13813016901625950235,13122112041264070587,5411952429942944177,1961649633888312091,3313452730168139547,12686565063585168218,1975441895501062587,338581088325290846,12803763447637663563,12803921326527722436,12695613899832097537,3311476391336524180,495681700158028170,2382688225136085473,5449277601630659074,2162027989390332182,3310421706122588411,12947852987719737770,13592672898710646271,265778065551867423]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_13 : List (List Nat) := [[w6,w11,w1,w0,w10,w2],[w7,w6,w11,w1,w0,w3,w2],[w7,w6,w11,w1,w0,w2],[w6,w135,w1,w0,w3,w2],[w8,w6,w1,w0,w3,w140,w2],[w122,w6,w1,w0,w3,w2],[w8,w6,w1,w58,w0,w3,w2],[w6,w1,w58,w0,w3,w2],[w8,w6,w1,w0,w3,w60,w2],[w8,w9,w6,w1,w0,w3,w2],[w8,w6,w1,w30,w3,w2],[w13,w8,w6,w1,w3,w2],[w8,w6,w1,w0,w10,w2],[w7,w8,w6,w1,w0,w3,w2],[w7,w8,w6,w1,w0,w2],[w6,w1,w0,w3,w60,w2,w16],[w6,w1,w216,w0,w3,w2],[w24,w6,w1,w0,w3,w60,w2],[w6,w1,w0,w3,w217,w2],[w6,w1,w277,w3,w2],[w6,w1,w141,w0,w3,w2],[w6,w1,w141,w3,w2],[w6,w1,w0,w3,w174],[w6,w1,w0,w3,w49,w2],[w6,w1,w0,w3,w49],[w24,w75,w6,w1,w0,w3,w2],[w95,w6,w1,w0,w3,w2],[w6,w35,w1,w0,w10,w2],[w7,w6,w35,w1,w0,w2],[w6,w68,w1,w0,w3,w2],[w68,w1,w0,w3,w2],[w6,w1,w0,w10,w16],[w142,w6,w1,w0,w2],[w6,w1,w139,w3,w2],[w6,w1,w278,w3,w2],[w6,w1,w0,w175,w2],[w9,w6,w53,w1,w0,w3,w2],[w6,w53,w1,w0,w3,w2],[w9,w6,w19,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_13 : LevelN true s18_T 6 s18_d_6_13 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 879 [12087838317183990811,7686979220467525578,12297539336303468571,6706047482643655292,12689904716803661593,12955160878378244527,4331242641509184452,14114347933036169499,2450024898310102787,5995699585431970529,2454990015988638513,3828406483094209186,4252443243028611155,12830775145507339008,2381067176635457363,10813743017190621472,16080425844373207913,12830667515426485056,2572597392988384755,4251648393292550162,2306452825851302832,1234590698031067871,2162768138487136930,3310674012160557791,8983022536192887339,3311134045840517738,16896496647531151241,10424155985699347970,1962198806866147677,15662844417828395929,12889030222904241653,273208546318989993,954650068680630062,16117026205089794620,7573654074052163152,7069284398714278745,266452423615812538,10384056895262732736,5428162160140488185,17731148145258194101,4261449917957628941,13375608092245097314,16311494769406219444,5446181966475066897,11034911044401182005,11796257372278621106,18307995824712034875,2034250697684896514,4473404064129933131,12817327661256998425,14849799060106557700,14678039451119366715,18425550683904932705,16255146143570508128,3310655576208617551,1493307859323788491,16069883726855516895,10813444114632518578,16157525753339191401,1130412095091229106,1085286472675797504,9048008706843721654,1962473291881886137,13970232060466445372,1342880899495104515,10822751685676433757,16946465804865574249,846603250020608,1225184759630247379,1572225958734204929,3183464515441778704,373525865638376160,16946469117835861435,7281746462875856368,7281748715599060348,5446181583666629520,12805058347422946489,2169011116277600740,11953254984862011922,13476924797882414,13372506913264361918,12775468290714312196,12771133156958777183,1295859244402151711,5866385131711829499,7808166383218289685,2304588482286633695,533347676422]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_14 : List (List Nat) := [[w6,w19,w1,w0,w3,w2],[w9,w6,w1,w0,w3,w18],[w13,w9,w6,w1,w0,w3],[w9,w6,w1,w0,w10,w2],[w9,w6,w1,w0,w10],[w7,w9,w6,w1,w0,w2],[w218,w6,w1,w0,w3,w2],[w6,w62,w1,w0,w3,w2],[w52,w6,w1,w0,w3,w2],[w121,w6,w1,w0,w2],[w6,w1,w37,w0,w3,w2],[w6,w1,w0,w143,w2],[w24,w13,w6,w1,w3],[w6,w38,w1,w0,w3,w2],[w6,w1,w15,w0,w3,w2],[w6,w15,w0,w3,w2],[w6,w36,w0,w3,w2],[w220,w6,w1,w0,w3,w2],[w6,w1,w55,w0,w3,w2],[w6,w1,w82,w0,w3,w2],[w7,w6,w1,w55,w0,w2],[w7,w6,w76,w1,w0,w2],[w7,w6,w1,w82,w0,w2],[w4,w1,w0,w20,w3,w144,w2],[w8,w4,w1,w0,w3,w144,w2],[w361,w4,w1,w0,w3,w2],[w4,w222,w1,w0,w3,w2,w18],[w24,w4,w222,w1,w0,w3,w2],[w4,w1,w279,w0,w3,w2,w16],[w4,w1,w0,w3,w144,w16],[w4,w1,w0,w362,w3,w2],[w4,w1,w363,w0,w3,w2],[w4,w1,w0,w3,w144,w18],[w4,w1,w0,w3,w364,w2],[w365,w4,w1,w0,w3,w2],[w4,w366,w1,w0,w3,w2],[w367,w4,w1,w0,w3,w2],[w4,w223,w1,w0,w3,w2,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_14 : LevelN true s18_T 6 s18_d_6_14 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1026 [10045631888045365,1973624795970274226,4251402102975963649,11253919189618782688,2679061975651088368,1229483114622615569,1153208674639077120,10100994500593106944,14041972035432746559,5475076055259791284,2232378504153862070,3311204415893911264,18086463548893952860,18113758861784702720,17969217843617360971,3310154255498743650,14271762500047301691,18094222886256445126,13814443170498408462,12682504903187890177,10465843698522260431,689651715023167513,7506932896435414192,2162266769649229755,2459875455154387889,192579394281499030,6377906008743021090,8659842641184777186,11673332581477946079,2172064654568278928,10528935559443035321,4259879544000996530,4597099851928171835,10809242602183716879,61975011745997161,208495531186003531,11045955516698505386,5446181376281845835,12249806117067948546,4286915309805415072,2732252507525448415,16110184749706640066,16125188979413871140,10499759028519968706,16078788786327179999,3310183297465648562,3311231506184997612,6848336717018952986,11052363579052936746,4403726535838667014,2162266760062096095,210083832213184994,3089801559578583521,2349001815758137950,8604098070417666,5428162786036592715,17984197921139253085,13351928001883793965,10716618519533043647,6722569447113077067,13372123341867339999,12869382984425018548,11045952345554373524,5421371573976934922,13137245704827919676,5561371408735462577,13814707053017297385,1945692880267718143,1971814999832214603,3313140529122450251,14461866804328274797,11868315056228057011,15114577095056640795,7052814834981854981,13140017361038586469,13005036501581149792,6576474012091919242,4906156634895223563,7689742618760754790,11193151931406792459,15064740920982725303,1462175991924986128,8266107299268631339,2166435589295092407,4999412375700595478,8265706964117793605,4684836884909351607,6951030806306731093,14671368293730468592,13383216718524304213,13380388775271838386,6008670591741899440,4281149395706777939,12733284024151910322,3842511067828302005,795900576021329844,13138455279019865526,12876832256940514926,13164502425936276322,13092440979254916785,13218827648260694198,6141170136808667058,13092158411225908275,1417256486940358514,784560767671]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_15 : List (List Nat) := [[w24,w4,w223,w1,w0,w3,w2],[w8,w4,w1,w280,w3,w2],[w368,w4,w1,w0,w3,w2],[w4,w1,w0,w369,w3,w2],[w4,w1,w120,w20,w3,w2],[w8,w4,w1,w120,w3,w2],[w4,w1,w120,w0,w3,w2,w16],[w56,w4,w1,w120,w0,w3,w2],[w4,w11,w1,w0,w3,w111,w2],[w4,w1,w0,w20,w3,w111,w2],[w44,w4,w1,w0,w3,w111,w2],[w8,w4,w1,w0,w3,w111,w2],[w4,w1,w0,w3,w258,w2],[w4,w1,w0,w3,w111,w16],[w259,w4,w1,w0,w3,w2],[w59,w4,w1,w0,w3,w48],[w59,w4,w11,w0,w3,w2,w16],[w56,w59,w8,w4,w0,w3,w2],[w4,w11,w79,w0,w3,w2],[w8,w4,w79,w0,w3,w2],[w4,w1,w206,w0,w3,w2],[w370,w4,w1,w0,w3,w2],[w4,w1,w79,w0,w10,w2],[w7,w4,w1,w79,w0,w2],[w4,w260,w1,w0,w3,w2],[w8,w164,w4,w0,w3,w2],[w7,w164,w4,w1,w0,w2],[w371,w4,w1,w0,w3,w2],[w86,w4,w1,w162,w0,w3,w2],[w4,w1,w162,w0,w3,w2],[w86,w372,w4,w1,w0,w3,w2],[w86,w4,w1,w0,w10,w2],[w7,w86,w4,w1,w0,w2],[w4,w1,w373,w0,w3,w2],[w51,w4,w11,w1,w0,w10,w2],[w7,w51,w4,w11,w1,w0,w2],[w374,w4,w1,w0,w3,w2],[w4,w375,w1,w0,w3,w2],[w4,w376,w1,w0,w3,w2],[w8,w51,w4,w1,w0,w10,w2],[w7,w8,w51,w4,w1,w0,w2],[w377,w4,w1,w0,w3,w2],[w4,w1,w378,w0,w3,w2],[w214,w8,w4,w1,w0,w2],[w379,w4,w1,w0,w3,w2],[w4,w1,w380,w0,w3,w2],[w4,w381,w1,w0,w3,w2],[w382,w4,w1,w0,w3,w2],[w383,w4,w1,w0,w3,w2],[w8,w4,w1,w281,w3,w2],[w384,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_15 : LevelN true s18_T 6 s18_d_6_15 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1145 [12836162785061927607,11530422563809987366,12733281653705889072,12689736504440194480,5887670891087774135,818321712794532667,1056968411045387019,7756241216038216618,12264343794519945402,4300572265645617972,17857581399004132522,13234701873424585997,8198534212950127026,9020136870385007131,12805014869034185139,12874997438354420412,3157831624548392323,12805085237775284920,12905940552614093500,9994748831015448049,6005465559823252395,3106106585734051099,818277835619842859,12337456333188696923,12915394831271705771,12150997936582140,13380388774466777783,13005123878085505712,13092440070977597873,17560013997899740981,1447954675888020781,14661410386792704833,916514070998379281,1404329169818145503,1707263456305393971,18434041708504886062,3684563759540669997,8879756491824507665,12928545541159135154,12917242608257152310,13093847445810819559,4304081609448403637,13067109854759477983,12731875942833042231,13525351707566241621,13167231629367385707,13525081262521261675,7375695154074480866,13524787657027820379,13157660387691247970,7402681600097089915,3327582549146919647,4274851848735407018,12731875932403675617,12962168436673704629,4269485199924147011,8532363685168078721,12962168463579093787,5633432193476114289,13093146375826518712,720609069459943600,13619988391288861407,8886542918121913211,8879826860501760981,1689231438233941059,7776362212645120987,7389208213510817398,12804498382690936411,193760775211760481,7393099387743120158,10068562728276990841,475529679243516774,7716132045617954960,13094131489120141585,13527495479181815984,16076558731436387254,9708469742372087266,373846549349851871,13092883529601856341,6776716589813575856,3692970390788985171,8598973336542978612,2464511011964583957,8598973336543048515,13214043699101285301,12350196995575549362,13092264297754845919,3459047089164890288,6143193919279662389,12682192650207540660,1225354135217418672,6138688935599044353,410021860550722643,1188954717942775927,6576755259583313201,6004153755281066763,7735785254668141568,7743662874709134859,15009562208763972,16164832693953343611,6576437724095665462,292751599914912523,2842452109453443140,3693553493192213570,13236210171164800436,167779875]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_16 : List (List Nat) := [[w8,w4,w1,w282,w3,w2],[w4,w11,w1,w0,w177,w2],[w8,w4,w1,w0,w177,w2],[w4,w385,w1,w0,w3,w2],[w145,w14,w4,w1,w0,w3],[w386,w4,w1,w0,w3,w2],[w8,w4,w104,w0,w3,w2],[w387,w4,w1,w0,w3,w2],[w4,w1,w104,w0,w10,w2],[w7,w4,w1,w104,w0,w2],[w261,w4,w1,w0,w3,w2],[w8,w118,w4,w0,w3,w2],[w7,w118,w4,w1,w0,w2],[w388,w4,w1,w0,w3,w2],[w61,w4,w1,w133,w0,w3,w2],[w4,w1,w133,w0,w3,w2],[w61,w4,w1,w0,w389,w2],[w262,w61,w4,w1,w0,w2],[w61,w4,w1,w0,w10,w2],[w7,w61,w4,w1,w0,w2],[w390,w4,w1,w0,w3,w2],[w207,w4,w1,w0,w3,w2],[w8,w66,w4,w1,w0,w10,w2],[w7,w8,w66,w4,w1,w0,w2],[w4,w11,w1,w58,w0,w3,w2],[w8,w4,w1,w0,w41,w2],[w8,w4,w1,w0,w3,w48],[w8,w14,w4,w1,w0,w3,w2],[w8,w14,w4,w1,w0,w3],[w8,w4,w11,w20,w3,w2],[w13,w8,w4,w11,w1,w3,w2],[w7,w8,w4,w11,w1,w0,w2],[w8,w4,w11,w3,w2,w16],[w7,w8,w4,w11,w1,w2],[w7,w8,w4,w1,w0,w2],[w4,w1,w0,w41,w2,w48],[w4,w1,w0,w41,w48],[w14,w4,w1,w0,w41],[w4,w11,w0,w20,w41,w2],[w4,w11,w0,w41,w2,w16],[w4,w11,w1,w0,w41,w2,w18],[w13,w4,w11,w1,w0,w41,w2],[w43,w4,w11,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_16 : LevelN true s18_T 6 s18_d_6_16 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1040 [296682821109678131,482413042507918852,8606385926028965558,12936590389183885419,435454297711325617,6004151721988718711,7735780290759758096,4707691368094043659,1243276140378918932,6163176756498406916,3612789956951091984,382906071319790388,5409198233437426062,149201438959676235,1707844290068790708,6582990580584504081,13456105949216454515,16100851799516307901,12804223812537266721,13095828521121659570,1973341311346258353,1953237375270981195,5437668523459156907,3146674851768158199,3842528679345929259,3124102909915321413,13178341218762566519,4767952232887113038,13020108707768429376,12805553851951277232,12806398299181386369,3654809833515505649,818319592005968725,1162528083852417803,10245120380404399882,1528188890787418448,4994908775072734847,13218827626769397057,10499212041913023922,12817722006166022971,12804776849550580629,5414467992449901745,1948733844363291419,16106576628179217198,4281417031125022946,4674519994877033243,15818455773689852600,1990078618615789787,8603482437956854495,34908264480853238,5407498356926389035,3335772365944251103,13454617460625906459,339405596364839818,3683385668644051739,818340413987697941,1225278239752280843,4995708206422622209,1291186686759996251,3310635983209115121,17415575572320082894,3313164001963925037,297994226698232958,13261706190437605696,12341169283528897241,2198957292935415940,18089182749525872,8881145744903839752,3165518134941588152,16736572613078278879,1418900924423582721,38355647380849694,8893220031683634210,935248023035839092,8864218826600811068,4647748351327012786,3350778730368383108,9848153898740288384,2094057113366966,16254286969209661608,13419369246865710658,9275313227922925731,2225304967421046027,2200540710782033774,16230114236141612347,12819529991524561985,16455625143428965506,4729079714740772485,13295158831889644106,1355914527216163491,16344860038802197172,2086366023616727712,11733551446378783083,17500828920188083588,15904634903505066567,9496789017463195785,12878188060311333768,35123633282]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_17 : List (List Nat) := [[w4,w1,w0,w20,w41,w2],[w4,w1,w0,w41,w2,w16],[w4,w1,w0,w41,w2,w18],[w24,w4,w1,w0,w41,w2],[w4,w1,w0,w198,w2],[w4,w11,w253,w1,w0,w2],[w106,w4,w1,w0,w48],[w106,w14,w4,w1,w0],[w106,w4,w11,w0,w2,w16],[w95,w4,w1,w0,w3,w2],[w14,w4,w1,w0,w3],[w129,w11,w1,w0,w3,w2],[w14,w4,w1,w0,w3,w48],[w7,w4,w11,w1,w0,w48],[w283,w4,w11,w1,w0,w2],[w129,w11,w1,w0,w3,w48],[w283,w4,w11,w1,w0,w48],[w83,w4,w1,w0,w3,w48],[w43,w14,w4,w11,w1,w0,w2],[w14,w4,w11,w0,w3,w16],[w14,w4,w11,w1,w0,w3,w18],[w13,w14,w4,w11,w1,w0,w3],[w7,w14,w4,w11,w1,w0,w2],[w7,w14,w4,w11,w1,w0],[w43,w14,w4,w11,w1,w0],[w14,w4,w11,w0,w20,w3],[w4,w36,w0,w3,w2],[w4,w19,w1,w0,w3,w2],[w14,w4,w1,w0,w3,w16],[w14,w4,w0,w3,w16],[w14,w4,w1,w0,w3,w18],[w24,w14,w4,w1,w0,w3],[w14,w4,w1,w0,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_17 : LevelN true s18_T 6 s18_d_6_17 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 938 [9557944921925198106,11734862756090251332,4819303161578736312,11181764190690116779,831057831873722939,2160224738288971960,11181622144937863743,9417785391977247908,1268496719301577610,836413586493123401,17428714210397268750,10570715486754157492,5446177899840584011,13351929043828122335,13118434988775243396,13598763969624873825,14666249849736968332,9952538526730651851,14658796655585889496,16270148763478069732,3319912585344278081,4912094714517790280,16257746101262738100,14811444070093758017,12989722789452501453,3842490404260627122,8096076898532357191,4747084279396438023,3107064485403444228,16743897297899822664,1165886951812983601,16069256273025112465,296692221951875314,17500740214086452343,17500707846365630345,16160111739776806424,1007883600952049281,14677768095036930164,9260157849919676547,9275176401436194824,9835866780060543133,9261662095642425472,1165886951813199537,13596670683862273521,4522298022162460,9497958851849981112,9808286095389918479,1255238242901100552,3316743347926238315,15193085954904066056,630273018700888194,1460446054423494660,9532352688571813953,13542850775771776043,9516073985794366230,3314071942203241183,17500856222271698159,16086436208540353210,17882530437895524338,9494652893522300989,10296037475542168031,17294912743536533120,16086005331615297597,14839888004180904946,9512692582860163203,4465407257487848456,4684059111619379520,2182136837328203840,209520933870638050,5148740767648011091,13092721545954308139,12682271808904720453,13297009034831085058,278942871243211906,3315920928189459991,9358527378421908456,1729664832544185899,2163980170976821547,12682183861619163144,72865765717377250,12686657845632894640,576508070023086157,7714950594200516616,11181039297054653940,3098524009311012864,3098524408767088670,2158042306136029320,11109808259832405890,12264]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_18 : List (List Nat) := [[w7,w14,w4,w1,w0],[w14,w391,w4,w1,w0,w3],[w14,w4,w36,w0,w3],[w14,w4,w19,w1,w0,w3],[w114,w14,w4,w1,w0],[w43,w14,w4,w1,w0],[w14,w4,w1,w0,w20,w3],[w65,w11,w1,w0,w3,w2],[w54,w4,w1,w0,w3,w2],[w65,w11,w1,w20,w3,w2],[w54,w4,w1,w20,w3,w2],[w54,w4,w1,w3,w2],[w9,w4,w11,w20,w3,w2],[w7,w4,w11,w1,w20,w2],[w54,w4,w11,w0,w3,w2],[w54,w4,w0,w3,w2],[w166,w11,w1,w0,w3,w2],[w136,w4,w1,w0,w3,w2],[w142,w4,w11,w1,w0,w2],[w136,w4,w11,w0,w3,w2],[w4,w11,w0,w10,w16],[w4,w11,w139,w3,w2],[w9,w4,w11,w1,w0,w3,w18],[w13,w9,w4,w11,w1,w0,w3],[w7,w9,w4,w11,w1,w0,w2],[w224,w11,w1,w0,w3,w2],[w167,w11,w1,w0,w3,w2],[w87,w4,w11,w1,w0,w3,w2],[w87,w4,w1,w0,w3,w2],[w52,w4,w11,w1,w0,w3,w2],[w121,w4,w11,w1,w0,w2],[w4,w11,w1,w37,w0,w3,w2],[w4,w11,w37,w0,w3,w2],[w4,w11,w1,w0,w143,w2],[w47,w11,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_18 : LevelN true s18_T 6 s18_d_6_18 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 964 [9359245678898515499,9431294095302069803,4360240914882898688,13835905639464695868,1292020686422420979,1243290550290944299,3142153111950329524,4747122836035962923,16465918798331915072,2199978035724345105,12876547983381016576,4278470170717022998,13270748283543614523,12699579764482618041,12686613948991744827,16725853544862220770,1006491856897449457,2173917606776372277,9287188164907164344,18168048128807677483,3311210478025080877,4615958689478473930,10161210376103935472,278944867380102111,3596199086497476126,1302140703528915819,16069142542291114385,6138582355719368195,12731875952282575939,2462609264267523845,5208485829990957345,8867730611436159040,11686312184561869345,2382936522209894417,308536234507961311,2180271119638997032,4689336828136649192,2395337656658944286,16430275227079950353,13297066502564773889,614777899048271882,2396218467746447368,17500852097097794271,278946374916670532,4765847528811923494,117520072478075524,3941505689525821697,1268063466359363249,103650892824645990,4933416543879958545,3548256744666302320,293987918397770507,12690721555722814529,16761694916103081136,8683090164986760082,2468113917547317367,4629986366804016632,137361884583297092,9249972007309797438,16230447370368835646,818441080808517,5211014356551795423,36799211804229851,12011700210095358647,462197353967938338,144232965368474414,2788258195875214090,7743781257147422390,8115493890674408944,3310937571866805314,2609082886826953311,818348519231603319,18315565398813447135,1431896199967213380,12334799587324764709,15040520870466674554,16306290400407756985,12740452411731094193,12326073861948514857,1025492164085151691,4268013532412456432,4252004653316405104,268703069931017184,57362874771389387,9224421660743153527,7719915995350133560,482694841618754402,176059411718699]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_19 : List (List Nat) := [[w4,w11,w1,w165,w0,w3,w2],[w4,w1,w165,w0,w3,w2],[w4,w11,w1,w15,w0,w3,w2],[w4,w11,w15,w0,w3,w2],[w4,w1,w0,w134,w2],[w7,w4,w11,w1,w0,w2],[w4,w11,w55,w0,w3,w2],[w7,w146,w4,w11,w1,w0,w2],[w7,w4,w11,w67,w1,w0,w2],[w4,w11,w67,w1,w0,w2],[w4,w67,w1,w0,w2],[w7,w4,w11,w1,w55,w0,w2],[w7,w4,w11,w55,w0,w2],[w7,w4,w11,w76,w0,w2],[w7,w4,w11,w1,w82,w0,w2],[w88,w65,w1,w0,w3,w2],[w8,w65,w1,w0,w3,w2],[w65,w35,w1,w0,w3,w2],[w9,w65,w1,w0,w3,w2],[w65,w1,w0,w10,w2],[w7,w65,w1,w0,w2],[w8,w88,w1,w0,w3,w2],[w9,w88,w1,w0,w3,w2],[w88,w1,w0,w10,w2],[w7,w88,w1,w0,w2],[w4,w1,w0,w20,w3,w49,w2],[w4,w1,w0,w20,w3,w49],[w284,w4,w1,w0,w3,w2],[w4,w19,w1,w20,w3,w2],[w9,w4,w1,w0,w20,w10],[w7,w4,w1,w0,w116],[w4,w1,w15,w0,w3,w2],[w4,w15,w0,w3,w2],[w7,w4,w225,w1,w0,w20,w2],[w7,w146,w4,w1,w0,w20,w2],[w8,w123,w1,w0,w3,w2],[w9,w123,w1,w0,w3,w2],[w123,w1,w0,w10,w2],[w7,w123,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_19 : LevelN true s18_T 6 s18_d_6_19 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 932 [4818620637926055794,2819859345067688962,12733281945957556254,2351477395219809712,14113934315367737783,12101981037641212894,3102684233668356763,16077429145051050530,11736236224093748769,9782618585516940941,3350881132348244222,15567678084978772747,614741466739542153,17872687415131862920,10278022701930319696,12876327956649588764,13390020404284588578,11349841495265599676,12732739459675083000,9494645644254457340,15581418068600427487,13598761954977546425,5832165776696408204,14429194061930615784,4350809224668742595,14664262169510493389,9839446774474651851,13315879603383621723,2034660827012838380,13389400768397388747,5833585971431266432,12329760714174960351,3110597825919921067,17908737094407913642,9995881075600818477,13598628423515450248,3102048516408684016,1806825478232877084,12805178864255897622,12901161608188900532,8871535571811574547,3941505094568190523,1159141511179146929,2458406273611202832,12760555275079845810,16071851734541074631,2208424197785389843,16870038987269341670,7574603676457014881,765777508910405993,12804316640981944894,2459284328434218164,1946153243429374480,4786178697677643,13145474052397068459,4463876600586217441,13020383375399984065,12817726008311723185,10714543676659642804,738039072506465051,14684878481023254938,3321874290146248747,795872578287350244,4231180027602711224,13093221164577669973,2180028163386880176,726169171876134976,17383325774320104512,9430708046091271664,13837498457586318000,1431870628416446213,11555721378762071692,13454380035655532554,766984857317084666,3833644892002323006,6577353453027876389,8929523188234914571,2171262917572443515,1986138725668487658,5432668034233504185,12989543874680763574,2459268990631195825,1536017882117325860,4907599004898041920,1946091601839526160,16725835884076840494,5425459979389886899,1966681173254675227,13020386673115732811,36170129388908980,2570]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_20 : List (List Nat) := [[w8,w96,w1,w0,w3,w2],[w9,w96,w1,w0,w3,w2],[w96,w1,w0,w10,w2],[w7,w96,w1,w0,w2],[w4,w1,w0,w285,w10],[w8,w54,w4,w1,w0,w3,w2],[w8,w54,w4,w1,w3,w2],[w7,w44,w8,w4,w1,w2],[w8,w54,w4,w0,w3,w2],[w9,w136,w4,w1,w0,w3,w2],[w7,w44,w146,w4,w1,w0,w2],[w7,w44,w4,w1,w55,w0,w2],[w8,w4,w1,w0,w392,w2],[w286,w112,w1,w0,w3,w2],[w4,w112,w1,w58,w0,w3,w2],[w8,w4,w112,w0,w3,w2,w16],[w8,w4,w112,w1,w0,w10,w2],[w7,w8,w4,w112,w1,w0,w2],[w215,w89,w1,w0,w3,w2],[w89,w4,w1,w0,w3,w2,w137],[w89,w4,w1,w58,w0,w3,w2],[w8,w89,w4,w0,w3,w2,w16],[w56,w8,w89,w4,w0,w3,w2],[w8,w89,w4,w1,w0,w10,w2],[w7,w8,w89,w4,w1,w0,w2],[w4,w1,w0,w3,w140,w2,w137],[w56,w8,w4,w0,w3,w140,w2],[w8,w4,w1,w0,w3,w264,w2],[w8,w4,w19,w1,w3,w2],[w122,w4,w1,w0,w3,w137],[w122,w4,w1,w0,w3,w18],[w393,w8,w4,w1,w0,w2],[w8,w394,w1,w0,w3,w2],[w8,w395,w1,w0,w3,w2],[w8,w4,w37,w0,w3,w2],[w8,w4,w1,w138,w3,w2],[w8,w4,w1,w0,w396,w2],[w287,w4,w1,w58,w0,w3],[w8,w4,w15,w0,w3,w2],[w8,w4,w58,w0,w3,w16],[w4,w1,w58,w0,w3,w16],[w24,w4,w1,w58,w0,w3],[w8,w4,w1,w0,w3,w174],[w8,w4,w1,w0,w3,w49,w2],[w8,w4,w1,w0,w3,w49],[w8,w166,w1,w0,w3,w2],[w8,w288,w1,w0,w3,w2],[w85,w8,w4,w1,w3,w2],[w8,w4,w1,w0,w10,w16],[w142,w8,w4,w1,w0,w2],[w8,w4,w0,w10,w16],[w8,w4,w1,w0,w175,w2],[w8,w284,w4,w0,w3,w2],[w8,w4,w1,w34,w3,w2],[w13,w8,w9,w4,w1,w0,w3],[w8,w9,w4,w1,w0,w10],[w8,w224,w1,w0,w3,w2],[w8,w289,w1,w0,w3,w2],[w8,w167,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_20 : LevelN true s18_T 6 s18_d_6_20 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 980 [1288145587539161363,1238635051353248292,293937500242707459,7953390477112262929,16590840902634038811,16599870862176689827,9901556003253950097,16870073029739184266,16870070274373459459,4774981640181735041,4764267730606042612,12359076178844692968,5233719471452633224,2164167105999606708,13291252841843803170,9274683378516789065,3729019934791799992,7714238672770321275,8906848871190147254,15815299449824689019,1259620578033904603,12915681305943127985,195067878509894419,16096355116002524477,1314474609436439075,8867963540650504465,10814008381400595889,18358852151040561939,12908407090303808061,830705490072218465,4464676366178782043,4879574023589079874,8875358580690302384,12682668388014893947,5926157095890062013,16168553713936545248,10955774363113926837,2093516042357579,12804033913010970795,76579887359571124,10810802959525031937,12949221647483105385,556036257419313783,8482323053101983664,13352614360434571012,12731883612740293812,2164030231503992588,13219718925047935099,137966384830723031,12682316879750701598,31655905519496711,554752181697708720,2168331352183534256,1155015527466812480,3145658822044173316,16261241148648704971,16081088390950570673,12340356857062012707,250859327635239396,267876728110145808,12758984791280324624,1157724682526700721,4765972217878085904,13452428041994073890,12358008240460585915,1381023247894699,48268333023955720,536077891733338504,12836349288468973568,12359300085022080506,9822596549853093384,599224276674970592,8577117634418704865,1459311450307707136,15542450226773115969,739753625045676590,3111410856706249695,16718992078116255531,18235883619265218564,2529698293416999725,12835787118868833970,2671004702168214435,2387503763763716626,2464511002652839970,2572593837416997483,42951911090]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_21 : List (List Nat) := [[w8,w290,w1,w0,w3,w2],[w121,w8,w4,w1,w0,w2],[w8,w4,w219,w0,w3,w2],[w8,w4,w1,w0,w143,w2],[w8,w87,w4,w1,w0,w3,w2],[w8,w50,w1,w0,w3,w2],[w8,w47,w1,w0,w3,w2],[w8,w4,w36,w0,w3,w2],[w8,w4,w55,w0,w3,w2],[w8,w4,w76,w0,w3,w2],[w7,w8,w4,w225,w1,w0,w2],[w7,w8,w146,w4,w1,w0,w2],[w7,w8,w4,w55,w0,w2],[w7,w8,w4,w76,w0,w2],[w7,w8,w4,w1,w82,w0,w2],[w4,w1,w138,w0,w3,w60,w2],[w397,w4,w1,w0,w3,w2],[w4,w1,w141,w0,w3,w2,w16],[w4,w1,w0,w3,w49,w16],[w119,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w49,w18],[w24,w4,w1,w0,w3,w49],[w4,w1,w0,w3,w49,w254],[w119,w4,w1,w0,w3,w49],[w75,w4,w1,w138,w0,w3,w2],[w4,w1,w0,w3,w398,w2],[w199,w4,w1,w0,w3,w2],[w399,w35,w1,w0,w3,w2],[w9,w4,w1,w0,w226,w3],[w95,w4,w1,w0,w10,w2],[w7,w95,w4,w1,w0,w2],[w101,w4,w1,w0,w3],[w209,w1,w0,w3,w2],[w168,w1,w0,w3,w2],[w4,w1,w0,w3,w291,w16],[w4,w36,w0,w3,w16],[w9,w4,w1,w0,w139,w3],[w9,w101,w4,w1,w0,w3],[w56,w9,w4,w19,w1,w0,w3],[w4,w92,w1,w0,w34,w3,w2],[w9,w4,w210,w1,w0,w3,w2],[w9,w4,w92,w1,w0,w3,w18],[w9,w4,w92,w1,w0,w10],[w108,w4,w1,w0,w34,w3,w2],[w9,w154,w4,w1,w0,w3,w2],[w9,w108,w4,w1,w0,w3,w18],[w9,w108,w4,w1,w0,w10],[w9,w265,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_21 : LevelN true s18_T 6 s18_d_6_21 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 1066 [1966748242169450773,2310384134541870960,13022581267847842570,3076557190965437076,4760435941146951714,12698931129965152322,11794927935397343420,13277773039825060000,2387494190175149898,2455061993284651803,2788329856598843650,13419358762660030870,9530779961841951270,208331142798106654,9802941254743884356,8897752954548456315,2860484413597094623,15820090920440724347,12732877550591168735,307406967812567728,13155491394850892676,16072972186734519476,830085089730411584,12333999960663722762,13450980149338234795,12360317928431354026,3311028492944771243,795953010671921803,6560361594589228536,9766182601743184056,818348365576779192,12878214143877516151,8587004891754474370,1523024901190493114,4937146593857084593,13598658515532726964,13261843622727807436,13003936482283534768,13092721545954308786,12948043210318655669,3115131100656184819,2067593806246321182,4263689818169879451,13380396852494999083,13027694677415735984,14666019525856297650,3142310971115233067,9380419451170269986,11173924981443206172,2029764071786807339,13380396852495003179,13027694677415019184,2055940569218908850,2512887843181879083,12878532085879672314,12694252072286204354,6004329926111780723,2358123375604644507,818260245548278283,13243803033545587355,12732438896088143152,13095536089562985136,3310340037811155125,16842544212396400578,10448953536524020528,8264175685254316385,1974973879029924103,412226393498744347,12718174694323257463,7039608388026305440,16179181693281267879,10537842644726783505,5035572137509667304,16085628881049086046,11053487604546878243,10849281317830794758,12805234658747080464,1018903249045044724,79680168868712734,122125072747666177,2692222945008459,536051532903230276,80572396951613616,16149486730995631841,16073105035918061185,9833361575939997747,1386528154758275447,1887816969032200680,17455379324054090719,11753823950116614187,4274849266049873164,73097954825735173,13096998450667400052,12876552972941833666,8659062454411459258,3110728126875033479,15075012725084172984,18353103136534425918,3737719596463637309,13898871247896490678,8659062645406776829,3110727524972256391,2174067837533600440,7608270956954435779,16171032085451030635,30935025842]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_22 : List (List Nat) := [[w9,w266,w1,w0,w3,w2],[w9,w4,w1,w0,w34,w10],[w9,w4,w19,w1,w0,w3,w18],[w9,w4,w19,w1,w0,w10],[w4,w19,w1,w37,w0,w3,w2],[w4,w19,w1,w0,w255,w2],[w200,w4,w19,w1,w0,w2],[w4,w19,w1,w0,w3,w18],[w13,w4,w19,w1,w0,w3],[w4,w19,w1,w0,w10,w2],[w7,w4,w19,w1,w0,w2],[w9,w4,w1,w201,w0,w3],[w4,w1,w0,w3,w400,w2],[w401,w4,w1,w0,w3],[w52,w4,w402,w1,w0,w3,w2],[w52,w403,w4,w1,w0,w3,w2],[w404,w4,w1,w37,w0,w3,w2],[w405,w4,w1,w37,w0,w3,w2],[w13,w4,w1,w37,w0,w3],[w47,w50,w1,w0,w3,w2],[w4,w50,w1,w15,w0,w3,w2],[w4,w50,w15,w0,w3,w2],[w13,w171,w4,w1,w0,w3,w2],[w13,w170,w4,w1,w0,w3,w2],[w50,w1,w15,w0,w3,w2],[w50,w15,w0,w3,w2],[w50,w36,w0,w3,w2],[w13,w171,w50,w1,w0,w3,w2],[w13,w170,w50,w1,w0,w3,w2],[w50,w1,w0,w10,w2],[w7,w50,w1,w0,w2],[w47,w4,w1,w15,w0,w3,w2],[w47,w4,w15,w0,w3,w2],[w47,w4,w36,w0,w3,w2],[w13,w4,w1,w169,w0,w3,w2],[w13,w172,w4,w1,w0,w3,w2],[w47,w1,w15,w0,w3,w2],[w47,w15,w0,w3,w2],[w47,w36,w1,w0,w3,w2],[w47,w36,w0,w3,w2],[w13,w47,w1,w169,w0,w3,w2],[w13,w172,w47,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_22 : LevelN true s18_T 6 s18_d_6_22 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 882 [5425459872039719189,7782238852374257947,374888569787071984,17488234001765958320,17319718491069137693,12719077875437826877,588564187890288522,3142197721300666411,3099233193086333620,18244609221954657323,16115618856594007085,3737849919851431874,12360176643740660409,12341843486647921579,5445608944460232651,1025593857426044089,4263601657366723499,1052500546149879451,836330512816220971,16085515482873339435,12878267209414327106,13768594261742861186,16069884375976698547,12948887054348847170,16085536297602188290,8614310697062237731,1973333354236981291,55219608061079990,3148928689894033272,8108086483257930719,12817292006854787767,4465894086693366530,3099007267147659987,15289141201860959072,195748804602329088,137125927711322155,8773821195187565232,6028766931303564359,13224691262184221267,12878776557493771173,4260020312625690480,11664919674078575595,16967227291676566046,555485609149839285,1041139658927077182,4463386218070917855,16481399702862011619,16117374837015124896,3676794796849413939,17572006750496893696,12701240950775365046,4890665461731284919,2207294044617176017,11664953585398116832,17777170750795538462,3752109241501221949,15223256500348861941,2710129308311240179,13020383582428981854,4419225238044213684,2162266848724403167,210083832213184994,3017726373356511713,16098981101120449118,11250311485923136323,7125170992132862943,3111426461423812123,13021227799387184667,12805054124003733937,5425460185497121204,14558516960785287963,13457691801514653630,4234502947274222761,2171121479333978796,16135304558541515194,2207294349991921475,2171979028714529248,7710462216198924728,12729901397884133918,5095739291971133474,4890681951494761253,18359279984971575878,12227871531644199997,7608301751331890146,16135399374577508832,2164730156457798467,210083832213184994,4479563350483351219,12694272987580963254,11538269721923821090,768597841909245616,12889489779491725854,18317229313056857634,428522745948247101,10172231580418774706]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_23 : List (List Nat) := [[w47,w1,w0,w10,w2],[w7,w47,w1,w0,w2],[w4,w36,w1,w15,w0,w3,w2],[w4,w36,w15,w0,w3,w2],[w13,w109,w4,w15,w0,w3,w2],[w13,w4,w15,w157,w0,w3,w2],[w13,w163,w4,w15,w0,w3,w2],[w13,w105,w4,w15,w0,w3,w2],[w109,w4,w1,w15,w0,w3,w2],[w105,w4,w1,w15,w0,w3,w2],[w4,w1,w15,w0,w10,w2],[w7,w4,w1,w15,w0,w2],[w109,w4,w15,w0,w3,w2],[w4,w15,w157,w0,w3,w2],[w163,w4,w15,w0,w3,w2],[w105,w4,w15,w0,w3,w2],[w4,w15,w0,w10,w2],[w7,w4,w15,w0,w2],[w13,w406,w4,w36,w0,w3,w2],[w13,w4,w36,w407,w0,w3,w2],[w13,w408,w4,w36,w0,w3,w2],[w13,w409,w4,w36,w0,w3,w2],[w7,w4,w36,w1,w0,w2],[w4,w36,w0,w256,w2],[w410,w4,w36,w0,w2],[w4,w36,w0,w10,w2],[w7,w4,w36,w0,w2],[w411,w4,w1,w0,w3,w2],[w4,w412,w1,w0,w3,w2],[w4,w1,w413,w0,w3,w2],[w4,w107,w1,w0,w3,w2],[w161,w4,w1,w0,w3,w2],[w292,w4,w1,w0,w3,w2],[w4,w1,w0,w293,w3,w2],[w7,w208,w1,w0,w2],[w7,w414,w1,w0,w2],[w7,w4,w107,w1,w0,w2],[w7,w161,w4,w1,w0,w2],[w7,w415,w1,w0,w2],[w7,w416,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_23 : LevelN true s18_T 6 s18_d_6_23 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 921 [16149452973567751910,2204114414930387634,13360375343008341654,8259781901918234980,17023021937697405595,13446523502906665789,4765981596239011497,153688310542273192,17011289856872215050,8376118968211141227,7776630505178371825,4890695053109832347,1043519900859150360,17849308467416933331,11652531187143662374,9417074297532973754,3132095235768039543,9273668860768201376,13118438135102738346,8659870818643221345,17023022181619560455,12682904678122917666,589407290322828994,4466519558415297451,4746648034438016212,13437371876266980310,8911457265415596473,11203732799927253996,8897752768533134094,13456106437313592300,13430844749624821687,17040473284517013945,15626007138688687995,14140739071997394424,193794070905084891,3101267289597930014,12381589422352277598,12271757717198331819,17504483570018722784,2387988283856165857,2206742287121257067,13270713006466743659,7532317842743197884,9835870640983356955,9262359278339522679,16073879234435121160,2198852298214347362,5201115179276417579,5035483009717299272,16149490355354593918,2173840599206395521,12252090250032968376,4470561537349394048,45038953359214760,13093161159596660026,9512799783165997232,194792826830402864,313944839509719899,6004175746585865079,13093102159619859426,5997440794523709616,12973475536976558931,13095536089462324412,4286155413461126053,4903087434252889803,4700534780046543707,4661423673345035140,135819889767811931,13237122969844695200,13095547098932231356,11055418685752979632,17972061361435729558,18066493231198508349,13351795614227825213,13022663322996657041,5425460488713658804,12805055019990600475,12733343808084423620,14672107236093898988,16076550742919214606,9643015313384846419,8609953111315319563,13599950285910135775,1953269766331350192,16115975928327217334,10817248867681957474,7257948369976419934,5412096002925136233,13022522899654480313,13021227812268585441,16188756971823937937,41123]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_24 : List (List Nat) := [[w7,w4,w417,w1,w0,w2],[w7,w292,w4,w1,w0,w2],[w7,w4,w1,w0,w293,w2],[w7,w418,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_24 : LevelN true s18_T 6 s18_d_6_24 := levelStep_fast (nl := 762) (nx := s18_x_5) (decHints s18_P 118 [3354258685545728779,49742490157932982,12733937441229469576,11969190579447574716,765621243982056202,13596380059986357424,13452746549819982284,14661621109978348732,7532494130346929015,8611085487962463003,7652252715]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := ((((s18_d_6_0 ++ (s18_d_6_1 ++ s18_d_6_2)) ++ (s18_d_6_3 ++ (s18_d_6_4 ++ s18_d_6_5))) ++ ((s18_d_6_6 ++ (s18_d_6_7 ++ s18_d_6_8)) ++ (s18_d_6_9 ++ (s18_d_6_10 ++ s18_d_6_11)))) ++ (((s18_d_6_12 ++ (s18_d_6_13 ++ s18_d_6_14)) ++ (s18_d_6_15 ++ (s18_d_6_16 ++ s18_d_6_17))) ++ ((s18_d_6_18 ++ (s18_d_6_19 ++ s18_d_6_20)) ++ ((s18_d_6_21 ++ s18_d_6_22) ++ (s18_d_6_23 ++ s18_d_6_24)))))
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_l_6_0 (LevelN_append s18_l_6_1 s18_l_6_2)) (LevelN_append s18_l_6_3 (LevelN_append s18_l_6_4 s18_l_6_5))) (LevelN_append (LevelN_append s18_l_6_6 (LevelN_append s18_l_6_7 s18_l_6_8)) (LevelN_append s18_l_6_9 (LevelN_append s18_l_6_10 s18_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s18_l_6_12 (LevelN_append s18_l_6_13 s18_l_6_14)) (LevelN_append s18_l_6_15 (LevelN_append s18_l_6_16 s18_l_6_17))) (LevelN_append (LevelN_append s18_l_6_18 (LevelN_append s18_l_6_19 s18_l_6_20)) (LevelN_append (LevelN_append s18_l_6_21 s18_l_6_22) (LevelN_append s18_l_6_23 s18_l_6_24)))))
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 1079 = s18_d_6.length := by decide +kernel
def s18_d_7_0 : List (List Nat) := [[w4,w1,w0,w419,w3,w2],[w28,w4,w1,w0,w3,w2],[w93,w4,w1,w0,w3,w2],[w23,w1,w26,w0,w3,w2],[w6,w23,w1,w0,w3,w2],[w23,w1,w0,w3,w73,w2],[w66,w23,w1,w0,w3,w2],[w23,w4,w1,w0,w20,w3,w2],[w8,w23,w4,w1,w0,w3,w2],[w23,w4,w1,w0,w3,w2,w16],[w9,w23,w4,w1,w0,w3,w2],[w23,w4,w1,w30,w0,w3,w2],[w23,w4,w1,w0,w3,w2,w18],[w24,w23,w4,w1,w0,w3,w2],[w13,w23,w4,w1,w0,w3,w2],[w23,w4,w1,w0,w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_0 : LevelN true s18_T 7 s18_d_7_0 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 955 [4775045087315044579,5064666952008619044,12889868254821167168,8246656458082618149,3837018379611907618,3689943171625710915,3115184038236362166,1095267173443270415,2260306869165592120,17610363425192473674,1097583743230735584,13976554156450332927,3130764002741844329,6121150741854991687,18006336206136907190,5279994788346061585,12877648833722627142,11321815705557082610,16411386642926057830,4918809845267923186,2187112613675373301,9723832061849987478,3843001304653887849,3698358127844480307,12912747240087565091,10853130977709929265,213587777582742377,4116059390477531497,6778448860692034395,16529730610205168357,16587666548163017425,6796306999637534098,3329618306114346799,11054614370443999775,10851229147578878678,6864065559353444431,4724544309351994876,9318320723127811396,11053033826839052733,13154884012673394166,4266405639862144835,6697905719109837892,4632031672372839444,4700492557719967311,4905678901992178747,4807439239755133956,13566022902049988572,4977943502510737425,10366402668823613279,7908858164261274552,5713466233396488552,17560902968580192187,4702961535498669827,3132051541145370692,5603633351657014337,16409867028421087988,4264961639568850608,17560575094701108011,4263632501651127024,4274851985040326175,14936983883014714293,4295373469279730502,15842281387122703324,11212736082175966139,3611653037891633850,16130852864883803100,12895173241047070608,6004384886218350127,12857580965693605340,15879953737104735683,4265880487804573334,4265810134120042299,4270458972490937685,15869390118135772731,13383074260905037371,2178575891942550441,17131943386689025823,14035765080223593248,4162827889574911017,4581559535670619971,14101815628315608129,5736497588237680873,8618811794845774324,1052982467913497031,14100893067261959439,1958625549114786749,3343279242571327078,15128354653524321883,9750168262044182630,15908105754973038110,2523164636]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_1 : List (List Nat) := [[w7,w23,w4,w1,w0,w2],[w5,w1,w26,w0,w3,w2],[w4,w1,w26,w0,w20,w3,w2],[w8,w4,w1,w26,w0,w3,w2],[w4,w1,w26,w0,w3,w2,w16],[w9,w4,w1,w26,w0,w3,w2],[w4,w1,w33,w0,w3,w2],[w267,w4,w1,w0,w3,w2],[w4,w1,w131,w0,w3,w2],[w4,w1,w26,w30,w0,w3,w2],[w4,w1,w26,w0,w3,w2,w18],[w24,w4,w1,w26,w0,w3,w2],[w13,w4,w1,w26,w0,w3,w2],[w4,w1,w26,w0,w10,w2],[w7,w4,w1,w26,w0,w2],[w4,w1,w0,w228,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_1 : LevelN true s18_T 7 s18_d_7_1 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 1046 [10817248926174384310,10811337629859178078,17983640180540965369,10868023082691958337,14445568934520617321,4580122183895584653,2590042804232336430,5921975601871789745,6437146166849524543,13157659182043582293,10850982817281280510,8876915872545116831,8869755989412369235,3540412627952801713,12328693397443466107,8924843180672687537,4014208185846692795,8887032882480748467,15815440655168455731,1475844848111337793,1787684013968396667,4732116695746980632,6015455976818479903,12788887343017840979,17487787078220618999,8311203425911510857,17849945351759024467,1980294900955723865,8887098724618582377,8453631928811223859,5087218989430438707,1707164575574791188,1851402765435226036,9916885798227194545,3667499055405756379,16515810225242321727,17829490801159615516,17373502738925859206,17633195308421345692,13506043542825012137,14949337515565692341,14335997428534194874,13398696865545040687,3624926410844085067,2716327345112949795,176328827304194571,5411302749497533157,13410347904062722481,6139221730117595572,3654420296568755509,12775337417688427377,2500111505708493585,13020105215192112939,1966748243045233072,3119617176543895083,13057396496406552379,13166190477150764734,4274678009733075634,3132020073824926498,13541106831708318699,13536619211719175147,13498224571784929054,13237340778541071797,13455386498844051195,14968675620923091385,13541017539570259804,10501187130538900459,12985377373322722198,8554329018842019774,16995730392736028139,16941256165400950507,4268056659720092603,13419322723645996011,13478969306681944505,14934849437185000206,7719538576529881022,17779860444344048322,16999797314555739149,12401207940140179356,13991504927578365084,13741247116445719466,9687048240984997563,12805452719505415014,10212024724915695201,13288428944864949979,1990839231242282749,3106176843958826523,7039607920097605403,1953169217104361023,13351929045004171595,5446176520386425264,1988693250594157753,13338300872074664779,12338905930243216561,8019692384262269756,3119669746299351485,13526349597646305051,6788375869927978235,3882474798571459298,6566444017653310003,2649437053809154]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_2 : List (List Nat) := [[w4,w1,w117,w0,w3,w2],[w4,w1,w420,w0,w3,w2],[w32,w22,w1,w0,w3,w2],[w32,w6,w1,w0,w3,w2],[w32,w4,w1,w0,w20,w3,w2],[w32,w8,w4,w1,w0,w3,w2],[w32,w4,w1,w0,w3,w2,w16],[w32,w9,w4,w1,w0,w3,w2],[w32,w4,w1,w30,w0,w3,w2],[w32,w4,w1,w0,w3,w2,w18],[w24,w32,w4,w1,w0,w3,w2],[w13,w32,w4,w1,w0,w3,w2],[w32,w4,w1,w0,w10,w2],[w7,w32,w4,w1,w0,w2],[w4,w1,w0,w421,w3,w2],[w4,w39,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_2 : LevelN true s18_T 7 s18_d_7_2 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 962 [6787309695534306019,12768615207442403649,8174333881473895189,4264079762581447345,15050914083423637727,5868610541281422901,7858202049654116721,7148157160815007153,3655068207634626201,3545198099234033491,16536388743652913502,18283963986033942085,5995755558918522389,1383470620619252531,5995209080597320499,13622812413449068894,12652475710218231611,12903114345028850752,1707292059833279799,4013582290553733499,4934563878865802549,12383627782991341974,1460596959534725043,12788842028445341617,1707769935659470871,1502931083256763972,13668841671943600961,12797849223499420746,3852040800952612626,4013582221834523959,8881451938753090869,16103600386060695473,7473349233343168736,3852040801816656233,1733911905854362935,6130262310261010843,13236500946473924533,12975086104893364579,13300253091908399431,220697458197455802,11212735682767301395,5982452540778181306,4268140619760352083,4268246120934369686,15833455472194286431,8267091158745800482,15786088074135155383,13622813681040211377,13032251142245268915,15824764240800742215,4268178491526985230,5995200887374721847,10643759895129076789,16937541061367446425,8587143729670464059,1070500171043715883,4161908871982347058,17596580059443945267,3096148743825366541,11257657018231282452,11215037153859644430,1581020491717720731,12948516366554554268,1958613591724503997,3343279345650542182,7511549764311606875,16635045471620931374,2191352905808731011,822300810523030367,16599870862176336281,1007000959614394001,17503629975448295005,4365841862660560617,12658452708826234027,3811491027839991217,4774981404716258610,295905744637870627,801836839431656708,5449832905324897714,6004797109219379995,17934785025766645582,12624748988413728090,13092444969308535590,17488521552788238516,4806450069844209421,17589728310504745716,5425460271167852301,16076596074192517915,170375744108784]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_3 : List (List Nat) := [[w4,w94,w1,w0,w3,w2],[w22,w5,w1,w0,w3,w2],[w59,w22,w1,w0,w3,w2],[w22,w51,w1,w0,w3,w2],[w22,w4,w1,w0,w20,w3,w2],[w8,w22,w4,w1,w0,w3,w2],[w22,w4,w1,w0,w3,w2,w16],[w9,w22,w4,w1,w0,w3,w2],[w22,w4,w1,w30,w0,w3,w2],[w22,w4,w1,w0,w3,w2,w18],[w24,w22,w4,w1,w0,w3,w2],[w13,w22,w4,w1,w0,w3,w2],[w22,w4,w1,w0,w10,w2],[w7,w22,w4,w1,w0,w2],[w4,w1,w17,w0,w3,w2],[w12,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_3 : LevelN true s18_T 7 s18_d_7_3 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 1030 [5468965291305555253,3107733002506695347,813844332398113458,17356667721812216651,12988861035836399436,12876271497797350466,3106106115682668018,3833324908129334143,10760550819320648990,3723057787485644117,16090010397212410335,16939268640089190657,10861258709039931793,8500093491347450729,6787403154505070953,3338067940644041499,9303968117503514031,1953269316054004097,1953270160437737686,1005117584761467318,16394777428904633615,14119157442955949045,10848357526065501169,7590806785556712809,17612157729383933945,17356662168103473015,3836573413425812556,13036588595605411093,13513040345621421902,13645711958329999291,11053035162476565303,2613236326828064438,5616234202514604980,5671189989352715284,4630898109361465332,12982601503159415007,9301061188811273467,12102387516980277691,13741942321338627140,10500260943074361019,16090536694285843350,13023061370876705664,4919788343882876158,5208489869893977153,10196461470871726967,1510446697275495921,4268264466717471208,12879931017421083317,8267091158760563634,4517961395617378999,16973377665847178549,13157654364680232436,9207608058329348814,13437318707894348733,17490775302692645305,13075488739721342733,13069405499981036475,3835857126518094779,2158556031540222901,1061632060289706850,16999764487497169846,9130892242670499159,12984980902532830699,5674176135668309502,13180792260669652660,12835509346389180081,12948613582028512163,16986393555704329150,12439538060231621406,12408924140447932895,15140526025426728277,2161516655278957023,16999797314555692035,12154972044053490860,3147021608761858971,12422600540124126251,16939433683554504108,2530443762161413051,1016583032190406171,13093686069472850143,9163447671501320673,1978758668324288099,9180054996926968246,1953262512910328245,13527827438284193414,800315938578832891,1966829153172409163,13351929043828165403,5412088241181548980,5412089753010024523,5412087788444170059,5412079606333087641,9970833998871226361,13654652515147025279,8432030708530107,3683367127032395747,16103490955291597027,1708607942851892529,1446354042710253435,13165629246476475237,17769342345962813362,16098453180548612893,3761415199175121457,812253581823726718,3653673240416174260,16435292086731682867,10868063272012291570,17312364642968919913,39711157094138]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_4 : List (List Nat) := [[w4,w1,w0,w21,w2],[w25,w4,w1,w0,w3,w2],[w5,w1,w0,w77,w3,w2],[w6,w5,w1,w0,w3,w2],[w6,w5,w1,w3,w2],[w5,w1,w0,w3,w73,w2],[w5,w1,w0,w3,w2,w227],[w66,w5,w1,w0,w3,w2],[w5,w4,w11,w1,w0,w3,w2],[w5,w4,w1,w0,w20,w3,w2],[w44,w5,w4,w1,w0,w3,w2],[w8,w5,w4,w1,w0,w3,w2],[w5,w4,w35,w1,w0,w3,w2],[w5,w4,w1,w0,w3,w2,w16],[w56,w5,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_4 : LevelN true s18_T 7 s18_d_7_4 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 1007 [3755424721338757859,2158422547957330659,2164951717916041044,836425012247388059,836460196740963102,5634059423157338591,12974355766536483883,6582902993852592210,6788532171879190713,3480788014642115711,10810079397458075422,7111940366314515305,13115135083078682265,2158688031780607634,16520643746688656181,3675220289472765426,6126396967978622499,2158725095309595909,6166929226255914341,3712406407367447909,17632123687735074291,3473181111404934173,12763358716372311859,7356894979543862259,17306192194912295314,7780365674954355259,13769220518305485651,7052521128570961687,6570247950691282485,1593906623690388315,7389029021644641878,12590634243377686121,3843353161359057715,10448634067284800830,17502525397881913697,7074680377233217211,17695458143654418064,7052449357830002205,6148070292286559578,3557340495868154511,10514515429680341843,17734619638587785569,4837681966162236957,16075234194209591635,16113153243936265265,2157231611114337345,16235849474081231860,1159309027651424802,78356805961625890,2071382178794529247,12930361265274428914,8881702586135551475,4746701476776252539,18145635930114525861,5932123655505060421,16078165138264445731,2317425411328451185,2536202918553586208,7102777023879533141,12013388569405161986,2441265495046242783,1306326473432441122,6130898496933371938,13065986315025363764,17294867763907666739,5989215430665991965,12950120258222701435,270154659391610362,2444113104272170480,268593010982206226,8205518869965708976,1416133530554216713,4689990896181330963,3136874850944778516,5860048780146191223,1635205884916335585,1207353451502247440,4615188923811754256,4746683766193552251,848777900081269176,13562369757833941471,2160537529954541040,14609602956707758400,5981713047542956747,2315378025606217808,10850866953143054349,9183366766162022800,3554770919372304753,1612598252406968595,16112590293979709696,4472205308482664769,76578883317207312,273]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_5 : List (List Nat) := [[w9,w5,w4,w1,w0,w3,w2],[w5,w4,w1,w30,w0,w3,w2],[w5,w4,w1,w0,w3,w2,w18],[w24,w5,w4,w1,w0,w3,w2],[w13,w5,w4,w1,w0,w3,w2],[w5,w4,w1,w0,w10,w2],[w7,w5,w4,w1,w0,w2],[w5,w1,w17,w0,w3,w2],[w12,w5,w1,w0,w3,w2],[w6,w1,w0,w3,w2],[w5,w1,w0,w3,w21,w2],[w5,w1,w0,w21,w2],[w74,w5,w1,w0,w2],[w5,w1,w0,w3,w2,w159],[w25,w5,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_5 : LevelN true s18_T 7 s18_d_7_5 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 992 [1737809740838155051,16083212107657186347,12683034599760417409,2157866464918904307,78418709070166872,4667900963623472192,868802256137171423,3110593674761908920,10308741449465868044,3409639430196209,9808267700647035275,16094924015008866140,16085594658749688705,13043892598487399985,12283404228999683,16950400261896255351,12835347255474017027,80513095811841795,144152737253163953,11726224430319587872,2652751030642014797,2692955807348982239,2530462145900100386,2554068008370917971,11734161754894638576,660096626309849602,3675834864463000434,1045361862034916688,4259884493874159617,12950667734011558875,8074032997146566137,4317609698366864247,4317724708560838891,598387732454922,5932686785948547522,1809867134577292069,171860411209871650,11311628056614902818,11243078271752641698,13774754388284916127,153834999494221476,7387705089516103178,2189754232513869339,7377659759495109467,17430802370696472175,7052468106377674587,16077408389722217981,17978896440572709745,13156819952657147933,6969614631062968720,10851738204476991849,11034977944776941049,11500331672163423819,13806231100667697506,2159922464221961718,16111379108661944294,4481610185591229553,16083296679439471071,2159073460141044529,10851737730562354041,7762268394776128361,17527846855004426719,7376493627292416285,11664315467001389545,7107206990231792384,2158528101542131353,10851319808044162906,5845168267005043167,2880792891363008991,16121230738771253601,16869918650872695969,17524371342690743091,12817084219941452317,2157675149903650577,12816987361496915771,12817098433054318069,18064465437675395432,11363108992766163741,6796832468162961302,17366191413815669281,9014834401538874168,11664092411240061771,16385000163366974271,7377953780939890161,2159676585176623465,7595714846449065804,12016131196441682478,7594873710182818611,2158122186952292710,16103779292309959476,11054861401475381441,15861111372281290230,16139808109562347999,16096658774371987665,7164440658220323793,2159873414941731177,12020634201307210589,11321478618560667130,12452980448000922079,3677720176568947167,1067879975435723488,11052081834233942495,6959909024812920326,2170155137104440582,16275932216229560803,2157965152949771762,16077886235093360462,10869013417854301921,3919488333992026009,16421283071647670110,16275728257447572230,10019350144055941482,17294050196353507807,16111240509428657693,241]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_6 : List (List Nat) := [[w5,w11,w1,w0,w3,w2],[w5,w1,w0,w20,w3,w2],[w44,w5,w1,w0,w3,w2],[w8,w5,w1,w0,w3,w2],[w5,w1,w0,w3,w60,w2],[w75,w5,w1,w0,w3,w2],[w5,w35,w1,w0,w3,w2],[w5,w1,w0,w3,w2,w16],[w56,w5,w1,w0,w3,w2],[w9,w5,w1,w0,w3,w2],[w5,w1,w0,w3,w147,w2],[w83,w5,w1,w0,w3,w2],[w5,w1,w30,w0,w3,w2],[w5,w1,w0,w3,w2,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_6 : LevelN true s18_T 7 s18_d_7_6 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 980 [17776078499585420081,11606105122314873117,2160157152100139487,4261014247531637613,10660547586990404047,7882972665698644447,2157363988075060721,17428689738870489487,2158032491184594427,117529073407435503,3395760483194499088,11538272797642120967,10511328138652484319,16078423457726856151,10096501530554213634,2158032491172989610,2440984682220937967,2315448489512937118,207007450520366754,2477580763557327400,11678421757634683394,17501584133076033018,6782438743112589357,4262643523444206112,11731627387314647989,16085567676791926262,16153845627222887426,16085618848087269179,17001298854707852209,16114929233498480122,14932720433081071569,17306764001398432289,16077288900332098271,1359983742007026194,7594497096710748675,7607540084889663897,17306764545895262611,7002526442887669462,1359971460933127052,12110988263596593815,10461291946745620889,7004946357569522073,11068179785654114582,16112069332060641681,7358343656705489938,84989644308387433,12817576529308850529,15469603996858489192,7710776049601713814,13443772013795729171,16108086213343305494,30272982258990017,17443011942658605451,10491335520970281517,1450967436579354251,16069355340651749136,131487157629027618,10016113520857505931,16121964304508855007,17636623614436378289,3317413356993563677,16069687908324073951,16081296578393868322,5921653160609183250,2305891251396670432,7196930522723192304,802448913474324176,85570326426038528,436851440189514463,30786364738035600,6637732669665536784,16189629164020416991,16146180421384732689,3665702278208302577,3513548640785477104,2534946873475117056,3311327559923478002,13153733777906917203,17519811290275089304,15644938383997588013,17406284045636198156,931152176913551243,1067879781176041245,16069123974719725451,3312593070300713490,10016516784820060210,13344973839146020864,50434573449756920,10562795741078138895,10850997967937508962,3256910853795570146,10242911914983350062,2459011123356275232,11140097217855185440,11068327887137827481,7594923180961655146,12684589120515909993,17522937301647107688,4267756529514879586,13764411134713639391,2160104925298211329,16172177703757340877,12157671712388820466,3036031606243894496,14990795005977698858,13775017982898609652,2441138605727394338,2823512062479581919,16080158403657329182,3034901969013449282,2797406083210944546,35340112832814]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_7 : List (List Nat) := [[w24,w5,w1,w0,w3,w2],[w13,w5,w1,w0,w3,w2],[w5,w1,w0,w10,w2],[w5,w1,w0,w3,w2,w148],[w7,w5,w1,w0,w3,w2],[w7,w5,w1,w0,w2],[w8,w4,w1,w0,w77,w3,w2],[w4,w213,w1,w0,w3,w2],[w173,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w77,w3,w2],[w4,w1,w0,w422,w3,w2],[w4,w1,w0,w77,w10,w2],[w7,w4,w1,w0,w77,w2],[w5,w1,w0,w3,w2],[w4,w1,w176,w0,w3,w2],[w4,w275,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_7 : LevelN true s18_T 7 s18_d_7_7 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 909 [3310145933620604976,477381990768705620,2480745248838573968,842700051302970290,12813268070298158015,1072383575184236451,17875595749310399199,3665824724455977261,2450134162131255343,3310676327148307167,18177336366688559012,13844736105139852333,13775580934179528185,2441138614317328932,9090853256955030046,12817077009454739104,16442068740494810109,207163512517455206,16097790133518858914,18028717492945225250,11574364130670719789,13373836495037623661,7607540097019713124,17950792420566894995,7608291907582100781,6946285213060800672,2203138105926430358,3312847385871882550,11044284209356708149,7595712994842582633,16116747190514837865,39245289058296850,7395086536285804171,6137836265767791981,16111155837267680761,10441270636554786642,16099241332879958495,16073098550560159073,514218847229707266,1306981989580221936,2163585348639073202,4774416070417130017,144856817302905089,5899555341071503522,6579693309105851988,5136148966203408564,12833926606640792619,17632072718954274852,18164518349150987565,1202754763280691762,16090887678254559579,1226352518080910673,3310622922792182193,6141875110817778613,1536056307174473987,11055865253464301397,1243349254094721302,1688878110411391248,16502003776915107948,292771470394086706,72368844700320784,2316171938255352432,813756575949464066,5412001847925103387,3322362014905801568,9345508105094620797,439975536364563995,11969190252197895982,12689836851003242014,1953318355112237937,834495565239241625,1016488926583147291,13020392028399964601,11536975098421753009,12805055054333561610,11572441112072025268,3797017495507848096,10859852307797783870,2756816430939955049,4818735700891410473,2417923251150913087,1706881856891353886,10428466947803129124,13238057337915553291,10476181295250707042,10245972818523250582,4662451912389710916,4912098189991326731,2314895452799004226,232699554182]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_8 : List (List Nat) := [[w4,w1,w0,w423,w3,w2],[w57,w6,w1,w0,w3,w2],[w57,w4,w11,w1,w0,w3,w2],[w57,w8,w4,w1,w0,w3,w2],[w57,w4,w35,w1,w0,w3,w2],[w57,w9,w4,w1,w0,w3,w2],[w57,w4,w1,w0,w10,w2],[w7,w57,w4,w1,w0,w2],[w4,w1,w45,w0,w3,w2],[w27,w4,w1,w0,w3,w2],[w4,w40,w1,w0,w3,w2],[w59,w6,w1,w0,w3,w2],[w6,w51,w1,w0,w3,w2],[w145,w6,w1,w0,w3,w2],[w6,w4,w1,w0,w20,w3,w2],[w8,w6,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_8 : LevelN true s18_T 7 s18_d_7_8 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 984 [288267759813592803,5941057602550694912,13124054601263633008,10404216031713758101,16083255121002311830,3797435343204200546,3595283395157105459,72446344918590771,1309686713925920226,2894163249111585503,1302140703592493088,16069142542291114385,1234162361512633442,3036028851755283378,11052416378482991144,720613466064428550,7124430952073453328,11205259412266627381,2467427595906936960,3472276481203640592,12695708247351766512,4646382357124481714,240151442928285713,10821569938728296990,282579052882326,7410222389858791516,7040929856370171750,6946634639732827739,17501021557854464638,822300688756680237,16599870862176336281,2751129374130305425,8761273246506940822,7593120196053043574,3811476439327353353,14868161238807041361,4693092629748773601,1250611674106671409,17416744334248735089,17419187647344789037,6873301494994298413,4918567708103298643,4919536128395336515,2158725342195042119,2184372122812802421,13020387988950872804,3311116453808042420,5412002397682851655,17678039409814303455,6127962602886849873,12975629977383807809,13021509280697708594,17366255464659072176,8277335855953184557,12689819160996948761,17487954200333512706,3687123299727030061,3684845077674013493,1959964908566294963,6175936314734772965,3310533970016444702,4297478696982262215,16516165146320247658,6149452343257017842,2536392128514093875,3689771030226531123,99520349637784347,17811162710140350385,16083257187567008105,3473174933082943874,9014832281405049630,72346650490889523,7052753109445075345,17443026371115783824,2513291173030881053,5990722446358093967,2387507105333123666,729618500739410466,4275397327766926673,1234605577776484659,4765796724981328278,1257312716715122449,1761715664472158523,12770829897924819758,5827441383302041619,3311696996501156789,104]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_9 : List (List Nat) := [[w6,w4,w1,w0,w3,w2,w16],[w9,w6,w4,w1,w0,w3,w2],[w6,w4,w1,w30,w0,w3,w2],[w6,w4,w1,w0,w3,w2,w18],[w24,w6,w4,w1,w0,w3,w2],[w13,w6,w4,w1,w0,w3,w2],[w6,w4,w1,w0,w10,w2],[w7,w6,w4,w1,w0,w2],[w6,w1,w45,w0,w3,w2],[w6,w27,w1,w0,w3,w2],[w6,w1,w0,w3,w110,w2],[w6,w1,w0,w3,w2,w221],[w6,w40,w1,w0,w3,w2],[w6,w11,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_9 : LevelN true s18_T 7 s18_d_7_9 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 995 [8149291773747860497,6300906798289191287,8930688739590472023,1157456383928815633,1225349990601282307,9430271340366921985,1230802758914826248,1349534933068210005,17677003553567494443,10825283766385358893,1851274202154393961,10317204355043258648,18095376861995568113,9430476244380553473,17784577351694022349,17563021357747407149,3473811567559386925,4285016761328967739,373867710791266992,2315341706087968821,12698761243270561466,2306406105843589123,11726026725425789874,3456545642363973662,3166799902999968699,3829522247943365154,16078444968079074610,2457599846557688210,231710003862457129,17380241229534670933,6959390759616260397,5129023546734010907,4285016761328967739,4317610549268917744,3317529958733200368,2160252277492674594,2464354456647709384,2454781038312067807,14799637255890821778,535962039413583354,17482037850248236303,9430293391207440971,4120213263696977668,9286913238476135178,2169428121465762278,13199472927897492343,1953429698807268086,7666845221039488870,8277442074901591579,18061617799505228223,3310282485152503853,1976942659623579784,12805055017409709595,13022522377048994992,5446181583666132145,1966748254956393657,17632913876618005323,1978404811738539821,12651932679295644855,13069973248447656368,5411928370760488113,14304240558586665737,5854206588296753155,17501426128330380565,12759033237806868781,3310445897373651220,17911623976326208377,1997678463944726829,15649433324260987615,6292055544439329109,6195033296572329461,1490992730263917333,733507369665895185,13020387976116302561,3311169230416507316,5434206416533643082,10583228603273530139,2184726656766547294,1951379914643861921,17373509748600279323,16263819737483549229,12262733316908849953,5408290212228584794,6127117622955413019,72077047204155408,11736100322200494815,216856685672968636,12805068147744944562,13021234527070782641,3341287052295844273,9592092572203822672,18027341621419640037,2314920238305697787,12818565816365801403,12757340882589798833,16139513149555546900,12889022534194934450,3310622571827687427,17632069405849608027,17717496633304906541,2170382150747414828,16248172846699962187,18064746375709646593,1229586130246220589,11586405018644785706,1010088915679]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_10 : List (List Nat) := [[w6,w1,w0,w20,w3,w2],[w44,w6,w1,w0,w3,w2],[w8,w6,w1,w0,w3,w2],[w6,w1,w0,w3,w60,w2],[w75,w6,w1,w0,w3,w2],[w6,w35,w1,w0,w3,w2],[w6,w1,w0,w3,w2,w16],[w56,w6,w1,w0,w3,w2],[w9,w6,w1,w0,w3,w2],[w6,w1,w0,w3,w147,w2],[w83,w6,w1,w0,w3,w2],[w6,w1,w30,w0,w3,w2],[w6,w1,w0,w3,w2,w18],[w24,w6,w1,w0,w3,w2],[w13,w6,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_10 : LevelN true s18_T 7 s18_d_7_10 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 893 [17508638494284521953,16290083908670816301,2170752724685220851,2644213431353224746,1306095165796130850,2460289079999595231,2387436676759822875,16887977301540480481,2460393919800365314,12949169179610292497,16077289656239725476,1626607680551252674,17417091838046252529,1228125836526324269,7341176593191458,3036341903080742657,16077893288119714015,11253925959404857282,5411947522641543903,5425519561163452849,1246421712691205297,12807161954218742043,3311473737408942527,3313236610953849292,5445337371443796700,5444934737649131339,2288636910149755217,12759211074757980434,3310674785254514196,71522398512537405,16118297001953714459,5857935966179403218,3162039508231344401,1230803286583275809,2242247798157152539,35234948329831174,1187806938798415867,3310163324160287455,11325972868594946331,3310427269841628656,4102779333567173052,17322266866730675168,337907418319076653,1521685416108142619,1234510962284696878,18243506710384553456,16214050478274752993,17357681456281280778,1433294473993773,3327581790130069499,13813876727198507743,16108234090013114292,11736100674134021154,14041959835660974875,17298607718364478229,17295197916416159841,16099856252749438509,13322456918471477218,1966695525800588465,5412039381590166299,11653428599924607771,12835787382962971154,5445337528599813665,10715388541560562178,12775387894023541171,13022620893625589985,12806435563264220068,12805055030154605745,12686554085897937572,1957423284003910079,4290010644779441050,13763850383816565471,4264331468823575041,2314881192095121424,11880689055004634608,3036026182807367707,12684951996764004906,13773031167237893627,17486964921034992162,3310955098240357421,279995231408099918,3325857863782278370,16070253056413790795,1000607262701719154,3311465147486175488,4261011979011141870,4319033603871380191,3310955669886263200,15195105757797425227,17302302014094565541,17500744063065456173,14924698207032454640,2644706167178206755,12446029600203610914,2162266739661185759,16081793426003981026,210259805887931874]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_11 : List (List Nat) := [[w6,w1,w0,w10,w2],[w6,w1,w0,w3,w2,w148],[w7,w6,w1,w0,w3,w2],[w7,w6,w1,w0,w2],[w4,w1,w0,w20,w3,w73,w2],[w8,w4,w1,w0,w3,w73,w2],[w4,w222,w1,w0,w3,w2],[w424,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w73,w2,w16],[w4,w1,w279,w0,w3,w2],[w425,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w73,w2,w18],[w24,w4,w1,w0,w3,w73,w2],[w4,w1,w0,w3,w144,w2],[w4,w1,w426,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_11 : LevelN true s18_T 7 s18_d_7_11 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 928 [13792887325049675547,15721485955039599605,12889138503697489691,1980876968382298796,16347798172691059423,11574281459761819126,10714543664010329469,10744263916619963289,10498077668588985163,5411439514664960441,13405529137346835167,12689766219511310596,2016474315218457009,12796163927674500382,13022462563955191284,5425596145970391332,12806435563264220699,12805055030154801588,14042130021510066612,13245566687003529657,13022522912949645327,13365976824486600705,13254902043224682932,11470092864001617396,3311480064533270141,13781823370670030714,66197161408154372,16347785778739987167,5860119500121251336,12254598139895669121,2745607025829028138,1922115835382813013,6147748849641192122,1012161317636289515,6130895946858060779,16938367827804119531,1923390263731820561,12392801930147785707,6004904917676585695,4918568840098800987,12901459114445304543,12818418024541603248,17500877230322893792,5899915672832388605,6148281398315038035,12901505660623069537,1518119281179167536,16230422331001234661,836503892058628273,2168502650760454326,1446969487331245235,18387630728120707870,1854018147917279249,13095541625751927224,278989052755097008,8580893774712369520,6580712531186226453,6796131834554332469,12799624045595063873,6168559242599063731,806341355003818165,5623636282818586038,3827509243380738486,2603980353246550869,6560431102033527775,8246691642093908747,2164857219758351618,819850717443064065,4227361756273323806,11212801085756749114,11721368660082412507,13428497867088735138,16081117368699695285,6293400234917327619,12327290315246032758,12745391135496778187,13067006970034501052,13459868315719214700,13671162373629520553,12878784972410043577,6209995849455546857,17383425848469312398,4692200777504108333,4463825233417092598,7070197182228508928,3476201336710955999,806344128115445291,6146863051316595547,12912764842797649461,8870089171984823093,17418148176004691889,800263190324404285,3106176472158899035,11177383536232609563,8456460088105947]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_12 : List (List Nat) := [[w4,w223,w1,w0,w3,w2],[w4,w1,w0,w280,w3,w2],[w4,w1,w120,w0,w3,w2],[w4,w1,w0,w3,w111,w2],[w59,w4,w11,w1,w0,w3,w2],[w59,w4,w1,w0,w20,w3,w2],[w59,w44,w4,w1,w0,w3,w2],[w59,w8,w4,w1,w0,w3,w2],[w59,w4,w1,w0,w3,w2,w16],[w56,w59,w4,w1,w0,w3,w2],[w59,w4,w1,w0,w3,w2,w18],[w24,w59,w4,w1,w0,w3,w2],[w4,w1,w79,w0,w3,w2],[w164,w4,w1,w0,w3,w2],[w4,w1,w0,w427,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_12 : LevelN true s18_T 7 s18_d_7_12 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 930 [5252071154234111411,13092165344024609348,5136148966147427152,2164857322763052075,836420751635767195,6572356219407567643,17501689868604257075,12699572890111221821,16302480015635783179,2715869635507761329,3594067875102926624,1960010448144374574,1954052833197907509,12804213246873432500,13692032739535216547,12687730798157738464,815350592930788153,804767133632174939,2164853782687161150,3869967685696729827,1431882164343102259,12817442536938356210,1953227109373516609,16190689932042251051,2429432372943446449,13045620918658473515,5623618293950625200,3544809112115184435,12759738048570278977,5860118881497903110,798742094092004113,9312877441975693582,1807033142324439825,2461960996567681496,3612365892282612395,4463078986347060018,1754806623507482657,12733278247687659905,12917356906277942704,4689399792656390929,3680530513381138986,12733288103959156049,16249446032193820080,3581401513113798819,8897785210770404155,4268051267980604340,4701177484691768287,6562213269071025075,9812160286622944011,16117153406503107387,13014131099712866835,8618529667948605449,1961796342929078711,18142893746297205623,13057409436293318445,16334884717223731036,10348017176043699376,818260246179584900,1664954256585722779,12948307498948047639,1773034748404173589,12758719592849424660,16077314205498390386,13383195851146467859,13446519415868619197,12930809913935050610,12293607229982841761,12799682913659736995,818429974287100842,13597272901915642715,1393075982719218097,16193173714294131627,11230740651709938864,13382925345493681119,13419385257538533234,16400873079840681145,3310958840599774709,8869763685151204311,12788862940759200735,2788427257913717426,833369733403500411,11053266250071455158,11462751091737473718,4910124871224385430,4662363908237049332,16364079197921236059,10820863760036474437,17972043310389996393,6788375869927928381,10827284564853015266,12889868254032552041,8246744419012840229,157918802]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_13 : List (List Nat) := [[w86,w4,w1,w0,w3,w2],[w51,w4,w11,w1,w0,w3,w2],[w51,w4,w1,w0,w20,w3,w2],[w44,w51,w4,w1,w0,w3,w2],[w8,w51,w4,w1,w0,w3,w2],[w51,w4,w1,w0,w10,w2],[w7,w51,w4,w1,w0,w2],[w8,w4,w1,w0,w3,w2,w227],[w4,w268,w1,w0,w3,w2],[w269,w4,w1,w0,w3,w2],[w4,w1,w428,w0,w3,w2],[w429,w4,w1,w0,w3,w2],[w214,w4,w1,w0,w2],[w4,w1,w276,w0,w3,w2],[w4,w430,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_13 : LevelN true s18_T 7 s18_d_7_13 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 830 [17598716404334195683,16230396595724571197,10428466893773284319,3831279535735027211,4485148582591807278,3128196596336636720,3098479500339849984,1194084992632897014,4697599812065211203,7729322313420729156,5986147600046766882,12817527188795511123,12787814007874097427,16119014121626669746,3468339591423986723,15149529408335913008,3462212294816742072,12686658842353022256,3747003069361426691,3688801373658245907,1592321608774669649,2053678830945632375,8461914772215915,8931269127930329008,6141558814175125307,8265962808244646837,13552421424055976631,9489686612836041655,4268238115465345963,17308422984024788993,8003986593683018557,7504087035094132838,3343754890508133979,16662878210478728575,16574159154841902947,7434086676632907377,11053441021323578215,4465765563095247209,10811337523011884546,9193704359527071225,17959916071399364966,6007363420557460029,8865177990293688373,17432120332711575025,1157709744619664189,1295937181610677268,3843036200994468267,4964504892147103461,12996057238799139396,5148585755927644992,9111262209315694430,1311637199211652405,12757308723380163090,6611088915509245813,1966748242661466526,2185184059228837863,17312118722270830160,16652926797591159613,813756575949477201,5412050456253258523,2536175660060580683,12850269617418133284,3978780029079391013,1491006125513041271,801176632896382747,2158039350704298862,6806121970004256150,7005092430487523,4464953886940166913,6586571489965777011,8463802422161805497,16361612508176750951,3737781267144586102,8607984223211772745,10826219076918408565,517993]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_14 : List (List Nat) := [[w4,w1,w0,w281,w3,w2],[w4,w1,w282,w0,w3,w2],[w4,w1,w0,w177,w2],[w145,w4,w11,w1,w0,w3,w2],[w145,w8,w4,w1,w0,w3,w2],[w4,w1,w104,w0,w3,w2],[w118,w4,w1,w0,w3,w2],[w4,w1,w0,w431,w3,w2],[w61,w4,w1,w0,w3,w2],[w66,w4,w1,w0,w20,w3,w2],[w8,w66,w4,w1,w0,w3,w2],[w66,w4,w1,w0,w10,w2],[w7,w66,w4,w1,w0,w2],[w44,w4,w11,w0,w3,w2],[w44,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_14 : LevelN true s18_T 7 s18_d_7_14 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 847 [17501654684310644963,12915745672225006397,4499626212228295062,6302606399512454578,16358731157152851799,16177842388520157302,3688984010480106994,6302606674507830710,16099869383967799127,4463081747166147202,2193781548197481443,235049588817091339,4689447960729304561,9227088247057285664,1226070918073495832,4463093030884610457,4252245771972313348,9456987128642749407,11762823884657345456,3737894269864505346,1225037729545093134,1157443924905716118,16516200749857854176,4890678421994479090,2387208155442753810,1202754763279842801,5425460075268485467,4890657595533765403,16516199833526187188,4890702771751572786,4847478534357408582,11410821692592965447,13106683572935062244,13676801711890805170,6360172612450746802,11408556096622580270,10681960257049256466,2172235858078012593,801836838357574219,5449834004836722098,1386637211894565659,4464117555843579380,4464392905487106356,4890657455665253316,5993007356335994301,1247723950766448431,3102999596424737040,3098479499023371035,4464388520475352859,1519122791156421108,1923324279442973986,1519178930404266008,475517957281222673,1530645441422557303,6147753589222535547,8587073207764268011,17586877868314726699,12790692517790184509,17366179299528192275,1016537478114256189,13406683381084996575,12745668217553154273,1973059663430114144,7039607923229455899,34953983434645942,3111554251355214815,800358371988451766,5412083967622470475,13351929043827865883,4464391805917928308,12806060166747986772,9170418780732064948,16110697175599872377,14044360311819058785,6588280164222627843,6779010689835876932,4845924351618204228,6575869272088986964,5136148966203408564,16439234157544087104,48782885]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_15 : List (List Nat) := [[w8,w4,w11,w1,w0,w3,w2],[w8,w4,w11,w1,w3,w2],[w8,w4,w1,w0,w3,w2],[w4,w11,w1,w0,w41,w2],[w4,w1,w0,w41,w2],[w106,w4,w11,w1,w0,w2],[w4,w271,w1,w0,w3,w2],[w4,w11,w1,w0,w3,w2,w48],[w4,w11,w1,w0,w3,w48],[w4,w1,w0,w3,w48],[w14,w4,w11,w1,w0,w3,w2],[w14,w4,w11,w1,w0,w3],[w14,w4,w1,w0,w3,w2],[w14,w4,w1,w0,w3],[w4,w11,w1,w0,w20,w3,w2],[w4,w11,w1,w20,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_15 : LevelN true s18_T 7 s18_d_7_15 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 850 [4463071293362938337,4819164909239604293,5748920057241027620,16101844162094292740,9512803720693434451,16107779235491035934,4464293528781855571,16490910643140854933,4955435067064475157,5859525876481207940,840866379071628091,13188513021828795259,17375650370651505341,2469116172469737707,2916929582911734340,4466084358412836906,17428670953257452773,13277831325951499795,16430888457340919365,4783912712721529265,17560071801980313470,16081937983380080189,1807335293046572643,16087299399670608607,16087386413344966499,7196641282907392099,13502881348735876601,9359618330659262944,4485938465432919918,16500114012447383025,4463825777082629297,4922262728213152998,16452832874956307003,4463881548318498577,4903083747005805575,9097680124605913947,4806158967936402496,3319843277005456401,13278007247902082116,12701122775804747340,2179746497436729410,9544217243200529120,16434781712107302974,1617882355097263891,16105404865935762462,16088219330518335587,4647222526684820339,8592290742842550340,112341498403438868,16652081471113866737,2195584285235167299,4620156550922886920,16734006477731151943,4920295009251966449,16088057305678869521,2180507774407165779,16069375642209566192,17562758574468123251,8349628895253284669,16088111549485686302,4466290858077211251,4920454438325861319,3334318647920181569,16435392026004444127,16431451359957737345,4914189245535166085,12791312844250593024,13269924414709236402,12732435568512054706,17325874712037055360,3105420156877258525,4688321837167456945,16070048845636296512,3110584659946177411,17318660468776643336,8664348132411205693,3136825245268738736,4464056650688618257,9502361740368948040,3154839677425283765,18212346974638956331,13487701742765330205,6043635553247795992,4904781302349711432,1234306114551682065,4775013115495988722,4933198578333597170,16494501737386755240,4632031666285829921,180849880191894592,1818875087584002562,4463792767441035554,6793755445669127225,3351243282519987167,365535]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_16 : List (List Nat) := [[w4,w11,w0,w20,w3,w2],[w4,w11,w1,w0,w3,w2,w16],[w4,w11,w0,w3,w2,w16],[w56,w4,w11,w0,w3,w2],[w9,w4,w11,w1,w0,w3,w2],[w4,w11,w1,w0,w3,w147,w2],[w83,w4,w11,w1,w0,w3,w2],[w4,w11,w1,w30,w0,w3,w2],[w4,w11,w1,w0,w3,w2,w18],[w24,w4,w11,w1,w0,w3,w2],[w13,w4,w11,w1,w0,w3,w2],[w4,w11,w1,w0,w10,w2],[w4,w11,w1,w0,w3,w2,w148],[w7,w4,w11,w1,w0,w3,w2],[w7,w4,w11,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_16 : LevelN true s18_T 7 s18_d_7_16 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 970 [17230193999209447700,6043585513160542434,9545728996545524265,4463137619471131615,712134070995534856,293090291645721218,4630899853281325073,8594217757940375428,5301826395561652295,3334995016729691200,281477073193787456,1157429576440910815,1153204085826908544,7196615918042939408,16069969391675897923,834255566478969459,16071238207418695688,16429272212504579219,5590056912035528184,16430338571289641118,135392659756935178,4908505445006589956,5166829576493416724,13003990278963764100,4901117375848399538,4463604862885467103,2790238500876826122,6568537517528818655,9870808856131592376,4776217067956242432,144258675117664264,6594871516689667762,9847301297163778059,13122198531448408132,13262550621640338081,12878193165710427573,9492042275103089289,4764809511361723293,266469097419010112,8574901672561193914,266842676038140855,2461282102407311874,2160519301978653184,3043855465125704247,5061476630403293474,16102462146219490810,17454331430516493171,10655268287553882685,3037013703015932494,4463808474031726112,17559663000243150954,11808161438210926653,11315294355835207159,208205894805726175,12950667742033281759,8074032997145656825,266310960056122231,2454780655324642048,4466343634356395883,2515891501425173706,11289569900506522180,7196649560153907884,8349523557120383909,17429112243393538828,9347335418802272573,206962301820476294,4463604665048091298,9825605079325737138,2199363768762908152,12143819914759141495,11574390184583564008,12682618254354800520,9286625132762632214,5206918215066213211,12117788065896902840,614776673170391176,13164328167469735688,5191384543517150016,4270687997239270724,16076550731431164706,2200522752571339522,12733940090505902251,3110728915088006016,9231967814884255912,17345661509900159448,6574680084421753661,17927564262526356381,12961229812124314429,4364525267355437528,16105931957435186251,12889086630332069233,4463076284527951358,196158638196514741,16129428723789493215,6430560310900473459,39780191999750272,128859758344]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_17 : List (List Nat) := [[w65,w4,w1,w0,w20,w3,w2],[w65,w1,w0,w20,w3,w2],[w65,w1,w0,w3,w2],[w88,w4,w1,w0,w20,w3,w2],[w88,w1,w0,w20,w3,w2],[w88,w1,w0,w3,w2],[w44,w4,w1,w20,w3,w2],[w8,w4,w1,w0,w20,w3,w2],[w8,w4,w0,w20,w3,w2],[w4,w1,w0,w20,w3,w60,w2],[w75,w4,w1,w0,w20,w3,w2],[w4,w35,w1,w0,w20,w3,w2],[w9,w4,w1,w0,w20,w3,w2],[w4,w1,w0,w116,w3,w2],[w211,w4,w1,w0,w3,w2],[w4,w1,w0,w20,w10,w2],[w7,w4,w1,w0,w20,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_17 : LevelN true s18_T 7 s18_d_7_17 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 876 [9592988410926576674,3332518020661512362,138111021130916686,185318433836114206,16349183440787120642,17446384112400809460,2207532642124044605,2315458385075380704,6788453166550753314,7608474495219631071,2965298463736902623,4465716964592328736,1378422690491409147,17442971450529028122,1160268587955759933,2644205764618625296,12961164160012001312,4476894758112465706,16285299521253065695,153687683596689849,2456121195733641762,16073366523251573727,17415984917868818883,4882991934673202237,4926396906428805774,15066704792252472898,13237119307729093707,1309337887639219895,2470598088437022194,144856826991477226,6043588496855642274,16293462607936864809,16870486395131535017,12791553445721451010,5226506852548248599,13093573974294653092,803247911961562016,13414916362001758731,1446917172306134188,19286519045170244,11608692410670112580,4937146565386317337,13307215694346783579,14645125519152255306,7799654288455910113,16430261746721391748,13623805622187204225,3133447543810302432,13454627522242310832,16069054616947082375,16070000422710943155,19144713771697299,578554715022334728,9213199243345970143,11890352951631421448,1970471638281003,194464723318221575,2315416055983833639,2460577327846808482,3646857899986780170,14114037360216921378,12829389409438416378,4574385726139030304,2207293910897278511,10213521852607635936,12007083601066353898,9358632480577288731,9224190828525291688,9361447203438870000,16895951136937339483,3046605659833477889,12732251339883154338,7041842743737371564,13441708507764406811,13092784939420269226,6583031961228086181,756792249087896330]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_18 : List (List Nat) := [[w7,w4,w1,w0,w20,w2],[w44,w123,w1,w0,w3,w2],[w123,w1,w0,w3,w2],[w44,w96,w1,w0,w3,w2],[w96,w1,w0,w3,w2],[w4,w11,w1,w0,w3,w2],[w4,w1,w0,w20,w3,w2],[w432,w4,w1,w0,w3,w2],[w4,w1,w0,w285,w3,w2],[w44,w8,w4,w1,w0,w3,w2],[w44,w8,w4,w1,w3,w2],[w44,w8,w4,w0,w3,w2],[w44,w9,w4,w1,w0,w3,w2],[w44,w4,w1,w0,w10,w2],[w7,w44,w4,w1,w0,w3,w2],[w7,w44,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_18 : LevelN true s18_T 7 s18_d_7_18 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 864 [12383841222480093099,12685409387427831838,46719050990987948,11870076011335909546,4463876730019400457,11736632683141308505,8835004670006042624,4909737444033328896,307375365129782452,6792059657880740324,2638637890064516578,17583208827068366324,1954597580257885245,2107109244757136351,7225062722573193540,16230447370297672772,3471859570039733829,10677258410356782446,2317425527733093476,6718800449769436704,2508243189831586868,811874230963830290,8583374586530280459,16439336505730352244,3351243282519966727,2531953332327592927,4684026880677192485,325530413732873252,801836839431586820,12153669649084458418,4918832690139251520,12973539791575548895,6779010483677846336,18317876207168484,3105321211034337570,308219773534142721,155093004297193543,6593868134869008935,17332178232166514864,17857862413567683901,17385280212341885245,289501979137551677,1243521393803665889,2180060127224001044,2317146006002893858,4124726422608807968,34654975025880804,16081938535263888603,5157711933430966739,2468012333443458082,2164167106008650043,12132170734388741090,5301827190226422410,4887495298957696788,1186495385431457860,293932340409810974,9231957041902273601,7530502418953517190,12891654582392116191,7871712192640786053,11810723016319345128,14630858941385321960,12760584815724510392,13288020277668907078,13094401221173818545,6582996776822442885,9952534895830632312,14627894483986459182,14789242574426112176,2197943569977523704,10377621877101473801,9226199147278095327,11531533076425836288,9267631709368106506,168427648]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_19 : List (List Nat) := [[w286,w8,w4,w1,w0,w3,w2],[w8,w4,w112,w1,w0,w3,w2],[w215,w8,w4,w1,w0,w3,w2],[w8,w89,w4,w1,w0,w3,w2],[w8,w4,w1,w0,w3,w140,w2],[w433,w8,w4,w1,w0,w3,w2],[w122,w8,w4,w1,w0,w3,w2],[w122,w4,w1,w0,w3,w2],[w8,w4,w1,w0,w3,w2,w137],[w287,w8,w4,w1,w0,w3,w2],[w8,w4,w1,w58,w0,w3,w2],[w4,w1,w58,w0,w3,w2],[w8,w4,w1,w0,w3,w60,w2],[w75,w8,w4,w1,w0,w3,w2],[w8,w4,w35,w1,w0,w3,w2],[w8,w4,w1,w0,w3,w2,w16],[w8,w4,w0,w3,w2,w16],[w56,w8,w4,w1,w0,w3,w2],[w56,w8,w4,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_19 : LevelN true s18_T 7 s18_d_7_19 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 1075 [5989215447838864657,13240252912124002577,4463484886237052039,11052141038297133565,12950021278986516406,13456119858344327955,12903852336510918423,13491407118915014931,4256248123160256315,4258226168791187771,2179162861594481585,1403737578278895089,12327371681254530846,16075516754917392769,1966748241900319971,8867934089152019323,3709647893363260177,6997419219920820145,16419908042368464537,9489687232777795510,13238259292864789483,12770834925502772147,11402543489162821107,13297626990620894175,13094365497598409863,18087264913167629817,12111218693848632365,4466083964825336744,13819215957849947086,8888848557581155834,8911352114054839057,13297065455475350272,8924898595475337399,4313177032444558235,266019927749286715,8911373397036595968,12683182958115141560,16071010306049094583,8879756146890182627,3146849812087834544,12875791552440128179,3101620438940794354,8897770420843522827,3311183716681726955,8863149122537794332,12106390510251563,3098492121478282736,12683794475625732907,557529068566727437,12118475561493471,2316111683542647099,13871089334792728580,8863086213595838479,16085451796498153515,4463072676197106675,18194550139076151391,12716758228281293568,16071015487172491964,16420084032037980147,16130611699093732784,12877958170243413075,1418980775284472578,18282279314176934623,8866937696543870781,13275242017905917424,15842321240866654906,5959154663738422735,16153839506897941291,3326818917799878400,3146958352289573632,311838127868855263,3082888918777264,521839999755488811,6569356760948890411,4463070185706757675,1252760115391672511,6593516934102534310,827267099057829979,17491062528538949643,11824114530447781933,2200774208634782852,8899265387712489394,9528282297552423588,18299215197564170308,12733281728326659901,84990860423509424,2169248801589447233,3132019475927531584,4773890445134479636,4630896993559151675,13277738409142246276,17572772755579898297,17328574865102014394,47278689672473661,351000404047032379,13239087846842560576,16081799771886471098,16071113197198779891,16071860598018703876,16103498144090964740,8911351580559607779,9535648775266475,16086307854902424543,6908737392706501696,5616135030238740512,4703662227059368000,4973345647630632001,2198957292924501124,4901117131087939440,16068852283735311492,594514871765255684,4939953947066622084,1159079378481831812,36311378507460992,2148015624]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_20 : List (List Nat) := [[w8,w9,w4,w1,w0,w3,w2],[w8,w4,w1,w0,w3,w147,w2],[w83,w8,w4,w1,w0,w3,w2],[w8,w4,w1,w30,w0,w3,w2],[w8,w4,w1,w0,w3,w2,w18],[w24,w8,w4,w1,w0,w3,w2],[w13,w8,w4,w1,w0,w3,w2],[w8,w4,w1,w0,w10,w2],[w8,w4,w1,w0,w3,w2,w148],[w7,w8,w4,w1,w0,w3,w2],[w7,w8,w4,w1,w0,w2],[w4,w1,w0,w3,w60,w2,w16],[w4,w1,w216,w0,w3,w2],[w434,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w60,w2,w18],[w24,w4,w1,w0,w3,w60,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_20 : LevelN true s18_T 7 s18_d_7_20 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 1065 [2316944191775255419,9924165856085676411,1707623710853659435,8092390717613147057,9780332874169563058,289457628463161156,16130636044874482692,2891981326627080452,9633393888755824058,5616617306783342722,12835974740998955680,3034907316927603882,13428339337030803466,11606820468069974197,11795534948456966820,4277161952367720096,11722872809506606603,4299715135385272970,5147745227518976542,8606390551352195904,17310429661778587707,2573719243292175405,2306443908164476960,11735010971301436160,12715639834948942622,351038544118275885,153927024991408684,2317016401566817054,351045625705925150,5118127618376364558,17847839751028833031,576724969900232509,4261245824133291947,8073436374725501470,160723033079692151,17371754991209021442,4261004816087665213,2490277253016130783,11241691252741197300,16873391171720490156,3310744371664192433,2461872365637595720,15783430191278060000,16419873394283920886,15851822256721930857,13670402902260562172,11750700513629035394,18229595762241056250,12142359762587303416,16071253363664660618,5619841991092142596,16140052931407423632,13094368362603703891,12694248429166375088,12682893749299904688,555073054949511187,10255786013456630274,12735259165878366392,4877701572676333754,16089874607101672363,1974969189963904532,13453859275403863579,13093576759691620528,14538428018142132082,138127842868902591,12718443509114933184,13599376340875391162,13454526837655948794,13408587918999637498,17990489614930800650,11161009817643597373,4466818625704947712,10316580647386983179,3312804206586018487,16117307703233019985,18110063946352296243,986461207739290941,17731480404464020254,1592527563326536749,5208562813076261835,13598789535817447467,12819571847968411129,836274641467835833,818394759926675592,4903059947101991095,6103386070333494457,14712684634361114105,9635530892214083083,801220585809533828,9766202818582764318,13419506123728956295,2473132750737902464,2164897005123551795,176328827305069403,5445380487668012217,801220585881216185,5596318521713877566,11869824067315669915,12084464689185728954,11216693065767101098,3101749470588942939,13220329284908362615,14662390052451716000,13596614363253486260,12733658615894275509,14042084197643357360,12293609542997619645,13448507816670968250,2986926533042]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_21 : List (List Nat) := [[w4,w1,w0,w3,w217,w2],[w4,w1,w0,w277,w3,w2],[w4,w1,w141,w0,w3,w2],[w4,w1,w0,w3,w174],[w4,w1,w0,w3,w49,w2],[w4,w1,w0,w3,w49],[w75,w4,w1,w0,w3,w2,w16],[w75,w4,w1,w0,w3,w2,w18],[w24,w75,w4,w1,w0,w3,w2],[w4,w35,w1,w0,w226,w3,w2],[w4,w1,w0,w226,w3,w2],[w95,w4,w35,w1,w0,w3,w2],[w95,w4,w1,w0,w3,w2],[w9,w4,w35,w1,w0,w3],[w9,w4,w1,w0,w3,w2],[w4,w35,w1,w0,w3,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_21 : LevelN true s18_T 7 s18_d_7_21 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 927 [13351925146912003257,10757754936116391412,9273448519047926963,16743125048075230731,10165996008832688307,1012003171028034226,2598937490456709979,2676021291628044606,2612529314577851683,863606684149039684,801120530190060078,2482171699079809883,10742092338049366539,16073788086233830675,1808509758448988370,5351679589087356340,11190905073177768884,3142205418338197003,11186390806354442012,4689406148821623738,805350423923863033,16194086500298778398,824354338008407665,17406906437963158558,5852798496503708973,17603513161960984985,8265710788657536829,5698424805455476148,3107732996492538548,2656857883600233695,6560384746454381233,3111436878265146155,1359968414447219471,10489412074359167261,16194649450344603457,16191202558838321394,12876957775599366833,307392751203987696,3118592403148197364,1359827788131931359,9530931015164145950,2657013602078340164,13094316638370188197,13527041145870267824,11181217116788008153,13405828841792452471,2657028881622202272,12293597322337217190,12892164895476587467,12734503382003983801,8236513882344044457,12997694236263152055,1012073357143395514,4295285723438472139,11181201590891748266,1359843330669262711,12262084324141903359,16069142817139301163,8349396657517762596,5135390338550614080,535961890793456711,3626015852702274568,4774959166262891090,5208500665644643364,207803613754360832,169765360019813090,135401054440419954,13218823467424827172,4901113840822128962,4630899659928364036,13048356640229864116,9530871338095375411,12877401069521181531,17560679825188259586,11175802519404225069,5207203782283236017,3100898802828312648,17489740306378305536,13220135799739232845,1378909721043304930,9647997165242906462,3653849844753008100,4463825902382528375,6593466326452647976,90685454605698887,12971526298137016561,8659023704165468231,6792245385525406510,4630947769414200817,5142631545755170910,132587143]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_22 : List (List Nat) := [[w4,w35,w1,w0,w10,w2],[w7,w4,w35,w1,w0,w2],[w166,w1,w0,w3,w2],[w288,w1,w0,w3,w2],[w83,w4,w1,w0,w3,w2,w16],[w13,w4,w1,w0,w3,w16],[w4,w1,w138,w0,w3,w2],[w85,w4,w1,w0,w3,w2],[w4,w1,w0,w10,w16],[w142,w4,w1,w0,w2],[w4,w35,w1,w0,w3,w2],[w4,w1,w0,w139,w3,w2],[w4,w1,w278,w0,w3,w2],[w4,w1,w0,w175,w2],[w56,w9,w4,w1,w0,w3],[w56,w83,w4,w1,w0,w3,w2],[w9,w4,w92,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_22 : LevelN true s18_T 7 s18_d_7_22 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 809 [2157760901405587560,9020138032801701815,5618390792567419368,8680046216501115042,9432559088610214671,804837198850548407,12682896004210197944,5442929226507909234,8227509660287876536,195992864631503872,608750876088250496,16365644226941058488,38630198107852278,7608302115218256863,98619754309113831,12819244640016289265,13551783721110385841,11202547807280543668,826305734620892656,1973061547196457143,9225626793761834160,409973315942227968,5622885628365179739,578561933216853508,17329735885447526400,4499863184914767954,516632724274066400,1059400016455993118,14645148557339067139,288234782382046187,1504144410486693931,12707756167151111676,8205682140792228608,2473132750740025422,13564273371878933043,801836838245843426,16203768912689395122,4477113623367572208,8206154945630635231,18334681334274455710,13631824888091157037,10655380273766549752,2198887874429843468,10317316051020755191,13356319746214988660,17634209044593462164,16069029553974529325,16452832874951766788,4919311084397190929,4662451846615352386,9529183485629412363,16078200469319051038,9594113223592979922,4816949387183681953,2612687584096436772,8157390215754302204,12829389410977047159,365640467081550624,17090580116763837715,13854233830639090456,13280684602873349199,37690552089578245,10512015028798135928,4630236008149757425,2164857520331752671,17831352778810765799,17830945527582106445,8583318897240249165,2180279001672581815,8207913975119228401,6967271451135576843,830263368685591323,5093880899480958990,9259401345109623944,5848789090484387976,4849799216495667989,17573357231173004075,17615620121144928285,8586977668094841677,17357636252036311828,724267853]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_23 : List (List Nat) := [[w9,w108,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w34,w3,w2],[w4,w1,w0,w34,w3,w2],[w9,w4,w19,w1,w0,w3,w2],[w4,w19,w1,w0,w3,w2],[w9,w4,w1,w0,w3,w18],[w13,w9,w4,w1,w0,w3],[w9,w4,w1,w0,w10,w2],[w9,w4,w1,w0,w10],[w7,w9,w4,w1,w0,w2],[w224,w1,w0,w3,w2],[w289,w1,w0,w3,w2],[w4,w272,w1,w0,w3,w2],[w218,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w435,w2],[w4,w1,w436,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_23 : LevelN true s18_T 7 s18_d_7_23 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 976 [14029470587776316689,7608333678561587901,16068856971489127185,8875318642509318452,3103510913217399931,3809779390364906161,3809811377849164475,17305928330285068296,2157272199293708349,5616001930060755000,8393316851265896899,588597173258562420,16069604609386088491,5699296115798576692,4477478388507991840,16149526892719186723,2605090659461180961,16285625717589286567,8215228866261362098,4263760042201334386,3099233068481774080,3311695896059645006,16347932704323592003,11181201485523613506,8610659146057394987,3696874938686967339,16081839643371299504,3725949359946379332,2158278325648471355,16068970111699181416,11212603243327895906,1463093988926958379,5618721785738692359,4962732643231402788,523629150988514739,12786809145902625463,13755083131545968387,3110612964566743474,307615877203814832,451731239147425264,13129364191419691696,1098300753948397042,2173906346921221888,3448590814190783991,3310154740707892726,8266842768205340616,13380966006727630654,13189266682972238521,1020912932511778674,3110582934176887775,3110582934176969392,2173974938292090740,17488234001808406391,6888801465078076493,41427366930486514,16077335403257758431,12695132229667393427,7111661762871962370,5616756237442135927,9753530915207100516,3665815876199504775,3136443641811038218,15816785596219357227,12719545816800832392,3130766087066662786,13220232378535326943,3134581065954577906,9889806892970193679,18398013388425429471,17905799743907276333,5618394732934926128,3528714410691365008,804837198844887823,8266122922447035179,3119634768737776399,5616747261639489401,2160244286005884788,16069058072718466834,738011890783744146,6260895729065634560,13404083728523589603,144643751179563488,6796897560573694130,12754508655241327137,16192640448190341305,3310460483924214593,16190969654524584659,6560614658504082496,3118539625530150411,4901117396473102916,2164965547907866804,8867037057201294137,818260162692625148,3142228792091302702,5414139488648271033,9563758373610578655,11171179442103366114,2165101170595470859,16190523269953852601,5446342033980756658,288990004202570937,792830015752045568,153222610488029214,13092211187718490914,4128557007819702752,5451988143745354554,813907680464446649,9779634810661808142,6560437906880969371,13449903129518353931,528564632855264]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_24 : List (List Nat) := [[w4,w437,w1,w0,w3,w2],[w4,w1,w0,w3,w291,w2],[w24,w83,w4,w1,w0,w3,w2],[w4,w1,w0,w212,w3,w2],[w438,w4,w1,w0,w3,w2],[w13,w4,w1,w30,w0,w3],[w13,w4,w1,w0,w3,w2],[w4,w1,w30,w0,w3,w18],[w4,w1,w30,w0,w10,w2],[w7,w4,w1,w30,w0,w2],[w167,w1,w0,w3,w2],[w290,w1,w0,w3,w2],[w4,w273,w1,w0,w3,w2],[w52,w4,w1,w0,w3,w2],[w121,w4,w1,w0,w2],[w4,w1,w37,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_24 : LevelN true s18_T 7 s18_d_7_24 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 786 [2169065842895246388,2619758942047247883,5022323605429924932,4470846155957684036,16192704686403400164,13423986643387894673,13372677378152829408,18035260690866157972,17459875400716555341,12080266784208499376,818429935649192539,826376146618374926,12731776594951387659,6602418527902833504,13446378888219386032,8619927803174493097,4299516173075851943,8893747977656083114,361136028697878395,10232945510557484291,526361203156627499,792827441688348418,3764448567733781936,8377861278394504276,8377921540272637364,208465274622706804,16285834418103781092,16950174777394034553,3315188353298656059,16293644631929905707,2468591768255668786,16087388642065695711,2355957811604058499,4479614652179228507,12891306139003548138,12951987185097580066,3315747869459357198,16883557303400330207,16656314913746022513,435863133689464052,3143524222243987483,193795523614767659,8587008216757149866,12080725271150353319,3130766605569669642,16166516044817543262,1943091132102308530,4468890864039038335,13194986925530481127,6788453167084363378,7608480061496402911,16516641014678708711,8192411785171509781,4990911870135311134,16222568587479369027,6579693377556860531,4932688943688401076,13251604581980786242,14145231914801618743,6502619394193717107,8483105471210412964,16096460967951626078,17407220847737699713,4463603426164129325,4502099325093012058,16192053509601307178,2612896563685201328,7655540919498568882,17849963652854374178,16109971768615074788,6792799568342498628,10583178010892861919,16702632397381709298,17847774823191297524,17575240008213417789,13237207414574355533,13596572543190678706,5616805718386237045,255988]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_25 : List (List Nat) := [[w4,w219,w1,w0,w3,w2],[w4,w1,w30,w0,w3,w2],[w4,w1,w0,w143,w2],[w24,w13,w4,w1,w0,w3],[w13,w4,w50,w1,w0,w3,w2],[w13,w50,w1,w0,w3,w2],[w50,w1,w0,w3,w2],[w13,w47,w4,w1,w0,w3,w2],[w13,w47,w1,w0,w3,w2],[w47,w1,w0,w3,w2],[w13,w4,w1,w15,w0,w3,w2],[w13,w4,w15,w0,w3,w2],[w4,w1,w15,w0,w3,w2],[w4,w15,w0,w3,w2],[w13,w4,w36,w1,w0,w3,w2],[w13,w4,w36,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_25 : LevelN true s18_T 7 s18_d_7_25 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 807 [17385092223283254324,4910124597516526637,4662363908236328436,2183969700898531163,12951987180802048999,11529813201919476494,12700151224574028587,13424801865072124418,11720379829746404101,17963615062034890354,859675107978343469,1503921463029262110,12819247897437659312,4962728700817749424,4499710101847752314,12951987154954189282,12673937645254950446,11251493673719947806,1535149282760348895,12847399887437976799,14474815136104325153,14075120055413775914,137966112058199546,16078424623945547895,6115700612251398228,2644706399643311654,16117403736239905570,16293462607449999700,3359824009513410209,2399840402662436432,5413804700373554353,1966847416463393282,13993569819842371403,16124379746439351801,10530231001759755604,18000699554997076578,16905292243256084045,2440842038904649473,153732813884628524,5616519044956889610,17538388169406603030,13844736105139816013,4478377791029923321,2207293911044103082,7939897409900032736,3552761946017070645,2317425449387125142,9677665405640767008,16078507412915805986,10830581930769906772,11682981080942142687,18005637519016657570,11953306149905551901,16872580058021290014,11538823335315468289,16313530928420822560,5616589501931802097,3036035545139765158,7268746361831743234,2440984687270055421,16863696004795460126,17852215577288511234,16136993392149114381,5797504050693619556,10583215737884676575,12290039155207668,3360775875383665195,11667061544488762142,11808204212175811258,13381807461366919757,8102023194860370352,5618838807616564011,3985107829067063319,17759064796691723487,6426058510946998557,17487480353577477071,11212741462643108413,11673896081635148474,2488043024043963615,7268567239751311889,17970733759945522681,12437819031009011277,2157980646608186524,16905292243256140291,16869959394215292929,2350916537867251201,16523128562825163038,14114182610907587807,8421452199601258027,14361411266141441529,11216810952762500066,209989000594590378]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_26 : List (List Nat) := [[w4,w36,w1,w0,w3,w2],[w4,w36,w0,w3,w2],[w13,w4,w1,w0,w10,w2],[w7,w13,w4,w1,w0,w2],[w7,w4,w1,w0,w2],[w4,w274,w1,w0,w3,w2],[w220,w4,w1,w0,w3,w2],[w4,w1,w439,w0,w3,w2],[w440,w4,w1,w0,w3,w2],[w4,w1,w55,w0,w3,w2],[w4,w76,w1,w0,w3,w2],[w4,w1,w0,w294,w3,w2],[w4,w1,w82,w0,w3,w2],[w7,w4,w225,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_26 : LevelN true s18_T 7 s18_d_7_26 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 858 [4905568177816359988,5133619657525439985,810842221236780103,3117744874558544708,1503995851968705503,5616022031063073860,9368052934445753347,2962792485030780718,12791334406558925535,4905791369764743961,17316187595619126776,3037862932679754573,16081087667612688416,13449241562825793924,5618988922003483297,598407136052305687,12059409150797129591,3593655833635800823,3347839314514378401,52488754429159979,11574354582656036955,6115689284956222128,2962419215256491,16068855046702527711,17939809732710497652,765614349875871567,8102735384978398832,5446181320715537198,16716223518596148729,6808971903874317809,5971511303279498292,4674932019410181648,13092160400517251652,5149223352442139360,2193781556789512990,10757785265127864075,17488042513644183731,8600518539701073997,17963615062989698487,814920586681324845,16662768296382293790,16192423127617233075,5420456756788153234,2193781541293043861,16190627588920574016,6570201392354106993,16662768278580868983,5932685682778271923,4765450855325512482,13220135484486524427,12962005779664558965,2193781548113621472,13339111725000506891,5420456757702511508,17634208439003077813,813907680464428845,5618161899045517326,10138368287789747025,14640276070969584427,13033617143633853618,16192050862908355253,12731872670265818290,6067567181062424828,2164857114225218020,16088056629787931105,12996056881619318404,7011527257483593541,12876319867755843083,10716629823057476796,5931858987811398219,2607061612550041099,16186747089535837218,12817809954947850417,2820856846838618912,13351925914649975591,5971655781233505172,10511602684527350964,13295998064162814283,2164889648215345996,5623688744296710187,818295519387035056,13596563787135778894,13597458785320540128,10500454315250004704,12806297360608760249,13372508604191586708,10888397218293322929,16085956535515460023,13597126748674373396,700]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_27 : List (List Nat) := [[w7,w146,w4,w1,w0,w2],[w7,w4,w1,w55,w0,w2],[w7,w4,w76,w1,w0,w2],[w7,w4,w1,w0,w294,w2],[w7,w4,w1,w82,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_27 : LevelN true s18_T 7 s18_d_7_27 := levelStep_fast (nl := 1079) (nx := s18_x_6) (decHints s18_P 333 [13163471477723958027,11053163440638615776,13364002377707394635,7608351730680031589,4466941768692004025,12879376510151352269,12735256021996190898,18208863344435182768,9574595192071436616,5619565123352179897,3311475359495354792,12961093694271043967,18067830237688446454,3110804041092534605,13596590530577620939,13092729151317979836,16194016137770220722,11046005633821228208,8443678979402582859,5446181874000247115,16125991741529001483,9633964346759154820,9949823404628030431,12879376502276803371,495603435471417520,5446181949208005387,15586378425399069449,16739299596187552587,17892220823042495673,16190968465940548106,13434372219717328896,12889495707895455925,13372511902726966172,16090117613096506548,5616248996278016498,4466652405632584473,12875794337184546971,410591756832387296,45088811]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7 : List (List Nat) := ((((s18_d_7_0 ++ (s18_d_7_1 ++ s18_d_7_2)) ++ ((s18_d_7_3 ++ s18_d_7_4) ++ (s18_d_7_5 ++ s18_d_7_6))) ++ ((s18_d_7_7 ++ (s18_d_7_8 ++ s18_d_7_9)) ++ ((s18_d_7_10 ++ s18_d_7_11) ++ (s18_d_7_12 ++ s18_d_7_13)))) ++ (((s18_d_7_14 ++ (s18_d_7_15 ++ s18_d_7_16)) ++ ((s18_d_7_17 ++ s18_d_7_18) ++ (s18_d_7_19 ++ s18_d_7_20))) ++ ((s18_d_7_21 ++ (s18_d_7_22 ++ s18_d_7_23)) ++ ((s18_d_7_24 ++ s18_d_7_25) ++ (s18_d_7_26 ++ s18_d_7_27)))))
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_l_7_0 (LevelN_append s18_l_7_1 s18_l_7_2)) (LevelN_append (LevelN_append s18_l_7_3 s18_l_7_4) (LevelN_append s18_l_7_5 s18_l_7_6))) (LevelN_append (LevelN_append s18_l_7_7 (LevelN_append s18_l_7_8 s18_l_7_9)) (LevelN_append (LevelN_append s18_l_7_10 s18_l_7_11) (LevelN_append s18_l_7_12 s18_l_7_13)))) (LevelN_append (LevelN_append (LevelN_append s18_l_7_14 (LevelN_append s18_l_7_15 s18_l_7_16)) (LevelN_append (LevelN_append s18_l_7_17 s18_l_7_18) (LevelN_append s18_l_7_19 s18_l_7_20))) (LevelN_append (LevelN_append s18_l_7_21 (LevelN_append s18_l_7_22 s18_l_7_23)) (LevelN_append (LevelN_append s18_l_7_24 s18_l_7_25) (LevelN_append s18_l_7_26 s18_l_7_27)))))
def s18_x_7 := toC16 s18_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_7 : 428 = s18_d_7.length := by decide +kernel
def s18_d_8_0 : List (List Nat) := [[w23,w4,w1,w0,w3,w2],[w4,w1,w26,w0,w3,w2],[w32,w4,w1,w0,w3,w2],[w22,w4,w1,w0,w3,w2],[w5,w4,w1,w0,w3,w2],[w5,w1,w0,w3,w2],[w4,w1,w0,w77,w3,w2],[w57,w4,w1,w0,w3,w2],[w6,w4,w1,w0,w3,w2],[w6,w1,w0,w3,w2],[w4,w1,w0,w3,w73,w2],[w59,w4,w1,w0,w3,w2],[w51,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w227],[w145,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_0 : LevelN true s18_T 8 s18_d_8_0 := levelStep_fast (nl := 428) (nx := s18_x_7) (decHints s18_P 966 [3607158175766368995,3707363385049920347,4039568590711779571,17645372316489847283,10826922819928233090,17726726821366746985,5997404040793254228,6004234353651020590,5409420283101786963,5989607249408889265,5815648344581156693,5412013339652060507,5905380135600593739,16415889685844012827,12957686478316712786,3690474725386160949,4552908562577112623,17393343236054249822,10736123468804649413,17724313656483444367,17678168907404490069,6175935971179477005,17525005027370162005,5707559728198513521,17583166016994997082,13327284842795414546,8053833403021871899,12805055830793194993,15632895343293876468,4364233278121260339,16785816806015851294,8012916332331856691,1437549339400412723,10318648823441183539,11052747329876468735,11053644492629333238,14943963390571129334,17973642496333289112,4008038687290433440,12248224429862592365,3442710384811965295,15956176495963272915,18216906521730599414,17788884169051197412,3690404354528866300,2401354643664401125,17502672663735963122,17649889630464576781,6580324214415405875,6137577214626018645,12805057350198842741,17524452889524951540,3833545206690704653,3707363385049920347,16858630463623988723,14775737091271745314,12637665714425011968,5827903376548927120,6128085954704457557,1094796188941899189,2279088822005216600,6860486171486795096,1536676580598691154,1274882735451607471,13020392373171577055,12626671341639954868,6174236194745348532,17879186027047874783,16093566191506119949,12636834425089250288,12653698614177008375,1007945260397885402,134888051581181919,16088534070419388368,7347575924213666817,5854456672698709855,6004193697429042515,14624628742269543409,13094692777965777637,4552677700328075445,3870203648266467773,6157922039199641179,10805036985122754139,12924191781536920371,5705561958480556853,1034474302509887034,13055856131280728547,13383873320764158437,16553462218440159717,2440725809933988018,4359259254727586609,3329623966304219995,2177277360450976591,8222999119999270271,3128196529612614038,2159888897032989559,6004764257014731666,2157506994963428179,2440759576091734434,13021227844215189083,2158039862072385137,6581260667881514978,3593712245095223477,3593647314048070448,807089033667621682,3833508154729312735,23395371878408046,7608302115217617375,2023]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8_1 : List (List Nat) := [[w66,w4,w1,w0,w3,w2],[w4,w11,w1,w0,w3,w2],[w4,w1,w0,w20,w3,w2],[w44,w4,w1,w0,w3,w2],[w8,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w60,w2],[w75,w4,w1,w0,w3,w2],[w4,w35,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w16],[w56,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w147,w2],[w83,w4,w1,w0,w3,w2],[w4,w1,w30,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_1 : LevelN true s18_T 8 s18_d_8_1 := levelStep_fast (nl := 428) (nx := s18_x_7) (decHints s18_P 1040 [9447977340645536741,11753820350396101973,2242288717409244597,3834062327665480538,17416297106829038389,12877886020614472477,17416184412230694065,1391104170017674013,1918291497451864853,17408648442198040223,2161357566286623191,4846400020242476804,4990515101583669339,2158450569497147403,17867912903055761268,4746728165320286068,368731402908474877,4746788504040722911,3827481691787118658,5899580623563333108,17334219854541299190,4321252159762042635,17311684093886395583,6626957906965917526,17693502901961321459,18061679981857202075,16137556329486024935,7052544597710205009,13777670108369370103,2160221618945777579,12389475001509544118,13405850197131536938,17469589218521013024,8205454025017714205,2158674605948324848,6277440942394922039,2160249143117736692,17607808678910866551,4689539266843537627,9158222610524533295,17504071251656826651,8205478385476034475,11713143409530652748,2159491903568085506,2158095163308761079,17530294488585336104,18424075571257374237,2158842455428899869,17708084149939538776,17841042876996220957,18195069951423260701,14930542376059543426,9083192898004717050,18430189014889328863,16096742453299606045,8511225235544669233,2160445651649690559,18223848866797583559,17406939265014661599,18179094302819297565,10511397583710425567,12186170571650309623,16139996295200890876,17963615064898272657,801178504807402438,5446181605650157747,2187579667254746616,13382720199844584203,729003357262362037,3034856265237868043,16550928422695838175,13190492771572560050,16551585496779403488,16072796601809166512,16100897213784635041,11664193421129594785,13451998182172266825,16089780230240178661,16087110416012263041,11664212114601101985,3750142085706685947,6052080615188345169,11175892541932113393,17816767098888090289,2161093740651862557,810850634993623034,4805867584940586424,8667264902090154463,9345496079551148511,12817106788935048091,15131830157007042420,16069051212104137823,15779275864007375072,3987773771505395659,2157877191749007191,14634761383193804853,2159418477855609311,16072422565992458043,2159365099279026353,17818764308724770731,8122061014073592605,8295205766574421851,17831979763534886261,17345461919635961835,1474776826314274811,16072767634872049473,5899506497759600408,5207165981823988740,13969893858098491000,3122333606047377283,9358246342735699445,2157989214768864760,6569516133991440358,16081047134885579563,6899782978337894833,18014204819181385981,11212604003000639711,2951355149760015147,11212603290304737759,13970015899325770539,2159242012641667954,17514265562823440300,3112259462008654877,3215452182524379615,1034433026411984050,3509724662067147531,5446181315385799947,6582953265483633119,16190952891267046155,2187512470924238322,818347950834866955,16191515841220259419,3509723925834500976,2157471288730258955,13190492844271229789,17963615062817894624,2187342172678343523,2160222941358036153,2159671595262434153,11172967828596431676,4967667088735673850,3481338272710786591,12541944451211851051,8264872473396314591,10168547915181765303,2159618816833560048,13382924269204209797,12707798565581714098,16117571559585002160,8994215605565570001,9066272903554527351,3978162871]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8_2 : List (List Nat) := [[w4,w1,w0,w3,w2,w18],[w24,w4,w1,w0,w3,w2],[w13,w4,w1,w0,w3,w2],[w4,w1,w0,w10,w2],[w4,w1,w0,w3,w2,w148],[w7,w4,w1,w0,w3,w2],[w7,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_2 : LevelN true s18_T 8 s18_d_8_2 := levelStep_fast (nl := 428) (nx := s18_x_7) (decHints s18_P 428 [17829686024850242335,5717313438891320012,3987934300203050912,2157822970253145943,16693614423635262089,17502991590856859122,16703039540388572701,13212283355958943219,2194345793244584816,8422258482290718067,13217534905050849143,13218266658628482933,17766491606115382709,5040564826334064406,860723864529174475,16085201990389456640,9015626784246119585,16083003500386004592,5962235897710508513,17504961731367854559,17424162104841199579,2158334590381322933,2843863864178761551,15122812370342165083,17640408357194833402,17631349398554245389,3132020073824927773,12230011498615939471,13555257323850430251,2159326131762768426,2157988897250846606,14926888287375544207,17473697121518479096,2159326633220004794,18334681806159331283,16101690139601516829,6619198523749399729,6593021328298729246,14957783996760711003,2193787060656772286,197965638546797323,17343897757555432944,8207172543458446116,2158034273580288798,16072040141790534623,5815566797573044721,1012165453149156107,1012028920163201503,5445385971592921823,13141305339935691961,8616993232610439397,18406738373700206411,6560437385238927645,6560353066929302363,3340311339453864715,17343928271943654155,3310343650542301229,8083381570722794320,14483400277649985115,17703377446108592591,13826928229683945333,16134460058839796724,9138331324119479729,9379319]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8 : List (List Nat) := (s18_d_8_0 ++ (s18_d_8_1 ++ s18_d_8_2))
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := (LevelN_append s18_l_8_0 (LevelN_append s18_l_8_1 s18_l_8_2))
def s18_x_8 := toC16 s18_d_8
theorem s18_n_8 : 36 = s18_d_8.length := rfl
def s18_d_9 : List (List Nat) := [[w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_9 : LevelN true s18_T 9 s18_d_9 := levelStep_fast (nl := 36) (nx := s18_x_8) (decHints s18_P 44 [2270090255932723197,17707889315126682105,143024137360920384,12835088483891672399,17955625170841358837,17704811159170719650,15201249836675051345,16696449809967]) s18_cfg s18_l_8 s18_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 10 := lowSearch s18_B s18_l_9 (by decide +kernel)

def s19_T : Nat := 12177080271910928298
def s19_R : List Nat := [0,1,2,3,4,5]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,33,37),(3,0,8),(4,8,24),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,10,[2,0,5,4,3],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,10,[2,0,5,4,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,8,13,14,21,31,35,37,42,53,54,63],[0,22,24,29,33,46,49,58,62])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,256,8192,16384,2097152,2147483648,34359738368,137438953472,4398046511104,9007199254740992,18014398509481984,9223372036854775808]
def s19_QM : List Nat := [1,4194304,16777216,536870912,8589934592,70368744177664,562949953421312,288230376151711744,4611686018427387904]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 12 9 512 (ofL [18049651735527937,550831656968]) (ofL [1152921504606846975,281474976710655]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_10 : List (List Nat) := [[w4,w1,w0,w3,w2,w441]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_10 : LevelN true s19_T 10 s19_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [200672]) s19_cfg (LevelN_nil true s19_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 11 := lowSearch s19_B s19_l_10 (by decide +kernel)

def T_raw : Nat := 6269663801798623317
def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [11, 3]⟩, ⟨.not, [9]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s19_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 25) (p3 := 27) (by decide +kernel) (by decide +kernel) s19_B (by change LowN true s19_R s19_T 11; exact s19_L) h hlt

end PEqualNP.Outside.V_meta_128282__k13

theorem PEqualNP.Outside.V_meta_128282__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6269663801798623317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6269663801798623317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128282__k13.upper, PEqualNP.Outside.V_meta_128282__k13.lower⟩
