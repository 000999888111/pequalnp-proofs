import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130224__k12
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
def w1 : Nat := 17361641481138401520
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18446744069414584320
def w6 : Nat := 12297641735351828480
def w7 : Nat := 12297829379609722880
def w8 : Nat := 2459565876494606882
def w9 : Nat := 868082074056920076
def w10 : Nat := 12297641732488560640
def w11 : Nat := 13889313184910721216
def w12 : Nat := 18374686483949813760
def w13 : Nat := 3472328296227680304
def w14 : Nat := 71776119077928960
def w15 : Nat := 18229723555195321596
def w16 : Nat := 18446462598732840960
def w17 : Nat := 47850746051952640
def w18 : Nat := 48038393173158570
def w19 : Nat := 4919281870686178508
def w20 : Nat := 47851476196393130
def w21 : Nat := 9838263505978427528
def w22 : Nat := 12249977903424471040
def w23 : Nat := 14902075604643794638
def w24 : Nat := 6148820870539182080
def w25 : Nat := 3038287259199220266
def w26 : Nat := 17361376567555522560
def w27 : Nat := 17216923606038006988
def w28 : Nat := 1012760212119882764
def w29 : Nat := 723401728380766730
def w30 : Nat := 11574427654092267680
def w31 : Nat := 1085086035472220160
def w32 : Nat := 14757170082422194176
def w33 : Nat := 4294901760
def w34 : Nat := 8102240645108789488
def w35 : Nat := 12249790989299875840
def w36 : Nat := 9838113388281462784
def w37 : Nat := 5787390436101386480
def w38 : Nat := 14902073397030603980
def w39 : Nat := 18085032171453214960
def w40 : Nat := 4340410370284600380
def w41 : Nat := 47851476185251840
def w42 : Nat := 723390690314813440
def w43 : Nat := 16204163393918124224
def w44 : Nat := 17216961134889585868
def w45 : Nat := 11574251045037015040
def w46 : Nat := 3689292520605548544
def w47 : Nat := 17940354033390252272
def w48 : Nat := 187647121205930
def w49 : Nat := 14178682706715790540
def w50 : Nat := 14178673876263027908
def w51 : Nat := 723578337436019370
def w52 : Nat := 12249977906276641280
def w53 : Nat := 2863267840
def w54 : Nat := 13527462199873765376
def w55 : Nat := 16204198715190198464
def w56 : Nat := 14974187289516638208
def w57 : Nat := 18398611856975790080
def w58 : Nat := 11719107999768421026
def w59 : Nat := 17216923602029379584
def w60 : Nat := 2459528347070365696
def w61 : Nat := 11574427651397386240
def w62 : Nat := 9982943851654580874
def w63 : Nat := 18374966855136706560
def w64 : Nat := 11574438692158220970
def w65 : Nat := 18085032167242465280
def w66 : Nat := 12659353634660679680
def w67 : Nat := 9838301035402668714
def w68 : Nat := 71777214277877760
def w69 : Nat := 1012762419699387404
def w70 : Nat := 14902075604610108620
def w71 : Nat := 2459715994191571626
def w72 : Nat := 4919131755279862988
def w73 : Nat := 5787213829741015280
def w74 : Nat := 723401728212336640
def w75 : Nat := 4557361348983324672
def w76 : Nat := 2459565875921944576
def w77 : Nat := 18388250265551646768
def w78 : Nat := 18085043209350738160
def w79 : Nat := 9838263503687778304
def w80 : Nat := 14178673876397771980
def w81 : Nat := 12297829379609766570
def w82 : Nat := 280375465148160
def w83 : Nat := 18388477860177248256
def w84 : Nat := 14974412466062085324
def w85 : Nat := 17506321826814554866
def w86 : Nat := 12153149036796881064
def w87 : Nat := 2314885530818453536
def w88 : Nat := 12249790986447749120
def w89 : Nat := 868294004923223244
def w90 : Nat := 18388477864458649392
def w91 : Nat := 17940362863843014904
def w92 : Nat := 8102099357864587376
def w93 : Nat := 17723071912712929280
def w94 : Nat := 17578393774649966592
def w95 : Nat := 17216923605465353420
def w96 : Nat := 18388250261270298624
def w97 : Nat := 47851479048563370
def w98 : Nat := 18394108034009071564
def w99 : Nat := 47850746040811520
def w100 : Nat := 15046755950319947984
def w101 : Nat := 18229445395933298688
def w102 : Nat := 18229710309516177648
def w103 : Nat := 3472540227093983472
def w104 : Nat := 17072280789786094828
def w105 : Nat := 4919131752989213764
def w106 : Nat := 5497853135693827148
def w107 : Nat := 6872211557990727680
def w108 : Nat := 48038396025285290
def w109 : Nat := 47850748904079360
def w110 : Nat := 13416428005257904128
def w111 : Nat := 66991920646062284
def w112 : Nat := 11574251042342174720
def w113 : Nat := 5787390438796226800
def w114 : Nat := 4268005072857399296
def w115 : Nat := 16927554084232937664
def w116 : Nat := 3038240899322216448
def w117 : Nat := 9259542123273814144
def w118 : Nat := 578721382704613384
def w119 : Nat := 18229670572478745804
def w120 : Nat := 17578658688232845552
def w121 : Nat := 13889366167627297008
def w122 : Nat := 13889101254044418048
def w123 : Nat := 868068828377776128
def w124 : Nat := 17216961135462248174
def w125 : Nat := 3327647950551526958
def w126 : Nat := 16204163393379156160
def w127 : Nat := 18388759339448926208
def w128 : Nat := 13455119822572105776
def w129 : Nat := 9982791526344425472
def w130 : Nat := 2459528346497712128
def w131 : Nat := 13416428008381659696
def w132 : Nat := 18398611856986931200
def w133 : Nat := 8608349214746279936
def w134 : Nat := 13889326430589865164
def w135 : Nat := 67555025218437360
def w136 : Nat := 17294086455919964160
def w137 : Nat := 1012760212086197260
def w138 : Nat := 47888859591746218
def w139 : Nat := 58265324474007552
def w140 : Nat := 3038278428746457634
def w141 : Nat := 4919281872976792780
def w142 : Nat := 14901848220485156864
def w143 : Nat := 57984729979158734
def w144 : Nat := 3511172435728281786
def w145 : Nat := 9259588483150817962
def w146 : Nat := 17149931685391944704
def w147 : Nat := 12297679264776069666
def w148 : Nat := 144680345676153346
def w149 : Nat := 217017207094444032
def w150 : Nat := 3472275313511104512
def w151 : Nat := 14916149568230969088
def w152 : Nat := 12297642465496268970
def w153 : Nat := 6845575888801652480
def w154 : Nat := 18374779942438196480
def w155 : Nat := 17361641477096079360
def w156 : Nat := 12442333119093935116
def w157 : Nat := 12258985240118165504
def w158 : Nat := 58211229374533326
def w159 : Nat := 12297829379609731618
def w160 : Nat := 14612703875225534656
def w161 : Nat := 12587190071096773644
def w162 : Nat := 11719107997039853568
def w163 : Nat := 9187061766998130688
def w164 : Nat := 3399936244479623168
def w165 : Nat := 13474826163322893056
def w166 : Nat := 5497994422938029260
def w167 : Nat := 10127482910086532108
def w168 : Nat := 6076759957906455804
def w169 : Nat := 12587011257156897804
def w170 : Nat := 12258985242972432928
def w171 : Nat := 7378810217756544204
def w172 : Nat := 6510781126416199920
def w173 : Nat := 17940354033255510256
def w174 : Nat := 8102240647264661744
def w175 : Nat := 15986934256530030592
def w176 : Nat := 6872211560685568000
def w177 : Nat := 14902073396996918476
def w178 : Nat := 14178682706850532556
def w179 : Nat := 17723071912881356800
def w180 : Nat := 18398892232452079360
def w181 : Nat := 3038428546443422378
def w182 : Nat := 12153151244410071722
def w183 : Nat := 578900199373056682
def w184 : Nat := 9982979173465631402
def w185 : Nat := 2315037856128608938
def w186 : Nat := 4008627404
def w187 : Nat := 70369774986199280
def w188 : Nat := 18397485888349208560
def w189 : Nat := 17149969068216863744
def w190 : Nat := 66992066672722124
def w191 : Nat := 11574427654260697770
def w192 : Nat := 15986934255957377024
def w193 : Nat := 9838113385990848512
def w194 : Nat := 18085032171284787440
def w195 : Nat := 723390690146385920
def w196 : Nat := 18374967589559402410
def w197 : Nat := 18442521880339415040
def w198 : Nat := 4967132616738131148
def w199 : Nat := 17169072859986054348
def w200 : Nat := 18388532840053604352
def w201 : Nat := 38844142354868906
def w202 : Nat := 1012762419733073422
def w203 : Nat := 18408313354885005312
def w204 : Nat := 13898355705978609888
def w205 : Nat := 868647231623663118
def w206 : Nat := 14757960416534384334
def w207 : Nat := 14755134628700669124
def w208 : Nat := 18443918281581527040
def w209 : Nat := 18220681034127432924
def w210 : Nat := 904252158328474764
def w211 : Nat := 13416276275776991280
def w212 : Nat := 723401728919743018
def w213 : Nat := 16131612394559307776
def w214 : Nat := 8391460049216894068
def w215 : Nat := 10344486871501832192
def w216 : Nat := 10344636989198796936
def w217 : Nat := 16131612394020339712
def w218 : Nat := 17651011002943470844
def w219 : Nat := 289369521805069324
def w220 : Nat := 18446744070559943884
def w221 : Nat := 11718966712524218914
def w222 : Nat := 66991920630464512
def w223 : Nat := 52636039688224768
def w224 : Nat := 70369774969815040
def w225 : Nat := 49258185348874240
def w226 : Nat := 8608349217036894208
def w227 : Nat := 16927554080291684352
def w228 : Nat := 12369984112922984448
def w229 : Nat := 144865785184168618
def w230 : Nat := 12587011254226255872
def w231 : Nat := 11719116830221183658
def w232 : Nat := 13455119819439341568
def w233 : Nat := 38430714538526856
def w234 : Nat := 14767002937602273006
def w235 : Nat := 9607678634631714
def w236 : Nat := 14718964544429114436
def w237 : Nat := 45212605339443360
def w238 : Nat := 17364467268972116730
def w239 : Nat := 2825787833715210
def w240 : Nat := 17316428875798958160
def w241 : Nat := 18014662396467015680
def w242 : Nat := 12610095452247822080
def w243 : Nat := 7378697631201807564
def w244 : Nat := 4966983231465114828
def w245 : Nat := 1157442765948203056
def w246 : Nat := 17216698428919906304
def w247 : Nat := 17433980550203568368
def w248 : Nat := 16204216376095731952
def w249 : Nat := 9838263506551089834
def w250 : Nat := 2314885530279477248
def w251 : Nat := 15046755950858924272
def w252 : Nat := 13527405906596397056
def w253 : Nat := 723401731075648170
def w254 : Nat := 17072280789247118540
def w255 : Nat := 6510615557953351920
def w256 : Nat := 18037191733165486320
def w257 : Nat := 18084767257701908480
def w258 : Nat := 15914838024915844348
def w259 : Nat := 15914820364010310860
def w260 : Nat := 10127694838796963020
def w261 : Nat := 12659337077814394880
def w262 : Nat := 16927600443402535104
def w263 : Nat := 3038287258491813888
def w264 : Nat := 12153149033967255552
def w265 : Nat := 6076574521228066044
def w266 : Nat := 2863311530
def w267 : Nat := 9982941644041390216
def w268 : Nat := 2353729670319055018
def w269 : Nat := 18388197282835070976
def w270 : Nat := 58265320192671744
def w271 : Nat := 14844090874664635904
def w272 : Nat := 14178457530170343424
def w273 : Nat := 14468025737162571968
def w274 : Nat := 12152963597288865792
def w275 : Nat := 11718929183099977728
def w276 : Nat := 1229764174107836416
def w277 : Nat := 4919056696431345664
def w278 : Nat := 361695345325834240
def w279 : Nat := 5787125525213347840
def w280 : Nat := 15987159433075477708
def w281 : Nat := 9838338562536295628
def w282 : Nat := 17723336826464235760
def w283 : Nat := 11574515955925053680
def w284 : Nat := 12731870419501494448
def w285 : Nat := 3617008641903833650
def w286 : Nat := 5787213827046133840
def w287 : Nat := 18085043209519168250
def w288 : Nat := 17601461820663854148
def w289 : Nat := 17293822573129236480
def w290 : Nat := 67553994426286080
def w291 : Nat := 57421771435671756
def w292 : Nat := 18446639212082995360
def w293 : Nat := 186916976765440
def w294 : Nat := 18446463333172183210
def w295 : Nat := 6125175870115086080
def w296 : Nat := 14771750482783227084
def w297 : Nat := 17294087486712115440
def w298 : Nat := 18446742978492890880
def w299 : Nat := 38843549649338368
def w300 : Nat := 2604257260236713518
def w301 : Nat := 18406335303401865216
def w302 : Nat := 18383729000737406976
def w303 : Nat := 4919281873549446348
def w304 : Nat := 17216923603174739148
def w305 : Nat := 18388478753530445824
def w306 : Nat := 57983849497296896
def w307 : Nat := 57984734260560078
def w308 : Nat := 18407672034663333888
def w309 : Nat := 18376093858850078720
def w310 : Nat := 18406493083320451072
def w311 : Nat := 47888862443907754
def w312 : Nat := 2353731869342311082
def w313 : Nat := 12258985251562367522
def w314 : Nat := 18388759348038860800
def w315 : Nat := 13416276272653271040
def w316 : Nat := 16927600444109941482
def w317 : Nat := 12258833507513532416
def w318 : Nat := 18407748197318393856
def w319 : Nat := 18388477860177313584
def w320 : Nat := 38844142624357050
def w321 : Nat := 13455066839855529984
def w322 : Nat := 38995874959501994
def w323 : Nat := 8680820740569200760
def w324 : Nat := 18406335307687424112
def w325 : Nat := 18383729005017702432
def w326 : Nat := 12297679261912793088
def w327 : Nat := 7378847747180785390
def w328 : Nat := 18398893323373772800
def w329 : Nat := 18442521884633399280
def w330 : Nat := 1085102592318504960
def w331 : Nat := 18388478757811847168
def w332 : Nat := 18407672038949204016
def w333 : Nat := 14935343742721523712
def w334 : Nat := 18408238296036540416
def w335 : Nat := 17578095738279293168
def w336 : Nat := 13898373366884135152
def w337 : Nat := 18220663373221907660
def w338 : Nat := 904322801950575820
def w339 : Nat := 18443912762548551680
def w340 : Nat := 3511118860306219008
def w341 : Nat := 3511172434910773248
def w342 : Nat := 14935571634503811072
def w343 : Nat := 3511119590450659498
def w344 : Nat := 3511383816838770938
def w345 : Nat := 14935568335151418436
def w346 : Nat := 67216221018180812
def w347 : Nat := 18394051958916041932
def w348 : Nat := 70633657776926960
def w349 : Nat := 18397469395674788080
def w350 : Nat := 18406493087606046704
def w351 : Nat := 10304252442497257216
def w352 : Nat := 723437050191817258
def w353 : Nat := 18374401688980160512
def w354 : Nat := 11574429861705458338
def w355 : Nat := 17289265982463803392
def w356 : Nat := 17149931681398915072
def w357 : Nat := 13816831721611460608
def w358 : Nat := 18157374547676889088
def w359 : Nat := 13474826160185540608
def w360 : Nat := 5835241182153339120
def w361 : Nat := 18037181425401262320
def w362 : Nat := 4210749680
def w363 : Nat := 18014662392272650240
def w364 : Nat := 14844088675641379840
def w365 : Nat := 57984721389224140
def w366 : Nat := 18446744070762066160
def w367 : Nat := 12610095449311805440
def w368 : Nat := 3511171843022794800
def w369 : Nat := 2459715996482185898
def w370 : Nat := 9838301035975322282
def w371 : Nat := 723578340130859690
def w372 : Nat := 11574438692326648490
def w373 : Nat := 17169109658704334028
def w374 : Nat := 67253750440185036
def w375 : Nat := 13816762182857064448
def w376 : Nat := 18393901841228025036
def w377 : Nat := 5835065305926267120
def w378 : Nat := 70644695842222320
def w379 : Nat := 14844090874631080960
def w380 : Nat := 57984729979027660
def w381 : Nat := 18397292786630062320
def w382 : Nat := 13416428006066368560
def w383 : Nat := 3511172435719237680
def w384 : Nat := 18407899929923026944
def w385 : Nat := 38995872105269898
def w386 : Nat := 18388197278553735168
def w387 : Nat := 13455272147882261178
def w388 : Nat := 18388478749235478528
def w389 : Nat := 12258833510367764512
def w390 : Nat := 3511324168332950202
def w391 : Nat := 4340609055471759600
def w392 : Nat := 14766740231632584704
def w393 : Nat := 3727573117447110656
def w394 : Nat := 17364191317323284480
def w395 : Nat := 1130122031756410880
def w396 : Nat := 17940089119807373312
def w397 : Nat := 17867750050775891968
def w398 : Nat := 17940239237504338056
def w399 : Nat := 578862669948815496
def w400 : Nat := 9259550953726576776
def w401 : Nat := 17506054705618485248
def w402 : Nat := 18301784464964780032
def w403 : Nat := 17506092235042726434
def w404 : Nat := 3399973773903864354
def w405 : Nat := 17072020291429597184
def w406 : Nat := 5497769246392582144
def w407 : Nat := 12948693356635160576
def w408 : Nat := 9259626012575059148
def w409 : Nat := 12442509728149187756
def w410 : Nat := 17072196900484849824
def w411 : Nat := 12948869965690413216
def w412 : Nat := 578937728797297868
def w413 : Nat := 14612714913291487946
def w414 : Nat := 14901859258551110154
def w415 : Nat := 4268016110923352586
def w416 : Nat := 14718889485580632064
def w417 : Nat := 18437117630362799308
def w418 : Nat := 38505773387009228
def w419 : Nat := 3679722371395158016
def w420 : Nat := 17316340571271331840
def w421 : Nat := 18443912766842859760
def w422 : Nat := 45300909867069680
def w423 : Nat := 1082271285704458240
def w424 : Nat := 9259400836029612032
def w425 : Nat := 578712552251850752
def w426 : Nat := 18374401693258284284
def w427 : Nat := 1157478087220277296
def w428 : Nat := 2314850209007403008
def w429 : Nat := 17506319619201364208
def w430 : Nat := 144678138062962688
def w431 : Nat := 15046791272130998512
def w432 : Nat := 4629912348881109184
def w433 : Nat := 12731729132257292336
def w434 : Nat := 17072245467975044300
def w435 : Nat := 3617006434290642992
def w436 : Nat := 15914873346187918588
def w437 : Nat := 2459565878785256106
def w438 : Nat := 9259542121117908992
def w439 : Nat := 17940362863708270832
def w440 : Nat := 578721382569869312
def w441 : Nat := 8102099360020492528
def w442 : Nat := 18374403900837788924
def w443 : Nat := 17506321826780868848
def w444 : Nat := 144680345642467328
def w445 : Nat := 4629771063792812224
def w446 : Nat := 17651002172625452284
def w447 : Nat := 289360691487050764
def w448 : Nat := 12731870417345589296
def w449 : Nat := 18394107449902432204
def w450 : Nat := 13474975694622569216
def w451 : Nat := 5497853137849732300
def w452 : Nat := 14468034567480590528
def w453 : Nat := 3617008641870147632
def w454 : Nat := 18014673391415521280
def w455 : Nat := 70369817935216880
def w456 : Nat := 10127624195174829068
def w457 : Nat := 18397485201164926960
def w458 : Nat := 12610271371423911680
def w459 : Nat := 13455272145557925936
def w460 : Nat := 9982943849330245632
def w461 : Nat := 17216886076041068544
def w462 : Nat := 2459715993618874368
def w463 : Nat := 13527593553717559296
def w464 : Nat := 9838301033112010752
def w465 : Nat := 18084954904823070720
def w466 : Nat := 723578337267548160
def w467 : Nat := 12659524724935557120
def w468 : Nat := 11574438689463336960
def w469 : Nat := 48038393161973760
def w470 : Nat := 15408221703705526272
def w471 : Nat := 14974399220382941376
def w472 : Nat := 6293499005738876928
def w473 : Nat := 6727533419927764992
def w474 : Nat := 18229458641612442636
def w475 : Nat := 9944099712153979392
def w476 : Nat := 38844139500601482
def w477 : Nat := 8463671076683317248
def w478 : Nat := 12153140206344118432
def w479 : Nat := 9982802564410378762
def w480 : Nat := 11719105792155230368
def w481 : Nat := 3038251937388169738
def w482 : Nat := 14178532589018825796
def w483 : Nat := 12153113714985830536
def w484 : Nat := 5497844305241064516

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w21,w124,w1],[w0,w2,w85],[w0,w284,w2],[w0,w104,w1],[w25,w2,w1],[w86,w2,w1],[w285,w0,w1],[w29,w286,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w21,w0,w2,w1],[w0,w2,w124,w1],[w8,w0,w2,w1],[w30,w0,w2,w1],[w0,w2,w1,w287],[w29,w0,w2,w1],[w13,w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 252205427482166144
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [128,256,512]
def s1_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 8191 3 13 8192 67117057 549755813887 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [53216]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 628261734531467448
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,32,128,2048]
def s4_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,0,1,3]]
def s4_d_3 : List (List Nat) := [[w21,w2,w1,w4],[w135,w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 4 [12816]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 3381691970726276846
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s5_QM : List Nat := [1,16,256,4096,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3093457196460944110
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s6_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 646276407923050744
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,64,128,2048]
def s7_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12460524401540771052
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s8_QM : List Nat := [1,2,16,256,512,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 628525892200102136
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_8 : SliceProp true s9_R s9_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false),(71776119077928960,3,[0,2,1],false),(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(12249977906276641280,3,[1,2,4],false),(14699973487531969536,3,[0,2,4],false),(12297641735351828480,3,[1,2,3],false),(18374966859414961920,4,[0,1,2,4],false),(71777214294589695,4,[0,2,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_8
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,0,1)]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6,12,15,20,21,23,27],[0,1,2,8,16,22,25,26,28,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,64,4096,32768,1048576,2097152,8388608,134217728]
def s9_QM : List Nat := [1,2,4,256,65536,4194304,33554432,67108864,268435456,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 11 11 1023 10 10 1024 (ofL [1127000493261825,1074791425]) (ofL [1152921504606846975,1099511627775]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[10,9,2,3,8,11,4,0,1,5,12,6,13,14,15,16],[20,7,17,18,19,21,22,23]]
def s9_d_3 : List (List Nat) := [[w2,w1,w288,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w21,w11,w1,w4,w3],[w21,w2,w136,w1,w3],[w21,w2,w26,w1,w4],[w9,w105,w1,w4,w3],[w105,w2,w136,w1,w3],[w105,w2,w26,w1,w4],[w106,w0,w1,w4,w3],[w0,w2,w1,w93,w4],[w0,w2,w1,w94,w4],[w0,w2,w136,w26,w1],[w135,w0,w2,w26,w1],[w0,w2,w289,w26,w1],[w290,w0,w2,w26,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 3 [2165]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 13 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w21,w0,w2,w1,w4,w3],[w21,w2,w1,w4,w3],[w105,w2,w1,w4,w3],[w30,w0,w2,w1,w4,w3],[w29,w0,w2,w1,w4,w3],[w0,w11,w2,w1,w4,w3],[w9,w0,w2,w1,w4,w3],[w0,w2,w136,w1,w3],[w135,w0,w2,w1,w3],[w0,w2,w26,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 13) (nx := s9_x_4) (decHints s9_P 64 [11032424509401682466,7731382804472279563,12687863563490637419,1755138604037546681,12683457852994533185,179682491]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 10 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 10) (nx := s9_x_5) (decHints s9_P 36 [4760932776280208037,16155591878585818626,567553615506737937]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 3092542385606552298
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,22,30),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,6,14,22],[0,2,4,8,16,30])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,64,16384,4194304]
def s10_QM : List Nat := [1,4,16,256,65536,1073741824]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 4 6 64 266305 16777215 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 166072770328658510
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[0,2],[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,64,512]
def s11_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,1,3]]
def s11_d_3 : List (List Nat) := [[w291,w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 4 [12816]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 10014469530089851642
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s12_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 9851774511022115000
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,128,2048,32768]
def s13_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3092331279373970154
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s14_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 12465028069888666876
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s15_QM : List Nat := [1,2,256,512,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 9262356915991249034
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,8,128,32768]
def s16_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9262461369595912074
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (17294086455919964160,3,[4,0,1],true) := mkSlice (w := 12) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (18374966859414961920,4,[4,0,2,1],true) := mkSlice (w := 8) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (56294136361779,3,[3,0,2],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (281470681808895,4,[1,3,0,2],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(217020518514230019,3,[0,3,4],false),(3689348814741910323,5,[0,3,2,4],false),(14757395258967641292,4,[0,2,3,4],false),(12297829382473034410,4,[3,4,2,1],true),(12249977906276641280,3,[4,2,1],true),(17361641481138401520,4,[1,0,3,4],false),(12297641735351828480,3,[3,2,1],true),(17294086455919964160,3,[4,0,1],true),(18374966859414961920,4,[4,0,2,1],true),(56294136361779,3,[3,0,2],false),(281470681808895,4,[1,3,0,2],false),(18446462603027742720,4,[0,1,2,3],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,7,8,9,11,12,14,15,17,19,31],[0,4,5,6,13,18,24,25,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,128,256,512,2048,4096,16384,32768,131072,524288,2147483648]
def s17_QM : List Nat := [1,16,32,64,8192,262144,16777216,33554432,134217728,268435456,536870912,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 12 12 4095 11 12 4096 (ofL [281543712968705,281543712968705,1]) (ofL [1152921504606846975,1152921504606846975,4095]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,4,3,5,0,8,7,10,11,2,12,6,9,13,14,15],[16,17]]
def s17_d_4 : List (List Nat) := [[w62,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [4]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 1 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w8,w0,w1,w4,w3],[w30,w0,w2,w4,w3],[w29,w0,w2,w4,w3],[w13,w0,w1,w4,w3],[w0,w2,w1,w12,w4],[w82,w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 1) (nx := s17_x_4) (decHints s17_P 59 [811004325305403648,10453456383558885924,1521678339683860490,456663660827604507]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 6 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 6) (nx := s17_x_5) (decHints s17_P 37 [5913854347350942176,6000448692040139378,1525595392672627]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 10004899234850573016
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[3,4,6,7,9,11,15],[0,1,2,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,64,128,512,2048,32768]
def s18_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [36832]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 550010496986777506
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,32,128,256,512,1024]
def s19_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [45024]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 9261849998181053312
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s20_B s18_B s18_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[7,8,13,19,31],[0,3,5,6,10,17,18,24,27,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [128,256,8192,524288,2147483648]
def s20_QM : List Nat := [1,8,32,64,1024,131072,262144,16777216,134217728,536870912,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 : List (List Nat) := [[w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [118752]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 17886906704432140
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,2,6),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s21_B s19_B s19_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,3,10,15,16,18,20],[0,6,7,13,14,22,24,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,1024,32768,65536,262144,1048576]
def s21_QM : List Nat := [1,64,128,8192,16384,4194304,16777216,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 7 8 256 282578800148737 72057594037927935 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [135136]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 9271468568852750218
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3472328296227680304,5,[0,4,3],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (12297829382473034410,5,[3,4,2,1],true) := mkSlice (w := 1) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (17294086455919964160,3,[4,0,1],true) := mkSlice (w := 12) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (18374966859414961920,4,[4,0,2,1],true) := mkSlice (w := 8) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (56294136361779,3,[3,0,2],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (2459565876494606882,3,[3,2,4],true) := mkSlice (w := 1) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (281470681808895,4,[1,3,0,2],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (264913582878960,3,[1,3,0],false) := mkSlice (w := 4) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(3472328296227680304,5,[0,4,3],false),(12297829382473034410,5,[3,4,2,1],true),(217020518514230019,3,[0,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(868082074056920076,3,[0,3,4],false),(12249977906276641280,3,[4,2,1],true),(17294086455919964160,3,[4,0,1],true),(18374966859414961920,4,[4,0,2,1],true),(3689348814741910323,6,[0,2,4,3],false),(56294136361779,3,[3,0,2],false),(14757395258967641292,4,[0,2,3,4],false),(2459565876494606882,3,[3,2,4],true),(281470681808895,4,[1,3,0,2],false),(264913582878960,3,[1,3,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(1,[(0,0,1)]),(1,[]),(2,[]),(1,[(2,2,3)]),(3,[]),(4,[]),(0,[(2,0,2)]),(5,[]),(6,[]),(7,[]),(8,[(2,0,2),(3,4,3)]),(3,[(2,0,3),(3,4,2)]),(9,[]),(10,[]),(8,[]),(11,[]),(12,[]),(8,[(0,0,3)]),(3,[(0,0,2)]),(13,[]),(8,[(2,0,2)]),(3,[(2,0,3)]),(8,[(3,2,3)]),(3,[(2,2,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,7,9,10,12,14,15,17,19,21,31],[2,4,5,6,13,16,22,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,128,512,1024,4096,16384,32768,131072,524288,2097152,2147483648]
def s22_QM : List Nat := [4,16,32,64,8192,65536,4194304,33554432,67108864,134217728,268435456,536870912,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 26 26 8191 12 13 8192 (ofL [4504149450301441,144132782409646112,8389632]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[3,11,0,16,6,9,18,15,4,2,10,14,24,26,27,31],[32,33,28,29,30,17,35,21,25,7,34,1,36,38,40,46],[47,5,8,12,13,19,20,37,39,41,42,43,44,45,22,23],[48,49,50,51]]
def s22_d_4 : List (List Nat) := [[w8,w152,w1,w4,w3],[w87,w153,w0,w4,w3],[w87,w107,w0,w4,w3],[w20,w87,w30,w4,w3],[w20,w153,w30,w2,w3],[w82,w20,w30,w2,w3],[w18,w30,w2,w4,w3],[w30,w152,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 4 [598210]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 8 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w8,w0,w1,w12,w4,w3],[w82,w8,w0,w1,w4,w3],[w87,w30,w0,w4,w3],[w153,w30,w0,w2,w4,w3],[w30,w0,w2,w4,w3,w292],[w107,w30,w0,w2,w4,w3],[w20,w30,w2,w4,w3],[w30,w0,w2,w12,w4,w3],[w82,w30,w0,w2,w4,w3],[w293,w0,w2,w1,w4,w3],[w82,w52,w0,w2,w1,w3],[w0,w2,w1,w4,w3,w294],[w82,w20,w0,w2,w1,w3],[w295,w0,w2,w1,w4,w3],[w82,w6,w0,w2,w1,w4],[w48,w0,w2,w1,w196,w3],[w0,w2,w1,w196,w3],[w48,w0,w2,w1,w154,w3],[w0,w2,w1,w154,w4,w3],[w0,w2,w1,w154,w3],[w48,w0,w2,w1,w12,w4],[w48,w82,w0,w2,w1,w4],[w18,w0,w2,w1,w4,w3],[w152,w0,w2,w1,w4,w3],[w0,w296,w1,w4,w3],[w0,w2,w297,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 8) (nx := s22_x_4) (decHints s22_P 74 [10046540674419794608,16999717269115431744,13086150688478873522,10716607007827778308,1857948054072238565,8670965760721095568,4706133265]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 26 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w8,w0,w1,w4,w3],[w30,w0,w2,w4,w3],[w52,w0,w2,w1,w4,w3],[w20,w0,w2,w1,w4,w3],[w6,w0,w2,w1,w4,w3],[w48,w0,w2,w1,w4,w3],[w0,w2,w1,w12,w4,w3],[w0,w2,w1,w4,w3,w298],[w82,w0,w2,w1,w4,w3],[w14,w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 26) (nx := s22_x_5) (decHints s22_P 285 [8842724936913920819,5959918575281111723,13067237963774313787,12817279853333617544,3464951838168722949,16171218311013761911,3995538515718488083,13402719211621483585,8288360657087107077,458819334995985975,4936920666244303627,203173058505001912,818613126894192190,5506090748657494827,7243026300086242059,5849702464815740619,1590919139348357136,9473100608374381342,14825766074088581188,12804223786547397313,9039064201595809213,1231972079638754071,1707653416951382]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 10 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 10) (nx := s22_x_6) (decHints s22_P 27 [12716791248945590755,5035942351134038792,807377001310]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 9223522302728112298
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,27,31),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,7,11,31],[0,9,17,23,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [2,128,2048,2147483648]
def s23_QM : List Nat := [1,512,131072,8388608,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 63 4 6 64 266305 16777215 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_4 : List (List Nat) := [[w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 9867668192123486192
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s24_B s15_B s15_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[4,8,20,23,27],[0,19,24,25,26])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,256,1048576,8388608,134217728]
def s24_QM : List Nat := [1,524288,16777216,33554432,67108864]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 5 5 32 1082401 33554431 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 12548205236931800622
def s25_R : List Nat := [0,1,2,3,4,5]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,49,57),(4,1,17),(5,21,53)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (71776119077928960,6,[5,0,2,1],false) := mkSlice (w := 16) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (12297829382473034410,7,[1,2,4,3,5],true) := mkSlice (w := 1) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (14757395258967641292,5,[2,0,4,3,5],true) := mkSlice (w := 2) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (71776119061217280,5,[0,2,1],false) := mkSlice (w := 48) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (18374966859414961920,7,[0,5,4,1,2],false) := mkSlice (w := 8) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (18446462598732840960,6,[0,3,1,2],false) := mkSlice (w := 48) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (71777214277877760,6,[0,4,2,1],false) := mkSlice (w := 32) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (18446462603027742720,7,[5,0,3,1,2],false) := mkSlice (w := 16) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (71777214294589695,7,[5,0,4,2,1],false) := mkSlice (w := 0) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (18446744069414584320,8,[0,3,4,1,2],false) := mkSlice (w := 32) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (17361641481138401520,5,[0,5,3,4,1],false) := mkSlice (w := 4) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (1085102592571150095,5,[3,5,1,0,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(71776119077928960,6,[5,0,2,1],false),(12297829382473034410,7,[1,2,4,3,5],true),(14757395258967641292,5,[2,0,4,3,5],true),(71776119061217280,5,[0,2,1],false),(18374966859414961920,7,[0,5,4,1,2],false),(18446462598732840960,6,[0,3,1,2],false),(71777214277877760,6,[0,4,2,1],false),(18446462603027742720,7,[5,0,3,1,2],false),(71777214294589695,7,[5,0,4,2,1],false),(18446744069414584320,8,[0,3,4,1,2],false),(17361641481138401520,5,[0,5,3,4,1],false),(1085102592571150095,5,[3,5,1,0,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1),(0,1,2)]),(1,[(3,1,2),(0,0,1)]),(2,[(0,1,2)]),(1,[(0,0,1),(0,2,3)]),(1,[(2,2,3),(0,0,1)]),(1,[(0,0,1),(0,2,4)]),(1,[(2,2,4),(0,0,1)]),(1,[(0,0,1)]),(1,[(1,1,2),(0,5,0)]),(3,[]),(3,[(2,0,2)]),(1,[(1,1,3),(0,0,1)]),(1,[(2,1,3),(0,0,1)]),(1,[(0,1,4),(0,0,1)]),(1,[(3,1,4),(0,0,1)]),(1,[(0,3,4),(0,0,1)]),(1,[(3,3,4),(0,0,1)]),(4,[(2,0,4),(3,5,3)]),(2,[(0,3,4)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(3,[(2,1,2)]),(4,[(3,1,2)]),(5,[(0,0,2),(1,4,3)]),(0,[(0,1,3),(1,4,2)]),(0,[(0,1,3),(3,4,2)]),(5,[(0,0,2),(3,4,3)]),(0,[(1,1,3),(0,4,2)]),(5,[(1,0,2),(0,4,3)]),(0,[(1,1,3),(2,4,2)]),(5,[(1,0,2),(2,4,3)]),(5,[]),(3,[(1,0,2)]),(3,[(3,0,2)]),(1,[(0,2,3)]),(3,[(1,0,1)]),(0,[(2,1,2),(1,4,3)]),(5,[(2,0,3),(1,4,2)]),(5,[(2,0,3),(3,4,2)]),(0,[(2,1,2),(3,4,3)]),(3,[(3,0,1)]),(0,[(1,1,2)]),(3,[(1,0,2),(0,3,1)]),(3,[(0,0,1)]),(4,[(0,0,2),(1,5,4)]),(4,[(0,0,2),(3,5,3)]),(3,[(0,0,2)]),(3,[(2,0,1)]),(4,[(0,0,2),(0,3,4)]),(2,[(0,1,2),(0,3,4)]),(4,[(2,0,2),(0,3,4)]),(6,[(1,0,3),(0,4,2)]),(6,[(1,0,3),(2,4,2)]),(6,[(2,0,2),(1,4,3)]),(6,[(2,0,2),(3,4,3)]),(3,[(3,0,1),(1,3,2)]),(4,[(0,0,1),(0,3,4)]),(4,[(2,0,4),(1,5,3)]),(4,[(0,3,4),(0,1,2)]),(6,[(2,2,3)]),(4,[(3,0,3),(0,3,4)]),(4,[(2,0,1),(0,3,4)]),(4,[(3,1,2),(0,3,4)]),(4,[(0,1,2)]),(4,[(2,0,2),(3,1,2)]),(7,[]),(8,[]),(9,[]),(10,[]),(1,[(3,0,1),(0,0,1)]),(8,[(2,1,3),(3,5,4)]),(7,[(2,1,4),(3,5,3)]),(4,[(2,3,4),(0,0,3)]),(11,[]),(4,[]),(4,[(2,3,4)]),(1,[(2,2,3)]),(1,[(0,2,4)]),(1,[(0,0,2),(1,5,1)]),(7,[(0,1,3),(1,5,4)]),(1,[(0,0,2),(3,5,1)]),(7,[(0,1,3),(3,5,4)]),(1,[]),(1,[(3,0,1),(0,2,3)]),(1,[(2,2,3),(3,0,1)]),(1,[(3,0,1),(0,2,4)]),(1,[(2,0,1)]),(8,[(2,1,3),(1,5,4)]),(7,[(2,1,4),(1,5,3)]),(0,[(2,1,3),(3,1,3)]),(1,[(0,0,2)]),(1,[(2,2,4)]),(1,[(2,0,2)]),(0,[(2,1,3)]),(5,[(2,0,2)]),(7,[(2,1,3)]),(4,[(0,0,2),(2,0,3)]),(1,[(1,0,1)]),(2,[]),(1,[(3,0,1),(3,5,3)]),(1,[(3,0,1),(1,5,3)]),(9,[(2,0,4),(1,5,3)]),(9,[(2,0,4),(3,5,3)]),(1,[(3,1,2),(1,5,0)]),(1,[(3,1,2),(3,5,0)]),(4,[(0,3,4)]),(8,[(0,3,4),(3,5,1)]),(0,[(0,2,3),(3,4,1)]),(6,[(0,2,3),(3,4,0)]),(0,[(2,2,3)]),(4,[(2,2,3)]),(4,[(0,2,3)]),(4,[(2,2,4)]),(4,[(0,2,4)]),(5,[(0,0,2)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(5,[(3,0,2)]),(4,[(0,0,2),(0,5,1)]),(5,[(1,0,2)]),(0,[(1,1,3)]),(4,[(0,0,2)]),(4,[(0,0,2),(0,1,2)]),(1,[(1,0,2),(0,5,1)]),(1,[(1,0,2),(2,5,1)]),(1,[(1,0,2),(0,5,4)]),(9,[(0,0,2),(1,5,3)]),(7,[(0,1,3)]),(1,[(2,0,2),(1,5,3)]),(1,[(2,0,2),(3,5,4)]),(9,[(0,0,2),(3,5,3)]),(5,[(2,0,3)]),(7,[(2,1,4)]),(0,[(0,1,2)]),(5,[(0,0,3)]),(0,[(3,1,2)]),(5,[(3,0,3)]),(5,[(1,0,3)]),(1,[(1,1,2),(0,5,4)]),(9,[(0,0,2),(1,5,4)]),(7,[(0,1,4)]),(0,[(2,1,2)]),(1,[(2,1,2),(3,5,4)]),(9,[(0,0,2),(3,5,4)]),(1,[(0,2,4),(0,2,3)]),(1,[(2,2,3),(2,2,4)]),(9,[(0,0,2),(2,5,1)]),(1,[(2,2,3),(0,2,4)]),(1,[(2,2,4),(0,2,4)]),(0,[(0,2,3)]),(5,[(0,2,3)]),(0,[(1,2,3)]),(5,[(1,2,3)]),(0,[(3,2,3)]),(5,[(2,2,3)]),(5,[(3,2,3)]),(4,[(0,0,2),(1,5,3)]),(1,[(3,0,1)]),(1,[(3,0,1),(1,1,2)]),(4,[(0,0,2),(3,5,4)]),(1,[(3,0,1),(2,1,2)]),(9,[(0,0,2),(2,5,3)]),(9,[(0,0,2),(0,5,3)]),(9,[(0,0,2),(2,5,4)]),(9,[(0,0,2),(0,5,4)]),(1,[(0,2,4),(0,5,3)]),(1,[(0,2,4),(2,5,3)]),(4,[(2,3,4),(0,0,2)]),(4,[(2,0,2),(2,3,4)]),(9,[(2,0,3),(3,0,3)]),(9,[(0,3,4),(3,5,0)]),(9,[(2,3,4),(3,5,0)]),(6,[]),(9,[(1,0,3),(2,0,3)]),(6,[(2,0,3)]),(9,[(0,0,3),(2,0,1)]),(6,[(0,0,3)]),(9,[(2,0,1),(2,0,3)]),(9,[(1,0,3),(0,0,3)]),(6,[(1,0,3)]),(9,[(1,0,3),(2,0,1)]),(1,[(0,3,4),(1,0,4)]),(4,[(0,0,1),(3,5,2)]),(9,[(1,0,3),(2,5,4)]),(9,[(2,0,4)]),(1,[(1,0,4),(0,5,1)]),(1,[(1,0,4),(2,5,1)]),(9,[(3,3,4),(3,5,0)]),(9,[(1,3,4),(0,5,0)]),(9,[(3,0,3),(0,0,3)]),(1,[(3,0,4),(0,3,4)]),(9,[(3,0,3),(2,0,1)]),(9,[(2,0,4),(3,0,4)]),(9,[(1,0,4),(2,0,4)]),(6,[(0,0,2)]),(9,[(0,0,4),(2,0,1)]),(6,[(3,0,2)]),(1,[(0,1,4),(0,3,4)]),(9,[(2,0,1),(2,0,4)]),(9,[(0,3,4),(2,0,4)]),(9,[(2,3,4),(2,0,4)]),(9,[(1,0,4),(0,0,4)]),(9,[(1,0,4),(2,0,1)]),(9,[(2,0,3)]),(1,[(3,1,4),(1,5,0)]),(1,[(3,1,4),(3,5,0)]),(9,[(3,0,4),(0,0,4)]),(9,[(0,3,4),(0,0,4)]),(9,[(2,3,4),(0,0,4)]),(9,[(3,0,4),(2,0,1)]),(1,[(2,1,4),(0,3,4)]),(9,[(0,3,4),(2,0,1)]),(1,[(0,3,4)]),(9,[(1,3,4),(2,0,1)]),(9,[(2,3,4),(2,0,1)]),(9,[(3,3,4),(2,0,1)]),(1,[(3,3,4),(3,5,2)]),(1,[(3,3,4),(2,2,4)]),(6,[(0,2,3)]),(1,[(3,3,4)]),(6,[(1,2,3)]),(6,[(3,2,3)]),(1,[(2,2,4),(1,5,3)]),(9,[(0,0,4),(0,5,3)]),(9,[(1,3,4),(3,5,0)]),(9,[(2,0,4),(0,5,3)]),(4,[(2,3,4),(0,0,1)]),(9,[(0,0,4),(2,5,3)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(0,2,3),(3,5,4)]),(0,[(1,2,3),(0,4,1)]),(4,[(2,3,4),(0,1,2)]),(0,[(3,2,3),(2,2,3)]),(7,[(2,3,4),(3,3,4)]),(5,[(2,2,3),(3,2,3)]),(8,[(2,3,4)]),(4,[(1,3,4)]),(9,[(3,3,4),(1,5,1)]),(11,[(0,0,1)]),(4,[(3,3,4)]),(8,[(2,1,4)]),(8,[(0,1,4)]),(8,[(2,1,3)]),(8,[(0,1,3)]),(9,[(2,0,3),(0,0,3)]),(9,[(0,0,3),(1,5,4)]),(4,[(0,0,3)]),(9,[(0,0,3),(3,5,4)]),(9,[(0,0,3),(1,3,4)]),(9,[(2,3,4),(0,0,3)]),(7,[(3,1,3)]),(4,[(2,0,3)]),(9,[(0,0,3)]),(4,[(2,0,3),(1,5,4)]),(9,[(2,0,3),(1,5,4)]),(9,[(2,0,3),(3,5,4)]),(4,[(2,0,3),(3,5,4)]),(9,[(2,0,3),(0,0,2)]),(9,[(2,0,3),(1,3,4)]),(4,[(2,3,4),(2,0,3)]),(9,[(2,3,4),(2,0,3)]),(9,[(2,0,4),(0,0,4)]),(9,[(0,0,4),(1,5,3)]),(9,[(0,0,4),(3,5,3)]),(1,[(3,1,2)]),(7,[(3,1,4)]),(4,[(0,0,4)]),(4,[(2,0,4)]),(9,[(0,0,4)]),(7,[(1,1,4)]),(8,[(0,3,4)]),(8,[(1,3,4)]),(8,[(3,3,4)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(9,[(0,0,2)]),(9,[(0,3,4)]),(7,[(0,3,4)]),(9,[(0,0,2),(0,3,4)]),(9,[(1,3,4)]),(7,[(1,3,4)]),(9,[(0,0,2),(1,3,4)]),(9,[(2,3,4)]),(7,[(2,3,4)]),(9,[(2,3,4),(0,0,2)]),(9,[(3,3,4)]),(7,[(3,3,4)]),(9,[(3,3,4),(0,0,2)]),(4,[(2,0,2)]),(9,[(3,0,3)]),(1,[(0,0,4)]),(1,[(1,0,4)]),(1,[(3,0,4)]),(1,[(2,0,4)]),(9,[(3,0,4)]),(1,[(0,1,4)]),(1,[(1,1,4)]),(1,[(3,1,4)]),(1,[(2,1,4)]),(9,[(2,0,1)]),(9,[(2,3,4),(0,3,4)]),(9,[(0,3,4),(3,3,4)]),(9,[(0,3,4),(1,3,4)]),(9,[(2,3,4),(1,3,4)]),(9,[(3,3,4),(1,3,4)]),(9,[(2,3,4),(3,3,4)]),(9,[(3,3,4),(3,5,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,5,9,10,11,13,18,26,33,34,35,37,41,43,45,50,53,57,58,59,61,63],[0,12,15,16,19,21,22,24,25,27,29,30,31,32,38,39,40,47,49,51,52,55,56,60,62])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,32,512,1024,2048,8192,262144,67108864,8589934592,17179869184,34359738368,137438953472,2199023255552,8796093022208,35184372088832,1125899906842624,9007199254740992,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,9223372036854775808]
def s25_QM : List Nat := [1,4096,32768,65536,524288,2097152,4194304,16777216,33554432,134217728,536870912,1073741824,2147483648,4294967296,274877906944,549755813888,1099511627776,140737488355328,562949953421312,2251799813685248,4503599627370496,36028797018963968,72057594037927936,1152921504606846976,4611686018427387904]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 310 310 33554431 22 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1023]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[66,32,83,0,10,99,69,74,173,67,75,68,8,87,158,78],[35,3,77,98,20,280,286,122,96,128,95,283,289,91,133,141],[229,230,106,151,266,115,76,132,110,155,150,285,119,154,288,135],[241,103,94,64,72,93,272,237,58,102,89,156,153,254,273,274],[118,279,147,204,60,152,185,18,138,270,243,282,33,88,120,71],[92,105,137,238,121,244,310,41,52,79,81,125,180,197,248,269],[312,350,104,127,140,144,175,195,220,242,245,11,28,30,253,268],[278,314,315,44,97,124,252,313,6,316,320,328,19,343,357,371],[100,219,222,4,5,319,321,323,326,327,360,36,362,37,373,383],[86,432,131,259,329,331,333,334,336,339,345,351,352,365,366,372],[381,382,84,85,101,433,434,518,546,186,213,872,267,271,311,322],[325,332,340,342,22,349,29,354,355,31,367,374,386,401,412,416],[422,80,82,107,117,522,523,540,183,276,277,302,305,308,317,324],[335,337,344,347,353,356,34,359,39,42,369,376,379,384,388,389],[394,395,396,397,398,399,48,403,406,409,413,418,419,424,427,428],[70,450,451,453,480,481,482,485,499,502,507,515,519,542,550,552],[554,559,568,780,221,890,893,275,281,287,294]]
def s25_d_3 : List (List Nat) := [[w125,w6,w4,w197],[w125,w6,w155,w63],[w299,w34,w0,w2],[w300,w6,w4,w5],[w108,w6,w2,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 5 = s25_d_3.length := rfl
def s25_d_4_0 : List (List Nat) := [[w0,w2,w1,w301,w3],[w0,w2,w1,w302,w3],[w28,w8,w6,w12,w5],[w14,w28,w8,w6,w5],[w28,w8,w6,w4,w16],[w33,w28,w8,w6,w4],[w8,w198,w6,w1,w5],[w28,w8,w35,w6,w5],[w8,w6,w199,w1,w5],[w17,w28,w8,w6,w5],[w8,w303,w6,w1,w4],[w28,w8,w10,w6,w4],[w8,w6,w304,w1,w4],[w53,w28,w8,w6,w4],[w28,w125,w6,w4,w5],[w28,w8,w6,w63,w5],[w68,w28,w8,w6,w5],[w8,w6,w156,w4,w5],[w8,w88,w6,w95,w1],[w137,w8,w10,w6,w4],[w109,w8,w10,w2,w1],[w9,w8,w6,w4,w197],[w9,w8,w6,w155,w63],[w0,w2,w1,w200,w3],[w0,w23,w1,w305,w3],[w157,w0,w23,w1,w3],[w201,w0,w23,w1,w3],[w6,w0,w23,w1,w127],[w48,w0,w23,w1,w127],[w306,w0,w23,w1,w3],[w307,w0,w23,w1,w3],[w0,w23,w1,w200,w3],[w158,w202,w0,w3,w5],[w0,w110,w11,w2,w3],[w9,w0,w110,w2,w3],[w6,w0,w110,w2,w1],[w0,w2,w1,w308,w3],[w18,w6,w2,w47,w5],[w6,w81,w2,w47,w4],[w33,w17,w34,w0,w2],[w18,w34,w6,w2,w5],[w34,w6,w81,w2,w4],[w17,w36,w81,w2,w1],[w18,w6,w2,w43,w5],[w6,w81,w2,w43,w4],[w18,w28,w6,w2,w5],[w28,w6,w81,w2,w4],[w18,w6,w2,w59,w1],[w18,w6,w54,w2,w1],[w17,w19,w81,w2,w1],[w18,w6,w2,w1,w65],[w0,w2,w1,w65,w309],[w18,w6,w38,w1,w5],[w6,w81,w38,w1,w4],[w18,w6,w49,w1,w5],[w6,w81,w49,w1,w4],[w18,w6,w66,w2,w1],[w81,w128,w2,w1,w4],[w129,w81,w2,w1,w4],[w6,w0,w2,w1,w96],[w18,w6,w2,w1,w203],[w18,w6,w204,w2,w5],[w18,w205,w6,w2,w5],[w18,w6,w206,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_0 : LevelN true s25_T 4 s25_d_4_0 := levelStep_fast (nl := 5) (nx := s25_x_3) (decHints s25_P 2 [3668767]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4_1 : List (List Nat) := [[w18,w6,w207,w1,w5],[w18,w6,w2,w1,w208],[w18,w6,w1,w209,w5],[w18,w210,w6,w1,w5],[w34,w6,w0,w2,w310],[w53,w17,w34,w0,w2],[w109,w34,w0,w2,w5],[w28,w25,w6,w4,w5],[w138,w6,w2,w43,w5],[w6,w159,w2,w43,w4],[w138,w28,w6,w2,w5],[w28,w6,w159,w2,w4],[w138,w6,w2,w59,w1],[w111,w6,w159,w2,w1],[w311,w6,w2,w59,w1],[w109,w0,w54,w2,w1],[w6,w160,w124,w4,w5],[w312,w6,w38,w1,w5],[w313,w6,w38,w1,w5],[w6,w0,w38,w1,w314],[w109,w0,w66,w2,w1],[w6,w211,w124,w1,w5],[w6,w0,w315,w2,w1],[w108,w6,w2,w95,w1],[w88,w6,w0,w2,w126],[w108,w130,w6,w2,w1],[w109,w112,w0,w2,w1],[w108,w112,w6,w2,w1],[w109,w113,w0,w2,w1],[w108,w113,w6,w2,w1],[w97,w7,w2,w55,w3],[w97,w69,w7,w2,w3],[w25,w22,w44,w1,w3],[w97,w0,w2,w55,w3],[w22,w2,w55,w316,w3],[w212,w22,w2,w55,w3],[w22,w6,w0,w2,w55],[w69,w25,w7,w4,w3],[w22,w0,w2,w213,w1],[w97,w7,w70,w1,w3],[w157,w0,w70,w1,w3],[w97,w7,w80,w1,w3],[w97,w161,w2,w1,w3],[w97,w162,w2,w1,w3],[w317,w0,w2,w1,w3],[w0,w11,w2,w96,w3],[w9,w0,w2,w96,w3],[w0,w2,w1,w318,w3],[w139,w0,w2,w56,w1],[w0,w2,w56,w1,w319],[w320,w0,w2,w1,w3],[w0,w321,w2,w1,w83],[w214,w0,w1,w83,w3],[w202,w0,w77,w3,w5],[w139,w0,w2,w1,w77],[w322,w0,w2,w1,w3],[w139,w0,w2,w1,w96]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_1 : LevelN true s25_T 4 s25_d_4_1 := levelStep_fast (nl := 5) (nx := s25_x_3) (decHints s25_P 4 [109909282911535]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4 : List (List Nat) := (s25_d_4_0 ++ s25_d_4_1)
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := (LevelN_append s25_l_4_0 s25_l_4_1)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_4 : 121 = s25_d_4.length := by decide +kernel
def s25_d_5_0 : List (List Nat) := [[w323,w0,w2,w4,w3,w5],[w163,w0,w2,w1,w12,w5],[w163,w0,w2,w1,w4,w16],[w33,w215,w0,w2,w1,w4],[w0,w2,w1,w324,w3,w5],[w19,w34,w0,w4,w3,w5],[w9,w216,w0,w4,w3,w5],[w33,w0,w2,w217,w1,w4],[w0,w2,w1,w325,w3,w5],[w164,w0,w2,w1,w12,w5],[w164,w0,w2,w1,w4,w16],[w28,w8,w6,w4,w3,w5],[w8,w6,w27,w1,w12,w5],[w14,w8,w6,w27,w1,w5],[w8,w6,w27,w1,w4,w16],[w33,w8,w6,w27,w1,w4],[w8,w19,w10,w1,w4,w3],[w8,w19,w6,w1,w12,w5],[w14,w8,w19,w6,w1,w5],[w8,w19,w6,w1,w4,w16],[w33,w8,w19,w6,w1,w4],[w17,w8,w6,w2,w1,w16],[w33,w17,w8,w6,w2,w1],[w8,w10,w6,w2,w1,w12],[w14,w8,w10,w6,w2,w1],[w8,w6,w1,w15,w12,w5],[w14,w8,w6,w1,w15,w5],[w8,w6,w1,w15,w4,w16],[w33,w8,w6,w1,w15,w4],[w9,w8,w6,w26,w4,w5],[w9,w31,w8,w6,w4,w5],[w9,w8,w6,w1,w12,w5],[w14,w9,w8,w6,w1,w5],[w9,w8,w6,w1,w4,w16],[w33,w9,w8,w6,w1,w4],[w89,w8,w6,w1,w4,w5],[w8,w6,w326,w2,w1,w4],[w8,w6,w2,w47,w4,w5],[w8,w34,w6,w2,w4,w5],[w8,w35,w6,w27,w1,w5],[w17,w8,w6,w27,w1,w5],[w8,w10,w6,w27,w1,w4],[w53,w8,w6,w27,w1,w4],[w28,w8,w6,w1,w4,w5],[w28,w8,w6,w4,w5],[w8,w6,w27,w1,w63,w5],[w68,w8,w6,w27,w1,w5],[w8,w6,w54,w2,w1,w4],[w19,w327,w6,w1,w4,w5],[w8,w6,w1,w218,w4,w5],[w219,w8,w6,w1,w4,w5],[w8,w19,w6,w1,w98,w5],[w8,w19,w6,w165,w1,w5],[w8,w19,w6,w1,w4,w220],[w8,w19,w6,w54,w1,w4],[w8,w19,w35,w6,w1,w5],[w17,w8,w19,w6,w1,w5],[w8,w19,w10,w6,w1,w4],[w53,w8,w19,w6,w1,w4],[w8,w19,w6,w1,w63,w5],[w68,w8,w19,w6,w1,w5],[w221,w6,w2,w1,w4,w5],[w8,w166,w6,w1,w4,w5],[w9,w8,w45,w6,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 44 [17744116514689645343,17542635727269212019,5729975870301343757,17555000522524578809,5186827305142444829,11886019124711767119,17690092012210289487,18320611527037607892,4027580046851911]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w8,w6,w39,w15,w4,w5],[w8,w6,w2,w1,w65,w4],[w140,w6,w2,w1,w4,w5],[w8,w6,w49,w1,w4,w5],[w42,w9,w8,w6,w4,w5],[w8,w167,w6,w1,w4,w5],[w8,w6,w66,w2,w1,w4],[w8,w37,w6,w15,w4,w5],[w8,w35,w10,w6,w2,w1],[w8,w35,w6,w1,w15,w5],[w9,w8,w35,w6,w1,w5],[w8,w6,w2,w1,w328,w5],[w17,w8,w10,w6,w2,w1],[w53,w17,w8,w6,w2,w1],[w17,w8,w6,w1,w15,w5],[w17,w9,w8,w6,w1,w5],[w8,w10,w6,w95,w1,w4],[w8,w141,w10,w6,w1,w4],[w8,w88,w10,w6,w2,w1],[w99,w8,w10,w6,w2,w1],[w8,w10,w6,w1,w15,w4],[w9,w8,w10,w6,w1,w4],[w8,w168,w6,w1,w4,w5],[w53,w8,w6,w1,w15,w4],[w8,w6,w1,w15,w63,w5],[w68,w8,w6,w1,w15,w5],[w9,w125,w6,w1,w4,w5],[w8,w6,w169,w1,w4,w5],[w53,w9,w8,w6,w1,w4],[w9,w8,w6,w4,w329,w5],[w135,w9,w8,w6,w4,w5],[w9,w8,w6,w155,w4,w5],[w9,w330,w8,w6,w4,w5],[w9,w8,w6,w1,w63,w5],[w68,w9,w8,w6,w1,w5],[w0,w156,w2,w4,w3,w5],[w29,w170,w23,w1,w3,w5],[w29,w0,w23,w1,w127,w3],[w0,w11,w23,w12,w3,w5],[w14,w0,w11,w23,w3,w5],[w0,w11,w23,w63,w3,w5],[w68,w0,w11,w23,w3,w5],[w0,w11,w23,w4,w16,w3],[w33,w0,w11,w23,w4,w3],[w33,w0,w2,w142,w1,w4],[w158,w0,w2,w1,w3,w5],[w0,w23,w1,w331,w3,w5],[w0,w23,w1,w127,w3,w5],[w0,w23,w1,w127,w3],[w143,w0,w23,w1,w16,w3],[w33,w143,w0,w23,w1,w3],[w33,w0,w142,w23,w1,w4],[w158,w0,w23,w1,w3,w5],[w114,w0,w2,w1,w12,w5],[w114,w0,w2,w1,w4,w16],[w114,w0,w50,w1,w12,w5],[w114,w0,w50,w1,w4,w16],[w0,w160,w2,w4,w3,w5],[w9,w25,w52,w1,w3,w5],[w25,w52,w1,w15,w3,w5],[w0,w131,w11,w2,w3,w5],[w40,w52,w0,w2,w3,w5],[w40,w52,w0,w1,w3,w5],[w9,w0,w131,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 42 [5210635021938813803,18032939889187944783,17798471381578432260,62997678260207629,9151611306676021246,18185453914534514166,1509358845120307033,17834190745729626447,2145305973708061]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_2 : List (List Nat) := [[w13,w0,w110,w2,w1,w3],[w0,w110,w131,w2,w1,w3],[w0,w110,w2,w1,w3],[w75,w0,w2,w1,w57,w5],[w0,w2,w1,w332,w3,w5],[w0,w2,w333,w1,w3,w5],[w0,w2,w1,w57,w334,w3],[w0,w2,w335,w57,w3,w5],[w0,w336,w2,w57,w3,w5],[w0,w1,w337,w57,w3,w5],[w338,w0,w1,w57,w3,w5],[w0,w2,w1,w57,w339,w3],[w20,w75,w0,w2,w1,w16],[w20,w40,w0,w2,w3,w5],[w20,w40,w0,w1,w3,w5],[w20,w9,w0,w84,w3,w5],[w340,w0,w2,w1,w3,w5],[w341,w0,w2,w1,w3,w5],[w0,w2,w342,w1,w3,w5],[w144,w0,w2,w1,w16,w3],[w33,w144,w0,w2,w1,w3],[w343,w0,w2,w1,w3,w5],[w33,w20,w0,w2,w56,w1],[w344,w0,w2,w1,w3,w5],[w0,w2,w345,w1,w3,w5],[w17,w0,w2,w47,w3,w5],[w10,w0,w2,w47,w4,w3],[w6,w0,w2,w47,w12,w5],[w14,w6,w0,w2,w47,w5],[w6,w0,w2,w47,w4,w16],[w33,w6,w0,w2,w47,w4],[w34,w0,w27,w4,w3,w5],[w17,w34,w0,w2,w3,w5],[w34,w10,w0,w2,w4,w3],[w34,w6,w0,w2,w12,w5],[w14,w34,w6,w0,w2,w5],[w34,w6,w0,w2,w4,w16],[w33,w34,w6,w0,w2,w4],[w171,w0,w1,w4,w3,w5],[w33,w17,w36,w0,w2,w1],[w18,w36,w6,w2,w1,w5],[w17,w0,w2,w43,w3,w5],[w17,w28,w0,w2,w3,w5],[w17,w0,w2,w59,w1,w3],[w10,w0,w2,w43,w4,w3],[w28,w10,w0,w2,w4,w3],[w71,w6,w27,w1,w4,w5],[w67,w6,w27,w1,w4,w5],[w6,w0,w2,w43,w12,w5],[w14,w6,w0,w2,w43,w5],[w6,w0,w2,w43,w4,w16],[w33,w6,w0,w2,w43,w4],[w28,w6,w0,w2,w12,w5],[w14,w28,w6,w0,w2,w5],[w28,w6,w0,w2,w4,w16],[w33,w28,w6,w0,w2,w4],[w6,w0,w2,w59,w1,w12],[w14,w6,w0,w2,w59,w1],[w18,w6,w2,w27,w1,w5],[w346,w6,w0,w2,w1,w5],[w222,w0,w2,w59,w1,w3],[w18,w60,w6,w2,w1,w5],[w17,w0,w54,w2,w1,w3],[w6,w0,w54,w2,w1,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_2 : LevelN true s25_T 5 s25_d_5_2 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 48 [10952577620519793231,1007207486936207118,17947090298736795505,17739582159382872333,8048229381058830605,7131625553600161776,17667559746180479391,11522448925381509079,17987114262470947834,112278821359575]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_3 : List (List Nat) := [[w14,w6,w0,w54,w2,w1],[w33,w17,w19,w0,w2,w1],[w71,w19,w6,w1,w4,w5],[w19,w67,w6,w1,w4,w5],[w6,w0,w2,w1,w347,w5],[w18,w19,w6,w2,w1,w5],[w0,w54,w2,w1,w98,w3],[w223,w0,w54,w2,w1,w3],[w172,w0,w2,w4,w3,w5],[w33,w17,w45,w0,w2,w1],[w18,w45,w6,w2,w1,w5],[w17,w0,w2,w1,w65,w3],[w51,w6,w2,w39,w4,w5],[w64,w6,w2,w39,w4,w5],[w6,w0,w2,w1,w65,w12],[w14,w6,w0,w2,w1,w65],[w18,w6,w2,w1,w39,w5],[w348,w6,w0,w2,w1,w5],[w224,w0,w2,w1,w65,w3],[w37,w0,w38,w4,w3,w5],[w17,w0,w38,w1,w3,w5],[w10,w0,w38,w1,w4,w3],[w6,w0,w38,w1,w12,w5],[w14,w6,w0,w38,w1,w5],[w6,w0,w38,w1,w4,w16],[w33,w6,w0,w38,w1,w4],[w17,w0,w49,w1,w3,w5],[w10,w0,w49,w1,w4,w3],[w6,w0,w49,w1,w12,w5],[w14,w6,w0,w49,w1,w5],[w6,w0,w49,w1,w4,w16],[w33,w6,w0,w49,w1,w4],[w18,w42,w6,w2,w1,w5],[w17,w0,w66,w2,w1,w3],[w6,w0,w66,w2,w1,w12],[w14,w6,w0,w66,w2,w1],[w33,w17,w37,w0,w2,w1],[w51,w37,w6,w2,w4,w5],[w37,w64,w6,w2,w4,w5],[w6,w0,w2,w1,w349,w5],[w18,w37,w6,w2,w1,w5],[w225,w0,w66,w2,w1,w3],[w17,w24,w10,w0,w2,w1],[w17,w71,w6,w2,w1,w5],[w17,w67,w6,w2,w1,w5],[w17,w51,w6,w2,w1,w5],[w17,w64,w6,w2,w1,w5],[w10,w6,w0,w2,w1,w132],[w99,w24,w6,w0,w2,w1],[w71,w10,w6,w2,w1,w4],[w67,w10,w6,w2,w1,w4],[w51,w10,w6,w2,w1,w4],[w64,w10,w6,w2,w1,w4],[w18,w10,w6,w2,w1],[w10,w0,w2,w173,w4,w3],[w174,w10,w0,w2,w4,w3],[w226,w10,w0,w2,w1,w4],[w10,w0,w2,w126,w4,w3],[w137,w10,w0,w2,w4,w3],[w10,w0,w2,w175,w1,w4],[w176,w10,w0,w2,w1,w4],[w10,w0,w177,w1,w4,w3],[w10,w0,w178,w1,w4,w3],[w10,w0,w2,w1,w179,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_3 : LevelN true s25_T 5 s25_d_5_3 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 34 [7052429600475446175,16070520178183501046,16096443352804096353,9371423896925502305,8054157906119425439,16095376263608254963,8649504]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_4 : List (List Nat) := [[w10,w0,w2,w1,w132],[w99,w24,w10,w0,w2,w1],[w24,w10,w0,w2,w1,w180],[w25,w10,w2,w1,w4,w3],[w75,w10,w0,w2,w1,w4],[w0,w2,w227,w1,w4,w3],[w0,w2,w115,w1,w12,w5],[w0,w2,w115,w1,w4,w16],[w116,w0,w2,w1,w12,w5],[w116,w0,w2,w1,w4,w16],[w25,w6,w2,w1,w12,w5],[w14,w25,w6,w2,w1,w5],[w25,w6,w2,w1,w4,w16],[w33,w25,w6,w2,w1,w4],[w181,w6,w2,w1,w4,w5],[w145,w6,w2,w1,w4,w5],[w51,w6,w11,w2,w4,w5],[w64,w6,w11,w2,w4,w5],[w18,w6,w11,w2,w1,w5],[w0,w228,w2,w1,w4,w3],[w229,w6,w2,w1,w4,w5],[w182,w6,w2,w1,w4,w5],[w18,w6,w2,w1,w15,w5],[w0,w230,w2,w1,w4,w3],[w58,w6,w2,w1,w12,w5],[w14,w58,w6,w2,w1,w5],[w58,w6,w2,w1,w4,w16],[w33,w58,w6,w2,w1,w4],[w231,w6,w2,w1,w4,w5],[w183,w6,w2,w1,w4,w5],[w51,w9,w6,w2,w4,w5],[w9,w64,w6,w2,w4,w5],[w9,w6,w0,w84,w4,w5],[w18,w9,w6,w2,w1,w5],[w0,w232,w2,w1,w4,w3],[w33,w0,w128,w2,w1,w4],[w33,w129,w0,w2,w1,w4],[w184,w6,w2,w1,w4,w5],[w185,w6,w2,w1,w4,w5],[w6,w0,w2,w1,w77,w5],[w18,w13,w6,w2,w1,w5],[w233,w18,w6,w2,w1,w5],[w18,w6,w2,w234,w1,w5],[w235,w18,w6,w2,w1,w5],[w18,w6,w236,w2,w1,w5],[w237,w18,w6,w2,w1,w5],[w18,w6,w2,w1,w238,w5],[w239,w18,w6,w2,w1,w5],[w18,w6,w2,w240,w1,w5],[w71,w6,w2,w47,w4,w5],[w71,w34,w6,w2,w4,w5],[w19,w34,w6,w0,w4,w5],[w35,w6,w0,w2,w47,w5],[w17,w6,w0,w2,w47,w5],[w10,w6,w0,w2,w47,w4],[w53,w6,w0,w2,w47,w4],[w6,w0,w2,w47,w63,w5],[w68,w6,w0,w2,w47,w5],[w34,w6,w0,w2,w350,w5],[w34,w351,w6,w0,w2,w5],[w34,w6,w0,w27,w4,w5],[w34,w35,w6,w0,w2,w5],[w17,w34,w6,w0,w2,w5],[w34,w10,w6,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_4 : LevelN true s25_T 5 s25_d_5_4 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 28 [17325875497462576100,6865443302768768249,2157417147648968947,17875032735131148183,16115882761111175437,16076436770226634016,2832]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_5 : List (List Nat) := [[w53,w34,w6,w0,w2,w4],[w34,w6,w0,w2,w63,w5],[w68,w34,w6,w0,w2,w5],[w171,w6,w0,w1,w4,w5],[w171,w0,w2,w1,w4,w5],[w53,w17,w36,w0,w2,w1],[w198,w6,w0,w2,w1,w5],[w35,w6,w0,w2,w43,w5],[w28,w35,w6,w0,w2,w5],[w35,w6,w0,w2,w59,w1],[w6,w0,w2,w199,w1,w5],[w17,w6,w0,w2,w43,w5],[w17,w28,w6,w0,w2,w5],[w17,w6,w0,w2,w59,w1],[w10,w6,w0,w2,w43,w4],[w28,w10,w6,w0,w2,w4],[w25,w6,w27,w1,w4,w5],[w28,w6,w0,w11,w4,w5],[w6,w0,w2,w43,w146,w5],[w111,w6,w0,w2,w43,w5],[w6,w0,w2,w43,w59,w4],[w186,w6,w0,w2,w43,w4],[w53,w6,w0,w2,w43,w4],[w352,w6,w2,w43,w4,w5],[w6,w0,w2,w43,w63,w5],[w68,w6,w0,w2,w43,w5],[w6,w0,w2,w1,w353,w4],[w28,w6,w0,w2,w146,w5],[w111,w28,w6,w0,w2,w5],[w28,w6,w0,w2,w59,w4],[w186,w28,w6,w0,w2,w4],[w28,w354,w6,w2,w4,w5],[w28,w6,w0,w38,w4,w5],[w53,w28,w6,w0,w2,w4],[w28,w6,w0,w2,w63,w5],[w68,w28,w6,w0,w2,w5],[w6,w0,w2,w355,w1,w4],[w138,w6,w2,w27,w1,w5],[w6,w0,w2,w146,w59,w1],[w111,w6,w0,w2,w59,w1],[w186,w111,w6,w0,w2,w1],[w6,w0,w2,w356,w59,w1],[w222,w6,w0,w2,w59,w1],[w6,w147,w2,w1,w98,w5],[w6,w147,w54,w2,w1,w4],[w6,w0,w357,w2,w1,w4],[w6,w0,w2,w1,w358,w4],[w6,w0,w2,w1,w98,w220],[w6,w0,w54,w2,w1,w98],[w6,w0,w165,w54,w2,w1],[w35,w6,w0,w54,w2,w1],[w17,w6,w0,w54,w2,w1],[w6,w0,w359,w54,w2,w1],[w223,w6,w0,w54,w2,w1],[w53,w17,w19,w0,w2,w1],[w25,w19,w6,w1,w4,w5],[w172,w6,w0,w2,w4,w5],[w172,w0,w2,w1,w4,w5],[w53,w17,w45,w0,w2,w1],[w6,w0,w156,w2,w4,w5],[w6,w0,w38,w39,w4,w5],[w360,w6,w0,w2,w1,w5],[w35,w6,w0,w2,w1,w65],[w6,w0,w2,w1,w361,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_5 : LevelN true s25_T 5 s25_d_5_5 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 65 [12616548972129611887,5708872727155064625,5702666807109869379,8049338258518446586,5042763931487000309,13164654114517728383,12245541036882913270,17487309116246850639,2157539858457359384,2157539858459587640,18324949655835352934,1003269]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_6 : List (List Nat) := [[w17,w6,w0,w2,w1,w65],[w6,w0,w160,w2,w4,w5],[w6,w0,w2,w1,w241,w65],[w187,w6,w0,w2,w1,w65],[w362,w187,w6,w0,w2,w1],[w6,w0,w2,w1,w363,w65],[w224,w6,w0,w2,w1,w65],[w64,w6,w38,w1,w4,w5],[w64,w6,w49,w1,w4,w5],[w6,w0,w11,w38,w4,w5],[w9,w6,w0,w38,w4,w5],[w37,w6,w0,w38,w4,w5],[w35,w6,w0,w38,w1,w5],[w17,w6,w0,w38,w1,w5],[w10,w6,w0,w38,w1,w4],[w53,w6,w0,w38,w1,w4],[w6,w0,w364,w38,w1,w5],[w365,w6,w0,w38,w1,w5],[w6,w0,w38,w1,w63,w5],[w68,w6,w0,w38,w1,w5],[w35,w6,w0,w49,w1,w5],[w17,w6,w0,w49,w1,w5],[w10,w6,w0,w49,w1,w4],[w53,w6,w0,w49,w1,w4],[w140,w6,w49,w1,w4,w5],[w6,w0,w49,w1,w63,w5],[w68,w6,w0,w49,w1,w5],[w6,w0,w2,w1,w188,w366],[w6,w0,w66,w2,w1,w188],[w6,w0,w242,w66,w2,w1],[w35,w6,w0,w66,w2,w1],[w17,w6,w0,w66,w2,w1],[w6,w0,w367,w66,w2,w1],[w225,w6,w0,w66,w2,w1],[w53,w17,w37,w0,w2,w1],[w35,w0,w2,w115,w1,w5],[w116,w35,w0,w2,w1,w5],[w25,w35,w6,w2,w1,w5],[w58,w35,w6,w2,w1,w5],[w6,w0,w211,w2,w1,w5],[w17,w25,w6,w2,w1,w5],[w17,w58,w6,w2,w1,w5],[w368,w6,w0,w2,w1,w5],[w369,w10,w6,w2,w1,w4],[w10,w6,w0,w2,w173,w4],[w174,w10,w6,w0,w2,w4],[w88,w6,w0,w2,w95,w1],[w10,w6,w0,w2,w126,w4],[w137,w10,w6,w0,w2,w4],[w370,w10,w6,w2,w1,w4],[w130,w88,w6,w0,w2,w1],[w371,w10,w6,w2,w1,w4],[w112,w88,w6,w0,w2,w1],[w372,w10,w6,w2,w1,w4],[w10,w6,w0,w177,w1,w4],[w10,w6,w0,w178,w1,w4],[w113,w88,w6,w0,w2,w1],[w108,w10,w6,w2,w1],[w10,w0,w2,w115,w1,w4],[w116,w10,w0,w2,w1,w4],[w25,w10,w6,w2,w1,w4],[w58,w10,w6,w2,w1,w4],[w6,w0,w2,w227,w1,w4],[w9,w25,w6,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_6 : LevelN true s25_T 5 s25_d_5_6 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 56 [1582646242882482271,2158949214157938911,9358348212987092918,11518510342053699065,429442587031447293,1215832321299248815,12661863408468986619,1008560984129791993,656946015711703026,10511359706442699407,2952865517026986738,1776815]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_7 : List (List Nat) := [[w53,w25,w6,w2,w1,w4],[w25,w6,w1,w15,w4,w5],[w25,w6,w2,w1,w63,w5],[w68,w25,w6,w2,w1,w5],[w40,w6,w0,w2,w4,w5],[w40,w6,w0,w1,w4,w5],[w6,w0,w228,w2,w1,w4],[w6,w0,w230,w2,w1,w4],[w53,w58,w6,w2,w1,w4],[w58,w6,w2,w1,w63,w5],[w68,w58,w6,w2,w1,w5],[w53,w0,w128,w2,w1,w4],[w6,w0,w232,w2,w1,w4],[w53,w129,w0,w2,w1,w4],[w13,w6,w0,w2,w1,w83],[w48,w40,w0,w2,w4,w5],[w48,w40,w0,w1,w4,w5],[w48,w13,w0,w2,w1,w83],[w7,w0,w2,w173,w4,w3],[w174,w7,w0,w2,w4,w3],[w243,w7,w0,w1,w4,w3],[w243,w0,w2,w1,w4,w3],[w76,w22,w0,w44,w1,w3],[w244,w7,w0,w2,w1,w3],[w22,w7,w0,w2,w55,w3],[w69,w22,w7,w0,w2,w3],[w244,w0,w2,w44,w1,w3],[w22,w0,w11,w44,w1,w3],[w13,w22,w0,w44,w1,w3],[w22,w0,w2,w55,w44,w3],[w22,w0,w2,w55,w1,w3],[w22,w0,w2,w55,w3],[w69,w22,w0,w2,w44,w3],[w245,w22,w0,w2,w1,w3],[w7,w0,w2,w373,w1,w3],[w41,w7,w0,w2,w55,w3],[w41,w69,w7,w0,w2,w3],[w10,w0,w2,w55,w4,w3],[w69,w10,w0,w2,w4,w3],[w24,w0,w2,w55,w4,w3],[w69,w24,w0,w2,w4,w3],[w24,w0,w2,w246,w1,w4],[w25,w7,w44,w1,w4,w3],[w69,w7,w0,w11,w4,w3],[w7,w0,w2,w55,w189,w3],[w190,w7,w0,w2,w55,w3],[w212,w7,w2,w55,w4,w3],[w7,w0,w2,w55,w12,w3],[w14,w7,w0,w2,w55,w3],[w69,w7,w0,w2,w189,w3],[w190,w69,w7,w0,w2,w3],[w69,w7,w0,w70,w4,w3],[w69,w7,w0,w2,w12,w3],[w14,w69,w7,w0,w2,w3],[w7,w0,w2,w247,w4,w3],[w7,w0,w2,w248,w4,w3],[w374,w7,w0,w2,w1,w3],[w76,w249,w22,w2,w1,w3],[w7,w0,w2,w213,w1,w4],[w250,w22,w0,w2,w1,w3],[w22,w0,w2,w251,w1,w3],[w14,w7,w0,w2,w175,w1],[w7,w0,w375,w2,w1,w4],[w24,w0,w252,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_7 : LevelN true s25_T 5 s25_d_5_7 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 34 [16074206821369247729,2158510509237596720,15129721863661268825,2161357874632794335,3521567320837250985,18127516106785542645,15131725114441185565,17992882931176775903,56]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_8 : List (List Nat) := [[w25,w72,w7,w1,w4,w3],[w7,w0,w2,w1,w376,w3],[w253,w61,w22,w2,w1,w3],[w22,w0,w2,w254,w1,w3],[w73,w61,w22,w0,w2,w3],[w176,w7,w0,w2,w1,w12],[w255,w7,w0,w2,w4,w3],[w255,w0,w2,w1,w4,w3],[w61,w22,w0,w11,w2,w3],[w9,w61,w22,w0,w2,w3],[w377,w7,w0,w2,w1,w3],[w7,w0,w2,w1,w256,w3],[w24,w0,w2,w1,w257,w4],[w378,w7,w0,w2,w1,w3],[w191,w7,w70,w1,w4,w3],[w191,w7,w80,w1,w4,w3],[w7,w0,w11,w70,w4,w3],[w22,w7,w0,w70,w1,w3],[w41,w7,w0,w70,w1,w3],[w10,w0,w70,w1,w4,w3],[w24,w0,w70,w1,w4,w3],[w7,w0,w379,w70,w1,w3],[w380,w7,w0,w70,w1,w3],[w7,w0,w70,w1,w12,w3],[w14,w7,w0,w70,w1,w3],[w22,w7,w0,w80,w1,w3],[w41,w7,w0,w80,w1,w3],[w10,w0,w80,w1,w4,w3],[w24,w0,w80,w1,w4,w3],[w7,w0,w80,w1,w12,w3],[w14,w7,w0,w80,w1,w3],[w7,w0,w177,w1,w4,w3],[w7,w0,w178,w1,w4,w3],[w14,w7,w0,w2,w1,w179],[w22,w0,w2,w258,w1,w3],[w7,w0,w259,w1,w4,w3],[w260,w7,w0,w1,w4,w3],[w24,w0,w261,w2,w1,w4],[w73,w0,w2,w1,w256,w3],[w7,w0,w2,w1,w381,w3],[w22,w0,w2,w262,w1,w3],[w263,w22,w0,w2,w1,w3],[w25,w22,w7,w2,w1,w3],[w264,w22,w0,w2,w1,w3],[w265,w22,w0,w2,w1,w3],[w22,w0,w161,w2,w1,w3],[w162,w22,w0,w2,w1,w3],[w7,w0,w382,w2,w1,w3],[w10,w7,w0,w2,w1,w132],[w31,w7,w0,w2,w1,w132],[w41,w24,w10,w0,w2,w1],[w41,w25,w7,w2,w1,w3],[w383,w7,w0,w2,w1,w3],[w41,w67,w7,w2,w1,w3],[w41,w51,w7,w2,w1,w3],[w7,w0,w2,w126,w4,w3],[w137,w7,w0,w2,w4,w3],[w24,w0,w2,w247,w4,w3],[w24,w0,w2,w248,w4,w3],[w24,w0,w259,w1,w4,w3],[w24,w260,w0,w1,w4,w3],[w25,w24,w2,w1,w4,w3],[w24,w0,w2,w56,w1,w4],[w9,w25,w7,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_8 : LevelN true s25_T 5 s25_d_5_8 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 18 [3521809398689430815,8290563491050888694,16089388600364904671,12830187032052085153,536799]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_9 : List (List Nat) := [[w25,w7,w1,w15,w4,w3],[w25,w7,w2,w1,w12,w3],[w14,w25,w7,w2,w1,w3],[w181,w7,w2,w1,w4,w3],[w75,w7,w0,w2,w1,w12],[w40,w7,w0,w2,w4,w3],[w40,w7,w0,w1,w4,w3],[w51,w7,w11,w2,w4,w3],[w182,w7,w2,w1,w4,w3],[w183,w7,w2,w1,w4,w3],[w51,w9,w7,w2,w4,w3],[w9,w7,w0,w84,w4,w3],[w13,w157,w0,w2,w1,w3],[w184,w7,w2,w1,w4,w3],[w7,w0,w2,w1,w77,w3],[w67,w7,w32,w2,w1,w4],[w36,w67,w7,w2,w1,w4],[w51,w31,w7,w2,w1,w4],[w42,w51,w7,w2,w1,w4],[w140,w7,w2,w1,w4,w3],[w33,w0,w11,w2,w56,w4],[w0,w11,w2,w77,w3,w5],[w145,w0,w2,w1,w12,w5],[w145,w0,w2,w1,w4,w16],[w18,w75,w0,w2,w1,w5],[w266,w40,w0,w2,w4,w3],[w40,w0,w2,w12,w3,w5],[w14,w40,w0,w2,w3,w5],[w40,w0,w2,w63,w3,w5],[w68,w40,w0,w2,w3,w5],[w40,w0,w2,w4,w16,w3],[w33,w40,w0,w2,w4,w3],[w266,w40,w0,w1,w4,w3],[w40,w0,w1,w12,w3,w5],[w14,w40,w0,w1,w3,w5],[w40,w0,w1,w63,w3,w5],[w68,w40,w0,w1,w3,w5],[w40,w0,w1,w4,w16,w3],[w33,w40,w0,w1,w4,w3],[w0,w1,w15,w77,w3,w5],[w33,w9,w0,w2,w56,w4],[w9,w0,w2,w77,w3,w5],[w9,w0,w1,w77,w3,w5],[w9,w267,w0,w4,w3,w5],[w62,w170,w2,w1,w3,w5],[w62,w0,w2,w1,w83,w3],[w268,w62,w2,w1,w3,w5],[w62,w0,w2,w1,w384,w3],[w385,w0,w2,w1,w3,w5],[w0,w2,w56,w1,w269,w5],[w0,w2,w56,w1,w83,w3],[w33,w0,w2,w56,w1,w90],[w13,w0,w2,w1,w386,w3],[w0,w387,w2,w1,w83,w3],[w13,w105,w0,w1,w83,w3],[w201,w13,w0,w2,w1,w3],[w139,w13,w0,w2,w1,w3],[w33,w185,w0,w2,w1,w4],[w0,w2,w56,w1,w388,w3],[w33,w270,w0,w2,w56,w1],[w13,w0,w2,w1,w96,w3],[w0,w124,w1,w77,w3,w5],[w105,w0,w1,w77,w3,w5],[w389,w0,w2,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_9 : LevelN true s25_T 5 s25_d_5_9 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 24 [5340690535973204191,11664139371918908893,11664089908623117815,16128250060652648441,1033850442415472176,3208376767]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_10 : List (List Nat) := [[w0,w2,w1,w96,w77,w3],[w0,w2,w1,w96,w3],[w390,w0,w2,w1,w3,w5],[w71,w67,w2,w1,w4,w5],[w391,w0,w2,w4,w3,w5],[w51,w64,w2,w1,w4,w5],[w18,w0,w2,w1,w203,w3],[w18,w0,w204,w2,w3,w5],[w18,w205,w0,w2,w3,w5],[w18,w0,w2,w392,w1,w5],[w18,w393,w0,w2,w1,w5],[w18,w0,w2,w1,w394,w5],[w18,w0,w206,w1,w3,w5],[w18,w0,w207,w1,w3,w5],[w18,w0,w2,w1,w208,w3],[w18,w0,w1,w209,w3,w5],[w18,w210,w0,w1,w3,w5],[w18,w395,w0,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_10 : LevelN true s25_T 5 s25_d_5_10 := levelStep_fast (nl := 121) (nx := s25_x_4) (decHints s25_P 20 [9221680583691465919,16111619784073747449,8017799807522832033,4674585908707538420,40565148401]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (((s25_d_5_0 ++ s25_d_5_1) ++ (s25_d_5_2 ++ (s25_d_5_3 ++ s25_d_5_4))) ++ ((s25_d_5_5 ++ (s25_d_5_6 ++ s25_d_5_7)) ++ (s25_d_5_8 ++ (s25_d_5_9 ++ s25_d_5_10))))
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append (LevelN_append (LevelN_append s25_l_5_0 s25_l_5_1) (LevelN_append s25_l_5_2 (LevelN_append s25_l_5_3 s25_l_5_4))) (LevelN_append (LevelN_append s25_l_5_5 (LevelN_append s25_l_5_6 s25_l_5_7)) (LevelN_append s25_l_5_8 (LevelN_append s25_l_5_9 s25_l_5_10))))
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 658 = s25_d_5.length := by decide +kernel
def s25_d_6_0 : List (List Nat) := [[w8,w36,w2,w1,w4,w3,w5],[w8,w133,w2,w1,w4,w3,w5],[w9,w8,w21,w1,w4,w3,w5],[w8,w21,w2,w1,w12,w3,w5],[w14,w8,w21,w2,w1,w3,w5],[w8,w21,w2,w1,w4,w16,w3],[w25,w21,w2,w1,w4,w3,w5],[w117,w0,w2,w91,w4,w3,w5],[w163,w0,w2,w1,w4,w3,w5],[w117,w0,w2,w1,w12,w3,w5],[w14,w117,w0,w2,w1,w3,w5],[w117,w0,w2,w1,w4,w16,w3],[w9,w21,w0,w91,w4,w3,w5],[w0,w11,w2,w91,w4,w3,w5],[w0,w2,w1,w396,w4,w3,w5],[w0,w2,w1,w91,w12,w3,w5],[w14,w0,w2,w1,w91,w3,w5],[w0,w2,w1,w91,w4,w16,w3],[w21,w58,w2,w1,w4,w3,w5],[w118,w92,w0,w2,w4,w3,w5],[w0,w2,w1,w397,w4,w3,w5],[w118,w0,w2,w1,w12,w3,w5],[w14,w118,w0,w2,w1,w3,w5],[w118,w0,w2,w1,w4,w16,w3],[w9,w92,w21,w0,w4,w3,w5],[w215,w0,w2,w1,w4,w3,w5],[w9,w92,w0,w2,w4,w3,w5],[w92,w0,w2,w1,w12,w3,w5],[w14,w92,w0,w2,w1,w3,w5],[w92,w0,w2,w1,w4,w16,w3],[w71,w21,w2,w1,w4,w3,w5],[w21,w0,w2,w47,w4,w3,w5],[w34,w21,w0,w2,w4,w3,w5],[w133,w36,w0,w2,w1,w4,w5],[w71,w36,w2,w1,w4,w3,w5],[w19,w36,w0,w1,w4,w3,w5],[w36,w0,w2,w47,w4,w3,w5],[w0,w2,w47,w4,w3,w5],[w34,w36,w0,w2,w4,w3,w5],[w34,w0,w2,w4,w3,w5],[w46,w36,w0,w2,w1,w4,w5],[w133,w0,w32,w2,w1,w4,w5],[w9,w21,w0,w15,w4,w3,w5],[w214,w0,w1,w15,w4,w3,w5],[w21,w0,w1,w15,w12,w3,w5],[w14,w21,w0,w1,w15,w3,w5],[w21,w0,w1,w15,w4,w16,w3],[w9,w13,w21,w0,w4,w3,w5],[w9,w21,w58,w1,w4,w3,w5],[w9,w21,w0,w26,w4,w3,w5],[w9,w31,w21,w0,w4,w3,w5],[w9,w21,w0,w1,w12,w3,w5],[w14,w9,w21,w0,w1,w3,w5],[w9,w21,w0,w1,w4,w16,w3],[w0,w2,w1,w398,w4,w3,w5],[w399,w0,w2,w1,w4,w3,w5],[w21,w0,w1,w119,w4,w3,w5],[w89,w21,w0,w1,w4,w3,w5],[w216,w0,w2,w1,w4,w3,w5],[w400,w0,w2,w1,w4,w3,w5],[w0,w2,w217,w1,w4,w3,w5],[w87,w0,w2,w1,w12,w3,w5],[w14,w87,w0,w2,w1,w3,w5],[w87,w0,w2,w1,w4,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 87 [5977261532674832784,13813086197988210672,10922370363070300661,8909129686735176698,16282610460475493707,10333788757890076430,10333782096355593718,17838493081439518566,11605204010386006001,8001532660117344479,13708838578411243255,4177825600597440437,3906870325727]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w8,w6,w2,w1,w85,w4,w5],[w0,w2,w26,w85,w4,w3,w5],[w0,w2,w1,w401,w4,w3,w5],[w0,w2,w1,w85,w12,w3,w5],[w14,w0,w2,w1,w85,w3,w5],[w0,w2,w1,w85,w4,w16,w3],[w0,w2,w1,w402,w4,w3,w5],[w148,w0,w2,w1,w12,w3,w5],[w14,w148,w0,w2,w1,w3,w5],[w148,w0,w2,w1,w4,w16,w3],[w8,w6,w2,w100,w1,w4,w5],[w164,w0,w2,w1,w4,w3,w5],[w31,w0,w2,w100,w4,w3,w5],[w0,w2,w100,w1,w12,w3,w5],[w14,w0,w2,w100,w1,w3,w5],[w0,w2,w100,w1,w4,w16,w3],[w8,w6,w2,w192,w1,w4,w5],[w8,w6,w27,w1,w4,w3,w5],[w8,w19,w6,w1,w4,w3,w5],[w8,w19,w2,w1,w4,w3,w5],[w17,w8,w6,w2,w1,w3,w5],[w8,w10,w6,w2,w1,w4,w3],[w8,w6,w1,w15,w4,w3,w5],[w9,w8,w6,w1,w4,w3,w5],[w8,w6,w32,w2,w1,w4,w5],[w8,w6,w2,w26,w1,w4,w5],[w31,w8,w6,w2,w1,w4,w5],[w8,w6,w2,w1,w12,w5],[w14,w8,w6,w2,w1,w5],[w8,w6,w2,w1,w4,w16],[w8,w6,w147,w2,w1,w4,w5],[w8,w36,w6,w2,w1,w4,w5],[w8,w6,w27,w1,w4,w5],[w8,w19,w6,w2,w1,w4,w5],[w8,w19,w6,w1,w4,w5],[w8,w45,w6,w2,w1,w4,w5],[w8,w6,w2,w1,w39,w4,w5],[w42,w8,w6,w2,w1,w4,w5],[w8,w37,w6,w2,w1,w4,w5],[w8,w35,w6,w2,w1,w5],[w17,w8,w6,w2,w1,w5],[w8,w10,w6,w2,w1,w4],[w8,w6,w11,w2,w1,w4,w5],[w8,w6,w1,w15,w4,w5],[w9,w8,w6,w2,w1,w4,w5],[w9,w8,w6,w1,w4,w5],[w8,w0,w1,w15,w12,w3,w5],[w14,w8,w0,w1,w15,w3,w5],[w8,w0,w1,w15,w4,w16,w3],[w9,w125,w0,w1,w4,w3,w5],[w9,w8,w0,w26,w4,w3,w5],[w9,w31,w8,w0,w4,w3,w5],[w9,w8,w0,w1,w12,w3,w5],[w14,w9,w8,w0,w1,w3,w5],[w9,w8,w0,w1,w4,w16,w3],[w0,w2,w1,w403,w4,w3,w5],[w89,w8,w0,w1,w4,w3,w5],[w404,w0,w2,w1,w4,w3,w5],[w29,w30,w2,w1,w12,w3,w5],[w14,w29,w30,w2,w1,w3,w5],[w29,w30,w2,w1,w4,w16,w3],[w0,w2,w405,w1,w4,w3,w5],[w0,w2,w104,w1,w12,w3,w5],[w14,w0,w2,w104,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 303 [12834130689321513579,13424955333179406002,14192108741104436407,5752497849310377119,12838817086371202302,5715614481043026741,7637365383181088253,2159335171926675935,13167073539091103573,6557372959091062262,8888950028307889499,13814037451758353247,13236096620903772991,18257588241942168823,10805436302595129479,12848604808881004413,10662231240096989119,2159651586966180319,18050264222869121989,17987111289850195810,4552200229589248967,7052404380447782873,10817082598169687734,2809227881033363807,16139195111538422639,3887854885479445105,2159827306514133135,10889130738560531319,13247689163928138207,12914027768211512831,9152425945317496245,3095203314534393594,1737809915815886131,17406191515796732723,13020435709736990749,17834781637636767668,18410441470409410589,12804497554829053798,17777237188327945906,3137590223374147450,16099079059542749035,13168330872726859921,3096912897267644088,16125968124085990575,8727410582470128785,13645761022260711903,6849990360121174516,2159563397956374014,6855882982070767445,33113029023]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_2 : List (List Nat) := [[w0,w2,w104,w1,w4,w16,w3],[w406,w0,w2,w1,w4,w3,w5],[w0,w407,w2,w1,w4,w3,w5],[w106,w0,w2,w1,w12,w3,w5],[w14,w106,w0,w2,w1,w3,w5],[w106,w0,w2,w1,w4,w16,w3],[w166,w0,w2,w1,w4,w3,w5],[w9,w45,w0,w2,w4,w3,w5],[w408,w0,w2,w1,w4,w3,w5],[w107,w0,w11,w2,w4,w3,w5],[w9,w107,w0,w2,w4,w3,w5],[w30,w0,w11,w2,w12,w3,w5],[w14,w30,w0,w11,w2,w3,w5],[w30,w0,w11,w2,w4,w16,w3],[w9,w0,w409,w2,w4,w3,w5],[w9,w30,w0,w2,w12,w3,w5],[w14,w9,w30,w0,w2,w3,w5],[w9,w30,w0,w2,w4,w16,w3],[w0,w2,w410,w1,w4,w3,w5],[w0,w411,w2,w1,w4,w3,w5],[w30,w0,w2,w120,w4,w3,w5],[w0,w50,w23,w1,w4,w3,w5],[w29,w0,w11,w23,w4,w3,w5],[w0,w23,w1,w93,w4,w3,w5],[w29,w0,w271,w23,w1,w3,w5],[w143,w29,w0,w23,w1,w3,w5],[w29,w0,w23,w1,w12,w3,w5],[w14,w29,w0,w23,w1,w3,w5],[w29,w0,w23,w1,w4,w16,w3],[w0,w11,w23,w1,w4,w3,w5],[w0,w11,w23,w4,w3,w5],[w0,w32,w23,w1,w4,w3,w5],[w0,w2,w142,w1,w4,w3,w5],[w0,w2,w23,w1,w12,w3,w5],[w14,w0,w2,w23,w1,w3,w5],[w0,w2,w23,w1,w4,w16,w3],[w0,w271,w23,w1,w3,w5],[w143,w0,w23,w1,w3,w5],[w0,w142,w23,w1,w4,w3,w5],[w0,w23,w26,w1,w4,w3,w5],[w0,w23,w1,w12,w3,w5],[w14,w0,w23,w1,w3,w5],[w0,w23,w1,w4,w16,w3],[w0,w50,w1,w93,w4,w3,w5],[w29,w0,w50,w1,w12,w3,w5],[w14,w29,w0,w50,w1,w3,w5],[w29,w0,w50,w1,w4,w16,w3],[w0,w272,w2,w1,w4,w3,w5],[w114,w0,w2,w1,w4,w3,w5],[w13,w0,w50,w1,w4,w3,w5],[w0,w50,w32,w1,w4,w3,w5],[w46,w0,w50,w1,w4,w3,w5],[w0,w50,w2,w1,w12,w3,w5],[w14,w0,w50,w2,w1,w3,w5],[w0,w50,w2,w1,w4,w16,w3],[w0,w272,w50,w1,w4,w3,w5],[w114,w0,w50,w1,w4,w3,w5],[w0,w50,w26,w1,w4,w3,w5],[w0,w50,w1,w12,w3,w5],[w14,w0,w50,w1,w3,w5],[w0,w50,w1,w4,w16,w3],[w0,w38,w1,w4,w3,w5],[w0,w49,w2,w1,w4,w3,w5],[w0,w49,w1,w4,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_2 : LevelN true s25_T 6 s25_d_6_2 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 200 [17750014022428569419,2160199359348346689,13792797291888512953,2161639005330170853,5882228092940967913,4187214448763649961,2447938717776068527,2244466205846070607,15935409347788738034,17137500464915274095,6133505723941395952,2161114427531174367,8574809089273634714,11664078906519517039,16129132850380135898,2449345081539755487,9725646529988026333,15196658062116454319,17843788552742062335,18437420076964568869,13903948213867371809,11664125055082693663,15586823019394899453,1142258414404994297,11357360339065749756,18162808373057485839,15658898230204137997,11664214858333944281,15481644739949891070,16533548967511618297,16129115258261331921,11340615952335004159,44365130839941021]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_3 : List (List Nat) := [[w42,w0,w11,w2,w4,w3,w5],[w0,w11,w2,w93,w4,w3,w5],[w9,w0,w2,w93,w4,w3,w5],[w412,w0,w2,w1,w4,w3,w5],[w0,w11,w413,w2,w4,w3,w5],[w29,w0,w11,w2,w12,w3,w5],[w14,w29,w0,w11,w2,w3,w5],[w29,w0,w11,w2,w4,w16,w3],[w29,w9,w0,w2,w12,w3,w5],[w14,w29,w9,w0,w2,w3,w5],[w29,w9,w0,w2,w4,w16,w3],[w0,w2,w414,w1,w4,w3,w5],[w415,w0,w2,w1,w4,w3,w5],[w29,w0,w121,w2,w4,w3,w5],[w25,w52,w11,w2,w1,w3,w5],[w25,w52,w2,w1,w3,w5],[w9,w52,w0,w11,w1,w3,w5],[w13,w52,w0,w11,w2,w3,w5],[w52,w0,w11,w2,w15,w3,w5],[w52,w0,w11,w1,w15,w3,w5],[w9,w52,w0,w2,w15,w3,w5],[w13,w52,w0,w1,w15,w3,w5],[w9,w13,w52,w0,w2,w3,w5],[w9,w13,w52,w0,w1,w3,w5],[w13,w0,w131,w2,w1,w3,w5],[w0,w131,w2,w1,w3,w5],[w0,w11,w2,w1,w57,w3,w5],[w0,w2,w1,w15,w57,w3,w5],[w9,w0,w2,w1,w57,w3,w5],[w13,w0,w2,w1,w57,w3,w5],[w0,w416,w2,w1,w57,w3,w5],[w0,w2,w1,w57,w417,w3,w5],[w418,w0,w2,w1,w57,w3,w5],[w419,w0,w2,w1,w57,w3,w5],[w0,w2,w420,w1,w57,w3,w5],[w0,w2,w1,w57,w421,w3,w5],[w422,w0,w2,w1,w57,w3,w5],[w423,w0,w2,w1,w57,w3,w5],[w20,w9,w0,w11,w1,w3,w5],[w20,w13,w0,w11,w2,w3,w5],[w20,w0,w122,w2,w1,w3,w5],[w20,w75,w0,w2,w1,w3,w5],[w20,w0,w11,w2,w15,w3,w5],[w20,w0,w11,w1,w15,w3,w5],[w20,w0,w11,w2,w26,w3,w5],[w20,w31,w0,w11,w2,w3,w5],[w20,w0,w11,w2,w1,w16,w3],[w20,w9,w0,w2,w15,w3,w5],[w20,w13,w0,w1,w15,w3,w5],[w20,w0,w2,w1,w101,w3,w5],[w20,w149,w0,w2,w1,w3,w5],[w20,w0,w2,w1,w15,w16,w3],[w20,w123,w0,w2,w1,w3,w5],[w20,w0,w2,w1,w94,w3,w5],[w20,w9,w13,w0,w2,w3,w5],[w20,w9,w13,w0,w1,w3,w5],[w20,w9,w0,w2,w26,w3,w5],[w20,w9,w31,w0,w2,w3,w5],[w20,w9,w0,w2,w1,w16,w3],[w13,w144,w0,w2,w1,w3,w5],[w144,w0,w2,w1,w3,w5],[w20,w150,w0,w2,w1,w3,w5],[w20,w0,w2,w56,w1,w3,w5],[w20,w13,w0,w2,w1,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_3 : LevelN true s25_T 6 s25_d_6_3 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 116 [18082954692909834719,17462330786500162703,1005121368189807205,7348308707156463558,8027096539891261663,10714590896637206427,5412752471472414201,15895167528706488057,17848292937932274031,13184586499425951632,17992407442860126687,15273410560945793821,12817203986359770951,873135042195820030,2814173743775051999,17852106168095184841,8933955935109598237,13970053519168029151,10096498351688850934,18068969041597424975,14708188699442199581,148488671]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_4 : List (List Nat) := [[w20,w0,w2,w1,w102,w3,w5],[w20,w103,w0,w2,w1,w3,w5],[w20,w46,w0,w32,w2,w1,w5],[w20,w0,w2,w1,w120,w3,w5],[w20,w0,w121,w2,w1,w3,w5],[w20,w0,w2,w1,w119,w3,w5],[w20,w89,w0,w2,w1,w3,w5],[w20,w31,w0,w2,w26,w1,w5],[w20,w0,w2,w84,w1,w3,w5],[w20,w0,w134,w2,w1,w3,w5],[w6,w0,w2,w47,w4,w3,w5],[w34,w6,w0,w2,w4,w3,w5],[w36,w0,w27,w1,w4,w3,w5],[w17,w36,w0,w2,w1,w3,w5],[w36,w10,w0,w2,w1,w4,w3],[w36,w6,w0,w2,w1,w12,w5],[w14,w36,w6,w0,w2,w1,w5],[w36,w6,w0,w2,w1,w4,w16],[w17,w0,w2,w27,w1,w3,w5],[w10,w0,w2,w27,w1,w4,w3],[w6,w0,w32,w27,w1,w4,w5],[w46,w6,w0,w27,w1,w4,w5],[w6,w0,w2,w43,w4,w3,w5],[w28,w6,w0,w2,w4,w3,w5],[w6,w0,w2,w59,w1,w4,w3],[w6,w0,w2,w27,w1,w12,w5],[w14,w6,w0,w2,w27,w1,w5],[w6,w0,w2,w27,w1,w4,w16],[w0,w11,w27,w1,w4,w3,w5],[w0,w2,w43,w4,w3,w5],[w28,w0,w2,w4,w3,w5],[w0,w2,w59,w1,w4,w3],[w60,w19,w0,w1,w4,w3,w5],[w17,w60,w0,w2,w1,w3,w5],[w60,w10,w0,w2,w1,w4,w3],[w60,w6,w0,w2,w1,w12,w5],[w14,w60,w6,w0,w2,w1,w5],[w60,w6,w0,w2,w1,w4,w16],[w6,w0,w54,w2,w1,w4,w3],[w17,w19,w0,w2,w1,w3,w5],[w19,w10,w0,w2,w1,w4,w3],[w19,w6,w0,w32,w1,w4,w5],[w46,w19,w6,w0,w1,w4,w5],[w19,w6,w0,w2,w1,w12,w5],[w14,w19,w6,w0,w2,w1,w5],[w19,w6,w0,w2,w1,w4,w16],[w19,w0,w2,w1,w98,w3,w5],[w19,w0,w54,w2,w1,w4,w3],[w0,w54,w2,w1,w4,w3],[w19,w0,w11,w1,w4,w3,w5],[w13,w19,w0,w1,w4,w3,w5],[w46,w19,w0,w2,w1,w4,w5],[w45,w0,w2,w39,w4,w3,w5],[w17,w45,w0,w2,w1,w3,w5],[w45,w10,w0,w2,w1,w4,w3],[w45,w6,w0,w2,w1,w12,w5],[w14,w45,w6,w0,w2,w1,w5],[w45,w6,w0,w2,w1,w4,w16],[w17,w0,w2,w1,w39,w3,w5],[w10,w0,w2,w1,w39,w4,w3],[w6,w0,w2,w26,w39,w4,w5],[w31,w6,w0,w2,w39,w4,w5],[w6,w0,w2,w1,w65,w4,w3],[w6,w0,w2,w1,w39,w12,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_4 : LevelN true s25_T 6 s25_d_6_4 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 282 [18357199474049008095,2161659512116605835,17424954075204607757,16090549976699972893,7862715474834093521,2159352536953770463,15122996417990352781,18166946753634180603,17352896980018713055,2157736455880604957,16130564615792877453,15123047608150258385,18239008461393042931,18140306835859028415,13784988446220369437,13257401021945167628,2159442896088854847,2159967657537953678,12546450492357508926,2153248173219111391,2254950952470650635,6577507126387547637,12546455586894454256,13339414576754531827,2159442894371180348,2235109910610304958,8133286392870346227,4585783994418074811,18122218904548778993,3396827937038745363,2593650086042862320,1292834630428163854,16073895861729259743,14758822705930482417,12825103760529030842,2254985051389278704,5166633720842493429,2095052882481312223,17938364003626841268,16074384038136880925,13371129293349123569,17314938642936623367,10327028133237339917,18226595156658806681,9286345452702075728,1114063118167306514,1031593411311811061,16136148910478593526,9286141154025066481,8901380008673858502,12814096599575757535,428036581633306100,3311587511489331935,14932933407708208960,20983281]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_5 : List (List Nat) := [[w14,w6,w0,w2,w1,w39,w5],[w6,w0,w2,w1,w39,w4,w16],[w13,w0,w2,w39,w4,w3,w5],[w0,w273,w2,w1,w4,w3,w5],[w0,w2,w1,w65,w4,w3],[w6,w0,w38,w1,w4,w3,w5],[w6,w0,w49,w1,w4,w3,w5],[w42,w37,w0,w2,w4,w3,w5],[w17,w42,w0,w2,w1,w3,w5],[w42,w10,w0,w2,w1,w4,w3],[w42,w6,w0,w2,w1,w12,w5],[w14,w42,w6,w0,w2,w1,w5],[w42,w6,w0,w2,w1,w4,w16],[w6,w0,w66,w2,w1,w4,w3],[w17,w37,w0,w2,w1,w3,w5],[w37,w10,w0,w2,w1,w4,w3],[w37,w6,w0,w2,w26,w4,w5],[w31,w37,w6,w0,w2,w4,w5],[w37,w6,w0,w2,w1,w12,w5],[w14,w37,w6,w0,w2,w1,w5],[w37,w6,w0,w2,w1,w4,w16],[w167,w0,w2,w1,w4,w3,w5],[w0,w66,w2,w1,w4,w3],[w37,w0,w2,w15,w4,w3,w5],[w17,w10,w6,w0,w2,w1,w3],[w17,w10,w0,w2,w1,w3],[w17,w6,w0,w32,w2,w1,w5],[w17,w46,w6,w0,w2,w1,w5],[w17,w6,w0,w2,w26,w1,w5],[w17,w31,w6,w0,w2,w1,w5],[w17,w6,w0,w2,w1,w16],[w99,w10,w6,w0,w2,w1,w3],[w24,w10,w6,w0,w2,w1,w4],[w10,w6,w0,w32,w2,w1,w4],[w46,w10,w6,w0,w2,w1,w4],[w10,w6,w0,w2,w26,w1,w4],[w31,w10,w6,w0,w2,w1,w4],[w10,w6,w0,w2,w1,w12],[w14,w10,w6,w0,w2,w1],[w193,w10,w0,w2,w1,w4,w3],[w10,w0,w2,w95,w1,w4,w3],[w130,w10,w0,w2,w1,w4,w3],[w141,w10,w0,w2,w1,w4,w3],[w112,w10,w0,w2,w1,w4,w3],[w10,w0,w2,w1,w194,w4,w3],[w195,w10,w0,w2,w1,w4,w3],[w113,w10,w0,w2,w1,w4,w3],[w99,w10,w0,w2,w1,w3],[w24,w10,w0,w2,w1,w4],[w10,w0,w11,w2,w1,w4,w3],[w10,w0,w2,w1,w15,w4,w3],[w9,w10,w0,w2,w1,w4,w3],[w13,w10,w0,w2,w1,w4,w3],[w0,w2,w115,w1,w4,w3,w5],[w116,w0,w2,w1,w4,w3,w5],[w25,w6,w2,w1,w4,w3,w5],[w6,w0,w122,w2,w1,w4,w5],[w75,w6,w0,w2,w1,w4,w5],[w6,w0,w11,w2,w26,w4,w5],[w31,w6,w0,w11,w2,w4,w5],[w6,w0,w11,w2,w1,w12,w5],[w14,w6,w0,w11,w2,w1,w5],[w6,w0,w11,w2,w1,w4,w16],[w274,w0,w2,w1,w4,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_5 : LevelN true s25_T 6 s25_d_6_5 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 318 [4399758463043681951,1008702821051887839,10591200644057601746,15056861776677567759,10351790235765831182,3313526586889866747,2368876009345966032,11374387397254000120,17587364897152439007,10344818917072916781,14704584816800640506,16126300847092195148,18231379762952926738,4696689274706997549,8212053197774172620,17947653210939662155,18019710736258071529,14482189775805881808,3661287056396325599,8212616144884916171,17372479383364399327,13976674753499422657,5669766338483000031,3333385962802187764,3778788377561941021,15490046334026101883,2512862576654632883,16088061899484442164,2512795592022160528,17587714403979818053,3311470298362934332,10533344144884976498,4904825663499128651,16088183817996551951,8139254650489487760,10439148300022117444,15145038348633753076,229110525286294239,4742359759229469140,17641114878556168140,2113083177015653165,5058350805294563828,14924388690522484212,6417053819602211143,4745161091170099019,14064161898150963861,17522941219618763487,17312645740790058752,2464645414605755437,3314584741770183391,3310255874596986787,3665863223803961204,9524541805214692798,3665812385632844796,15272342813186141693,1676]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_6 : List (List Nat) := [[w168,w0,w2,w1,w4,w3,w5],[w6,w0,w2,w1,w101,w4,w5],[w149,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w1,w15,w12,w5],[w14,w6,w0,w2,w1,w15,w5],[w6,w0,w2,w1,w15,w4,w16],[w0,w169,w2,w1,w4,w3,w5],[w275,w0,w2,w1,w4,w3,w5],[w58,w6,w2,w1,w4,w3,w5],[w123,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w1,w94,w4,w5],[w9,w6,w0,w2,w26,w4,w5],[w9,w31,w6,w0,w2,w4,w5],[w9,w6,w0,w2,w1,w12,w5],[w14,w9,w6,w0,w2,w1,w5],[w9,w6,w0,w2,w1,w4,w16],[w0,w128,w2,w1,w4,w3,w5],[w129,w0,w2,w1,w4,w3,w5],[w150,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w56,w1,w4,w5],[w13,w6,w0,w2,w1,w12,w5],[w14,w13,w6,w0,w2,w1,w5],[w13,w6,w0,w2,w1,w4,w16],[w71,w6,w32,w2,w1,w4,w5],[w71,w6,w2,w1,w4,w5],[w6,w0,w2,w1,w102,w4,w5],[w103,w6,w0,w2,w1,w4,w5],[w46,w67,w6,w2,w1,w4,w5],[w67,w6,w2,w1,w4,w5],[w6,w0,w2,w1,w120,w4,w5],[w6,w0,w121,w2,w1,w4,w5],[w51,w6,w2,w26,w1,w4,w5],[w51,w6,w2,w1,w4,w5],[w6,w0,w2,w1,w119,w4,w5],[w89,w6,w0,w2,w1,w4,w5],[w31,w64,w6,w2,w1,w4,w5],[w64,w6,w2,w1,w4,w5],[w6,w0,w2,w84,w1,w4,w5],[w6,w0,w134,w2,w1,w4,w5],[w18,w6,w2,w1,w5],[w60,w36,w0,w2,w1,w4,w5],[w71,w36,w6,w2,w1,w4,w5],[w19,w36,w6,w0,w1,w4,w5],[w424,w6,w0,w2,w1,w4,w5],[w36,w6,w0,w2,w47,w4,w5],[w6,w0,w2,w1,w47,w4,w5],[w6,w0,w2,w47,w4,w5],[w425,w6,w0,w2,w1,w4,w5],[w34,w36,w6,w0,w2,w4,w5],[w34,w6,w0,w2,w1,w4,w5],[w34,w6,w0,w2,w4,w5],[w36,w6,w0,w27,w1,w4,w5],[w36,w0,w2,w27,w1,w4,w5],[w36,w35,w6,w0,w2,w1,w5],[w17,w36,w6,w0,w2,w1,w5],[w36,w10,w6,w0,w2,w1,w4],[w60,w6,w0,w27,w1,w4,w5],[w19,w0,w2,w27,w1,w4,w5],[w35,w6,w0,w2,w27,w1,w5],[w17,w6,w0,w2,w27,w1,w5],[w10,w6,w0,w2,w27,w1,w4],[w6,w0,w11,w27,w1,w4,w5],[w13,w6,w0,w27,w1,w4,w5],[w6,w0,w2,w43,w27,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_6 : LevelN true s25_T 6 s25_d_6_6 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 290 [11830378514411991706,1136083538973830642,16080829319569462778,4818821012260961602,3310745315883429375,4984920047436558885,6591007415474662896,15515709222913196767,3311474485721167794,13281923625214168837,3049745816598425072,5971492671317562079,3312238360128375612,4283169016506004453,5628921328569480543,2512747105737044447,16126248836123389879,12415576927128910321,3310711834673872910,2512782290220801969,14755009398584507593,12686463425048917692,16098132246418749110,3312189577797366818,455672164772564309,3310677210883370163,7124437522085765109,6209888166702624242,2161395627400258271,14334960774948962063,16479284513251660511,8443682240537570801,17938363983468581599,17938364017904940589,7124679166919677485,18042228699105849847,2294071622205683245,16133633232206793214,2297387898563854178,16085935803368615422,16102892661604479090,3311116455670313586,18383525651038789447,16102389509808702749,3312805304321570930,11974499485871169319,17613824352148746975,16088878751523213869,3313632137670687602,17775825431730891863,17535794276797976349,17651627835374163757,3311125815919566737,3599563772169215768,16089160183150212959,3310627874299266434,1038989942467276664,3312822897481740335,193126312]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_7 : List (List Nat) := [[w6,w0,w2,w43,w1,w4,w5],[w6,w0,w2,w43,w4,w5],[w6,w0,w2,w1,w426,w4,w5],[w28,w6,w0,w2,w27,w4,w5],[w28,w6,w0,w2,w1,w4,w5],[w28,w6,w0,w2,w4,w5],[w427,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w146,w27,w1,w5],[w111,w6,w0,w2,w27,w1,w5],[w6,w0,w2,w59,w27,w1,w4],[w6,w0,w2,w59,w1,w4],[w60,w67,w6,w2,w1,w4,w5],[w428,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w1,w429,w4,w5],[w430,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w431,w1,w4,w5],[w60,w19,w6,w0,w1,w4,w5],[w60,w19,w0,w2,w1,w4,w5],[w60,w35,w6,w0,w2,w1,w5],[w17,w60,w6,w0,w2,w1,w5],[w60,w10,w6,w0,w2,w1,w4],[w19,w6,w147,w2,w1,w4,w5],[w432,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w1,w218,w4,w5],[w219,w6,w0,w2,w1,w4,w5],[w6,w0,w433,w2,w1,w4,w5],[w19,w6,w0,w2,w1,w98,w5],[w19,w6,w0,w165,w2,w1,w5],[w19,w6,w0,w54,w2,w1,w4],[w6,w0,w54,w2,w1,w4],[w19,w35,w6,w0,w2,w1,w5],[w17,w19,w6,w0,w2,w1,w5],[w19,w10,w6,w0,w2,w1,w4],[w19,w6,w0,w11,w1,w4,w5],[w13,w19,w6,w0,w1,w4,w5],[w42,w45,w0,w2,w1,w4,w5],[w51,w45,w6,w2,w1,w4,w5],[w6,w0,w2,w434,w1,w4,w5],[w166,w6,w0,w2,w1,w4,w5],[w37,w45,w6,w0,w2,w4,w5],[w45,w6,w0,w2,w39,w4,w5],[w45,w0,w2,w1,w39,w4,w5],[w45,w35,w6,w0,w2,w1,w5],[w17,w45,w6,w0,w2,w1,w5],[w45,w10,w6,w0,w2,w1,w4],[w45,w6,w0,w11,w2,w4,w5],[w9,w45,w6,w0,w2,w4,w5],[w42,w6,w0,w2,w39,w4,w5],[w37,w0,w2,w1,w39,w4,w5],[w35,w6,w0,w2,w1,w39,w5],[w17,w6,w0,w2,w1,w39,w5],[w10,w6,w0,w2,w1,w39,w4],[w6,w0,w2,w39,w15,w4,w5],[w13,w6,w0,w2,w39,w4,w5],[w6,w0,w273,w2,w1,w4,w5],[w435,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w1,w241,w39,w5],[w187,w6,w0,w2,w1,w39,w5],[w6,w0,w2,w1,w65,w39,w4],[w6,w0,w2,w1,w65,w4],[w42,w64,w6,w2,w1,w4,w5],[w42,w6,w0,w38,w1,w4,w5],[w6,w0,w2,w38,w1,w4,w5],[w6,w0,w38,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_7 : LevelN true s25_T 6 s25_d_6_7 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 313 [16129411104619361218,13167543306024776066,16077468028976997366,14641254529353252482,3310399413713670879,10583240518849978137,17835063326710647844,9430371790851596034,9430510329260876791,7710997722196094450,3310673696916942895,16074415400142692233,18209016161473313426,17638679931147749421,10583344972426556305,3600274490159345138,17551336611234540395,1377874976159287597,1636692889280392689,18334399356244750559,17296687894573868813,18105278903916617675,8277509591218184050,15490093256964701626,17379851516310959311,11736120916594993709,3310493928345553395,3576666348492640074,17969889635315589855,16075026723871962001,16098730331807281792,1247766544878794658,9286160310555157215,16080117804721714418,3868735977324149410,8277377520002280948,3312858080701290748,1099389906304856010,11736206844878606581,13480081826770980349,17313794438320843558,16134759132461773101,1004305877597814690,2512739409076608872,1156855829474702553,933194298524021471,17560343942594212575,6570187391409250053,5552836073337828063,1006469716378685213,17942587047932911570,3311070084143475681,3312594197226381211,17632400758722596763,1258507586909465389,18136804630975971551,18352977563949779757,12876599896566849292,877638646124717750,17488286585010729007,16085782489735306285,16658651655518942402,7795157640731635185,703370284982846175]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_8 : List (List Nat) := [[w42,w6,w0,w49,w1,w4,w5],[w6,w0,w49,w2,w1,w4,w5],[w6,w0,w49,w1,w4,w5],[w42,w37,w6,w0,w2,w4,w5],[w42,w37,w0,w2,w1,w4,w5],[w42,w35,w6,w0,w2,w1,w5],[w17,w42,w6,w0,w2,w1,w5],[w42,w10,w6,w0,w2,w1,w4],[w42,w6,w0,w11,w2,w4,w5],[w42,w9,w6,w0,w2,w4,w5],[w6,w0,w2,w436,w1,w4,w5],[w167,w6,w0,w2,w1,w4,w5],[w37,w6,w0,w2,w1,w188,w5],[w37,w6,w0,w242,w2,w1,w5],[w37,w6,w0,w66,w2,w1,w4],[w6,w0,w66,w2,w1,w4],[w37,w35,w6,w0,w2,w1,w5],[w17,w37,w6,w0,w2,w1,w5],[w37,w10,w6,w0,w2,w1,w4],[w37,w6,w0,w2,w15,w4,w5],[w13,w37,w6,w0,w2,w4,w5],[w35,w10,w6,w0,w2,w1],[w35,w6,w0,w11,w2,w1,w5],[w35,w6,w0,w2,w1,w15,w5],[w9,w35,w6,w0,w2,w1,w5],[w13,w35,w6,w0,w2,w1,w5],[w17,w10,w6,w0,w2,w1],[w17,w6,w0,w11,w2,w1,w5],[w17,w6,w0,w2,w1,w15,w5],[w17,w9,w6,w0,w2,w1,w5],[w17,w13,w6,w0,w2,w1,w5],[w193,w10,w6,w0,w2,w1,w4],[w10,w6,w0,w2,w95,w1,w4],[w130,w10,w6,w0,w2,w1,w4],[w141,w10,w6,w0,w2,w1,w4],[w112,w10,w6,w0,w2,w1,w4],[w10,w6,w0,w2,w1,w194,w4],[w195,w10,w6,w0,w2,w1,w4],[w113,w10,w6,w0,w2,w1,w4],[w88,w10,w6,w0,w2,w1],[w99,w10,w6,w0,w2,w1],[w10,w6,w0,w11,w2,w1,w4],[w10,w6,w0,w2,w1,w15,w4],[w9,w10,w6,w0,w2,w1,w4],[w13,w10,w6,w0,w2,w1,w4],[w6,w0,w2,w115,w1,w4,w5],[w116,w6,w0,w2,w1,w4,w5],[w25,w6,w11,w2,w1,w4,w5],[w25,w6,w2,w1,w4,w5],[w9,w6,w0,w11,w1,w4,w5],[w13,w6,w0,w11,w2,w4,w5],[w6,w0,w11,w2,w15,w4,w5],[w6,w0,w11,w1,w15,w4,w5],[w274,w6,w0,w2,w1,w4,w5],[w168,w6,w0,w2,w1,w4,w5],[w9,w6,w0,w2,w15,w4,w5],[w13,w6,w0,w1,w15,w4,w5],[w6,w0,w169,w2,w1,w4,w5],[w275,w6,w0,w2,w1,w4,w5],[w9,w58,w6,w2,w1,w4,w5],[w58,w6,w2,w1,w4,w5],[w9,w13,w6,w0,w2,w4,w5],[w9,w13,w6,w0,w1,w4,w5],[w6,w0,w128,w2,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_8 : LevelN true s25_T 6 s25_d_6_8 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 296 [17734905894035960543,3313174741562267421,17735135947680571324,16139825681560235053,2030556702053363922,17492789540664877791,9286346522702621741,13559762071377292798,14757384343297848783,18099394825097063932,3311644218781466847,18383653163332919052,5526711548446110490,4408446597765255903,3311503481536378655,16124889974039318877,3312066435358785408,3239445888375119741,6714291484666082015,16100918550683243231,16071673609618649522,10439140592210362784,8005445175267700209,12478904826601942518,18177336808274321243,12643062092805397317,17829721435310730738,13817482675679323248,15253587455575404023,1021741727187072946,16347831411869211851,3601406231210503665,3310510111645295327,17555276664326512478,2095503011194043949,16089687975421497588,2111361041076378082,18222373050202300639,16347910465664114221,1005552823226011470,17645911954870689642,4966957994607611437,1007931689893535967,16073116141664460666,1224204145581666802,15469843001139049903,3312910857569046337,1509514889071100431,3313192332747424479,2457558430453445151,15195103558715498267,8011326437114850811,17938645865656218335,1004407367810129709,16104641348339985171,17382977704851012594,2949893399990226733,5971524559890493487,3313755281627818787,17500969657630384125,9947883072961658367,12902881049456074603,18890236]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_9 : List (List Nat) := [[w129,w6,w0,w2,w1,w4,w5],[w13,w6,w0,w2,w1,w90,w5],[w13,w6,w0,w2,w151,w1,w5],[w48,w9,w0,w11,w1,w4,w5],[w48,w13,w0,w11,w2,w4,w5],[w48,w0,w11,w2,w15,w4,w5],[w48,w0,w11,w1,w15,w4,w5],[w48,w9,w0,w2,w15,w4,w5],[w48,w13,w0,w1,w15,w4,w5],[w48,w9,w13,w0,w2,w4,w5],[w48,w9,w13,w0,w1,w4,w5],[w48,w13,w0,w2,w1,w90,w5],[w76,w79,w0,w2,w1,w4,w3],[w437,w79,w7,w2,w1,w4,w3],[w72,w79,w7,w0,w1,w4,w3],[w438,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w439,w4,w3],[w440,w7,w0,w2,w1,w4,w3],[w441,w7,w0,w2,w1,w4,w3],[w193,w7,w0,w2,w1,w4,w3],[w226,w7,w0,w2,w1,w4,w3],[w79,w7,w0,w44,w1,w4,w3],[w79,w0,w2,w44,w1,w4,w3],[w79,w22,w7,w0,w2,w1,w3],[w41,w79,w7,w0,w2,w1,w3],[w79,w10,w0,w2,w1,w4,w3],[w24,w79,w0,w2,w1,w4,w3],[w79,w7,w0,w2,w1,w12,w3],[w14,w79,w7,w0,w2,w1,w3],[w76,w7,w0,w44,w1,w4,w3],[w72,w0,w2,w44,w1,w4,w3],[w22,w7,w0,w2,w44,w1,w3],[w22,w0,w2,w44,w1,w3],[w41,w7,w0,w2,w44,w1,w3],[w10,w0,w2,w44,w1,w4,w3],[w24,w0,w2,w44,w1,w4,w3],[w7,w0,w11,w44,w1,w4,w3],[w13,w7,w0,w44,w1,w4,w3],[w7,w0,w2,w55,w44,w4,w3],[w7,w0,w2,w55,w1,w4,w3],[w7,w0,w2,w55,w4,w3],[w7,w0,w2,w1,w442,w4,w3],[w69,w7,w0,w2,w44,w4,w3],[w69,w7,w0,w2,w1,w4,w3],[w69,w7,w0,w2,w4,w3],[w245,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w189,w44,w1,w3],[w190,w7,w0,w2,w44,w1,w3],[w7,w0,w2,w246,w1,w4,w3],[w276,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w44,w1,w12,w3],[w14,w7,w0,w2,w44,w1,w3],[w76,w249,w7,w2,w1,w4,w3],[w250,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w443,w4,w3],[w444,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w251,w1,w4,w3],[w130,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w175,w1,w4,w3],[w76,w72,w7,w0,w1,w4,w3],[w76,w72,w0,w2,w1,w4,w3],[w76,w22,w7,w0,w2,w1,w3],[w76,w22,w0,w2,w1,w3],[w41,w76,w7,w0,w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_9 : LevelN true s25_T 6 s25_d_6_9 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 230 [16126052295035867871,4629127240985998083,5782044887838911435,11592072192825099231,278997986919333369,11591996790881169591,9923361412463857146,3310585796922433531,279117890045665250,12744917625158480635,18150120024468819441,3389958109961182990,16108528160271437297,6561165420345032195,16073893729248604463,17775953506235971248,4463370556564778769,1431934940854083361,2238842154503978485,1432005309566489329,16118732647431224825,18236164588600904723,4467311207513383229,16135573097169542929,4465513503188185619,12750325229367320354,16127951033182190463,12771642430315164947,16641965967600849887,12745013488727088926,2584891630023580552,4463388150370287095,4467148514557943698,1432075678459879408,4465921422228393470,1366582862739828658,9308784565179113371,16073894086749397983,16123517719937781523,2584805537959492899,12763168624783539701,16072135674394042185,9925002154706072496,15784537474090614257,284012627035938797,18015488345587659487,12745102261653334797,4465804708915383793,4463400988097699826,12893875019342667539,1004372049267962079,796568891398569979]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_10 : List (List Nat) := [[w76,w10,w0,w2,w1,w4,w3],[w76,w24,w0,w2,w1,w4,w3],[w76,w7,w0,w2,w1,w12,w3],[w14,w76,w7,w0,w2,w1,w3],[w445,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w446,w4,w3],[w447,w7,w0,w2,w1,w4,w3],[w7,w0,w448,w2,w1,w4,w3],[w72,w7,w0,w2,w1,w449,w3],[w72,w7,w0,w450,w2,w1,w3],[w277,w7,w0,w2,w1,w4,w3],[w7,w0,w252,w2,w1,w4,w3],[w72,w22,w7,w0,w2,w1,w3],[w41,w72,w7,w0,w2,w1,w3],[w72,w10,w0,w2,w1,w4,w3],[w72,w24,w0,w2,w1,w4,w3],[w72,w7,w0,w11,w1,w4,w3],[w13,w72,w7,w0,w1,w4,w3],[w72,w7,w0,w2,w1,w12,w3],[w14,w72,w7,w0,w2,w1,w3],[w74,w61,w0,w2,w1,w4,w3],[w253,w61,w7,w2,w1,w4,w3],[w7,w0,w2,w254,w1,w4,w3],[w451,w7,w0,w2,w1,w4,w3],[w73,w61,w7,w0,w2,w4,w3],[w112,w7,w0,w2,w1,w4,w3],[w176,w7,w0,w2,w1,w4,w3],[w61,w7,w0,w2,w78,w4,w3],[w61,w0,w2,w1,w78,w4,w3],[w61,w22,w7,w0,w2,w1,w3],[w61,w22,w0,w2,w1,w3],[w41,w61,w7,w0,w2,w1,w3],[w61,w10,w0,w2,w1,w4,w3],[w24,w61,w0,w2,w1,w4,w3],[w61,w7,w0,w11,w2,w4,w3],[w9,w61,w7,w0,w2,w4,w3],[w61,w7,w0,w2,w1,w12,w3],[w14,w61,w7,w0,w2,w1,w3],[w74,w7,w0,w2,w78,w4,w3],[w73,w0,w2,w1,w78,w4,w3],[w22,w7,w0,w2,w1,w78,w3],[w41,w7,w0,w2,w1,w78,w3],[w10,w0,w2,w1,w78,w4,w3],[w24,w0,w2,w1,w78,w4,w3],[w7,w0,w452,w2,w1,w4,w3],[w453,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w454,w78,w3],[w455,w7,w0,w2,w1,w78,w3],[w7,w0,w2,w1,w257,w4,w3],[w278,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w78,w12,w3],[w14,w7,w0,w2,w1,w78,w3],[w74,w191,w7,w2,w1,w4,w3],[w74,w7,w0,w70,w1,w4,w3],[w7,w0,w2,w70,w1,w4,w3],[w7,w0,w70,w1,w4,w3],[w74,w7,w0,w80,w1,w4,w3],[w7,w0,w80,w2,w1,w4,w3],[w7,w0,w80,w1,w4,w3],[w195,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w179,w4,w3],[w74,w73,w7,w0,w2,w4,w3],[w74,w73,w0,w2,w1,w4,w3],[w74,w22,w7,w0,w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_10 : LevelN true s25_T 6 s25_d_6_10 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 188 [3435317407673167345,12732295437670417403,3425158410197135753,13263755378069977521,16072236499713736185,16090674360225496323,9742376036266857779,3737737061939067316,2021536508465593848,16105982241591145439,4463842247695004210,1007592193653989315,9456989368636137292,4463405741041908655,16123722567620112291,7786152280507741376,14051006399102449727,3396609059159145519,3737960171802968828,16076952591507656190,12397843286214245171,4890834488431414027,1284674049965761264,2519780631355840756,11212697681436547227,4890640131515735944,4917362074445954548,15688442194027601773,4465393657544834782,16077529672350687124,4466238082978281027,4890878675240869828,6043817771925954261,17009517809687150064,16090593176042331934,16092256408333841747,4467501422660679507,4465112183889211347,130080756]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_11 : List (List Nat) := [[w41,w74,w7,w0,w2,w1,w3],[w74,w10,w0,w2,w1,w4,w3],[w74,w24,w0,w2,w1,w4,w3],[w74,w7,w0,w11,w2,w4,w3],[w74,w9,w7,w0,w2,w4,w3],[w74,w7,w0,w2,w1,w12,w3],[w14,w74,w7,w0,w2,w1,w3],[w7,w0,w2,w258,w1,w4,w3],[w456,w7,w0,w2,w1,w4,w3],[w73,w7,w0,w2,w1,w457,w3],[w73,w7,w0,w458,w2,w1,w3],[w279,w7,w0,w2,w1,w4,w3],[w7,w0,w261,w2,w1,w4,w3],[w73,w22,w7,w0,w2,w1,w3],[w73,w22,w0,w2,w1,w3],[w41,w73,w7,w0,w2,w1,w3],[w73,w10,w0,w2,w1,w4,w3],[w73,w24,w0,w2,w1,w4,w3],[w73,w7,w0,w2,w1,w12,w3],[w14,w73,w7,w0,w2,w1,w3],[w22,w7,w0,w11,w2,w1,w3],[w22,w7,w0,w2,w1,w15,w3],[w9,w22,w7,w0,w2,w1,w3],[w13,w22,w7,w0,w2,w1,w3],[w7,w0,w2,w1,w132,w3],[w41,w10,w7,w0,w2,w1,w3],[w41,w10,w0,w2,w1,w3],[w41,w24,w7,w0,w2,w1,w3],[w41,w24,w0,w2,w1,w3],[w41,w7,w0,w11,w2,w1,w3],[w41,w7,w0,w2,w1,w15,w3],[w41,w9,w7,w0,w2,w1,w3],[w41,w13,w7,w0,w2,w1,w3],[w41,w7,w0,w32,w2,w1,w3],[w41,w46,w7,w0,w2,w1,w3],[w41,w7,w0,w2,w26,w1,w3],[w41,w31,w7,w0,w2,w1,w3],[w7,w0,w2,w95,w1,w4,w3],[w141,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w194,w4,w3],[w113,w7,w0,w2,w1,w4,w3],[w99,w10,w7,w0,w2,w1,w3],[w24,w10,w7,w0,w2,w1,w4],[w7,w0,w2,w280,w1,w4,w3],[w281,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w282,w4,w3],[w283,w7,w0,w2,w1,w4,w3],[w24,w7,w0,w2,w1,w180,w3],[w277,w24,w0,w2,w1,w4,w3],[w24,w0,w2,w280,w1,w4,w3],[w276,w24,w0,w2,w1,w4,w3],[w24,w281,w0,w2,w1,w4,w3],[w279,w24,w0,w2,w1,w4,w3],[w24,w0,w2,w1,w282,w4,w3],[w278,w24,w0,w2,w1,w4,w3],[w24,w283,w0,w2,w1,w4,w3],[w24,w0,w2,w1,w180,w3],[w24,w0,w11,w2,w1,w4,w3],[w24,w0,w2,w1,w15,w4,w3],[w9,w24,w0,w2,w1,w4,w3],[w13,w24,w0,w2,w1,w4,w3],[w7,w0,w2,w262,w1,w4,w3],[w263,w7,w0,w2,w1,w4,w3],[w25,w7,w11,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_11 : LevelN true s25_T 6 s25_d_6_11 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 254 [4465393656870599599,3310519420823924997,15050789427817471827,2093602840342969840,16090575584023011149,16101844149191179843,17343963570788862035,2026489790704096573,1458596426047945759,18182122012836810975,16100718279594575906,17451380369692752435,16415866665850318093,15145362487196500464,18110064050792705857,2277486808567897890,17671560149053804028,4467412377162290143,7196495184951041798,9011127139222044146,1386537309590991839,4761395027978425311,7146636903670121604,8520234667928946756,573195468860310683,4927832943758297220,9503729849154224255,3415123441554294776,7196599345839750653,13131930467937876410,1685436204752818932,11209006335594983711,10096940285499115953,1204487359884943172,17372652197056153588,3737791494412847235,4467399165156983797,12759259680133189383,17470552670416785663,17643128753338840280,4920128846893622333,3980607160304259295,3338257245886565775,17784962179478220555,374701487421]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_12 : List (List Nat) := [[w25,w7,w2,w1,w4,w3],[w9,w7,w0,w11,w1,w4,w3],[w13,w7,w0,w11,w2,w4,w3],[w7,w0,w122,w2,w1,w4,w3],[w75,w7,w0,w2,w1,w4,w3],[w7,w0,w11,w2,w15,w4,w3],[w7,w0,w11,w1,w15,w4,w3],[w7,w0,w11,w2,w26,w4,w3],[w31,w7,w0,w11,w2,w4,w3],[w7,w0,w11,w2,w1,w12,w3],[w14,w7,w0,w11,w2,w1,w3],[w264,w7,w0,w2,w1,w4,w3],[w265,w7,w0,w2,w1,w4,w3],[w9,w7,w0,w2,w15,w4,w3],[w13,w7,w0,w1,w15,w4,w3],[w7,w0,w2,w1,w101,w4,w3],[w149,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w15,w12,w3],[w14,w7,w0,w2,w1,w15,w3],[w7,w0,w161,w2,w1,w4,w3],[w162,w7,w0,w2,w1,w4,w3],[w123,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w94,w4,w3],[w9,w13,w7,w0,w2,w4,w3],[w9,w13,w7,w0,w1,w4,w3],[w9,w7,w0,w2,w26,w4,w3],[w9,w31,w7,w0,w2,w4,w3],[w9,w7,w0,w2,w1,w12,w3],[w14,w9,w7,w0,w2,w1,w3],[w7,w0,w459,w2,w1,w4,w3],[w460,w7,w0,w2,w1,w4,w3],[w13,w7,w0,w2,w1,w90,w3],[w13,w7,w0,w2,w151,w1,w3],[w150,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w56,w1,w4,w3],[w13,w7,w0,w2,w1,w12,w3],[w14,w13,w7,w0,w2,w1,w3],[w7,w0,w2,w461,w1,w4,w3],[w462,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w102,w4,w3],[w103,w7,w0,w2,w1,w4,w3],[w46,w7,w0,w32,w2,w1,w4],[w7,w0,w463,w2,w1,w4,w3],[w464,w7,w0,w2,w1,w4,w3],[w46,w67,w7,w2,w1,w4,w3],[w67,w7,w2,w1,w4,w3],[w7,w0,w2,w1,w120,w4,w3],[w7,w0,w121,w2,w1,w4,w3],[w7,w0,w2,w1,w465,w4,w3],[w466,w7,w0,w2,w1,w4,w3],[w51,w7,w2,w26,w1,w4,w3],[w51,w7,w2,w1,w4,w3],[w7,w0,w2,w1,w119,w4,w3],[w89,w7,w0,w2,w1,w4,w3],[w31,w7,w0,w2,w26,w1,w4],[w7,w0,w467,w2,w1,w4,w3],[w468,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w84,w1,w4,w3],[w7,w0,w134,w2,w1,w4,w3],[w469,w7,w0,w2,w1,w3],[w9,w25,w0,w1,w4,w3,w5],[w0,w2,w470,w1,w4,w3,w5],[w25,w0,w1,w15,w4,w3,w5],[w25,w0,w2,w1,w12,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_12 : LevelN true s25_T 6 s25_d_6_12 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 166 [4463106671863597835,3665813814473121635,6286451632405691897,8349404909656306655,16111414303999783093,7439378634578393650,8592293807821452255,2165660172389428465,12732348908268774367,12744965110371704608,17457709118912437128,16086310292646000445,13265420807854488691,10596400070923259385,11184757786769112568,5208481111801806328,9921499989673058203,3438982148407002079,6658640153033409503,16117447065176318175,2655355813248025987,7820568856895128543,18144946603570363311,2075252897520289853,18215293311097495307,9502359609319612291,5179385056913010313,4464741646910036763,16104641346129304407,17910549854732547699,32008766509]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_13 : List (List Nat) := [[w14,w25,w0,w2,w1,w3,w5],[w25,w0,w2,w1,w4,w16,w3],[w9,w0,w11,w1,w12,w3,w5],[w14,w9,w0,w11,w1,w3,w5],[w9,w0,w11,w1,w4,w16,w3],[w62,w0,w11,w2,w4,w3,w5],[w0,w11,w2,w56,w4,w3,w5],[w13,w0,w11,w2,w12,w3,w5],[w14,w13,w0,w11,w2,w3,w5],[w13,w0,w11,w2,w4,w16,w3],[w181,w0,w2,w1,w4,w3,w5],[w75,w0,w11,w2,w1,w12,w5],[w75,w0,w11,w2,w1,w4,w16],[w145,w0,w2,w1,w4,w3,w5],[w75,w0,w32,w2,w1,w4,w5],[w75,w0,w2,w1,w12,w5],[w75,w0,w2,w1,w4,w16],[w40,w0,w2,w1,w4,w3,w5],[w86,w0,w11,w2,w4,w3,w5],[w40,w0,w11,w2,w4,w3,w5],[w40,w0,w2,w4,w3,w5],[w0,w11,w2,w101,w4,w3,w5],[w0,w11,w2,w15,w12,w3,w5],[w14,w0,w11,w2,w15,w3,w5],[w0,w11,w2,w15,w4,w16,w3],[w40,w0,w1,w4,w3,w5],[w0,w11,w1,w15,w12,w3,w5],[w14,w0,w11,w1,w15,w3,w5],[w0,w11,w1,w15,w4,w16,w3],[w0,w11,w2,w102,w4,w3,w5],[w51,w0,w11,w2,w4,w3,w5],[w64,w0,w11,w2,w4,w3,w5],[w0,w11,w2,w471,w4,w3,w5],[w18,w0,w11,w2,w1,w3,w5],[w9,w86,w0,w2,w4,w3,w5],[w472,w0,w2,w1,w4,w3,w5],[w86,w0,w2,w1,w12,w3,w5],[w14,w86,w0,w2,w1,w3,w5],[w86,w0,w2,w1,w4,w16,w3],[w9,w0,w2,w101,w4,w3,w5],[w9,w0,w2,w15,w12,w3,w5],[w14,w9,w0,w2,w15,w3,w5],[w9,w0,w2,w15,w4,w16,w3],[w62,w0,w1,w15,w4,w3,w5],[w13,w0,w1,w15,w12,w3,w5],[w14,w13,w0,w1,w15,w3,w5],[w13,w0,w1,w15,w4,w16,w3],[w229,w0,w2,w1,w4,w3,w5],[w182,w0,w2,w1,w4,w3,w5],[w18,w0,w2,w1,w15,w3,w5],[w473,w0,w2,w1,w4,w3,w5],[w58,w0,w2,w1,w12,w3,w5],[w14,w58,w0,w2,w1,w3,w5],[w58,w0,w2,w1,w4,w16,w3],[w231,w0,w2,w1,w4,w3,w5],[w183,w0,w2,w1,w4,w3,w5],[w0,w32,w2,w1,w94,w4,w5],[w9,w40,w0,w2,w4,w3,w5],[w9,w62,w0,w2,w4,w3,w5],[w9,w0,w2,w56,w4,w3,w5],[w9,w13,w0,w2,w12,w3,w5],[w14,w9,w13,w0,w2,w3,w5],[w9,w13,w0,w2,w4,w16,w3],[w9,w62,w0,w1,w4,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_13 : LevelN true s25_T 6 s25_d_6_13 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 135 [4463422234483777759,18185780551693081991,8957863696678228781,10937981116392660860,3313629936919568139,17672933079006830404,16370004917313587261,14981292329274213343,16137292436210698442,3665767367896513923,17852052447834392778,16120421513737252653,4463511291842920323,10655315773810269993,5277639955752500725,18154818565896974815,16098466497497620541,4465763093804087187,10655456511432843177,4818670816978353655,4818706909255154934,13373686343444717368,17297092052283274160,18105279253195039789,16133070326624937789,17304287652143300418,14221172176867767597,17959775406930869755,16203750514697166780,7582649]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_14 : List (List Nat) := [[w9,w13,w0,w1,w12,w3,w5],[w14,w9,w13,w0,w1,w3,w5],[w9,w13,w0,w1,w4,w16,w3],[w9,w103,w0,w2,w4,w3,w5],[w9,w0,w2,w474,w4,w3,w5],[w51,w9,w0,w2,w4,w3,w5],[w9,w64,w0,w2,w4,w3,w5],[w9,w0,w84,w4,w3,w5],[w18,w9,w0,w2,w1,w3,w5],[w62,w0,w2,w1,w90,w3,w5],[w62,w0,w2,w151,w1,w3,w5],[w475,w62,w0,w2,w1,w3,w5],[w476,w62,w0,w2,w1,w3,w5],[w477,w0,w2,w1,w4,w3,w5],[w62,w0,w2,w1,w12,w3,w5],[w14,w62,w0,w2,w1,w3,w5],[w62,w0,w2,w1,w4,w16,w3],[w0,w2,w56,w1,w90,w3,w5],[w13,w170,w0,w2,w1,w3,w5],[w13,w0,w2,w1,w269,w3,w5],[w13,w0,w2,w1,w83,w3],[w13,w0,w2,w1,w90,w16,w3],[w268,w13,w0,w2,w1,w3,w5],[w184,w0,w2,w1,w4,w3,w5],[w185,w0,w2,w1,w4,w3,w5],[w270,w0,w2,w56,w1,w3,w5],[w13,w0,w2,w1,w77,w3,w5],[w0,w2,w1,w77,w3,w5],[w18,w13,w0,w2,w1,w3,w5],[w0,w32,w2,w47,w4,w3,w5],[w34,w0,w32,w2,w4,w3,w5],[w71,w46,w0,w2,w1,w4,w5],[w60,w71,w0,w2,w1,w4,w5],[w0,w122,w2,w102,w4,w3,w5],[w478,w0,w2,w1,w4,w3,w5],[w123,w103,w0,w2,w4,w3,w5],[w479,w0,w2,w1,w4,w3,w5],[w67,w0,w32,w2,w1,w4,w5],[w36,w67,w0,w2,w1,w4,w5],[w480,w0,w2,w1,w4,w3,w5],[w481,w0,w2,w1,w4,w3,w5],[w51,w31,w0,w2,w1,w4,w5],[w0,w482,w2,w1,w4,w3,w5],[w42,w51,w0,w2,w1,w4,w5],[w483,w0,w2,w1,w4,w3,w5],[w221,w0,w2,w1,w4,w3,w5],[w64,w0,w2,w26,w1,w4,w5],[w484,w0,w2,w1,w4,w3,w5],[w45,w64,w0,w2,w1,w4,w5],[w267,w0,w2,w1,w4,w3,w5],[w140,w0,w2,w1,w4,w3,w5],[w233,w18,w0,w2,w1,w3,w5],[w18,w0,w2,w234,w1,w3,w5],[w235,w18,w0,w2,w1,w3,w5],[w18,w0,w236,w2,w1,w3,w5],[w237,w18,w0,w2,w1,w3,w5],[w18,w0,w2,w1,w238,w3,w5],[w239,w18,w0,w2,w1,w3,w5],[w18,w0,w2,w240,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_14 : LevelN true s25_T 6 s25_d_6_14 := levelStep_fast (nl := 658) (nx := s25_x_5) (decHints s25_P 218 [17911905378064896991,593899362660956477,16091823123192950261,13694872877701790432,16203764327787889631,14847799390243786235,6292337636761395423,18056402318750113705,16109973220785539645,10529304729307968163,12217491586097259487,15682624112272319455,9502450259645263772,4465217737435436994,4463436367022608298,17854451794960273210,17946722468758552077,1511137853507731220,18276697076731257823,16072807171286319165,1008423547606790384,16092762648696714163,4052671573051217059,16113778173236080794,4463546476248561571,4463827953645772761,11808257069645291323,10445118433284926966,18416309425388880863,16109647119516305981,4466952668854679475,4463319216298385291,16098877590952865947,4465798276051327667,17322678013132664920,13492203973739789117,52703922803475423,16096326724213257183,17934171010920807520,16070582894948502333,1098794608407477683,14114055157433380351,16088597242186801648,14114048401988334019,7124507890903408515,14114059972096310774,7]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := (((s25_d_6_0 ++ (s25_d_6_1 ++ s25_d_6_2)) ++ ((s25_d_6_3 ++ s25_d_6_4) ++ (s25_d_6_5 ++ s25_d_6_6))) ++ (((s25_d_6_7 ++ s25_d_6_8) ++ (s25_d_6_9 ++ s25_d_6_10)) ++ ((s25_d_6_11 ++ s25_d_6_12) ++ (s25_d_6_13 ++ s25_d_6_14))))
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append (LevelN_append (LevelN_append s25_l_6_0 (LevelN_append s25_l_6_1 s25_l_6_2)) (LevelN_append (LevelN_append s25_l_6_3 s25_l_6_4) (LevelN_append s25_l_6_5 s25_l_6_6))) (LevelN_append (LevelN_append (LevelN_append s25_l_6_7 s25_l_6_8) (LevelN_append s25_l_6_9 s25_l_6_10)) (LevelN_append (LevelN_append s25_l_6_11 s25_l_6_12) (LevelN_append s25_l_6_13 s25_l_6_14))))
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 955 = s25_d_6.length := by decide +kernel
def s25_d_7_0 : List (List Nat) := [[w8,w21,w2,w1,w4,w3,w5],[w117,w21,w0,w2,w1,w4,w3,w5],[w117,w0,w2,w1,w4,w3,w5],[w21,w0,w2,w1,w91,w4,w3,w5],[w0,w2,w1,w91,w4,w3,w5],[w118,w21,w0,w2,w1,w4,w3,w5],[w118,w0,w2,w1,w4,w3,w5],[w92,w21,w0,w2,w1,w4,w3,w5],[w92,w0,w2,w1,w4,w3,w5],[w36,w21,w0,w2,w1,w4,w3,w5],[w36,w0,w2,w1,w4,w3,w5],[w133,w21,w0,w2,w1,w4,w3,w5],[w133,w0,w2,w1,w4,w3,w5],[w21,w0,w11,w2,w1,w4,w3,w5],[w21,w0,w2,w1,w15,w4,w3,w5],[w21,w0,w1,w15,w4,w3,w5],[w9,w21,w0,w2,w1,w4,w3,w5],[w9,w21,w0,w1,w4,w3,w5],[w13,w21,w0,w2,w1,w4,w3,w5],[w21,w0,w32,w2,w1,w4,w3,w5],[w46,w21,w0,w2,w1,w4,w3,w5],[w21,w0,w2,w26,w1,w4,w3,w5],[w31,w21,w0,w2,w1,w4,w3,w5],[w21,w0,w2,w1,w12,w3,w5],[w14,w21,w0,w2,w1,w3,w5],[w21,w0,w2,w1,w4,w16,w3],[w87,w0,w2,w1,w4,w3,w5],[w8,w0,w2,w1,w85,w4,w3,w5],[w0,w2,w1,w85,w4,w3,w5],[w148,w0,w2,w1,w4,w3,w5],[w8,w0,w2,w100,w1,w4,w3,w5],[w0,w2,w100,w1,w4,w3,w5],[w60,w0,w2,w1,w4,w3,w5],[w8,w0,w2,w192,w1,w4,w3,w5],[w0,w2,w192,w1,w4,w3,w5],[w8,w6,w2,w1,w4,w3,w5],[w8,w6,w2,w1,w4,w5],[w8,w0,w11,w2,w1,w4,w3,w5],[w8,w0,w1,w15,w4,w3,w5],[w9,w8,w0,w2,w1,w4,w3,w5],[w9,w8,w0,w1,w4,w3,w5],[w8,w0,w32,w2,w1,w4,w3,w5],[w8,w0,w2,w26,w1,w4,w3,w5],[w31,w8,w0,w2,w1,w4,w3,w5],[w8,w0,w2,w1,w12,w3,w5],[w14,w8,w0,w2,w1,w3,w5],[w8,w0,w2,w1,w4,w16,w3],[w29,w30,w2,w1,w4,w3,w5],[w30,w0,w2,w104,w1,w4,w3,w5],[w0,w2,w104,w1,w4,w3,w5],[w106,w30,w0,w2,w1,w4,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_0 : LevelN true s25_T 7 s25_d_7_0 := levelStep_fast (nl := 955) (nx := s25_x_6) (decHints s25_P 1112 [3410209745093659426,17356713594665812981,12879801695686587382,12292419838696438257,16071952331832230009,18392600785945997536,16203868930960199181,13153651892363344368,5931922746807887144,6918830414163932774,15345311358593265887,1008330773691363551,7113037545726080895,2157231482847238939,4479724891757655716,3318575548076653151,17523269438043716447,4261069763053566960,10928731714665010546,17356603632755081337,9034070555417097145,17356632299531106191,17338592476576812537,13483645297080905079,17847191368395334910,17853709242494002461,12734718161578535335,3236696342322662080,13459797754845850412,12683802469495410366,2664348221801889838,14087080053427645675,1074960588713406693,5700191706271165612,6131357577199743612,12963807393893792631,18082198622639691506,8225454244012994317,5699011964285879538,7358303597108535987,6865727922397294959,10668457149331286908,13766936647909571743,1007663782584476127,10055340659807739839,2309980811777078063,8098311329979434736,18410494236852773343,18397197837908440777,17690039236557680579,1061144165491318693,14120392020523142832,17705267197724528475,17362273700465991623,17848661675342556076,3744250149027647472,2159053624162876283,8911648038917827365,17849945344376717179,5466090110702411735,15268886500951674699,16933793723176466648,12249425831402621771,2377547362773721567,10784614327082268139,16071952143927410777,17604418477659739360,17536821295853920070,3110620688068988429,2749259823033230006,16097960599929878101,16095865822436220929,2159882700514701313,17415138412645703591,12292104271296790557,16071952186877083737,17757507467419890144,16203746889464487437,12805188543468364209,7093860875850855025,17295962946011624743,16073379989679446045,16073380017198297601,1161349269273899905,6220982592034698415,14965655856867814039,13672283423762133221,16080981344619708351,14821595691613075073,12292406362004128450,13672294809367197017,12838389247625772991,12823579783776112054,15673053953937342943,12644700063883483895,13671432496621525752,13669145991881235965,15851539467475990493,15818330456605896699,6421553467165368171,17776463553431515682,17897300501452385171,8727402947466189085,2160199362183467487,10662623939908571065,13804060099349483999,16099041524557676479,17777914112971108769,17858672202537200531,6916398205564960659,9653571337129949144,6164111450438966059,17359323922714207605,16092120031518908282,2158352180218557601,3410662254997507904,2427923579993918453,3326881895841723730,17654637334934321327,134995967261757469,16085726067228155382,6925960904754198017,11664140168790476205,2158819576226117469,10332787661098631146,1136026004654464497,6267165560211355071,989071174532301279,1034636042492165552,15842301184346275375,4587512106955266907,11794291630380364787,12916291790691841011,16088819087184978943,13668439934462524017,16130520005665077391,6493618606272524945,5425689059508728767,15623913945706459999,4601272389099191096,10366120632209761463,13263061165501271029,17753021635308335661,18117823099935252390,13081596989858607133,2690185361405715752,16639981771711826,5412751754955595253,17870810537734287839,8607137928916724509]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_1 : List (List Nat) := [[w106,w0,w2,w1,w4,w3,w5],[w45,w0,w2,w1,w4,w3,w5],[w107,w30,w0,w2,w1,w4,w3,w5],[w107,w0,w2,w1,w4,w3,w5],[w30,w0,w11,w2,w4,w3,w5],[w30,w0,w2,w1,w15,w4,w3,w5],[w9,w30,w0,w2,w1,w4,w3,w5],[w9,w30,w0,w2,w4,w3,w5],[w30,w0,w32,w2,w1,w4,w3,w5],[w46,w30,w0,w2,w1,w4,w3,w5],[w31,w30,w0,w2,w1,w4,w3,w5],[w30,w0,w2,w1,w12,w3,w5],[w14,w30,w0,w2,w1,w3,w5],[w30,w0,w2,w1,w4,w16,w3],[w29,w0,w2,w23,w1,w4,w3,w5],[w29,w0,w23,w1,w4,w3,w5],[w0,w2,w23,w1,w4,w3,w5],[w0,w23,w1,w4,w3,w5],[w29,w0,w50,w2,w1,w4,w3,w5],[w29,w0,w50,w1,w4,w3,w5],[w0,w50,w2,w1,w4,w3,w5],[w0,w50,w1,w4,w3,w5],[w42,w0,w2,w1,w4,w3,w5],[w29,w0,w2,w1,w93,w4,w3,w5],[w0,w2,w1,w93,w4,w3,w5],[w29,w0,w11,w2,w1,w4,w3,w5],[w29,w0,w11,w2,w4,w3,w5],[w29,w9,w0,w2,w4,w3,w5],[w29,w13,w0,w2,w1,w4,w3,w5],[w29,w0,w32,w2,w1,w4,w3,w5],[w29,w46,w0,w2,w1,w4,w3,w5],[w29,w0,w2,w26,w1,w4,w3,w5],[w29,w0,w2,w1,w12,w3,w5],[w14,w29,w0,w2,w1,w3,w5],[w29,w0,w2,w1,w4,w16,w3],[w52,w0,w11,w2,w1,w3,w5],[w52,w0,w2,w1,w15,w3,w5],[w9,w52,w0,w2,w1,w3,w5],[w13,w52,w0,w2,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_1 : LevelN true s25_T 7 s25_d_7_1 := levelStep_fast (nl := 955) (nx := s25_x_6) (decHints s25_P 1032 [17990352624636047910,10384729758620482333,17831407583871568651,16109408829667515165,4357516174886304001,14382994691935040855,7803628112638053236,5569910916811454316,16090236012953619533,12186743800507750321,1052801122727458714,873135042205621324,13208015702063860855,16102475836101568289,16263192187215249329,15050867165779405685,6272685213710355952,5484812009390943019,13599841007644910219,17424672201432216031,7790656431223151885,17852795713754353887,8871519022159961357,9185867555470581237,12817144458695274609,3428846500470277364,15601828930297393919,13096238311015822772,17924075956959818949,4200816450102116163,4899686888567488314,6565684478947782477,21527869312070767,13434091982981451084,13970003280809740215,2160407568440411334,15225346232289550187,5476461040768989400,8931979348147129163,16209797308476801503,14708177746775725644,16096909891932725686,15429885229113916353,13145680677578071919,13970004149056453475,2098097785621192190,13065996756605464045,2158725322162643891,15357826019873644349,17104343718842982237,11143499311791548245,17657219877913940447,2161409893999803677,4280173621881335197,7299523504072753662,16131149297749194043,6833646584704490449,7913351683103651309,15122843418162550525,2449907481730743774,11240666764257779181,7764732861708365309,13529340366362358299,17770469790793557603,16264217231031195307,16099644356477828964,7385370270476195041,2157238238583542311,16097584073233100142,17590990858352719841,16634575049207942685,17786645541513207281,18310341058219593245,18162808355110741506,16113208619112341440,17780482091950464737,2262731628215729693,18162808373048712692,17590990835885743901,15481637130340232640,16097514290135460310,14310937023070729457,11257889235120360291,14757236309100511132,8530006800607427644,16099361773138478016,17428751060756723697,14728629683715317849,4381101096614759179,13219878773326822204,15122908061484654067,9159757315522173780,6781051648861585631,17924572597589098342,7101066096792275981,16097761061505819218,1974303324251318513,16140652570335993387,1004305876322744768,17595312497642249116,2160812344611923617,6152483199233679197,16131082360420164063,6913859265952743393,17086085042075934202,1089302532921750895,17057959254776667,17358480861339110460,18428548647636130721,14756641501457936157,17595417796645462979,7490682066661814177,18433760546989920735,17428858118802104166,14451140533789636529,16103600390733014780,14659001544790113521,13807224961328199156,16126860253259056633,2072655891134722801,6794725620833307841,14757170276520288060,13659905663110691900,12833962596076088281,12848820262931471137,4594711548198843873,9236309232257925059,18433164897991328479,17981519812467511140,17514394441659513136,16077440726661499804,4303464938458707970,11597677304342559631,17987651856682748367,13578118827305340736,9750061416111122673,17496735306143790328,18054868190524559168,8427029699441442861,18221004301651859279,4261033729214771245,15867267921164680079,1066573959806880015,10312385406159539676,994676504946290171]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_2 : List (List Nat) := [[w0,w2,w1,w57,w3,w5],[w20,w0,w11,w2,w1,w3,w5],[w20,w0,w2,w1,w15,w3,w5],[w20,w9,w0,w2,w1,w3,w5],[w20,w13,w0,w2,w1,w3,w5],[w20,w0,w32,w2,w1,w3,w5],[w20,w46,w0,w2,w1,w3,w5],[w20,w0,w2,w26,w1,w3,w5],[w20,w31,w0,w2,w1,w3,w5],[w20,w0,w2,w1,w16,w3],[w36,w6,w0,w2,w1,w4,w3,w5],[w6,w0,w2,w27,w1,w4,w3,w5],[w0,w2,w27,w1,w4,w3,w5],[w60,w6,w0,w2,w1,w4,w3,w5],[w19,w6,w0,w2,w1,w4,w3,w5],[w19,w0,w2,w1,w4,w3,w5],[w45,w6,w0,w2,w1,w4,w3,w5],[w6,w0,w2,w1,w39,w4,w3,w5],[w0,w2,w1,w39,w4,w3,w5],[w42,w6,w0,w2,w1,w4,w3,w5],[w37,w6,w0,w2,w1,w4,w3,w5],[w37,w0,w2,w1,w4,w3,w5],[w17,w6,w0,w2,w1,w3,w5],[w10,w6,w0,w2,w1,w4,w3],[w10,w0,w2,w1,w4,w3],[w6,w0,w11,w2,w1,w4,w3,w5],[w6,w0,w2,w1,w15,w4,w3,w5],[w9,w6,w0,w2,w1,w4,w3,w5],[w13,w6,w0,w2,w1,w4,w3,w5],[w6,w0,w32,w2,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_2 : LevelN true s25_T 7 s25_d_7_2 := levelStep_fast (nl := 955) (nx := s25_x_6) (decHints s25_P 1023 [2176843053163306587,1237909436440135092,17587364897152439007,16388931053879775533,16109707885572726337,12258307681935030802,14590714720859405898,13029159445671572455,16081167852835576609,18379998440142912786,157050739968462093,15491559045582627551,17640845262449746655,18053577359279211053,2238621033483598465,10027460345878875640,2512747105607671582,5921655939151903989,9714509917829145311,7858210853004054008,16072991016167975882,3108094508944572946,3877470989263682703,1006703847893249523,16091974981308525437,7853753144880004130,17308142046136488159,3665669709822065933,17358513116699844002,12836306570176180525,3310635089851530483,9839536103351071539,14974800761504452831,5993725005324758515,16114003572550062303,3657534375211511920,6698597429873423404,3689723818164040415,6980490778051295183,16083299996916784703,11758323374498902834,14935558540365150159,2814180387821604407,5099038116839965747,3313579362203071183,3665705668230082355,3734379038580966461,4747663780976463354,18316948224889465284,4887300543387721548,14930046243302917256,4487248609092513270,5418362838649713635,3312717343191069155,2180273413773516547,3310219255342138083,8133489872907230228,18355199022793502196,16101545103463502893,16109933135422944160,8655341375831537730,18105279348221746946,2306629423142519853,373235006817845983,2314952254793274079,18216939512876824863,17695194144841880881,6004106948237022609,11143499311828098917,6137829183021449765,3598632422976042251,3311602492782016799,18123942815692979557,5971673247791636443,2306472686402539003,10332715494918139377,16091641100490845689,445292669585062017,17537825254006678239,13789741356893786229,10352267438029497982,5832771540428466585,17658427419257779471,16922699869845284397,10347293247423262195,18104354151285634041,1123924358049632080,7124584918834721781,7124613444048838522,18330459544338351324,8549571475598734893,15055941331500007071,14642173116272210559,17686443965556924418,7966747857323517741,2880386114430902304,8277483271614430863,7361123600682079833,154981277791317263,13117762155607712262,15059649197894492336,16120403920532533887,16721299661312674930,16085957331061207775,1005009561552023682,4048156759854724682,5201086377077714423,7506921683571540703,17979178438396183263,16092892134980429869,516110391522589570,16100921782520193648,18415086995044793474,15577378402837036962,8212058773272399351,9183394347567542655,5022581430311655409,3312471052351566644,8277534948770111349,16084523068372233712,12644751297805766274,3677521098791661109,10583233901301437151,1400887985220482099,10583275703247114417,4818645090418630422,14280349625352531449,5008811988310127327,5426699971611254558,16090004760172360881,1842780977822242706,4691504923658497521,16129974053812907505,3310324808959262354,11736163122969501466,7651036623359909444,1530964711192257713,11736251083983609630,1289188455534439929,16103925449355032446,8988599879373550162,2006967102979154655,16139262723696549803,3310905347374182578,15577378115003014971,17514335321000882911,17350028512469376897,11181866896960027437,7787251225723581151,12889070904833520351,2157438484560424446,17355081720868697819,16081278885813009290,17074767826556679106,17567271308321631733,7124511829023296557,12262727689257299448,13559769767956200253,13991558288865280735,3311652344258976802,3177169548762543093,17018537580312666818,16068864098172596930,3314564525846298274,82108867341]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_3 : List (List Nat) := [[w46,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w26,w1,w4,w5],[w31,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w1,w12,w5],[w14,w6,w0,w2,w1,w5],[w6,w0,w2,w1,w4,w16],[w36,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w27,w1,w4,w5],[w60,w6,w0,w2,w1,w4,w5],[w19,w6,w0,w2,w1,w4,w5],[w45,w6,w0,w2,w1,w4,w5],[w6,w0,w2,w1,w39,w4,w5],[w42,w6,w0,w2,w1,w4,w5],[w37,w6,w0,w2,w1,w4,w5],[w35,w6,w0,w2,w1,w5],[w17,w6,w0,w2,w1,w5],[w10,w6,w0,w2,w1,w4],[w6,w0,w11,w2,w1,w4,w5],[w6,w0,w2,w1,w15,w4,w5],[w9,w6,w0,w2,w1,w4,w5],[w13,w6,w0,w2,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_3 : LevelN true s25_T 7 s25_d_7_3 := levelStep_fast (nl := 955) (nx := s25_x_6) (decHints s25_P 961 [6655243152827505756,12716907494039330,17920631321117901535,17739397586384801069,17552267108197315629,14081449920517052717,11251894488145270213,17539319285031296806,14605010973679888685,7867214410126486566,15195121150816185394,805573424227102199,13921155442949604063,17449700086805309897,18099398261073550637,924046662429299423,17542329170722364976,12190667578497529901,16076102184384461249,3310145808462901682,7124577160312053588,589396999985835505,17382429162617733855,6568766025354033453,12771595974413050670,16112522612254383637,16365537765454902210,10608577137061600785,16068845545428601651,3313051593702504002,9430369591976189734,12817747213637135857,1707196840255812071,14042130377014959902,4818570151571762676,3904052785348685303,17474775207116759775,4545056910627547181,14623720914094721813,16236586290225819211,6642241771110346228,16221457750779806431,15194965841519128113,18073194756005819087,16086345440225599021,3312084024963232994,1005371215526944638,3314296054498660666,16348045954116673438,16009730301718572528,2174210705274937567,10518472738903138527,18366488169558958815,1093811634401312301,14769606857642341087,174269135398424427,16094883139592069227,1005695657462071010,3312449765577383897,17500846512378404703,13775942756236996088,16126039924372468447,9439530384602480370,1045663149674464223,16094757026568000223,2323285867536184018,3820142375950549983,11592002838195325899,18366488440142151090,16104940398608080957,13097207548673390851,17483219125167842758,4463668307239632429,16108516877451329712,16086580654065450243,6859845615148118035,17825002400076887543,16072834675575304509,4465041813488402402,15519229759674638145,16922435988840378602,16288948191505759729,14489169748102619359,3312066433019624953,1431898657104584478,17567358222259535356,17637439335417600525,16109725507840368957,4463388146423168275,2192385464221097762,17699392011166229471,18308222272856349197,3414359590578417981,9384928931953655290,12186176059334009823,17360970981713706639,2584980690393358226,15149544014133276156,2368842886409346972,14642295569313141501,17308423244872623071,10588271888867516306,11250904424246402830,17524596170620064479,16086925992313963325,4465376065342010931,5336189190117338962,10465789131221950225,18028999556786889695,16128302843955229501,16077460038645040288,1005605500529540659,14916520731371364170,1458599974391791096,17055769364781667295,1270853125501369840,9175026485604662769,16096496175344982001,4464830708379941171,4107159315297853300,4465675133305155471,16874717383768465316,16419330349760033585,17362185521374376782,16069474538926080061,16088621346891626275,16555143300149824323,4890843490677971778,16383619647358123517,17524474805687413940,16109443976475430445,4465358471528576275,4635294117772124099,16797848162672799988,17389488307649662587,1100353799255434557,16244752441964295239,8448179316106542580,18038006764631774175,15948336224366736701,16347803953821250001,7007031489794616829,18245172334605509599,16077038904753292349,16483053548671287379,7196740375998778178,2097905998136491504,2174659979277835588,3312625426525021151,3737761457460469567,17671545855410454014,6214388808102821327,16263781445089518559,14642240873748119028,10826088145068291019,1004442862726308831,10019417205280661267,18114567954002224095,16124643634092937005,2157334031564143939,2932302813340797889,7196635922357072523,4464120991820692986,17567358236017765350,3310405287618396445,8349638791050551134,17487886230243947184,15437760867652806461,17073461537764324235,16137310008581761979,17073537472660373059,16086342318017154603,4464039060863580003,17208124493816454983,14928858217816538609,16590684548731663327,17057229516137594763,17370983955247349232,4464460171214332445,4890808306461040513,2458387482375699967,4463207067266256443,2440747854461132774,2235890]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_4 : List (List Nat) := [[w48,w0,w11,w2,w1,w4,w5],[w48,w0,w2,w1,w15,w4,w5],[w48,w9,w0,w2,w1,w4,w5],[w48,w13,w0,w2,w1,w4,w5],[w79,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w44,w1,w4,w3],[w76,w7,w0,w2,w1,w4,w3],[w72,w7,w0,w2,w1,w4,w3],[w61,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w78,w4,w3],[w74,w7,w0,w2,w1,w4,w3],[w73,w7,w0,w2,w1,w4,w3],[w22,w7,w0,w2,w1,w3],[w41,w7,w0,w2,w1,w3],[w10,w7,w0,w2,w1,w4,w3],[w24,w7,w0,w2,w1,w4,w3],[w24,w0,w2,w1,w4,w3],[w7,w0,w11,w2,w1,w4,w3],[w7,w0,w2,w1,w15,w4,w3],[w9,w7,w0,w2,w1,w4,w3],[w13,w7,w0,w2,w1,w4,w3],[w7,w0,w32,w2,w1,w4,w3],[w46,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w26,w1,w4,w3],[w31,w7,w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_4 : LevelN true s25_T 7 s25_d_7_4 := levelStep_fast (nl := 955) (nx := s25_x_6) (decHints s25_P 979 [12833973244020136875,12462227026207447841,16108269261261095739,12464120848682187635,10019538287310208252,2932422298307395776,14972003636406591115,17491545405373496827,17370681979789439932,13527418756564389648,8349439659922602795,17019897747810873785,13617042351526243345,17018308080326112223,4259310141442895340,13723557934598405660,16130794619685022968,1085650029886948129,4467135284914676656,9502314828631629815,17874647229434659058,16093681387158063165,11207352668529751683,18051516998092716187,18195632901913186080,16129710185821186109,2157386811662270083,2245393996998188626,16125206616258589171,4464230373521224595,17767790227429252937,10655386142514313533,18226642877206756601,18056020768004247326,16129991695426107709,4463247413078785683,11808220785726971674,17914082754685417604,9961390234007595581,4463646846190461919,18227074703438253994,18276697772515894239,2279911618999020093,9502455541667675633,3115912272056761842,4464390903992398815,17848855399893774171,11186370500884328989,16071977130085618655,13492215709121442947,16950978193013912543,882134398116236955,4464491445935660817,12961108205505863496,5493815143050264050,14114068485771740127,11258428163647880694,12753002135344038879,4466660294470269711,2440929274052730810,16073905888156162953,16077074406179926227,4467223245832975059,17713747282223705917,2440807228145655746,4465833462615372266,4466743795673980845,15267146927759941405,17095098846999092733,17430020235116663775,17441069970021659165,17959777949538234909,4466180215470339039,6790858384043401165,16419861931599895451,12411350905206488567,16132173208542379535,4466695480553633667,16420104716431908830,12834692499986398719,4463368444825942456,4466097346005634863,17572851398527410125,10321678547800767989,17572939359423570399,15942176380322528762,12339283201909006815,18371272746215535583,16843449272875609149,17370670595850653168,18357762186662584397,16091148111595953469,5786549398001611524,2159199903787381295,9840450913433501394,9560720479509577887,10655333366163038088,3187973164629704182,18362265628564509663,16447231545311190845,5616521959620671219,351210737114603424,17993085480340053581,10655490596242251853,6718794241698119159,17655482108073726943,1246921227916800077,18243875926996817119,1503992603611553746,5617192790210465269,16258361841377664897,18031844550130548210,18236447065594664159,5617264504176844605,16073646295617221873,4464953853246046083,17572779930319839052,17649692640978947575,16073387610568130893,2453105090824455842,11808176873949880075,3624818278328847863,5930669247976432607,17370667771649870260,16103533034730359101,4463599254719296963,4689618433133043599,11736116904501318879,801101007981646102,17808604439837192465,16114528149145879117,17603767061917334308,2240156943664865869,16236023410824463845,1391031969813515761,16221475342966207711,3696880815873679607,18056021257630266591,16113666130670742589,5618138139656583684,17668992545703730162,969204063263679309,5618411627378914527,16119313228313334163,1006612651034147892,3809996141625401235,10016551224854400510,18276697974378677471,16087225084457985101,2932422297590298786,16123816832235675275,15295595688689005380,4962836745137966576,5618034786419208469,12961241315181584260,3809811235539799548,9924166161905086903,940623736226923743,18159885541216736223,3103910302763143501,4962742823850139486,4471498152203275773,17389769275060733151,16083847387405034829,16085488132045009827,5618270785907504196,5618388234222345045,4464144581744595317,1504149833852903353,17574086111090322934,16128601877043446605,17373291831794466372,16124379782725998653,3180316591755575491,16110305989804960834,4939979161051462996,1294026169212292600,17844351366743434207,2760128376040330829,16101861740540911452,4937463477104931940,1735257227011640824,17645654530124962881,16102143238359481405,7793128518679740676,14134939816672753346,16115654049321129670,5619706044378643300,2169720031645536756,7268562674497905887,13990940650044800509,7227713785714462201,14289350165823255775,11284966346558750993,14289341440040586737,737]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_5 : List (List Nat) := [[w7,w0,w2,w1,w12,w3],[w14,w7,w0,w2,w1,w3],[w25,w0,w11,w2,w1,w4,w3,w5],[w25,w0,w2,w1,w4,w3,w5],[w9,w0,w11,w2,w1,w4,w3,w5],[w9,w0,w11,w1,w4,w3,w5],[w13,w0,w11,w2,w4,w3,w5],[w0,w122,w2,w1,w4,w3,w5],[w75,w0,w11,w2,w1,w4,w3,w5],[w75,w0,w2,w1,w4,w3,w5],[w0,w11,w2,w1,w15,w4,w3,w5],[w0,w11,w2,w15,w4,w3,w5],[w0,w11,w1,w15,w4,w3,w5],[w0,w11,w32,w2,w1,w4,w3,w5],[w46,w0,w11,w2,w1,w4,w3,w5],[w0,w11,w2,w26,w4,w3,w5],[w31,w0,w11,w2,w1,w4,w3,w5],[w31,w0,w11,w2,w4,w3,w5],[w0,w11,w2,w1,w12,w3,w5],[w14,w0,w11,w2,w1,w3,w5],[w0,w11,w2,w1,w4,w16,w3],[w86,w0,w2,w1,w15,w4,w3,w5],[w86,w0,w2,w1,w4,w3,w5],[w9,w0,w2,w15,w4,w3,w5],[w13,w0,w1,w15,w4,w3,w5],[w0,w32,w2,w1,w15,w4,w3,w5],[w0,w2,w26,w1,w15,w4,w3,w5],[w0,w2,w1,w101,w15,w4,w3,w5],[w0,w2,w1,w101,w4,w3,w5],[w149,w0,w2,w1,w4,w3,w5],[w0,w2,w1,w15,w12,w3,w5],[w14,w0,w2,w1,w15,w3,w5],[w0,w2,w1,w15,w4,w16,w3],[w9,w58,w0,w2,w1,w4,w3,w5],[w58,w0,w2,w1,w4,w3,w5],[w123,w0,w2,w1,w4,w3,w5],[w9,w0,w2,w1,w94,w4,w3,w5],[w0,w2,w1,w94,w4,w3,w5],[w9,w13,w0,w2,w1,w4,w3,w5],[w9,w13,w0,w2,w4,w3,w5],[w9,w13,w0,w1,w4,w3,w5],[w9,w0,w32,w2,w1,w4,w3,w5],[w9,w46,w0,w2,w1,w4,w3,w5],[w9,w0,w2,w26,w1,w4,w3,w5],[w9,w0,w2,w26,w4,w3,w5],[w9,w31,w0,w2,w4,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_5 : LevelN true s25_T 7 s25_d_7_5 := levelStep_fast (nl := 955) (nx := s25_x_6) (decHints s25_P 1126 [4465499209134373000,16420033248094314379,16077437274274348536,6565832528364667252,4962952830481685272,16221553905448078839,3335395016395792001,4463792767713797275,15267093051805523866,10398245239027285499,5616518129072452577,6115647835800395524,1979080598940179994,6002723687650831863,1016443641997194463,17297379350079435301,1004497036807976781,9867869953997029306,16130255527982990047,3809968378817394275,17470834351820353974,16121213168300021581,7303608102351141792,2832191827056419255,4465147368361979751,8536557829219475351,16111431921449264999,2160167476466155297,14219283998706628082,3593692684697819079,575637076846165840,17685690572734331599,16069720874107787085,17469517792566702129,13736787197795895373,12292429736198753786,14608191479067683705,16102473910674176207,17450501735491432836,12292294097431312461,3314588580692150137,10134029325866033137,5619014348576163039,16108438589220301656,16093182594769401476,16069456963634681988,1872148205559216483,6150374335942287190,9574461077690048380,9574399858372529660,3310627618460998142,8349575019136999312,5617806578624450044,11464280022133467128,6919527882148485617,6177658397107178992,5282149586300895455,3809951874283302908,6269139324289906893,12370135260195177847,18356520471696739580,14395006981357984077,62804164187047799,18064416252049096642,18206833936784221005,6290954435055823756,18154504738659913563,16117023167902703549,16087131049815244596,773134510628593012,5717405466062282496,670469567161890950,12375256083507737823,5745885852479147947,14394528809372793526,16103733172487576535,16099235413162964596,13854444280223759601,13105040469985283576,15586387425571287050,13723839805445477599,5455260728523541178,8934367415349245151,11736171919283450335,15741452524360431815,10104064165795024368,2904241220394650641,10727548258965839787,14974415386905628146,18066956057749141704,9893833702453783392,16112376599191835221,13668670718600021426,4506808371047690416,18056302586846807263,16130501873602902349,8001584093996121236,5921664578635489105,2158144374179718111,2158870525353743651,2161610035573945635,3593602357557059363,6147612877997268818,4467117690850086715,16093387997176979431,2158123481266254500,13482707588191936307,2716479081650905019,16100982169822143711,5616287065067014066,433846419302178744,795748405118408294,13889399909695668495,12292106063575982672,18018639260075494489,1109097104794640204,13889399909695669585,6604896041598699504,3312297329460360559,9574543918639287451,3048372438150237692,4680101140671815629,56630290816079071,2247570883803410624,1117438893374779640,1117441429135926186,8915242654734735354,4962699243735725679,16075966096126972152,14097638325079637908,9299664949900561915,16093888829417328888,3312977291855051924,14678039399537762194,742516234811624944,16072584343818904799,1085667623410938020,13889399909695619265,17666261750741991920,12837341512852727325,61693570231457314,16071952657647445215,16072831837940284576,11880247512717459122,14559570938236128761,5616594334544274655,13167234116936709834,13813348597403402416,17018464982707490299,15793550342020447163,16118996537255284210,13477000737795584194,12206532216434085360,13527665437926254234,18142615720347561005,8828426771434002240,6178019863457750869,16092292935149374965,4464039060526988290,13694871602595160055,3022653376978662623,13800400856773080287,16096682397511669091,4464320535772134658,13033265769365167880,13033181968667987446,17792118972947507704,16102452295361076045,2157998045499804340,16132507336285937627,13571013586175373762,17018464982711166652,6919406327781833659,14293779663670693366,11105312974899492459,6115812617416527661,845479099181547200]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_6 : List (List Nat) := [[w9,w0,w2,w1,w12,w3,w5],[w14,w9,w0,w2,w1,w3,w5],[w9,w0,w2,w1,w4,w16,w3],[w13,w62,w0,w2,w1,w4,w3,w5],[w62,w0,w2,w1,w4,w3,w5],[w13,w0,w2,w1,w90,w3,w5],[w13,w0,w2,w151,w1,w3,w5],[w150,w0,w2,w1,w4,w3,w5],[w13,w0,w2,w56,w1,w4,w3,w5],[w0,w2,w56,w1,w4,w3,w5],[w13,w0,w32,w2,w1,w4,w3,w5],[w31,w13,w0,w2,w1,w4,w3,w5],[w13,w0,w2,w1,w12,w3,w5],[w14,w13,w0,w2,w1,w3,w5],[w13,w0,w2,w1,w4,w16,w3],[w36,w0,w32,w2,w1,w4,w3,w5],[w71,w0,w32,w2,w1,w4,w3,w5],[w71,w0,w2,w1,w4,w3,w5],[w0,w122,w32,w2,w1,w4,w3,w5],[w0,w32,w2,w1,w102,w4,w3,w5],[w0,w2,w1,w102,w4,w3,w5],[w123,w0,w32,w2,w1,w4,w3,w5],[w103,w0,w32,w2,w1,w4,w3,w5],[w103,w0,w2,w1,w4,w3,w5],[w46,w0,w32,w2,w1,w4,w5],[w46,w67,w0,w2,w1,w4,w3,w5],[w67,w0,w2,w1,w4,w3,w5],[w46,w0,w2,w1,w120,w4,w3,w5],[w0,w2,w1,w120,w4,w3,w5],[w46,w0,w121,w2,w1,w4,w3,w5],[w0,w121,w2,w1,w4,w3,w5],[w51,w0,w2,w26,w1,w4,w3,w5],[w51,w0,w2,w1,w4,w3,w5],[w0,w2,w26,w1,w119,w4,w3,w5],[w0,w2,w1,w119,w4,w3,w5],[w89,w0,w2,w26,w1,w4,w3,w5],[w89,w0,w2,w1,w4,w3,w5],[w31,w0,w2,w26,w1,w4,w5],[w31,w64,w0,w2,w1,w4,w3,w5],[w64,w0,w2,w1,w4,w3,w5],[w31,w0,w2,w84,w1,w4,w3,w5],[w0,w2,w84,w1,w4,w3,w5],[w31,w0,w134,w2,w1,w4,w3,w5],[w0,w134,w2,w1,w4,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_6 : LevelN true s25_T 7 s25_d_7_6 := levelStep_fast (nl := 955) (nx := s25_x_6) (decHints s25_P 1146 [8421619487831603807,17586436766453070808,5730959150168127808,16108244065368546807,4336402069020802801,17903180112062635963,1111067437888956749,14683792473922974180,14097300081322443003,9164187803874738907,14516473421467465654,14677244071038766583,7790650932454148238,6115812754856079839,5620374548018757314,13749150719510110011,18132863514186218427,10173843372589688653,18136008613332697997,207020575984432669,18359384434667287248,742524893462748205,17018308643234559199,989591166191909868,18119352504888414733,6759123833839418189,2482111575343441237,12262261624128949751,1005363603898641913,13065994411774249931,11880415887458809715,5498320877274222065,18208299356664480991,16094017187280284749,15877824592859193268,18306558063273594357,8592293975457502965,6908767385859228639,16203772640938030933,18141870791051726335,6128358909032136205,1119247600398476757,8349616869494574937,15516406013833903560,17448595171200261580,11050331936904305741,3314016071656886725,1113882183694737203,2025495022287308112,15374664351294639600,16080035258977613276,11253919543210028740,16091449433691315996,15884203947847449716,69059960206391961,18285109024423611147,888086468404059136,3562593233654542559,11880298239745176655,15339150231298060530,2060904585342352592,17829628846908840960,2066076850032987510,5619776413587035359,6727651400889982762,15725940573355970509,18286264673114641317,4201284253318347590,2017643955844151327,16106834272978501647,5616005937982720962,13033201052619694055,14186140137640018375,4233230676084280822,68466318090421471,6869662613588938513,70547824234593733,11880486256167928543,71433848273718772,15339176708838071324,3421032300279582195,16130818486088697126,8531790359489541588,12685989612357655209,2174244660177846205,12881084099065995227,15851540235157327357,8634771887215064795,10182073743386858719,18171450769870484066,7175605370370711308,56764031748690000,1084255219710234448,16883426242169934074,16101220849333128694,8094387814661257684,13194421393085343639,3665891060241985712,71587961309572599,71425245056814583,3097037800545308,6115744203676710447,3439991406420230175,168082677307727622,13606746229554177824,12397015236572408590,13741277272223931477,16094840556621579726,6827099465123281876,2751089003427127157,16121546558766505773,3271109079570760804,14267609892451698363,13541248463922049214,14948271032232138427,18065295863247142848,11144532623836862029,18182593049643364359,13317085526470667127,5617627967430994618,16092811687921770374,2183675905302462692,14702858380288998406,14107194739011775607,16099362160751986371,14975840112847221908,13507829942159459267,17461069617630215088,16072358806619873184,909994192054319716,11144533332464046325,13890520767851200524,8912712451369181424,5798171549758549879,12735840753135823110,3310953462899408576,17056906382245289923,13541458470639578487,5642437194337234363,3311268662345730816,7066992683132444627,17755954861227003382,12290886495801136633,5569827165692644857,16090251633581951755,6435074087567280850,5552459289793967327,17513010947987098701,2677360151852553997,16076932775041753052,14822717889424981860,12275292324708250961,2040324901416468937,12350648920702966812,17734938821070397280,12379601524804811873,12291731266541221087,7389293232840704121,188753293090475]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_7 : List (List Nat) := [[w18,w0,w2,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_7 : LevelN true s25_T 7 s25_d_7_7 := levelStep_fast (nl := 955) (nx := s25_x_6) (decHints s25_P 45 [5619055134182865305,16492144786990751678,2440723351346236926,6572411792081937315,17431282975464304115,16135075816003303757,3596157502151865044,62]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7 : List (List Nat) := (((s25_d_7_0 ++ s25_d_7_1) ++ (s25_d_7_2 ++ s25_d_7_3)) ++ ((s25_d_7_4 ++ s25_d_7_5) ++ (s25_d_7_6 ++ s25_d_7_7)))
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := (LevelN_append (LevelN_append (LevelN_append s25_l_7_0 s25_l_7_1) (LevelN_append s25_l_7_2 s25_l_7_3)) (LevelN_append (LevelN_append s25_l_7_4 s25_l_7_5) (LevelN_append s25_l_7_6 s25_l_7_7)))
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_7 : 257 = s25_d_7.length := by decide +kernel
def s25_d_8_0 : List (List Nat) := [[w21,w0,w2,w1,w4,w3,w5],[w8,w0,w2,w1,w4,w3,w5],[w30,w0,w2,w1,w4,w3,w5],[w29,w0,w2,w1,w4,w3,w5],[w52,w0,w2,w1,w3,w5],[w20,w0,w2,w1,w3,w5],[w6,w0,w2,w1,w4,w3,w5],[w6,w0,w2,w1,w4,w5],[w48,w0,w2,w1,w4,w5],[w7,w0,w2,w1,w4,w3],[w0,w11,w2,w1,w4,w3,w5],[w0,w2,w1,w15,w4,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_0 : LevelN true s25_T 8 s25_d_8_0 := levelStep_fast (nl := 257) (nx := s25_x_7) (decHints s25_P 876 [14120244124017930738,3593654791813985855,17364247363458822398,13038179369808274681,17343941655113299071,503887620961603360,18325099559661468751,6913292812058300164,17429510705429528249,16980258410814713840,13114217262002634731,18379126252594328367,1090138497055141664,17504120600726821362,5899550573825483441,17966356308697177938,988680142244698675,13262961219430665989,16335103959180970832,6385979109048055294,6786737926152409567,17690409658607424319,18315915329381004672,3395292978701130518,15560851381471397886,17527977809119608367,9293195267202879360,7358306950321599195,2981910671611886751,17843032645726869282,7052555781189684245,16208656320553684860,17799068104930504207,3418357323925778214,14181729617441670143,8376539099202788852,17861547997730209583,4608013921364684768,17506687887082468852,1102265896080045119,18320469788709413118,8205443200940209949,6268009984437411690,2280690785598973551,16080929715598522010,17345063869618282881,431821437258108848,5400853231710368143,9358376620836190751,17432043791240643526,7189583517410588321,10961192080936758031,18023224238577677359,1130671991887769520,11041894978744511227,12610921355124387474,2198288416606489335,18080432514481947107,17307300425366112541,17623112879623495464,11495449034033944861,718484528392904176,218979005016088456,18127516214116867840,2161325260429831992,860646983322603513,6493615213810938303,2347407129811589427,1228095935333130000,640344516268722955,18059961833752945246,16202295526554910523,2157257421102915058,7999239430729818362,1153253812383985162,17501080447017529823,16098994234054363933,2159953069970683825,13599940547089391531,2211794443682127356,3049463743273456625,13969897892110000110,17371860667748019185,6048639135881409363,18303192196166276083,17636623339163214338,2175767614880604043,8943569282863608289,18068969041597874655,16130800936755903517,2159961729543409345,2157526308523735053,15122809364279320365,9015633410321620468,2157532986164754872,17373429270553671837,2158492839388429597,16135585965616068573,13303381630358028241,9358225977059013041,1957086449474977139,13811163447615398367,6985563310517186999,13794766175125747215,16103110470412104667,14696619832028869601,17730402836699635959,16275866245501411168,14396842249264536568,16275916331920784343,13653919870203355386,16126860265235815927,1108157504150273505,16103954711838587862,1115975149581754337,1108161146212278518,14203778547352992438,16077602148785024907,17514262273975276273,16108013700914318218,13969898360469846689,142063301256411316,17861803261170331679,15370536995033353757,16093647710008057331,7278367861562430961,17002920337567760141,10596794136098988230,2159460488938266533,142410804661847439,17302637010746036255,9363845101168746288,17514360344182587327,17351509404464193409,12590849]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_1 : List (List Nat) := [[w9,w0,w2,w1,w4,w3,w5],[w13,w0,w2,w1,w4,w3,w5],[w0,w32,w2,w1,w4,w3,w5],[w46,w0,w2,w1,w4,w3,w5],[w0,w2,w26,w1,w4,w3,w5],[w31,w0,w2,w1,w4,w3,w5],[w0,w2,w1,w12,w3,w5],[w14,w0,w2,w1,w3,w5],[w0,w2,w1,w4,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_1 : LevelN true s25_T 8 s25_d_8_1 := levelStep_fast (nl := 257) (nx := s25_x_7) (decHints s25_P 689 [16131645317130740726,15849962568649801457,17767843638404538399,16068893980896263965,15046726513624703234,13127896099825112304,3115072986367916018,17491048275520451599,3137878310298705723,13806895030613434125,3310373463234821994,206955558081924928,7210014572965247925,13504046639957282492,964005671807757814,13329463094001857551,6868518142262332941,16153845627223352253,6988389735077977589,18219974950194732437,5772507711473778989,4412774550410964464,6031732721209881867,12320959397495257915,13784379041364532539,16086078779582170038,17428749960754747345,14789871688575102452,6040765622606845397,3312147373469037885,15425637746289661777,16090866074953047253,14933814515901650962,17450517467181014818,16081503190439111829,17308901130338748033,2168713976586754589,15072971679326597120,3314633794894295759,664907912302485250,16073640711380077935,3311556259397630433,16365550459529847617,16146217469535657473,17519810851065331539,3310447951423226413,8227506911505010514,968002590597526735,6503724601192788241,14376017072429594053,16206799126710394421,6548760653548609297,16225921277886684271,3329250969310469681,17828650274065956353,8247726519341968405,8727397612195536748,12474391654299721475,16118996541802246625,16104347662222752802,17424404950378574098,8463903578619949,1226895587043588400,14933375489162285233,17743620879836782102,3665652117577833541,3665687302177415009,3665722486448840547,7849936481540046853,11270241646510018832,17429946945911769503,2157538709199882525,7917855696252690877,16149403668973628918,16225913993622134289,6608456171951177217,13367210752137870463,16187890438519070357,18366206077698170753,137748113716653853,11033398936689829918,10802502637846015632,8923873575081011865,16192393922855023455,18311056747719155473,9303881657838272447,13087247218460712984,5434424939531446772,17302287430286242275,17428665704233581341,16221464561549585916,3328688019357244929,235617793]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8 : List (List Nat) := (s25_d_8_0 ++ s25_d_8_1)
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := (LevelN_append s25_l_8_0 s25_l_8_1)
def s25_x_8 := toC16 s25_d_8
theorem s25_n_8 : 21 = s25_d_8.length := rfl
def s25_d_9 : List (List Nat) := [[w0,w2,w1,w4,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_9 : LevelN true s25_T 9 s25_d_9 := levelStep_fast (nl := 21) (nx := s25_x_8) (decHints s25_P 59 [3188307945590827807,4178847423086617593,16193342319602294528,12293788253392204785,12290851928195222009,5733610908593214713,11825877442564696320,7691]) s25_cfg s25_l_8 s25_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 10 := lowSearch s25_B s25_l_9 (by decide +kernel)

def T_raw : Nat := 12548205236931800622
def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s25_T) (V := 12) (p0 := 1) (p1 := 17) (p2 := 53) (p3 := 55) (by decide +kernel) (by decide +kernel) s25_B (by change LowN true s25_R s25_T 10; exact s25_L) h hlt

end PEqualNP.Outside.V_meta_130224__k12

theorem PEqualNP.Outside.V_meta_130224__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12548205236931800622 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12548205236931800622 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130224__k12.upper, PEqualNP.Outside.V_meta_130224__k12.lower⟩
