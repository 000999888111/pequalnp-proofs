import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128292__k12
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
def w2 : Nat := 12297829382473034410
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18446744069414584320
def w6 : Nat := 3689348813882916864
def w7 : Nat := 18085043209519168250
def w8 : Nat := 18432388630850633676
def w9 : Nat := 3689292520605548544
def w10 : Nat := 12297641735351828480
def w11 : Nat := 14757170082422194176
def w12 : Nat := 18446687779573189836
def w13 : Nat := 14355442855575552
def w14 : Nat := 3689573990428311552
def w15 : Nat := 6144129543616877892
def w16 : Nat := 47851476196393130
def w17 : Nat := 3674993371882992384
def w18 : Nat := 12288259087233755784
def w19 : Nat := 71776119077928960
def w20 : Nat := 3689292519746568192
def w21 : Nat := 4919281870686178508
def w22 : Nat := 225176545447116
def w23 : Nat := 3674993371027341312
def w24 : Nat := 9838263505978427528
def w25 : Nat := 18446742978492890880
def w26 : Nat := 18446518892869189632
def w27 : Nat := 6144317044709195724
def w28 : Nat := 5787213827046133840
def w29 : Nat := 18446744072850558156
def w30 : Nat := 1084258154755919628
def w31 : Nat := 18432387754677305088
def w32 : Nat := 3617008641903833650
def w33 : Nat := 14468034567615334600
def w34 : Nat := 2459565876494606882
def w35 : Nat := 14757170083281174528
def w36 : Nat := 187647121205930
def w37 : Nat := 57421771435671756
def w38 : Nat := 12302426809957023744
def w39 : Nat := 18070969245931993800
def w40 : Nat := 281251638476748
def w41 : Nat := 13527405908887011328
def w42 : Nat := 18446742974197923840
def w43 : Nat := 8608480565726806016
def w44 : Nat := 17216961135462248174
def w45 : Nat := 18442521884633399280
def w46 : Nat := 18432388629994982604
def w47 : Nat := 6148820867675914240
def w48 : Nat := 4919131752989213764
def w49 : Nat := 8608349214746279936
def w50 : Nat := 9838263506551089834
def w51 : Nat := 17216923606038006988
def w52 : Nat := 17506321826814554866
def w53 : Nat := 280375465148160
def w54 : Nat := 13527405908600684544
def w55 : Nat := 18389322297992282112
def w56 : Nat := 3689348594839584768
def w57 : Nat := 361419384918639876
def w58 : Nat := 18446743853807226060
def w59 : Nat := 12302614530091559594
def w60 : Nat := 56294136348672
def w61 : Nat := 18432107379212156928
def w62 : Nat := 14771750482783227084
def w63 : Nat := 18374967735588290508
def w64 : Nat := 15986934255957377024
def w65 : Nat := 18446518897164091392
def w66 : Nat := 18374966855136706560
def w67 : Nat := 18446462598732840960
def w68 : Nat := 3689348595698578176
def w69 : Nat := 18085032171453214960
def w70 : Nat := 18084480250975681272
def w71 : Nat := 67555025218437360
def w72 : Nat := 18374686483949813760
def w73 : Nat := 13522676909374845696
def w74 : Nat := 18084767257870336000
def w75 : Nat := 3978709505167851520
def w76 : Nat := 3675218548428439500
def w77 : Nat := 18432163454305186560
def w78 : Nat := 13527612320434006698
def w79 : Nat := 12288259087235984042
def w80 : Nat := 17364456273855836410
def w81 : Nat := 18422818335611355050
def w82 : Nat := 2814792717434890
def w83 : Nat := 18389041707765399552
def w84 : Nat := 3675217672255110912
def w85 : Nat := 2459715994191571626
def w86 : Nat := 2459565875921944576
def w87 : Nat := 18446727516610621680
def w88 : Nat := 1085086035472220160
def w89 : Nat := 71777214277877760
def w90 : Nat := 18432388626559008768
def w91 : Nat := 17940362863843014904
def w92 : Nat := 275951648832250
def w93 : Nat := 17348130476094714048
def w94 : Nat := 18431262713763659720
def w95 : Nat := 3689517697150995660
def w96 : Nat := 18446556353573901636
def w97 : Nat := 17216698429492559872
def w98 : Nat := 18446650250148948650
def w99 : Nat := 17577817561837401072
def w100 : Nat := 13902824189954408688
def w101 : Nat := 14699973487531969536
def w102 : Nat := 57646071807790284
def w103 : Nat := 14754017507706719424
def w104 : Nat := 17361376567555522560
def w105 : Nat := 12302426809955909632
def w106 : Nat := 13513256877861419912
def w107 : Nat := 281470681743360
def w108 : Nat := 18446537661876225092
def w109 : Nat := 13527612317570695168
def w110 : Nat := 3675217671399407616
def w111 : Nat := 14356319028903936
def w112 : Nat := 3684563521093382912
def w113 : Nat := 18422817605466914560
def w114 : Nat := 14757432788391882478
def w115 : Nat := 17361652519204354810
def w116 : Nat := 17216886076613765802
def w117 : Nat := 1229782937960972288
def w118 : Nat := 15987159432502824140
def w119 : Nat := 12297818344407081120
def w120 : Nat := 14757394382794312704
def w121 : Nat := 14699974363705298124
def w122 : Nat := 1081144286285725440
def w123 : Nat := 8594275241713519820
def w124 : Nat := 6144317044423969996
def w125 : Nat := 14757451553103989964
def w126 : Nat := 18070969245935270650
def w127 : Nat := 3617008641061683200
def w128 : Nat := 14468034568457485050
def w129 : Nat := 3689498931579846656
def w130 : Nat := 18445335603609009920
def w131 : Nat := 9838338564826909900
def w132 : Nat := 6158391016886304768
def w133 : Nat := 71776338104549376
def w134 : Nat := 18432387754680647424
def w135 : Nat := 14757394383653306112
def w136 : Nat := 18413248040372076424
def w137 : Nat := 18394107449893519172
def w138 : Nat := 13527593556008217258
def w139 : Nat := 18422537230001766400
def w140 : Nat := 17294086455919964160
def w141 : Nat := 45036683478958240
def w142 : Nat := 18229710309516177648
def w143 : Nat := 3688504376926679856
def w144 : Nat := 48038393173158570
def w145 : Nat := 18442240478376099840
def w146 : Nat := 281406257299440
def w147 : Nat := 18084988019189401800
def w148 : Nat := 8608630684569095372
def w149 : Nat := 8608349212741992448
def w150 : Nat := 9838113390285750272
def w151 : Nat := 5787401474167339770
def w152 : Nat := 12302427028999241728
def w153 : Nat := 18446687778714209484
def w154 : Nat := 3689498931579890346
def w155 : Nat := 3689311284458684416
def w156 : Nat := 18085324688790846202
def w157 : Nat := 8574984532397129728
def w158 : Nat := 18374742554764640256
def w159 : Nat := 71776338121261056
def w160 : Nat := 3689349690056245248
def w161 : Nat := 3746769709131890688
def w162 : Nat := 13527462199873765376
def w163 : Nat := 17506321826780868848
def w164 : Nat := 206411833322154
def w165 : Nat := 17940362863876700922
def w166 : Nat := 12659248767391674286
def w167 : Nat := 17506330657267317498
def w168 : Nat := 18446462822071074816
def w169 : Nat := 17362485918953435376
def w170 : Nat := 9838301035402668714
def w171 : Nat := 3689330050029789730
def w172 : Nat := 11574427654092267680
def w173 : Nat := 723401728380766730
def w174 : Nat := 1080880403494997760
def w175 : Nat := 47851433246720160
def w176 : Nat := 38281180957114504
def w177 : Nat := 47850746051952640
def w178 : Nat := 14755143424793693380
def w179 : Nat := 18446686903399861248
def w180 : Nat := 18446463479201071308
def w181 : Nat := 876173328588
def w182 : Nat := 13889326430589865164
def w183 : Nat := 18379188984066604800
def w184 : Nat := 14757170958595522764
def w185 : Nat := 71777149870080240
def w186 : Nat := 18374702976624234240
def w187 : Nat := 264913582878960
def w188 : Nat := 4933637313541754060
def w189 : Nat := 8608574390432746700
def w190 : Nat := 5782897659790555848
def w191 : Nat := 12663846194875663620
def w192 : Nat := 13513256877005768840
def w193 : Nat := 9852618948834003080
def w194 : Nat := 4933487195844789316
def w195 : Nat := 18446687775278235648
def w196 : Nat := 13522676909089619968
def w197 : Nat := 13513256877576202888
def w198 : Nat := 13513256877863648170
def w199 : Nat := 13513256877578431146
def w200 : Nat := 18446687779286863052
def w201 : Nat := 18432163453449535488
def w202 : Nat := 3689517696292015308
def w203 : Nat := 3675218547572788428
def w204 : Nat := 8608424273594762308
def w205 : Nat := 13527556026583976072
def w206 : Nat := 8608480056630015744
def w207 : Nat := 3978648796731473920
def w208 : Nat := 13527462202737033216
def w209 : Nat := 12288352837779914700
def w210 : Nat := 8608405508309975040
def w211 : Nat := 13527687379282471594
def w212 : Nat := 9838113388854160042
def w213 : Nat := 8608349214173626368
def w214 : Nat := 18441958780061024204
def w215 : Nat := 1225035174023017216
def w216 : Nat := 14761955157027389440
def w217 : Nat := 3684563520235503616
def w218 : Nat := 3689423872731381760
def w219 : Nat := 8608405506878341120
def w220 : Nat := 5782710158698238016
def w221 : Nat := 18446462817776173056
def w222 : Nat := 17362220992485851136
def w223 : Nat := 879609302220
def w224 : Nat := 18432163454308515840
def w225 : Nat := 187720135649962
def w226 : Nat := 18084480250975812346
def w227 : Nat := 12297829235871484040
def w228 : Nat := 33496033329676288
def w229 : Nat := 18389322302270537472
def w230 : Nat := 3684563667122271010
def w231 : Nat := 14757245141270676548
def w232 : Nat := 18432201129758315844
def w233 : Nat := 2459528347070365696
def w234 : Nat := 1229764173535182848
def w235 : Nat := 18432107379215499264
def w236 : Nat := 16204198715729174752
def w237 : Nat := 15914838024376868060
def w238 : Nat := 11719107999768421026
def w239 : Nat := 15924971278159633664
def w240 : Nat := 17149969068787297792
def w241 : Nat := 15127821980582072816
def w242 : Nat := 2449995581255328256
def w243 : Nat := 1224997790627664128
def w244 : Nat := 18229723555195321596
def w245 : Nat := 3472328296227680304
def w246 : Nat := 14757958217511128270
def w247 : Nat := 12297642319467380872
def w248 : Nat := 70932724939751664
def w249 : Nat := 3688729501932519408
def w250 : Nat := 18422818292661682080
def w251 : Nat := 72056494543077120
def w252 : Nat := 730144440490
def w253 : Nat := 2497847057451721386
def w254 : Nat := 18226345803934399728
def w255 : Nat := 3746713415867891712
def w256 : Nat := 57420895262343168
def w257 : Nat := 11577242446809702570
def w258 : Nat := 18446479095702163200
def w259 : Nat := 17365598692207165440
def w260 : Nat := 18442505391958978800
def w261 : Nat := 12297642465496268970
def w262 : Nat := 17361657973812822000
def w263 : Nat := 6148895926524396612
def w264 : Nat := 17361588498421825728
def w265 : Nat := 1085099281151364108
def w266 : Nat := 18216212550151634124
def w267 : Nat := 18229670572478745804
def w268 : Nat := 18432332555757604044
def w269 : Nat := 8246929820395555016
def w270 : Nat := 8607072681746134784
def w271 : Nat := 8608480566872130628
def w272 : Nat := 13455122030185296434
def w273 : Nat := 6143191127622221768
def w274 : Nat := 8246779702968078416
def w275 : Nat := 5782897874538920698
def w276 : Nat := 18441958779775798476
def w277 : Nat := 18441958779203144908
def w278 : Nat := 18080539541171272426
def w279 : Nat := 12649678472152395660
def w280 : Nat := 5797065601554862160
def w281 : Nat := 71776630179037184
def w282 : Nat := 18413247456264322816
def w283 : Nat := 4933487194699464704
def w284 : Nat := 8608480054625697792
def w285 : Nat := 9838262923867193088
def w286 : Nat := 11068046443939399816
def w287 : Nat := 18446743560604125320
def w288 : Nat := 7378697628911158340
def w289 : Nat := 14757451549668016128
def w290 : Nat := 3978930266486865920
def w291 : Nat := 15481359942287360
def w292 : Nat := 361695121819107276
def w293 : Nat := 18446744072850505728
def w294 : Nat := 18432387750385680384
def w295 : Nat := 18374967731310034944
def w296 : Nat := 18431262713766936570
def w297 : Nat := 18157162616810635264
def w298 : Nat := 3689067120721801984
def w299 : Nat := 3689569575201931264
def w300 : Nat := 13474826160185540608
def w301 : Nat := 52636039688224768
def w302 : Nat := 18070958216455975104
def w303 : Nat := 18446518678120772352
def w304 : Nat := 14762180549179080704
def w305 : Nat := 3684787821465501440
def w306 : Nat := 5782886630314537152
def w307 : Nat := 361430414394658572
def w308 : Nat := 6144317043278610432
def w309 : Nat := 12302427026135973888
def w310 : Nat := 12659072149746487052
def w311 : Nat := 14355734913351680
def w312 : Nat := 3675142904608718848
def w313 : Nat := 14356026971127808
def w314 : Nat := 17348141505570732744
def w315 : Nat := 1084434772401106862
def w316 : Nat := 33495741271900160
def w317 : Nat := 3616445683360346672
def w318 : Nat := 5796221163741925488
def w319 : Nat := 3675218547572736000
def w320 : Nat := 18432163450013614080
def w321 : Nat := 18432163454305173504
def w322 : Nat := 3675218547572801484
def w323 : Nat := 12297652764827847176
def w324 : Nat := 14580619400970240
def w325 : Nat := 14771525521841848320
def w326 : Nat := 14771525525281112064
def w327 : Nat := 18432163454308528896
def w328 : Nat := 3689572895211651072
def w329 : Nat := 17506330657233629424
def w330 : Nat := 52636915872694442
def w331 : Nat := 17940354033423940346
def w332 : Nat := 18413247456258752426
def w333 : Nat := 14771525525277769728
def w334 : Nat := 14757226376558542848
def w335 : Nat := 18085034378897977584
def w336 : Nat := 71776922231242922
def w337 : Nat := 17361650311759592186
def w338 : Nat := 18374967443541655466
def w339 : Nat := 14580619401022668
def w340 : Nat := 11068065208937851562
def w341 : Nat := 11068046444512062122
def w342 : Nat := 14771525526136750080
def w343 : Nat := 5782710158699286608
def w344 : Nat := 5796221163739828304
def w345 : Nat := 5787495306317811792
def w346 : Nat := 14757226377417523200
def w347 : Nat := 6148914617935742020
def w348 : Nat := 17361641274171506880
def w349 : Nat := 1085102579635719180
def w350 : Nat := 18408462892744638208
def w351 : Nat := 18446593956012556288
def w352 : Nat := 131352984813568
def w353 : Nat := 7378697629483820646
def w354 : Nat := 9871759028214794376
def w355 : Nat := 2459791053040053998
def w356 : Nat := 17216735958916801058
def w357 : Nat := 18441957903887695616
def w358 : Nat := 15987177248027172096
def w359 : Nat := 2521771846362145314
def w360 : Nat := 14467813806296268800
def w361 : Nat := 3616953451574067200
def w362 : Nat := 14829509151453675520
def w363 : Nat := 3617229403222899450
def w364 : Nat := 18084822448200102450
def w365 : Nat := 14468089757945101050
def w366 : Nat := 18374348710541708492
def w367 : Nat := 289581452671372492
def w368 : Nat := 14757450449297407742
def w369 : Nat := 14757174497648575492
def w370 : Nat := 3708432819026329600
def w371 : Nat := 3708489404357017600
def w372 : Nat := 3684507446000353280
def w373 : Nat := 3684788551609941930
def w374 : Nat := 18422762114489437320
def w375 : Nat := 18422593451123684130
def w376 : Nat := 14738310889611001770
def w377 : Nat := 3684563666264391680
def w378 : Nat := 14738254669346963370
def w379 : Nat := 18441902704967994572
def w380 : Nat := 12316782909945938124
def w381 : Nat := 1229820467385204736
def w382 : Nat := 18432294880304474760
def w383 : Nat := 3689330049170800640
def w384 : Nat := 14757320200978148010
def w385 : Nat := 57608834441325294
def w386 : Nat := 3689480167726754474
def w387 : Nat := 2459584640634060800
def w388 : Nat := 17207390840222969548
def w389 : Nat := 18446650104120060552
def w390 : Nat := 15982393049595305420
def w391 : Nat := 18446479147241770764
def w392 : Nat := 12259548198661521408
def w393 : Nat := 38281183811513002
def w394 : Nat := 18389041703483867136
def w395 : Nat := 18446743197536157696
def w396 : Nat := 280594508414976
def w397 : Nat := 57420899543875584
def w398 : Nat := 2459715993618874368
def w399 : Nat := 1229857996809437184
def w400 : Nat := 18389323178443865856
def w401 : Nat := 3689572896070696704
def w402 : Nat := 12297679261912793088
def w403 : Nat := 18446669013429430954
def w404 : Nat := 150120560241322
def w405 : Nat := 6148839630956396544
def w406 : Nat := 18446743197519511296
def w407 : Nat := 17506319619201364208
def w408 : Nat := 18384537008625352448
def w409 : Nat := 17940365071456205562
def w410 : Nat := 18389322078948950016
def w411 : Nat := 12302614457078229674
def w412 : Nat := 12288259233262643882
def w413 : Nat := 17362485906068730096
def w414 : Nat := 15986934256530030592
def w415 : Nat := 52636623814918314
def w416 : Nat := 17216698429778886656
def w417 : Nat := 18413248040374304682
def w418 : Nat := 18389041707762057216
def w419 : Nat := 3675217671399472896
def w420 : Nat := 3746769709148602368
def w421 : Nat := 3674993590070673408
def w422 : Nat := 12297828649465282560
def w423 : Nat := 733007751850
def w424 : Nat := 14757394379358339072
def w425 : Nat := 14738254668489084040
def w426 : Nat := 14757320200119158920
def w427 : Nat := 18389322083230547712
def w428 : Nat := 14355223815585792

def s0_T : Nat := 3182967604875373612
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32]
def s0_QM : List Nat := [1,2,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w236],[w237,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w44,w3],[w34,w0,w3],[w172,w0,w3],[w28,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 4485090715960753726
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32]
def s1_QM : List Nat := [1,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,1,3]]
def s1_d_1 : List (List Nat) := [[w0,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w44,w3],[w173,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 772379121664133816
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(71777214294589695,3,[0,2,1],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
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
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,32,128,512,2048]
def s3_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[3,2,0,5,1,4,6]]
def s3_d_3 : List (List Nat) := [[w18,w3,w4,w8],[w71,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w2,w3,w4,w8],[w2,w0,w3,w4,w45],[w71,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 9 [13173409090]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 3 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 3) (nx := s3_x_4) (decHints s3_P 12 [10751098067229152]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 776882790012029640
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,64,128,512,2048]
def s5_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,1,3]]
def s5_d_3 : List (List Nat) := [[w37,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 4 [12816]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 777146672802757320
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,6,9,13,14,22,25],[1,2,20,24,29,30])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,64,512,8192,16384,4194304,33554432]
def s6_QM : List Nat := [2,4,1048576,16777216,536870912,1073741824]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 7 6 64 69810262081 4398046511103 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1504]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 7957419012188434030
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64]
def s7_QM : List Nat := [1,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,1]]
def s7_d_1 : List (List Nat) := [[w238,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w172,w2,w0],[w173,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 17213583384201326306
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s8_QM : List Nat := [1,4,8,16,256,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12153148349602113544
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,5,13),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,15,23,27,29],[1,2,7,14,25,28])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32768,8388608,134217728,536870912]
def s9_QM : List Nat := [2,4,128,16384,33554432,268435456]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 5 6 64 17043521 1073741823 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 12298392341016521388
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9845019008500271264
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [32,128,2048,32768]
def s11_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12154274953883855020
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 12304021926451391168
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [64,128,512,2048,8192,32768]
def s13_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12153153400483654816
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,3,2,4],false),(1085102592571150095,4,[1,0,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(281470681808895,4,[0,1,3,2],false)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[5,10,11,19,27,29],[1,2,3,4,8,14,17,25,26])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,1024,2048,524288,134217728,536870912]
def s14_QM : List Nat := [2,4,8,16,256,16384,131072,33554432,67108864]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 511 6 9 512 35253226045953 18014398509481983 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_5 : List (List Nat) := [[w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 8 [215252852752]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 3382254929269763824
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,3,1],false),(3689348814741910323,3,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(2,0,2)]),(2,[]),(3,[]),(0,[]),(1,[]),(1,[(2,1,2)]),(0,[(3,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,128,512,1024,2048,8192]
def s15_QM : List Nat := [1,2,4,8,256,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[4,2,3,8,9,10,11,5,6,7,0,1,12,13,14]]
def s15_d_1 : List (List Nat) := [[w239,w99],[w100,w240],[w241,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 3 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w34,w99,w4],[w100,w44,w4],[w242,w99,w4],[w243,w100,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 3) (nx := s15_x_1) (decHints s15_P 6 [4535619]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 4 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w2,w0,w99,w4],[w2,w100,w0,w4],[w17,w2,w99,w4],[w17,w2,w100,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 4) (nx := s15_x_2) (decHints s15_P 4 [25923]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 4 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w2,w0,w3,w244,w4],[w245,w2,w0,w3,w4],[w2,w101,w3,w4],[w17,w2,w0,w3,w4],[w17,w2,w3,w4],[w2,w0,w140,w3,w4],[w174,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 23 [1838655029907624122,571565449]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 7 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 7) (nx := s15_x_4) (decHints s15_P 20 [7000023268050470656,992095003]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 623758066183571624
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [8,32,128,2048]
def s16_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 774630955838081728
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,128,512,2048]
def s17_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1504]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 790393795055717112
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,32,64,128,512,2048]
def s18_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1504]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 39068396923047040
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (47851476196393130,3,[1,4,2],false) := mkSlice (w := 1) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s19_B s4_B s4_L (by decide +kernel)
def s19_Z : List SliceD := [(47851476196393130,3,[1,4,2],false),(12297829382473034410,6,[1,2,4,3],false),(723401728380766730,4,[1,4,3],false),(9838263505978427528,4,[2,3,4],false),(868082074056920076,4,[0,3,4],false),(71777214294589695,4,[0,1,4,2],false),(17361641481138401520,4,[1,0,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(13889313184910721216,3,[0,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,3),(1,1,3)]),(2,[]),(3,[(2,0,1)]),(2,[(0,0,2)]),(4,[(2,0,1)]),(3,[]),(1,[(1,1,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(5,[]),(1,[]),(6,[]),(4,[]),(7,[]),(8,[]),(9,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(1,[(1,1,3),(0,4,0)]),(2,[(2,0,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[7,10,11,14,15,17,19,23],[0,1,2,3,5,6,8,12,13,16,18,21,22,25,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [128,1024,2048,16384,32768,131072,524288,8388608]
def s19_QM : List Nat := [1,2,4,8,32,64,256,4096,8192,65536,262144,2097152,4194304,33554432,67108864,134217728,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 21 21 262143 8 18 262144 (ofL [18014467229220865,281476050456576,64]) (ofL [1152921504606846975,1152921504606846975,16777215]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[10,14,13,2,12,11,15,0,6,8,7,16,5,21,9,32],[22,30,33,47,56,27,28,29,31,34,35,36,37,49,51,52],[23,38,39,40,41,42,43,44,45,46,17,53,60,61,62,64],[65,95,24,25,26,48,54,55,57,59,63,1,4,50,18,19],[58,66,72,73,76,77,82,83,87,88,93,99,3,20,67,68],[69,70,71,74,75,78,79,80,81,84,85,86,89,90,91,92],[94,96,97,98,100]]
def s19_d_3 : List (List Nat) := [[w53,w175,w0,w3],[w102,w119,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w82,w176,w0,w4,w1],[w141,w177,w0,w4,w1],[w141,w16,w0,w1,w25],[w16,w178,w3,w4,w1],[w82,w16,w246,w4,w1],[w82,w16,w178,w4,w1],[w82,w16,w37,w0,w1],[w82,w16,w0,w1,w25],[w16,w0,w3,w1,w179],[w16,w37,w0,w45,w1],[w16,w0,w3,w1,w180],[w181,w16,w0,w3,w1],[w22,w16,w37,w3,w1],[w16,w0,w142,w4,w1],[w16,w0,w3,w31,w1],[w16,w11,w0,w3,w25],[w22,w16,w0,w3,w25],[w16,w103,w3,w4,w1],[w16,w103,w4,w45,w1],[w16,w143,w4,w45,w1],[w16,w0,w45,w1,w25],[w16,w71,w0,w1,w25],[w175,w0,w3,w4,w1],[w53,w16,w0,w3,w87],[w16,w182,w3,w4,w1],[w16,w0,w3,w183,w1],[w53,w16,w88,w0,w3],[w16,w120,w0,w3,w1],[w16,w184,w0,w3,w1],[w247,w0,w3,w4,w1],[w22,w37,w2,w45,w1],[w22,w37,w19,w2,w3],[w144,w37,w0,w3,w1],[w248,w2,w0,w4,w1],[w249,w2,w0,w4,w1],[w2,w103,w4,w145,w1],[w146,w143,w2,w4,w1],[w0,w3,w4,w250,w1],[w119,w0,w3,w72,w4],[w53,w119,w0,w3,w4],[w102,w2,w3,w4,w87],[w53,w185,w2,w0,w3],[w102,w88,w2,w3,w4],[w144,w0,w3,w1,w25],[w251,w2,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 15 [12805722693248155895,762729110614705]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 45 = s19_d_4.length := rfl
def s19_d_5_0 : List (List Nat) := [[w176,w16,w0,w3,w4,w1],[w141,w16,w0,w4,w1],[w82,w16,w0,w3,w4,w1],[w82,w16,w0,w4,w1],[w177,w16,w0,w3,w4,w1],[w252,w16,w0,w3,w4,w1],[w16,w101,w0,w3,w1],[w16,w37,w0,w3,w4,w1],[w16,w37,w0,w3,w1],[w16,w11,w0,w3,w4,w1],[w22,w16,w0,w3,w4,w1],[w16,w0,w3,w4,w45,w1],[w16,w0,w4,w45,w1],[w16,w71,w0,w4,w1],[w16,w0,w3,w4,w1,w87],[w16,w88,w0,w3,w4,w1],[w16,w0,w3,w4,w1,w25],[w16,w0,w3,w1,w25],[w53,w16,w0,w3,w1],[w16,w19,w0,w3,w4,w1],[w253,w0,w3,w4,w1],[w2,w0,w254,w4,w1],[w2,w0,w3,w4,w1,w179],[w255,w2,w0,w3,w4,w1],[w2,w101,w0,w45,w1],[w19,w2,w101,w0,w3,w1],[w256,w2,w0,w3,w4,w1],[w2,w0,w3,w4,w1,w180],[w181,w2,w0,w3,w4,w1],[w2,w0,w3,w4,w83,w1],[w22,w37,w2,w3,w4,w1],[w37,w2,w0,w4,w45,w1],[w37,w2,w0,w45,w1],[w37,w2,w0,w3,w72,w1],[w37,w19,w2,w0,w3,w1],[w22,w2,w11,w3,w4,w1],[w2,w11,w0,w142,w4,w1],[w2,w0,w142,w4,w1],[w2,w0,w3,w4,w31,w1],[w2,w11,w0,w4,w45,w1],[w2,w11,w0,w3,w4,w25],[w19,w2,w11,w0,w3,w4],[w2,w0,w3,w4,w63,w1],[w22,w2,w0,w4,w45,w1],[w22,w2,w0,w3,w4,w25],[w22,w19,w2,w0,w3,w4],[w2,w103,w3,w4,w1],[w2,w0,w3,w4,w145,w1],[w146,w2,w0,w3,w4,w1],[w2,w103,w4,w45,w1],[w143,w2,w4,w45,w1],[w2,w0,w4,w45,w1,w25],[w19,w2,w0,w4,w45,w1],[w2,w0,w4,w145,w45,w1],[w146,w2,w0,w4,w45,w1],[w71,w2,w0,w4,w1,w25],[w71,w19,w2,w0,w4,w1],[w257,w0,w3,w4,w1],[w2,w0,w3,w4,w1,w258],[w2,w0,w3,w259,w4,w1],[w119,w0,w3,w4,w1],[w2,w0,w3,w72,w4,w87],[w53,w2,w0,w3,w4,w87],[w185,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0 : LevelN true s19_T 5 s19_d_5_0 := levelStep_fast (nl := 45) (nx := s19_x_4) (decHints s19_P 293 [8600501149787976376,4168312230125198363,6599950123981548339,14627832840562701239,12805850651455160752,1131506847140657162,8206551112836493324,3707317652331939504,10144283440060576515,13500677644721646812,8070533739119924599,687867799355261632,14632516247913256311,1450354939236872198,14389005990275190747,863584057798149315,2687629412655702539,5745419856244912369,4777224519583321409,4680440826676297999,16305760609792954236,15943346297960669762,6143766195900256156,807477289086566576,1237906185387193355,17241535187590604]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_1 : List (List Nat) := [[w2,w182,w3,w4,w1],[w2,w0,w3,w4,w183,w1],[w88,w2,w0,w3,w72,w4],[w53,w88,w2,w0,w3,w4],[w144,w0,w3,w4,w1],[w102,w2,w0,w3,w4,w1],[w102,w2,w3,w4,w1],[w2,w0,w4,w260,w1],[w2,w0,w3,w72,w1,w25],[w2,w120,w0,w3,w4,w1],[w19,w2,w0,w3,w1,w25],[w261,w0,w3,w4,w1],[w2,w184,w0,w3,w4,w1],[w2,w0,w262,w4,w1],[w53,w19,w2,w0,w3,w1],[w2,w121,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1 : LevelN true s19_T 5 s19_d_5_1 := levelStep_fast (nl := 45) (nx := s19_x_4) (decHints s19_P 64 [15064908824966209346,346778066094623519,8205836890792198263,8436558618208307972,15065737041310385495,5]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5 : List (List Nat) := (s19_d_5_0 ++ s19_d_5_1)
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := (LevelN_append s19_l_5_0 s19_l_5_1)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 80 = s19_d_5.length := by decide +kernel
def s19_d_6 : List (List Nat) := [[w16,w0,w3,w4,w1],[w2,w101,w0,w3,w4,w1],[w37,w2,w0,w3,w4,w1],[w2,w11,w0,w3,w4,w1],[w22,w2,w0,w3,w4,w1],[w2,w0,w3,w4,w45,w1],[w2,w0,w4,w45,w1],[w71,w2,w0,w4,w1],[w174,w2,w0,w3,w4,w1],[w2,w0,w3,w4,w1,w87],[w88,w2,w0,w3,w4,w1],[w2,w0,w3,w72,w4,w1],[w2,w0,w3,w4,w1,w25],[w53,w2,w0,w3,w4,w1],[w19,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 80) (nx := s19_x_5) (decHints s19_P 539 [6140611669148534827,9993630201342163157,8884257205427686331,486881393573564083,9693325332640730236,1234738501661667374,171249360356229222,2456159810337383132,12891590160505419361,2453701088447433915,13296517845595246013,17077951212343382377,3252199086524096651,18230890247066310717,7100166191968575532,17713258000227611590,2455927672259424608,3320883720721015329,5905417515069346836,4875770808435418020,12829994672830691898,2653215505707590128,17618635960676712721,16374554149077783697,1083413703303249589,4784557967638090554,230178312674349473,15128787087099248930,16232703834930361653,16281709750441165121,17434074511979139857,1207863074216932372,9083708707271950882,535933934558840071,4736949198910584326,15058646272808403696,2030718876341481472,3199015187555899756,1085090519585878262,3418325927320173421,1173239655243408902,538110267888304129,6030353986145468656,7859979349123445685,17572164799903805449,8733217401605984]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 15 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 15) (nx := s19_x_6) (decHints s19_P 31 [14293126011918924773,13482292743545191781,18152738288775377355]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 48075639129558154
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[1,7,11,14,19,21],[0,5,6,9,12,18,27,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,128,2048,16384,524288,2097152]
def s20_QM : List Nat := [1,32,64,512,4096,262144,134217728,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 6 8 256 1103823438081 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := [[w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [2528]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 777698593280291008
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,6,[1,3,4,2],false) := mkSlice (w := 1) s21_B s15_B s15_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,6,[1,3,4,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[6,12,17,19,23,25],[2,3,4,8,16,18,21,24,28,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,4096,131072,524288,8388608,33554432]
def s21_QM : List Nat := [4,8,16,256,65536,262144,2097152,16777216,268435456,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [135136]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 3381691970726276846
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s22_QM : List Nat := [1,16,256,4096,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 9852337469565601978
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,128,2048,32768]
def s23_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 4539134736135503614
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s24_QM : List Nat := [1,256,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 15 12 4 16 18764998447377 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1504]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 791221521153194952
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (2459565876494606882,4,[3,4,2],false) := mkSlice (w := 1) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (281470681808895,4,[3,1,0,2],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SliceProp true s25_R s25_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_14 : SliceProp true s25_R s25_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_15 : SliceProp true s25_R s25_T (12297829382473034410,5,[1,3,4,2],false) := mkSlice (w := 1) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_16 : SliceProp true s25_R s25_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(2459565876494606882,4,[3,4,2],false),(93823560602965,3,[2,3,1],false),(5787213827046133840,4,[1,3,4],false),(217020518514230019,3,[0,3,4],false),(16557098929935,3,[0,3,1],false),(1229782938247303441,4,[2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(11574427654092267680,4,[1,3,4],false),(3689292520605548544,3,[0,2,3],false),(14757395258967641292,4,[0,2,3,4],false),(14699973487531969536,3,[0,2,4],false),(281470681808895,4,[3,1,0,2],false),(3689348814741910323,6,[0,2,3,4],false),(6148914691236517205,6,[2,1,3,4],false),(18374966859414961920,4,[4,2,1,0],true),(12297829382473034410,5,[1,3,4,2],false),(14757170082422194176,3,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_16
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,2)]),(1,[]),(2,[(1,0,2)]),(3,[]),(4,[]),(5,[]),(0,[]),(6,[]),(2,[]),(7,[(1,0,2)]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[(3,1,3)]),(12,[]),(13,[(2,2,3),(1,1,3)]),(14,[]),(15,[]),(13,[]),(13,[(1,1,3)]),(7,[]),(16,[]),(13,[(1,2,3)]),(13,[(2,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,6,7,8,9,11,13,14,15,17,20,22,23,25,27],[0,1,2,4,5,10,16,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,64,128,256,512,2048,8192,16384,32768,131072,1048576,4194304,8388608,33554432,134217728]
def s25_QM : List Nat := [1,2,4,16,32,1024,65536,16777216,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 25 25 4095 15 12 4096 (ofL [281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[8,15,7,19,13,11,12,3,18,4,17,5,1,6,10,2],[25,26,27,28,29,30,21,31,32,0,9,20,33,34,35,36],[22,14,16,37,38,39,40,41,23,24,42]]
def s25_d_3 : List (List Nat) := [[w122,w7,w4,w12],[w104,w147,w4,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [235]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 2 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w104,w7,w4,w12],[w3,w147,w4,w1,w12],[w53,w3,w7,w4,w12],[w122,w0,w7,w4,w1],[w122,w2,w3,w4,w12],[w2,w3,w186,w4,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 2) (nx := s25_x_3) (decHints s25_P 14 [5434695878077795099,392378665835]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 6 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w3,w7,w4,w1,w12],[w0,w140,w7,w4,w1],[w0,w104,w7,w4,w1],[w0,w3,w7,w4,w1,w25],[w53,w0,w3,w7,w4,w1],[w263,w3,w4,w1,w12],[w2,w104,w3,w4,w12],[w187,w2,w3,w4,w12],[w2,w264,w4,w1,w12],[w265,w2,w4,w1,w12],[w2,w3,w72,w4,w12],[w53,w2,w3,w4,w12],[w2,w3,w266,w4,w1],[w2,w3,w267,w4,w1],[w122,w2,w0,w3,w4,w1],[w2,w0,w3,w186,w4,w1],[w2,w3,w4,w268,w1],[w2,w62,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 6) (nx := s25_x_4) (decHints s25_P 175 [10499961229718129419,12733850067546090315,11032446897210487328,10025049817667974946,804820073314265344,795841249352088331,5138520183315831620,1925082644882048155,8598947544157108081,12949175263099840089,12806359058003350932,4933524498174866529,8440359681871608593,1277240653877695778,2853247889]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 18 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w0,w3,w7,w4,w1],[w2,w3,w4,w1,w12],[w2,w0,w140,w3,w4,w1],[w71,w2,w0,w3,w4,w1],[w2,w0,w104,w3,w4,w1],[w187,w2,w0,w3,w4,w1],[w2,w0,w3,w72,w4,w1],[w2,w0,w3,w4,w1,w25],[w53,w2,w0,w3,w4,w1],[w19,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 18) (nx := s25_x_5) (decHints s25_P 335 [12875986945364929291,3653176542184387248,6809970931218690099,867887593635297465,804749237914635051,7614226921966799659,2059511977067889846,7227216801701841749,590033929194509909,8597690049427932848,10385305292073075321,150115442215140153,11091461053592064,8863228117917383072,13001932883890426112,3468300218097738828,11673916622590478523,11115734916533186,1449249034484259728,4620733091158541765,9476660533232577083,11862516785755788214,9382216609708830,4272855493484651586,18183867921181854102,11653427605339771301,78292038]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 10 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 10) (nx := s25_x_6) (decHints s25_P 23 [1231373727513818083,15837764268210040955,11292]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 790657677846444792
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[3,5,9,13,14,19,22],[1,2,8,10,17,18,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,32,512,8192,16384,524288,4194304]
def s26_QM : List Nat := [2,4,256,1024,131072,262144,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 7 8 256 282578800148737 72057594037927935 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2528]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 8247211080623900872
def s27_R : List Nat := [0,1,2,3,4,5]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,33,41),(4,3,19),(5,9,41)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (2814792717434890,4,[5,1,4],false) := mkSlice (w := 1) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (723401728212336640,4,[3,1,4],false) := mkSlice (w := 33) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (1085102592318504960,6,[0,3,4,1],false) := mkSlice (w := 32) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (18374966859414961920,6,[2,5,0,1,4],false) := mkSlice (w := 8) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (67555025202708480,4,[1,4,0],false) := mkSlice (w := 36) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (3689348814741910323,5,[5,4,3,0,2],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (6148914691236517205,6,[2,5,1,4,3],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (71777214277877760,6,[2,0,4,1],false) := mkSlice (w := 32) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (45036683478958240,4,[5,1,4],false) := mkSlice (w := 5) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (1085102592571150095,8,[5,0,3,1,4],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (4222189075169280,4,[0,4,1],false) := mkSlice (w := 32) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (18446462603027742720,6,[5,2,3,1,0],false) := mkSlice (w := 16) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (71777214294589695,7,[5,2,1,0,4],false) := mkSlice (w := 0) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (11574427651397386240,4,[3,1,4],false) := mkSlice (w := 37) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (18446744069414584320,8,[2,3,0,4,1],false) := mkSlice (w := 32) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (17361641481138401520,6,[5,3,1,4,0],false) := mkSlice (w := 4) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(2814792717434890,4,[5,1,4],false),(723401728212336640,4,[3,1,4],false),(1085102592318504960,6,[0,3,4,1],false),(18374966859414961920,6,[2,5,0,1,4],false),(67555025202708480,4,[1,4,0],false),(3689348814741910323,5,[5,4,3,0,2],false),(6148914691236517205,6,[2,5,1,4,3],false),(71777214277877760,6,[2,0,4,1],false),(45036683478958240,4,[5,1,4],false),(1085102592571150095,8,[5,0,3,1,4],false),(4222189075169280,4,[0,4,1],false),(18446462603027742720,6,[5,2,3,1,0],false),(71777214294589695,7,[5,2,1,0,4],false),(11574427651397386240,4,[3,1,4],false),(18446744069414584320,8,[2,3,0,4,1],false),(17361641481138401520,6,[5,3,1,4,0],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(1,[(2,0,1)]),(1,[]),(2,[(0,2,3),(3,4,0)]),(3,[(0,2,4),(1,0,2)]),(1,[(1,0,1)]),(3,[(0,3,4),(1,1,3)]),(4,[]),(5,[(1,3,4)]),(4,[(0,0,2)]),(6,[(1,3,4),(0,5,1)]),(7,[]),(0,[(2,0,1)]),(8,[]),(9,[]),(4,[(0,1,2)]),(0,[(0,0,2)]),(2,[]),(6,[(1,2,4)]),(6,[(1,2,4),(1,1,2)]),(10,[]),(11,[(1,2,3),(2,5,4)]),(12,[]),(13,[(1,0,1)]),(7,[(3,1,3)]),(3,[(0,3,4)]),(7,[(0,2,3)]),(2,[(0,2,3),(1,1,3)]),(11,[(2,0,3)]),(2,[(2,2,3),(1,1,3)]),(10,[(0,0,2)]),(5,[]),(9,[(0,1,3),(1,2,3)]),(13,[]),(7,[(0,1,3)]),(6,[(2,1,2)]),(9,[(0,1,4),(2,5,3)]),(9,[(3,3,4),(3,5,1)]),(6,[]),(14,[(0,2,4),(1,5,1)]),(14,[(1,1,4),(0,2,4)]),(6,[(2,1,4)]),(9,[(2,1,3),(1,2,3)]),(9,[(2,0,3),(2,1,3)]),(9,[(2,1,4),(2,1,3)]),(6,[(1,3,4)]),(6,[(2,3,4)]),(9,[(1,2,3)]),(12,[(0,2,3)]),(11,[]),(14,[(0,2,4),(2,2,4)]),(9,[(2,0,3),(2,5,2)]),(14,[]),(3,[]),(12,[(2,2,4)]),(7,[(1,1,3)]),(3,[(2,1,3)]),(9,[(2,0,3),(1,2,3)]),(9,[(0,3,4),(1,5,2)]),(9,[(0,3,4),(3,5,0)]),(9,[(2,3,4),(1,5,2)]),(2,[(3,2,3)]),(14,[(1,1,4),(2,2,4)]),(7,[(2,1,3)]),(14,[(0,2,4),(1,0,2)]),(9,[(2,3,4),(3,5,1)]),(11,[(1,1,4)]),(9,[(2,1,4),(1,2,3)]),(6,[(3,2,4)]),(6,[(3,2,3)]),(6,[(1,2,3)]),(9,[(1,3,4),(2,1,4)]),(9,[(3,3,4),(2,1,4)]),(9,[(2,0,3),(2,1,4)]),(3,[(1,0,2)]),(15,[]),(9,[(1,2,3),(3,5,1)]),(14,[(1,0,2),(1,1,4)]),(9,[(1,2,3),(0,5,1)]),(9,[(0,3,4),(3,5,1)]),(14,[(1,0,2),(3,3,4)]),(14,[(1,0,2),(0,3,4)]),(9,[(2,0,3),(0,5,1)]),(14,[(1,0,2),(1,3,4)]),(14,[(1,0,2),(2,3,4)]),(9,[(0,1,4),(1,5,2)]),(3,[(2,3,4)]),(14,[(0,2,4),(0,5,3)]),(14,[(0,2,3),(1,5,1)]),(3,[(0,2,4)]),(11,[(1,2,3)]),(7,[(0,1,2)]),(14,[(2,2,4),(0,5,3)]),(14,[(1,1,4),(0,2,3)]),(14,[(0,2,3),(1,3,4)]),(14,[(0,2,3),(2,3,4)]),(7,[(1,1,2)]),(3,[(2,2,4)]),(14,[(2,2,4),(2,5,3)]),(14,[(1,1,4),(2,2,3)]),(7,[(2,1,2)]),(14,[(2,2,3),(1,3,4)]),(7,[(3,1,2)]),(7,[(3,2,3)]),(11,[(2,2,3)]),(14,[(1,1,4),(0,3,4)]),(11,[(1,2,3),(2,5,1)]),(12,[(0,2,4)]),(14,[(1,1,4),(3,3,4)]),(7,[(2,2,3)]),(14,[(1,1,4),(1,3,4)]),(14,[(1,1,4),(2,3,4)]),(3,[(2,0,2)]),(7,[(1,2,3)]),(14,[(0,3,4),(1,5,1)]),(14,[(0,3,4)]),(14,[(0,3,4),(1,3,4)]),(14,[(3,3,4),(2,3,4)]),(14,[(0,3,4),(2,3,4)]),(11,[(1,0,3)]),(14,[(3,3,4)]),(14,[(3,3,4),(1,5,1)]),(14,[(3,3,4),(1,3,4)]),(14,[(1,3,4)]),(3,[(1,1,3)]),(14,[(0,2,4),(3,5,3)]),(9,[(0,1,3),(3,5,4)]),(14,[(0,2,4)]),(9,[(2,1,3)]),(9,[(0,1,3)]),(9,[(1,3,4)]),(12,[(1,2,4)]),(9,[(3,3,4)]),(12,[(3,2,4)]),(14,[(2,3,4)]),(14,[(2,2,4)]),(9,[(2,0,3),(0,1,3)]),(14,[(2,2,4),(3,5,3)]),(9,[(0,3,4)]),(9,[(2,3,4)]),(9,[(2,1,4)]),(14,[(0,2,3),(1,0,2)]),(9,[(0,1,4)]),(14,[(0,2,3),(1,5,4)]),(14,[(0,2,3),(3,5,4)]),(9,[(0,1,4),(3,5,3)]),(11,[(1,2,4)]),(9,[(0,1,4),(1,2,3)]),(9,[(0,1,4),(1,3,4)]),(9,[(3,3,4),(0,1,4)]),(14,[(2,2,3)]),(9,[(2,0,3),(0,1,4)]),(14,[(2,2,3),(1,5,4)]),(14,[(2,2,3),(3,5,4)]),(14,[(2,2,3),(2,3,4)]),(14,[(0,2,3)]),(14,[(1,1,4)]),(9,[(1,2,3),(0,5,4)]),(14,[(1,1,4),(0,5,2)]),(9,[(1,2,3),(2,5,1)]),(14,[(1,1,4),(2,5,2)]),(9,[(0,3,4),(1,2,3)]),(9,[(1,2,3),(3,3,4)]),(9,[(1,2,3),(1,3,4)]),(9,[(2,3,4),(1,2,3)]),(14,[(1,1,4),(2,5,0)]),(14,[(1,1,4),(0,5,3)]),(14,[(1,1,4),(2,5,3)]),(9,[(1,2,3),(2,5,4)]),(9,[(3,2,3),(3,5,4)]),(9,[(3,2,3),(3,5,0)]),(9,[(3,2,3),(2,0,3)]),(9,[(2,2,3),(0,3,4)]),(9,[(2,2,3),(1,3,4)]),(9,[(2,3,4),(2,2,3)]),(9,[(2,2,3),(3,3,4)]),(9,[(2,2,3),(2,0,3)]),(9,[(0,3,4),(1,5,1)]),(14,[(0,3,4),(3,5,2)]),(9,[(0,3,4),(3,5,2)]),(9,[(3,3,4),(0,3,4)]),(9,[(0,3,4),(1,3,4)]),(9,[(2,0,3),(0,3,4)]),(9,[(0,3,4),(1,2,4)]),(9,[(3,2,4),(0,3,4)]),(9,[(2,0,3),(1,3,4)]),(9,[(2,3,4),(3,5,0)]),(9,[(2,3,4),(3,3,4)]),(9,[(2,3,4),(2,0,3)]),(9,[(2,3,4),(3,2,4)]),(9,[(3,3,4),(2,0,3)]),(9,[(2,0,3),(3,5,1)]),(9,[(2,0,3),(0,5,2)]),(9,[(2,0,3),(1,5,2)]),(9,[(2,0,3),(0,5,4)]),(9,[(2,0,3),(1,5,4)]),(9,[(2,0,3),(2,5,4)]),(9,[(2,0,3),(3,5,4)]),(9,[(2,0,3),(1,2,4)]),(9,[(3,2,4),(2,0,3)]),(9,[(1,2,4),(0,5,3)]),(9,[(1,2,4),(2,5,3)]),(9,[(1,2,4),(0,5,0)]),(9,[(3,2,4),(1,5,3)]),(9,[(3,2,4),(3,5,3)]),(14,[(1,0,2)]),(9,[(3,2,3)]),(9,[(2,2,3)]),(9,[(2,0,3)]),(9,[(1,2,4)]),(9,[(3,2,4)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,11,14,15,22,30,35,38,39,41,43,44,45,48,49,52,53,54,57,60,61,62],[1,2,4,5,9,10,12,13,16,17,18,19,20,25,27,28,31,32,33,34,36,37,40,50,55,56,59])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,2048,16384,32768,4194304,1073741824,34359738368,274877906944,549755813888,2199023255552,8796093022208,17592186044416,35184372088832,281474976710656,562949953421312,4503599627370496,9007199254740992,18014398509481984,144115188075855872,1152921504606846976,2305843009213693952,4611686018427387904]
def s27_QM : List Nat := [2,4,16,32,512,1024,4096,8192,65536,131072,262144,524288,1048576,33554432,134217728,268435456,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,1099511627776,1125899906842624,36028797018963968,72057594037927936,576460752303423488]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 212 212 134217727 22 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,134217729]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[1,54,3,39,12,50,32,23,76,8,14,57,53,9,18,15],[36,19,34,27,6,67,35,13,21,29,75,91,110,26,104,108],[48,135,133,116,134,70,52,90,5,124,139,58,121,105,60,131],[132,157,87,114,2,92,59,17,140,221,55,69,79,115,136,214],[78,98,106,212,217,218,62,71,128,213,216,237,249,22,314,47],[49,159,219,16,265,304,41,61,65,112,156,224,11,232,233,240],[264,283,327,89,220,222,223,225,228,241,243,253,258,262,263,267],[274,275,279,292,296,316,317,318,320,46,348,349,109,151,209,226],[230,238,239,242,244,245,252,254,255,256,257,266,268,270,278,281],[282,295,300,301,302,306,315,322,40,63,401,82,120,142,215,227],[234,235,236,248,269,272,273,276,285,287,289,290,291,293,294,297],[298,307,311,312,313,25,323,64,335,336,337,338,339,340,342,347],[351,361,362,393,111,229,231,246,247,251,261,271,277,284,286,299],[334,341,344,345,350,354,366,377,381,384,391,397,438,94,101,526],[117,119,634,122,138,144,187,206,7,10,250,259,280,288,319,321],[324,325,326,328,330,331,332,333,343,358,360,364,367,368,369,370],[372,374,375,379,380,382,383,385,387,388,390]]
def s27_d_2 : List (List Nat) := [[w13,w269,w1],[w20,w123,w7],[w20,w124,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 3 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w13,w148,w7,w1],[w6,w123,w7,w1],[w23,w20,w21,w7],[w6,w188,w7,w1],[w6,w189,w7,w4],[w56,w21,w7,w4],[w190,w38,w0,w5],[w9,w27,w7,w29],[w27,w125,w7,w5],[w20,w10,w7,w46],[w9,w124,w7,w5],[w6,w124,w7,w1],[w6,w38,w0,w39],[w6,w105,w0,w126],[w20,w123,w2,w3],[w20,w124,w2,w3],[w27,w191,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 3) (nx := s27_x_2) (decHints s27_P 7 [1084876020175140879,16638]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 17 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w49,w7,w8,w1,w29],[w49,w7,w46,w1,w5],[w149,w2,w3,w46,w1],[w150,w2,w3,w46,w1],[w24,w39,w8,w1,w29],[w6,w192,w0,w7,w1],[w6,w24,w7,w46,w1],[w6,w193,w0,w7,w1],[w270,w0,w7,w1,w5],[w6,w41,w7,w4,w12],[w41,w0,w39,w8,w5],[w13,w6,w41,w0,w7],[w106,w0,w39,w1,w5],[w6,w194,w0,w7,w1],[w13,w271,w0,w7,w1],[w6,w21,w7,w66,w1],[w89,w6,w21,w7,w1],[w6,w21,w7,w4,w67],[w107,w6,w21,w7,w4],[w6,w148,w7,w4,w1],[w23,w6,w21,w7,w1],[w13,w6,w21,w7,w1],[w20,w6,w21,w7,w4],[w60,w6,w21,w7,w4],[w6,w272,w7,w4,w1],[w6,w21,w7,w4,w25],[w19,w6,w21,w7,w4],[w68,w21,w7,w4,w5],[w21,w0,w7,w4,w42],[w21,w0,w7,w66,w67],[w273,w0,w7,w1,w5],[w27,w33,w7,w1,w5],[w32,w151,w8,w1,w5],[w32,w27,w7,w1,w5],[w32,w9,w151,w4,w5],[w32,w6,w151,w4,w1],[w27,w0,w39,w1,w5],[w57,w27,w0,w1,w5],[w190,w27,w0,w1,w5],[w27,w38,w0,w7,w5],[w27,w0,w7,w12,w5],[w9,w27,w0,w7,w5],[w27,w0,w7,w1,w29],[w6,w27,w0,w7,w1],[w27,w0,w7,w67,w5],[w107,w27,w0,w7,w5],[w9,w10,w7,w8,w29],[w10,w0,w7,w90,w67],[w152,w0,w7,w1,w5],[w10,w125,w7,w8,w5],[w73,w0,w7,w12,w5],[w9,w73,w0,w7,w5],[w6,w73,w0,w7,w1],[w10,w0,w7,w66,w195],[w20,w10,w0,w7,w66],[w9,w10,w7,w46,w5],[w6,w196,w0,w7,w1],[w6,w10,w7,w46,w1],[w23,w20,w10,w0,w7],[w6,w152,w0,w7,w1],[w6,w10,w7,w4,w153],[w6,w10,w125,w7,w4],[w56,w10,w0,w7,w4],[w10,w0,w7,w4,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 17) (nx := s27_x_3) (decHints s27_P 32 [62910699310940383,17363645092024279284,11599600286830633999,15649852545192556319,4683421661408722654,37106]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w6,w274,w33,w4,w1],[w13,w127,w2,w33,w1],[w13,w32,w2,w128,w1],[w38,w0,w39,w1,w5],[w275,w38,w0,w8,w5],[w6,w38,w0,w7,w8],[w38,w0,w39,w5],[w6,w15,w0,w39,w1],[w6,w197,w0,w7,w1],[w6,w54,w0,w7,w8],[w6,w198,w0,w7,w1],[w14,w54,w0,w7,w4],[w14,w2,w7,w46,w1],[w6,w199,w0,w7,w1],[w13,w6,w54,w0,w7],[w6,w54,w7,w4,w200],[w6,w21,w54,w7,w4],[w6,w50,w7,w46,w1],[w20,w2,w7,w46,w1],[w2,w35,w7,w46,w1],[w6,w59,w0,w126,w1],[w13,w6,w105,w0,w7],[w6,w2,w3,w276,w1],[w6,w123,w2,w3,w1],[w23,w20,w21,w2,w3],[w6,w188,w2,w3,w1],[w13,w148,w2,w3,w1],[w6,w189,w2,w3,w4],[w56,w21,w2,w3,w4],[w6,w2,w3,w277,w1],[w27,w0,w278,w1,w5],[w9,w27,w2,w3,w29],[w27,w2,w125,w3,w5],[w20,w10,w2,w3,w46],[w129,w2,w3,w46,w1],[w154,w2,w3,w46,w1],[w155,w2,w3,w46,w1],[w36,w20,w2,w3,w46],[w6,w15,w279,w0,w1],[w38,w191,w0,w8,w5],[w57,w27,w38,w0,w5],[w57,w6,w38,w0,w8],[w40,w9,w15,w3,w29],[w20,w2,w11,w3,w46],[w20,w2,w0,w3,w201],[w2,w35,w3,w46,w12],[w23,w202,w2,w0,w3],[w203,w20,w2,w0,w3],[w9,w2,w35,w3,w46],[w20,w2,w35,w3,w46],[w6,w280,w59,w0,w1],[w13,w6,w105,w0,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 17) (nx := s27_x_3) (decHints s27_P 34 [17991891574577101327,3431112890957967106,3959806761360114940,17955695553877702671,15202480676259491142,13398651367471]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4 : List (List Nat) := (s27_d_4_0 ++ s27_d_4_1)
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append s27_l_4_0 s27_l_4_1)
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 116 = s27_d_4.length := by decide +kernel
def s27_d_5_0 : List (List Nat) := [[w13,w6,w2,w0,w91,w1],[w49,w0,w7,w8,w1,w5],[w17,w49,w0,w7,w1,w5],[w49,w0,w7,w4,w1,w29],[w6,w49,w0,w7,w4,w1],[w49,w0,w74,w7,w4,w5],[w92,w49,w0,w7,w4,w5],[w49,w0,w7,w66,w1,w5],[w89,w49,w0,w7,w1,w5],[w49,w2,w3,w8,w1,w29],[w157,w149,w2,w0,w3,w1],[w157,w150,w2,w0,w3,w1],[w281,w43,w2,w0,w3,w1],[w43,w2,w0,w3,w282,w1],[w15,w43,w0,w3,w8,w1],[w43,w2,w0,w93,w8,w1],[w30,w43,w2,w0,w8,w1],[w283,w43,w2,w0,w3,w1],[w284,w2,w0,w3,w4,w1],[w285,w2,w0,w3,w4,w1],[w32,w24,w7,w8,w1,w5],[w32,w6,w24,w7,w4,w1],[w24,w0,w39,w4,w1,w5],[w24,w7,w8,w1,w29],[w24,w0,w39,w8,w1,w5],[w57,w24,w0,w8,w1,w5],[w24,w0,w7,w90,w1,w5],[w13,w24,w0,w7,w1,w5],[w106,w0,w7,w1,w5],[w204,w0,w7,w4,w1,w5],[w205,w0,w7,w4,w1,w5],[w23,w6,w24,w0,w7,w1],[w13,w6,w24,w0,w7,w1],[w24,w0,w7,w130,w1,w5],[w206,w0,w7,w4,w1,w5],[w24,w0,w7,w4,w1,w42],[w6,w286,w0,w3,w4,w1],[w6,w2,w192,w0,w3,w1],[w6,w193,w2,w0,w3,w1],[w2,w0,w3,w4,w1,w287],[w6,w288,w0,w3,w4,w1],[w6,w2,w0,w52,w8,w1],[w2,w0,w52,w31,w1,w5],[w14,w2,w0,w52,w4,w1],[w2,w0,w52,w63,w1,w5],[w2,w0,w52,w4,w1,w26],[w13,w6,w2,w0,w52,w1],[w2,w64,w3,w8,w1,w29],[w2,w0,w64,w3,w4,w42],[w18,w0,w3,w8,w108,w5],[w13,w6,w2,w0,w3,w108],[w41,w0,w7,w8,w1,w5],[w41,w0,w7,w4,w12,w5],[w9,w41,w0,w7,w4,w5],[w6,w41,w0,w7,w4,w1],[w6,w2,w41,w3,w4,w12],[w41,w0,w7,w8,w5],[w6,w41,w0,w7,w4],[w18,w41,w0,w3,w8,w5],[w13,w6,w2,w41,w0,w3],[w18,w109,w0,w3,w8,w1],[w106,w0,w7,w8,w1,w5],[w48,w0,w39,w8,w1,w5],[w6,w48,w7,w4,w1,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 116) (nx := s27_x_4) (decHints s27_P 76 [4681509271560487161,3926054078120815,5664385911584460587,3110751066404221168,17806951511676129520,5264447350874282986,1071525478501282292,2493757286723037982,11723628642299490251,733808494150102941,237]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w13,w6,w48,w0,w7,w1],[w6,w194,w2,w0,w3,w1],[w32,w21,w7,w4,w1,w5],[w9,w21,w7,w4,w1,w5],[w6,w21,w7,w4,w1,w5],[w6,w21,w7,w4,w1],[w21,w0,w7,w4,w25,w5],[w19,w21,w0,w7,w4,w5],[w21,w0,w7,w66,w1,w5],[w89,w21,w0,w7,w1,w5],[w21,w0,w7,w4,w67,w5],[w107,w21,w0,w7,w4,w5],[w10,w0,w7,w94,w1,w5],[w207,w10,w0,w7,w4,w5],[w75,w10,w0,w7,w4,w1],[w10,w33,w7,w8,w1,w5],[w9,w10,w33,w7,w4,w5],[w6,w10,w33,w7,w4,w1],[w32,w10,w7,w8,w1,w5],[w32,w9,w10,w7,w4,w5],[w32,w6,w10,w7,w4,w1],[w27,w0,w7,w4,w1,w5],[w10,w0,w39,w4,w1,w5],[w27,w0,w7,w8,w1,w5],[w27,w0,w7,w1,w5],[w10,w0,w7,w8,w12,w5],[w9,w10,w0,w7,w8,w5],[w10,w0,w7,w8,w1,w29],[w6,w10,w0,w7,w8,w1],[w10,w0,w39,w8,w1,w5],[w57,w10,w0,w8,w1,w5],[w10,w0,w7,w90,w1,w5],[w13,w10,w0,w7,w1,w5],[w10,w0,w7,w8,w67,w5],[w107,w10,w0,w7,w8,w5],[w10,w0,w7,w4,w83,w5],[w10,w0,w7,w4,w55,w1],[w73,w0,w7,w1,w5],[w17,w10,w0,w7,w12,w5],[w17,w9,w10,w0,w7,w5],[w17,w6,w10,w0,w7,w1],[w10,w0,w7,w31,w1,w5],[w14,w10,w0,w7,w4,w1],[w10,w0,w7,w4,w12,w29],[w6,w10,w0,w7,w4,w12],[w10,w0,w7,w66,w12,w5],[w89,w10,w0,w7,w12,w5],[w10,w0,w7,w4,w195,w5],[w20,w10,w0,w7,w4,w5],[w10,w0,w289,w7,w4,w5],[w9,w10,w0,w7,w4,w29],[w9,w6,w10,w0,w7,w4],[w9,w10,w0,w7,w66,w5],[w89,w9,w10,w0,w7,w5],[w6,w208,w0,w7,w4,w1],[w23,w6,w10,w0,w7,w1],[w13,w6,w10,w0,w7,w1],[w20,w6,w10,w0,w7,w4],[w60,w6,w10,w0,w7,w4],[w6,w10,w0,w7,w4,w25],[w19,w6,w10,w0,w7,w4],[w68,w10,w0,w7,w4,w5],[w10,w0,w7,w4,w42],[w10,w0,w62,w7,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 116) (nx := s27_x_4) (decHints s27_P 152 [878003118753307695,13515114441893672047,17489288622177723122,8426345885287197558,16353818219779387423,5716460883720262384,5734475067353642168,15914610093048237834,13916117341371860720,286910571342719229,815139430675577935,3104101985143746623,864059046112984399,5762620430191165919,17667482744934101007,3398813913502457729,17334910352989291189,4895517260133954053,2518180243552805552,2736621920492581023,17302640611282056559,3392052501834625124,18220944866233094900,3885403188051811]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w9,w131,w7,w4,w1,w5],[w209,w0,w7,w8,w1,w5],[w6,w47,w0,w7,w8,w1],[w47,w0,w39,w8,w1,w5],[w47,w0,w7,w31,w1,w5],[w14,w47,w0,w7,w4,w1],[w6,w210,w0,w7,w4,w1],[w13,w6,w47,w0,w7,w1],[w32,w2,w33,w8,w1,w5],[w32,w6,w2,w33,w4,w1],[w75,w2,w0,w7,w94,w1],[w6,w2,w33,w7,w94,w1],[w6,w2,w0,w7,w94,w1],[w290,w2,w0,w7,w4,w1],[w75,w2,w33,w7,w8,w1],[w75,w50,w0,w7,w4,w1],[w291,w75,w2,w0,w7,w1],[w75,w2,w0,w7,w8,w1],[w6,w2,w33,w7,w8,w1],[w18,w33,w7,w8,w1,w5],[w2,w33,w39,w8,w1,w5],[w2,w33,w7,w31,w1,w5],[w14,w2,w33,w7,w4,w1],[w6,w50,w33,w7,w4,w1],[w127,w6,w2,w33,w4,w1],[w13,w6,w2,w33,w7,w1],[w32,w6,w2,w7,w8,w1],[w32,w18,w7,w8,w1,w5],[w32,w2,w39,w8,w1,w5],[w32,w2,w7,w31,w1,w5],[w32,w14,w2,w7,w4,w1],[w32,w6,w50,w7,w4,w1],[w32,w6,w2,w128,w4,w1],[w13,w32,w6,w2,w7,w1],[w6,w2,w0,w39,w4,w1],[w132,w0,w7,w8,w1,w5],[w18,w0,w7,w8,w1,w29],[w6,w18,w0,w7,w8,w1],[w18,w0,w7,w90,w1,w5],[w38,w0,w7,w8,w1,w5],[w38,w0,w7,w8,w5],[w6,w15,w0,w7,w8,w1],[w15,w0,w39,w1,w5],[w40,w15,w0,w7,w1,w5],[w76,w2,w0,w7,w1,w5],[w14,w2,w0,w7,w8,w1],[w2,w11,w7,w8,w1,w29],[w2,w0,w7,w77,w1,w5],[w2,w0,w7,w8,w1,w26],[w9,w2,w7,w8,w1,w29],[w6,w78,w0,w7,w8,w1],[w6,w50,w0,w7,w8,w1],[w6,w2,w0,w39,w8,w1],[w57,w6,w2,w0,w8,w1],[w2,w0,w39,w8,w1,w29],[w2,w0,w39,w61,w1,w5],[w2,w0,w39,w90,w1,w5],[w40,w57,w2,w0,w1,w5],[w292,w2,w0,w7,w1,w5],[w17,w14,w2,w0,w7,w1],[w17,w2,w0,w7,w1,w26],[w17,w6,w50,w0,w7,w1],[w2,w0,w7,w31,w1,w293],[w14,w2,w0,w7,w31,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 116) (nx := s27_x_4) (decHints s27_P 63 [11473813330911599872,13345840660666752913,10366191163604727474,387270004319133198,4539635224496683440,17489366518520108535,13383975893546778893,16308626225980156]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w2,w0,w7,w31,w1,w29],[w6,w2,w0,w7,w31,w1],[w2,w0,w7,w294,w1,w5],[w84,w14,w2,w0,w7,w1],[w14,w211,w0,w7,w4,w1],[w14,w212,w0,w7,w4,w1],[w110,w14,w2,w0,w7,w1],[w111,w14,w2,w0,w7,w1],[w95,w2,w0,w7,w4,w5],[w2,w11,w0,w7,w4,w42],[w2,w0,w7,w63,w1,w29],[w6,w2,w0,w7,w63,w1],[w2,w0,w7,w295,w1,w5],[w2,w0,w7,w158,w1,w26],[w133,w2,w0,w7,w1,w26],[w13,w6,w78,w0,w7,w1],[w6,w54,w0,w7,w4,w1],[w6,w54,w0,w7,w4],[w23,w6,w50,w0,w7,w1],[w13,w6,w50,w0,w7,w1],[w6,w213,w0,w7,w4,w1],[w13,w127,w2,w0,w7,w1],[w13,w2,w128,w0,w7,w1],[w6,w2,w0,w7,w296,w1],[w23,w20,w2,w0,w7,w1],[w23,w2,w35,w0,w7,w1],[w6,w2,w0,w126,w4,w1],[w13,w6,w59,w0,w7,w1],[w13,w6,w79,w0,w7,w1],[w13,w6,w2,w0,w156,w1],[w13,w6,w2,w0,w126,w1],[w159,w6,w2,w0,w7,w1],[w6,w2,w0,w7,w134,w1],[w6,w2,w0,w7,w130,w1],[w56,w2,w0,w7,w4,w1],[w2,w135,w0,w7,w4,w1],[w2,w0,w7,w297,w4,w1],[w298,w2,w0,w7,w1,w5],[w299,w2,w0,w7,w4,w1],[w160,w2,w0,w7,w4,w1],[w2,w0,w7,w4,w1,w58],[w161,w2,w0,w7,w4,w1],[w14,w2,w0,w80,w4,w1],[w2,w0,w80,w4,w1,w26],[w6,w2,w51,w3,w8,w1],[w17,w6,w2,w51,w3,w1],[w14,w2,w51,w3,w4,w1],[w23,w6,w2,w51,w3,w1],[w13,w6,w2,w51,w3,w1],[w6,w2,w51,w3,w214,w1],[w215,w6,w2,w51,w3,w1],[w2,w300,w162,w0,w3,w1],[w301,w2,w162,w0,w3,w1],[w23,w6,w21,w2,w3,w1],[w13,w6,w21,w2,w3,w1],[w20,w6,w21,w2,w3,w4],[w60,w6,w21,w2,w3,w4],[w6,w21,w3,w7,w4,w1],[w6,w21,w2,w3,w4,w25],[w19,w6,w21,w2,w3,w4],[w68,w21,w2,w3,w4,w5],[w21,w2,w0,w3,w4,w42],[w6,w2,w0,w69,w8,w1],[w2,w0,w302,w8,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 116) (nx := s27_x_4) (decHints s27_P 57 [9195777529899384431,4546366780513067696,14638949969417400872,4034578062232895151,12630337731602805343,5007831215644426142,17969228313456407711,8008930064930561842,8429084170963100150,10613807]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w2,w0,w69,w31,w1,w5],[w14,w2,w0,w69,w4,w1],[w13,w6,w2,w0,w69,w1],[w112,w2,w0,w3,w303,w5],[w112,w2,w0,w216,w3,w5],[w217,w2,w0,w3,w1,w5],[w2,w0,w304,w3,w1,w5],[w112,w2,w0,w3,w1,w29],[w112,w6,w2,w0,w3,w1],[w305,w2,w0,w3,w1,w5],[w14,w2,w0,w3,w113,w1],[w217,w6,w2,w0,w3,w1],[w15,w27,w0,w3,w1,w5],[w27,w2,w0,w93,w1,w5],[w30,w27,w2,w0,w1,w5],[w306,w27,w2,w0,w1,w5],[w307,w27,w2,w0,w1,w5],[w27,w2,w38,w0,w3,w5],[w308,w2,w0,w3,w1,w5],[w2,w309,w0,w3,w1,w5],[w27,w0,w3,w7,w1,w5],[w27,w2,w0,w3,w12,w5],[w9,w27,w2,w0,w3,w5],[w27,w2,w0,w3,w1,w29],[w6,w27,w2,w0,w3,w1],[w27,w2,w0,w3,w67,w5],[w107,w27,w2,w0,w3,w5],[w9,w10,w2,w3,w8,w29],[w2,w310,w0,w8,w1,w5],[w2,w73,w0,w3,w12,w5],[w9,w2,w73,w0,w3,w5],[w6,w2,w73,w0,w3,w1],[w6,w2,w196,w0,w3,w1],[w23,w20,w10,w2,w0,w3],[w6,w2,w152,w0,w3,w1],[w56,w10,w2,w0,w3,w4],[w10,w2,w0,w3,w4,w58],[w311,w218,w2,w0,w3,w1],[w2,w114,w3,w8,w1,w29],[w312,w129,w2,w0,w3,w1],[w313,w129,w2,w0,w3,w1],[w6,w2,w0,w115,w8,w1],[w2,w0,w314,w8,w1,w5],[w13,w6,w2,w0,w115,w1],[w36,w38,w0,w3,w8,w5],[w36,w9,w2,w3,w8,w29],[w315,w2,w0,w8,w1,w5],[w23,w154,w2,w0,w3,w1],[w23,w155,w2,w0,w3,w1],[w36,w23,w20,w2,w0,w3],[w316,w219,w2,w0,w3,w1],[w14,w18,w0,w3,w4,w1],[w18,w0,w3,w4,w1,w26],[w14,w15,w0,w3,w4,w1],[w15,w0,w3,w4,w1,w26],[w30,w14,w2,w0,w4,w1],[w30,w2,w0,w4,w1,w26],[w6,w2,w0,w70,w8,w1],[w6,w15,w18,w0,w3,w1],[w6,w28,w18,w0,w8,w1],[w132,w0,w70,w8,w1,w5],[w18,w33,w70,w8,w1,w5],[w317,w18,w70,w8,w1,w5],[w18,w0,w70,w8,w1,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 116) (nx := s27_x_4) (decHints s27_P 43 [18041175951761677817,18108831779627097873,18252922148115349251,1438477821037109220,17689882004137701951,2251974799098073885,18057854636231971834,2270352327081847]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_5 : List (List Nat) := [[w6,w18,w0,w70,w8,w1],[w18,w0,w70,w90,w1,w5],[w76,w18,w0,w3,w1,w5],[w14,w18,w0,w3,w8,w1],[w18,w11,w3,w8,w1,w29],[w18,w0,w3,w77,w1,w5],[w18,w0,w3,w8,w1,w26],[w9,w18,w3,w8,w1,w29],[w6,w318,w18,w0,w8,w1],[w6,w2,w0,w3,w8,w96],[w6,w2,w38,w0,w3,w8],[w6,w28,w15,w0,w8,w1],[w40,w28,w15,w0,w1,w5],[w57,w38,w0,w8,w1,w5],[w57,w38,w0,w8,w5],[w57,w6,w15,w0,w8,w1],[w40,w57,w15,w0,w1,w5],[w38,w0,w3,w8,w96,w5],[w6,w15,w0,w3,w8,w96],[w40,w15,w38,w0,w3,w5],[w15,w27,w38,w0,w3,w5],[w6,w15,w38,w0,w3,w8],[w76,w15,w0,w3,w1,w5],[w14,w15,w0,w3,w8,w1],[w15,w11,w3,w8,w1,w29],[w15,w0,w3,w77,w1,w5],[w15,w0,w3,w8,w1,w26],[w9,w15,w3,w8,w1,w29],[w40,w9,w15,w0,w3,w5],[w6,w220,w15,w0,w8,w1],[w40,w6,w15,w0,w3,w1],[w15,w0,w3,w1,w221,w5],[w40,w220,w15,w0,w1,w5],[w40,w15,w0,w3,w1,w29],[w40,w15,w0,w3,w67,w5],[w76,w2,w0,w93,w1,w5],[w30,w76,w2,w0,w1,w5],[w76,w28,w2,w0,w1,w5],[w319,w14,w2,w0,w3,w1],[w14,w28,w2,w0,w8,w1],[w14,w2,w0,w93,w8,w1],[w30,w14,w2,w0,w8,w1],[w30,w2,w11,w8,w1,w29],[w2,w0,w93,w77,w1,w5],[w30,w2,w0,w77,w1,w5],[w28,w2,w0,w77,w1,w5],[w28,w2,w0,w8,w1,w26],[w2,w0,w93,w8,w1,w26],[w30,w2,w0,w8,w1,w26],[w2,w0,w3,w320,w1,w26],[w30,w9,w2,w8,w1,w29],[w40,w30,w9,w2,w0,w5],[w9,w2,w3,w61,w8,w29],[w40,w9,w2,w3,w8,w29],[w6,w2,w0,w163,w8,w1],[w6,w2,w197,w0,w3,w1],[w6,w2,w54,w0,w3,w8],[w164,w6,w2,w0,w3,w8],[w6,w2,w0,w165,w8,w1],[w6,w2,w0,w3,w321,w1],[w322,w6,w2,w0,w3,w1],[w6,w2,w166,w0,w8,w1],[w40,w30,w6,w2,w0,w1],[w40,w2,w166,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_5 : LevelN true s27_T 5 s27_d_5_5 := levelStep_fast (nl := 116) (nx := s27_x_4) (decHints s27_P 48 [17355766817593881695,4601553288595243189,17739568550277394442,18032168791209746355,4552228804005572531,986160517254951420,15488617732604112091]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_6 : List (List Nat) := [[w30,w323,w0,w8,w1,w5],[w40,w30,w2,w0,w222,w5],[w30,w2,w0,w1,w221,w5],[w40,w30,w2,w0,w1,w29],[w40,w30,w2,w0,w67,w5],[w324,w14,w2,w0,w3,w1],[w17,w14,w28,w2,w0,w1],[w2,w0,w325,w3,w1,w26],[w17,w28,w2,w0,w1,w26],[w6,w2,w198,w0,w3,w1],[w6,w2,w0,w326,w3,w1],[w6,w2,w0,w3,w327,w1],[w28,w0,w116,w31,w1,w5],[w14,w28,w0,w116,w4,w1],[w2,w0,w167,w31,w1,w5],[w14,w2,w0,w167,w4,w1],[w85,w28,w0,w31,w1,w5],[w85,w84,w28,w0,w1,w5],[w85,w14,w28,w0,w4,w1],[w14,w28,w2,w0,w31,w1],[w6,w28,w2,w0,w31,w1],[w84,w14,w28,w2,w0,w1],[w110,w20,w2,w11,w0,w3],[w328,w2,w11,w0,w3,w4],[w14,w2,w0,w329,w4,w1],[w330,w14,w2,w0,w3,w1],[w14,w2,w54,w0,w3,w4],[w14,w2,w0,w331,w4,w1],[w14,w2,w0,w3,w332,w1],[w110,w14,w28,w2,w0,w1],[w111,w14,w28,w2,w0,w1],[w95,w28,w2,w0,w4,w5],[w95,w2,w0,w3,w66,w5],[w89,w95,w2,w0,w3,w5],[w6,w2,w0,w3,w201,w1],[w23,w20,w2,w11,w0,w3],[w6,w2,w0,w333,w3,w1],[w6,w2,w334,w0,w3,w4],[w56,w2,w11,w0,w3,w4],[w28,w2,w11,w0,w4,w42],[w2,w11,w0,w3,w4,w58],[w2,w11,w3,w4,w42,w58],[w223,w2,w11,w3,w4,w42],[w23,w2,w35,w0,w3,w12],[w6,w202,w2,w0,w3,w4],[w6,w28,w2,w0,w63,w1],[w2,w0,w335,w4,w1,w26],[w336,w2,w0,w3,w1,w26],[w2,w0,w337,w4,w1,w26],[w2,w0,w3,w338,w1,w26],[w28,w2,w0,w158,w1,w26],[w133,w28,w2,w0,w1,w26],[w203,w6,w2,w0,w3,w1],[w22,w23,w20,w2,w0,w3],[w339,w6,w2,w0,w3,w1],[w340,w0,w3,w4,w1,w5],[w23,w9,w2,w35,w0,w3],[w13,w6,w2,w0,w163,w1],[w6,w341,w0,w3,w4,w1],[w6,w2,w199,w0,w3,w1],[w13,w6,w2,w54,w0,w3],[w164,w13,w6,w2,w0,w3],[w6,w2,w54,w3,w4,w200],[w6,w21,w2,w54,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_6 : LevelN true s27_T 5 s27_d_5_6 := levelStep_fast (nl := 116) (nx := s27_x_4) (decHints s27_P 36 [8017461829225282992,4322680818360192510,13824640938172150852,6897257878501967348,11315287326836768588,8647039]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_7 : List (List Nat) := [[w13,w6,w2,w0,w165,w1],[w23,w20,w2,w0,w3,w65],[w23,w20,w2,w35,w0,w3],[w23,w20,w2,w3,w1,w153],[w23,w20,w28,w2,w0,w1],[w6,w2,w0,w342,w3,w1],[w6,w2,w0,w3,w224,w1],[w2,w35,w0,w3,w224,w1],[w23,w28,w2,w35,w0,w1],[w6,w79,w59,w0,w3,w1],[w13,w6,w28,w59,w0,w1],[w13,w6,w2,w105,w0,w3],[w225,w13,w6,w2,w0,w3],[w6,w59,w0,w3,w1,w168],[w13,w6,w59,w0,w156,w1],[w13,w6,w343,w59,w0,w1],[w13,w6,w105,w59,w0,w3],[w225,w13,w6,w59,w0,w3],[w13,w6,w2,w0,w226,w1],[w13,w6,w28,w79,w0,w1],[w13,w6,w79,w0,w226,w1],[w13,w6,w344,w79,w0,w1],[w6,w2,w0,w169,w1,w168],[w13,w6,w345,w2,w0,w1],[w6,w2,w346,w0,w3,w4],[w159,w6,w28,w2,w0,w1],[w6,w28,w2,w0,w134,w1],[w56,w2,w35,w0,w3,w4],[w56,w2,w3,w4,w1,w58],[w56,w28,w2,w0,w4,w1],[w28,w2,w135,w0,w4,w1],[w160,w28,w2,w0,w4,w1],[w227,w0,w3,w4,w1,w42],[w28,w2,w0,w4,w1,w58],[w227,w0,w3,w4,w1,w58],[w347,w0,w3,w4,w1,w58],[w2,w0,w348,w4,w1,w58],[w349,w2,w0,w4,w1,w58],[w161,w28,w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_7 : LevelN true s27_T 5 s27_d_5_7 := levelStep_fast (nl := 116) (nx := s27_x_4) (decHints s27_P 22 [13817340516605324281,17960247137819810263,17986658904214847346,2798317200208141]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := (((s27_d_5_0 ++ s27_d_5_1) ++ (s27_d_5_2 ++ s27_d_5_3)) ++ ((s27_d_5_4 ++ s27_d_5_5) ++ (s27_d_5_6 ++ s27_d_5_7)))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append (LevelN_append s27_l_5_0 s27_l_5_1) (LevelN_append s27_l_5_2 s27_l_5_3)) (LevelN_append (LevelN_append s27_l_5_4 s27_l_5_5) (LevelN_append s27_l_5_6 s27_l_5_7)))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 487 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w2,w0,w91,w8,w1,w5],[w2,w0,w91,w4,w1,w12,w5],[w9,w2,w0,w91,w4,w1,w5],[w6,w2,w0,w91,w4,w1],[w2,w0,w3,w136,w1,w12,w5],[w9,w2,w0,w3,w136,w1,w5],[w6,w2,w0,w3,w136,w1],[w49,w0,w7,w4,w1,w5],[w49,w2,w0,w3,w8,w1,w5],[w17,w49,w2,w0,w3,w1,w5],[w6,w49,w2,w0,w3,w4,w1],[w157,w43,w2,w0,w3,w1],[w43,w2,w0,w3,w4,w350,w1],[w228,w43,w2,w0,w3,w4,w1],[w228,w43,w2,w0,w3,w1],[w149,w43,w2,w0,w3,w4,w1],[w43,w2,w0,w3,w4,w1,w351],[w352,w43,w2,w0,w3,w4,w1],[w43,w150,w2,w0,w3,w4,w1],[w43,w2,w0,w3,w4,w8,w1],[w43,w2,w0,w3,w8,w1],[w17,w43,w2,w0,w3,w1],[w43,w2,w0,w3,w4,w1,w12],[w9,w43,w2,w0,w3,w4,w1],[w43,w2,w0,w3,w4,w1,w25],[w19,w43,w2,w0,w3,w4,w1],[w353,w0,w3,w4,w1,w5],[w32,w24,w0,w7,w4,w1,w5],[w24,w0,w7,w4,w8,w1,w5],[w24,w0,w7,w8,w1,w5],[w17,w24,w0,w7,w1,w5],[w24,w0,w7,w4,w1,w12,w5],[w9,w24,w0,w7,w4,w1,w5],[w6,w24,w0,w7,w4,w1],[w24,w0,w74,w7,w4,w1,w5],[w92,w24,w0,w7,w4,w1,w5],[w24,w0,w7,w4,w1,w25,w5],[w19,w24,w0,w7,w4,w1,w5],[w15,w24,w0,w3,w8,w1,w5],[w30,w24,w2,w0,w8,w1,w5],[w2,w106,w0,w3,w1,w5],[w204,w2,w0,w3,w4,w1,w5],[w2,w205,w0,w3,w4,w1,w5],[w117,w6,w24,w0,w3,w4,w1],[w23,w6,w24,w2,w0,w3,w1],[w13,w6,w24,w2,w0,w3,w1],[w206,w2,w0,w3,w4,w1,w5],[w24,w2,w0,w3,w4,w1,w42],[w354,w2,w0,w3,w4,w1,w5],[w18,w0,w44,w3,w8,w1,w5],[w6,w2,w0,w44,w3,w8,w1],[w2,w0,w97,w3,w8,w1,w5],[w355,w2,w0,w3,w4,w1,w5],[w2,w0,w44,w3,w31,w1,w5],[w14,w2,w0,w44,w3,w4,w1],[w6,w2,w44,w3,w4,w1,w12],[w2,w0,w97,w3,w4,w12,w5],[w2,w0,w356,w3,w4,w1,w5],[w2,w0,w44,w3,w63,w1,w5],[w2,w0,w44,w3,w4,w1,w26],[w22,w6,w2,w44,w3,w4,w1],[w9,w2,w0,w97,w3,w4,w5],[w6,w50,w0,w44,w3,w4,w1],[w13,w6,w2,w0,w44,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 278 [1300966965726833408,2860827791426988432,309535500023544726,16209358998650097136,10448086389197288463,1147820840896821775,2283883276827095284,13599515876704512955,13411965013392020988,16114457798569079291,3437073553439259168,13133828551007681468,8051139049562026492,13527524354756956916,7063536429322455876,16929034500270213920,3132367615034735,3098514961622503211,17302679078133198747,12108024630431588,3116757780590029552,17506303378085261102,1021123105691674959,1005194606372110095,17537595226145230674,10360799103244292621,4970197220808990509,16128226994482956720,18841257028745232,18315953230249947323,17374644580234227844,13545419410283069361,5726209260339051419,17659445497381319093,18235206539905683432,144096074091355]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w6,w2,w0,w97,w3,w4,w1],[w2,w0,w97,w3,w357,w1,w5],[w2,w0,w52,w8,w1,w5],[w2,w11,w0,w52,w4,w1,w5],[w2,w0,w52,w4,w1,w12,w5],[w22,w2,w0,w52,w4,w1,w5],[w9,w2,w0,w52,w4,w1,w5],[w6,w2,w0,w52,w4,w1],[w2,w0,w64,w3,w8,w1,w5],[w17,w2,w0,w64,w3,w1,w5],[w2,w0,w64,w3,w4,w12,w5],[w9,w2,w0,w64,w3,w4,w5],[w6,w2,w0,w64,w3,w4,w1],[w2,w0,w64,w3,w4,w25,w5],[w19,w2,w0,w64,w3,w4,w5],[w34,w15,w0,w3,w8,w1,w5],[w34,w6,w2,w0,w3,w8,w1],[w30,w34,w2,w0,w8,w1,w5],[w34,w2,w0,w3,w4,w55,w1],[w34,w17,w6,w2,w0,w3,w1],[w34,w2,w0,w3,w31,w1,w5],[w34,w14,w2,w0,w3,w4,w1],[w34,w2,w0,w3,w63,w1,w5],[w34,w2,w0,w3,w4,w1,w26],[w34,w6,w78,w0,w3,w4,w1],[w34,w23,w6,w2,w0,w3,w1],[w13,w34,w6,w2,w0,w3,w1],[w2,w0,w358,w3,w4,w1,w5],[w34,w2,w0,w3,w4,w1,w42],[w359,w2,w0,w3,w4,w1,w5],[w2,w0,w3,w137,w1,w12,w5],[w9,w2,w0,w3,w137,w1,w5],[w6,w2,w0,w3,w137,w1],[w2,w0,w3,w8,w108,w5],[w6,w2,w0,w3,w4,w108],[w41,w0,w7,w4,w1,w5],[w2,w41,w0,w3,w8,w1,w5],[w2,w41,w0,w3,w4,w12,w5],[w9,w2,w41,w0,w3,w4,w5],[w6,w2,w41,w0,w3,w4,w1],[w41,w0,w7,w4,w5],[w2,w41,w0,w3,w8,w5],[w6,w2,w41,w0,w3,w4],[w2,w109,w0,w3,w8,w1],[w2,w109,w0,w3,w4,w1,w12],[w9,w2,w109,w0,w3,w4,w1],[w48,w0,w7,w8,w1,w5],[w48,w0,w7,w4,w1,w12,w5],[w9,w48,w0,w7,w4,w1,w5],[w6,w48,w0,w7,w4,w1],[w2,w106,w0,w3,w8,w1,w5],[w48,w18,w0,w3,w8,w1,w5],[w6,w48,w2,w3,w4,w1,w12],[w86,w6,w48,w0,w3,w4,w1],[w13,w6,w48,w2,w0,w3,w1],[w21,w0,w7,w4,w1,w5],[w10,w33,w0,w7,w4,w1,w5],[w32,w10,w0,w7,w4,w1,w5],[w10,w0,w7,w4,w8,w1,w5],[w10,w0,w7,w8,w1,w5],[w37,w10,w0,w7,w4,w1,w5],[w17,w10,w0,w7,w1,w5],[w10,w11,w0,w7,w4,w1,w5],[w10,w0,w7,w4,w12,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 410 [11576133449927625563,17441402978132293888,8876864186006569940,4268140496812581467,134909028638914482,11572857978183748212,13674333343298621663,1149821018801691983,18194513897501460219,134919000489180179,554580611338355236,3006638762789763312,17573102259752139954,6857046178583982131,4896872070000045568,17667387434088134943,1582417264179686289,17294576874599358464,11214075222378348565,2492445665729913499,11188078846159512639,18117699837488005275,3115929500591849538,9580616127667846955,15128384966202947135,16301688332812798754,7202015232387909106,5907041579838140715,4895600191809650575,11471528033349072447,14335132590806116337,3099235972246612787,17501748322756132907,17680927566674668403,12963316445264125794,572791659187401394,17520143785550672255,10661813861920857909,14609058992252536819,1038998965803201213,15746651489957023,16114441462658496607,2159053657942126897,12352075383312604995,42766668841035647,68313448227800752,18032274349648637952,3080660000041344897,17888543739714124863,12370317219306606272,14264236874285708223,703359]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w9,w10,w0,w7,w4,w1,w5],[w9,w10,w0,w7,w4,w5],[w6,w10,w0,w7,w4,w1],[w10,w0,w7,w4,w25,w5],[w19,w10,w0,w7,w4,w1,w5],[w19,w10,w0,w7,w4,w5],[w131,w0,w7,w4,w1,w5],[w47,w0,w7,w8,w1,w5],[w47,w11,w0,w7,w4,w1,w5],[w9,w47,w0,w7,w4,w1,w5],[w6,w47,w0,w7,w4,w1],[w32,w2,w33,w0,w4,w1,w5],[w2,w33,w0,w7,w94,w1,w5],[w2,w0,w7,w94,w1,w5],[w2,w360,w0,w7,w4,w1,w5],[w207,w2,w0,w7,w4,w1,w5],[w75,w2,w33,w0,w7,w4,w1],[w75,w2,w0,w7,w4,w1],[w2,w33,w0,w7,w8,w1,w5],[w2,w33,w7,w8,w1,w5],[w2,w33,w11,w7,w4,w1,w5],[w9,w2,w33,w7,w4,w1,w5],[w6,w2,w33,w0,w7,w4,w1],[w6,w2,w33,w7,w4,w1],[w361,w2,w0,w7,w4,w1,w5],[w2,w0,w362,w7,w4,w1,w5],[w32,w2,w0,w7,w8,w1,w5],[w32,w2,w7,w8,w1,w5],[w32,w2,w11,w7,w4,w1,w5],[w32,w9,w2,w7,w4,w1,w5],[w32,w6,w2,w0,w7,w4,w1],[w32,w6,w2,w7,w4,w1],[w6,w2,w0,w7,w4,w8,w1],[w2,w0,w39,w4,w1,w5],[w2,w0,w7,w4,w61,w1,w5],[w18,w0,w7,w8,w1,w5],[w15,w0,w7,w8,w1,w5],[w2,w11,w0,w7,w8,w1,w5],[w2,w0,w7,w8,w1,w12,w5],[w22,w2,w0,w7,w8,w1,w5],[w9,w2,w0,w7,w8,w1,w5],[w6,w2,w0,w7,w8,w1],[w2,w0,w39,w7,w8,w1,w5],[w2,w0,w39,w8,w1,w5],[w57,w2,w0,w8,w1,w5],[w2,w0,w74,w7,w8,w1,w5],[w92,w2,w0,w7,w8,w1,w5],[w2,w0,w7,w61,w8,w1,w5],[w40,w2,w0,w7,w8,w1,w5],[w2,w0,w7,w4,w83,w1,w5],[w2,w0,w7,w4,w55,w1],[w37,w6,w2,w0,w7,w4,w1],[w17,w2,w11,w0,w7,w1,w5],[w17,w2,w0,w7,w1,w12,w5],[w22,w17,w2,w0,w7,w1,w5],[w17,w9,w2,w0,w7,w1,w5],[w17,w6,w2,w0,w7,w1],[w363,w2,w0,w7,w4,w1,w5],[w2,w11,w0,w7,w31,w1,w5],[w2,w0,w7,w31,w1,w5],[w84,w2,w11,w0,w7,w1,w5],[w9,w2,w11,w0,w7,w4,w5],[w14,w2,w11,w0,w7,w4,w1],[w14,w2,w0,w7,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 630 [12875791961628819248,14030612090940410554,12442482658280389322,17852187530571937855,2718414492973711218,12877374407986621426,13420972472672630197,4585219945288312245,16428709056235951098,990792897020556639,12321863421778689963,66059274957798848,2270374691130317040,17355751595238712052,194183494452019073,3108204107730694707,16171026166973640736,11212555756311738801,10305232044956789552,5259274326730734274,12938598029295071922,193742693104026156,12682184211669055744,18088177908664418063,1593697784614828432,11069603977778655024,16110417875056929439,7052391271891121249,17681659421646662549,8511222754327656947,18059311364545976304,544769494456766715,440774606042376255,3126024987516882729,2459736574558080242,5416024468844651135,17577587771357466547,14928886578623330809,4391177874028330753,2535292649346204879,17523263929943978063,16111010993129071108,7852348874213696881,9151319617173477106,1130420784310844165,955008771703156793,8153299081295536,8205554104936198623,14915929331185946554,18424465742027070712,196392275066683564,13285381535026880159,17775968287129513990,11069742317899472789,11513998702028174607,17986145372586615293,297996517345309,1131880661421719487,2160267648237768944,12114102459714879251,16139696128332956127,140140432839392385,18125010478921879472,16725805722616041647,17775910167958455984,15842303579901702076,13347327477842491519,16130489504607829439,1084979382846619521,11195668229611453872,17725246283286418703,13420687148955982811,194411595318999452,13631036221482504671,17766553175017126845,16093927679641714748,10511360860159456913,4115712483819435191,13371714548645990879,12879047949197112243,14949972328127386578,66603437300]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w2,w11,w0,w7,w4,w12,w5],[w6,w2,w11,w0,w7,w4,w1],[w2,w11,w0,w7,w4,w25,w5],[w19,w2,w11,w0,w7,w4,w5],[w6,w2,w0,w7,w4,w1,w12],[w2,w0,w74,w7,w4,w12,w5],[w2,w0,w147,w7,w4,w1,w5],[w2,w0,w364,w7,w4,w1,w5],[w2,w0,w7,w63,w1,w5],[w2,w0,w7,w4,w1,w26],[w22,w9,w2,w0,w7,w4,w5],[w22,w6,w2,w0,w7,w4,w1],[w22,w19,w2,w0,w7,w4,w5],[w9,w138,w0,w7,w4,w1,w5],[w9,w170,w0,w7,w4,w1,w5],[w2,w365,w0,w7,w4,w1,w5],[w9,w6,w2,w0,w7,w4,w1],[w9,w2,w0,w74,w7,w4,w5],[w92,w9,w2,w0,w7,w4,w5],[w6,w78,w0,w7,w4,w1],[w6,w50,w0,w7,w4,w1],[w127,w6,w2,w0,w7,w4,w1],[w6,w2,w128,w0,w7,w4,w1],[w23,w6,w2,w0,w7,w1],[w6,w2,w0,w7,w4,w229,w1],[w13,w6,w2,w0,w7,w4,w1],[w13,w6,w2,w0,w7,w1],[w20,w6,w2,w0,w7,w4,w1],[w6,w2,w0,w7,w4,w1,w65],[w60,w6,w2,w0,w7,w4,w1],[w6,w2,w35,w0,w7,w4,w1],[w6,w2,w0,w74,w7,w4,w1],[w92,w6,w2,w0,w7,w4,w1],[w6,w2,w0,w7,w4,w1,w25],[w19,w6,w2,w0,w7,w4,w1],[w2,w0,w7,w366,w4,w1,w5],[w367,w2,w0,w7,w4,w1,w5],[w2,w0,w74,w7,w130,w1,w5],[w2,w0,w7,w130,w1,w5],[w2,w0,w368,w7,w4,w1,w5],[w2,w369,w0,w7,w4,w1,w5],[w2,w120,w0,w7,w4,w1,w5],[w68,w2,w0,w7,w4,w1,w5],[w2,w0,w7,w4,w1,w42],[w2,w0,w62,w7,w4,w1,w5],[w2,w121,w0,w7,w4,w1,w5],[w370,w2,w0,w3,w4,w1,w5],[w371,w2,w0,w3,w4,w1],[w372,w2,w0,w3,w4,w1,w5],[w2,w0,w216,w3,w4,w1,w5],[w230,w6,w2,w0,w3,w4,w1],[w373,w2,w0,w3,w4,w1,w5],[w14,w2,w0,w3,w4,w81,w1],[w2,w0,w3,w4,w139,w12,w5],[w2,w0,w3,w4,w374,w1,w5],[w2,w0,w3,w4,w375,w1,w5],[w2,w0,w3,w4,w81,w1,w26],[w2,w376,w0,w3,w4,w1,w5],[w9,w2,w0,w3,w4,w139,w5],[w377,w6,w2,w0,w3,w4,w1],[w6,w2,w378,w0,w3,w4,w1],[w6,w2,w0,w3,w4,w139,w1],[w2,w0,w3,w4,w379,w1,w5],[w2,w11,w0,w80,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 319 [17450064330993295147,17354935559503042845,12901320190024105793,2288376935030656948,10511376370096585404,18090725696065904127,4253964303271177136,10511166363402362683,13400775107308616396,2644504724374569458,3251329322040373083,4268043226773965614,2172320375669387810,2159091051026759631,1034478873484602234,17542047996864668127,11664079845045788665,2575249377433095417,10740968355203768123,11664265419261546393,18276134822025739702,17986456345001053170,11069462914039919184,2159925769327845855,11664105460213079835,10735070643526433175,2158508158963403887,17604816525954506710,4259834763038149149,15716988339268482482,16078894902076633691,12816992692734760369,70654513892808695,5827529403599949747,1004578694495141894,6565678276394594405,12817028489672852377,219464579184308282,14832886570683144944,12324376069317319643,12817152013518896043,10305357014198983420,13668951788721541041,4811839337580442033,6848640328506984203,4136221547780941]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w2,w0,w80,w4,w1,w12,w5],[w22,w2,w0,w80,w4,w1,w5],[w9,w2,w0,w80,w4,w1,w5],[w6,w2,w0,w80,w4,w1],[w16,w14,w2,w0,w3,w4,w1],[w16,w2,w0,w3,w4,w1,w26],[w2,w0,w51,w3,w8,w1,w5],[w17,w2,w0,w51,w3,w1,w5],[w2,w11,w51,w3,w4,w1,w5],[w9,w2,w51,w3,w4,w1,w5],[w6,w2,w0,w51,w3,w4,w1],[w6,w2,w51,w3,w4,w1],[w2,w0,w51,w3,w214,w1,w5],[w215,w2,w0,w51,w3,w1,w5],[w2,w162,w0,w3,w4,w1],[w9,w21,w2,w3,w4,w1,w5],[w6,w21,w2,w3,w4,w1],[w21,w2,w0,w3,w4,w25,w5],[w19,w21,w2,w0,w3,w4,w5],[w2,w0,w69,w8,w1,w5],[w2,w11,w0,w69,w4,w1,w5],[w9,w2,w0,w69,w4,w1,w5],[w6,w2,w0,w69,w4,w1],[w112,w2,w0,w3,w1,w5],[w2,w11,w0,w3,w113,w1,w5],[w9,w2,w0,w3,w113,w1,w5],[w6,w2,w0,w3,w113,w1],[w27,w2,w0,w3,w4,w1,w5],[w27,w2,w0,w3,w8,w1,w5],[w27,w2,w0,w3,w1,w5],[w15,w10,w0,w3,w8,w1,w5],[w10,w2,w0,w3,w8,w12,w5],[w9,w10,w2,w0,w3,w8,w5],[w6,w10,w2,w0,w3,w8,w1],[w30,w10,w2,w0,w8,w1,w5],[w2,w380,w0,w3,w4,w1,w5],[w10,w2,w0,w3,w4,w83,w5],[w10,w2,w0,w3,w4,w55,w1],[w2,w73,w0,w3,w1,w5],[w17,w10,w2,w0,w3,w12,w5],[w17,w9,w10,w2,w0,w3,w5],[w17,w6,w10,w2,w0,w3,w1],[w10,w2,w0,w3,w31,w1,w5],[w14,w10,w2,w0,w3,w4,w1],[w6,w10,w2,w0,w3,w4,w12],[w9,w10,w138,w0,w3,w4,w5],[w9,w6,w10,w2,w0,w3,w4],[w6,w2,w208,w0,w3,w4,w1],[w381,w6,w2,w0,w3,w4,w1],[w23,w6,w10,w2,w0,w3,w1],[w13,w6,w10,w2,w0,w3,w1],[w20,w6,w10,w2,w0,w3,w4],[w60,w6,w10,w2,w0,w3,w4],[w6,w10,w2,w0,w3,w4,w25],[w19,w6,w10,w2,w0,w3,w4],[w68,w10,w2,w0,w3,w4,w5],[w10,w2,w0,w3,w4,w42],[w10,w2,w0,w62,w3,w4,w5],[w18,w0,w3,w8,w1,w98,w5],[w171,w2,w0,w3,w8,w1,w5],[w6,w2,w0,w3,w8,w1,w98],[w2,w0,w3,w382,w8,w1,w5],[w218,w2,w0,w3,w4,w1],[w171,w6,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 328 [12948052488583246337,18094887015637029043,13970009299475102479,2157437386293517809,16085764892966259484,13969985852872701121,2157623849995141366,17852795705389439852,17763619660804557853,16121793728911219741,5043400322775411905,17364787243245329243,15123065687071907669,750694845721751409,17985755260694683536,10530266752672091421,1814139157429539295,11321478618560667121,13627311994724602335,16105714295263515103,863879655311212241,8668053595520457563,7730974805826240257,14042750433562255839,17573572923407333052,7934768468967837213,13213436091072766431,2160005845992208054,16275954206515519406,16073523861138578941,16071200402984190177,873135248363616993,18222090805876432374,16275756576364683169,9169851760021806274,15767103471718232072,2160270907549883898,16082901765458865471,16087968237030343409,15335284101602697665,15122914658554736667,4570097592085378005,2356615955430438445,12629485195323330783,11249415458243157490,18073146454593764793,13577541414423579677,16095616575656111039,14708176256924122049,9173482656654816671,9159742096360464205,17379203825867477471,15914275005508033821,12523575758948206844,12514883785868243423,1953154973936226252,7018680278987]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_5 : List (List Nat) := [[w13,w6,w2,w0,w3,w1,w98],[w383,w6,w2,w0,w3,w4,w1],[w6,w2,w384,w0,w3,w4,w1],[w2,w0,w114,w3,w8,w1,w5],[w17,w2,w0,w114,w3,w1,w5],[w6,w2,w0,w114,w3,w4,w1],[w129,w2,w0,w3,w4,w1],[w19,w2,w231,w0,w3,w4,w5],[w2,w0,w115,w8,w1,w5],[w6,w2,w0,w115,w4,w1],[w2,w0,w3,w4,w232,w1,w5],[w2,w0,w3,w232,w8,w1,w5],[w36,w15,w0,w3,w8,w1,w5],[w36,w9,w2,w0,w3,w8,w5],[w36,w6,w2,w0,w3,w8,w1],[w36,w30,w2,w0,w8,w1,w5],[w385,w2,w0,w3,w4,w1,w5],[w36,w2,w0,w3,w4,w83,w5],[w36,w2,w0,w3,w4,w55,w1],[w36,w17,w9,w2,w0,w3,w5],[w36,w17,w6,w2,w0,w3,w1],[w9,w386,w2,w0,w3,w4,w5],[w36,w9,w6,w2,w0,w3,w4],[w6,w154,w2,w0,w3,w4,w1],[w155,w6,w2,w0,w3,w4,w1],[w36,w23,w6,w2,w0,w3,w1],[w36,w13,w6,w2,w0,w3,w1],[w36,w20,w6,w2,w0,w3,w4],[w36,w19,w6,w2,w0,w3,w4],[w36,w2,w0,w62,w3,w4,w5],[w2,w0,w118,w3,w8,w1,w5],[w2,w11,w118,w3,w4,w1,w5],[w9,w2,w118,w3,w4,w1,w5],[w6,w2,w0,w118,w3,w4,w1],[w219,w2,w0,w3,w4,w1],[w9,w131,w2,w3,w4,w1,w5],[w209,w2,w0,w3,w8,w1,w5],[w47,w18,w0,w3,w8,w1,w5],[w6,w47,w2,w0,w3,w8,w1],[w47,w2,w0,w3,w31,w1,w5],[w14,w47,w2,w0,w3,w4,w1],[w6,w210,w2,w0,w3,w4,w1],[w387,w6,w2,w0,w3,w4,w1],[w13,w6,w47,w2,w0,w3,w1],[w18,w11,w0,w3,w4,w1,w5],[w18,w0,w3,w4,w1,w12,w5],[w22,w18,w0,w3,w4,w1,w5],[w9,w18,w0,w3,w4,w1,w5],[w6,w18,w0,w3,w4,w1],[w15,w11,w0,w3,w4,w1,w5],[w15,w0,w3,w4,w1,w12,w5],[w22,w15,w0,w3,w4,w1,w5],[w9,w15,w0,w3,w4,w1,w5],[w6,w15,w0,w3,w4,w1],[w14,w2,w0,w3,w4,w8,w1],[w30,w2,w11,w0,w4,w1,w5],[w30,w2,w0,w4,w1,w12,w5],[w2,w0,w3,w4,w61,w12,w5],[w2,w0,w3,w4,w8,w1,w26],[w22,w30,w2,w0,w4,w1,w5],[w30,w9,w2,w0,w4,w1,w5],[w9,w2,w0,w3,w4,w61,w5],[w30,w6,w2,w0,w4,w1],[w6,w2,w0,w3,w4,w61,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_5 : LevelN true s27_T 6 s27_d_6_5 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 189 [2158363091331539167,14924361756424477615,750877037738482523,2997971414062063504,16696448778146799506,1516613885352680944,12937612423635051,17356294479307208207,16130659909879078957,206943541405631234,16130649230412885492,18144987365124207712,6985171180388933434,2738997586820811675,4105770387179632226,17484414047994115999,8083393639877670413,12731935322131118849,206919411183628517,1718689365134152393,849785316154585632,4434796785168474059,3220124275404636895,4368542181772721409,207019355331754767,833702158345967580,110147851]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_6 : List (List Nat) := [[w2,w0,w70,w8,w1,w5],[w132,w2,w0,w3,w8,w1,w5],[w15,w18,w0,w3,w1,w5],[w6,w18,w2,w0,w3,w8,w1],[w18,w0,w388,w3,w8,w1,w5],[w18,w0,w70,w8,w1,w5],[w18,w0,w3,w8,w1,w389,w5],[w132,w18,w0,w3,w8,w1,w5],[w18,w11,w0,w3,w8,w1,w5],[w18,w0,w3,w8,w1,w12,w5],[w22,w18,w0,w3,w8,w1,w5],[w9,w18,w0,w3,w8,w1,w5],[w6,w18,w0,w3,w8,w1],[w2,w0,w3,w8,w96,w5],[w2,w38,w0,w3,w8,w1,w5],[w2,w38,w0,w3,w8,w5],[w6,w15,w2,w0,w3,w8,w1],[w40,w15,w2,w0,w3,w1,w5],[w15,w0,w390,w3,w8,w1,w5],[w57,w15,w0,w8,w1,w5],[w15,w0,w3,w8,w1,w96,w5],[w15,w0,w3,w8,w96,w5],[w15,w38,w0,w3,w8,w1,w5],[w15,w38,w0,w3,w8,w5],[w15,w11,w0,w3,w8,w1,w5],[w15,w0,w3,w8,w1,w12,w5],[w22,w15,w0,w3,w8,w1,w5],[w9,w15,w0,w3,w8,w1,w5],[w6,w15,w0,w3,w8,w1],[w40,w15,w0,w3,w1,w5],[w76,w2,w0,w3,w8,w1,w5],[w76,w2,w0,w3,w1,w5],[w14,w2,w0,w3,w8,w1],[w30,w2,w11,w0,w8,w1,w5],[w6,w2,w0,w3,w8,w1,w12],[w30,w2,w0,w8,w1,w12,w5],[w2,w0,w3,w61,w8,w12,w5],[w2,w0,w3,w77,w8,w1,w5],[w2,w0,w3,w77,w1,w5],[w2,w0,w3,w8,w1,w26],[w22,w30,w2,w0,w8,w1,w5],[w9,w6,w2,w0,w3,w8,w1],[w30,w9,w2,w0,w8,w1,w5],[w9,w2,w0,w3,w61,w8,w5],[w40,w9,w2,w0,w3,w8,w5],[w86,w6,w2,w0,w3,w8,w1],[w6,w2,w78,w0,w3,w8,w1],[w117,w6,w2,w0,w3,w8,w1],[w6,w50,w2,w0,w3,w8,w1],[w20,w6,w2,w0,w3,w8,w1],[w6,w2,w0,w3,w8,w1,w65],[w60,w6,w2,w0,w3,w8,w1],[w6,w2,w35,w0,w3,w8,w1],[w30,w6,w2,w0,w8,w1],[w6,w2,w0,w3,w61,w8,w1],[w40,w6,w2,w0,w3,w8,w1],[w2,w166,w0,w8,w1,w5],[w30,w2,w0,w8,w1,w391,w5],[w30,w2,w0,w222,w8,w1,w5],[w40,w30,w2,w0,w1,w5],[w6,w2,w0,w3,w4,w83,w1],[w392,w2,w0,w3,w4,w55,w1],[w393,w2,w0,w3,w4,w55,w1],[w2,w0,w3,w4,w55,w1,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_6 : LevelN true s27_T 6 s27_d_6_6 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 445 [47969109870160491,9003145422964973456,2236600831703326481,206966544305403570,21109536086159581,3312039776888792752,16116730697700531969,1360082669038072594,7002516959474614197,1359947646907899835,16986191171249109945,5403214403018289328,436567736319720203,11574481037734969356,12727175706114628507,44173979205700806,11169030558766375116,9867626175282418399,3313980690302571231,18144733478442545137,12961536315238580781,4415647066926335,16112472238647747295,16112642800389960482,30137748488324386,16112472444806127856,13380791944243447330,16073528639275281913,5921653458250547425,18212746834293420512,13405284109618545197,18096272112261921209,15145025082539950637,17450868116432281499,3310353231987618527,2512739533630660371,3665681657711701494,17446682174950350322,2252413290487427885,16069738413320973810,2447199381471753522,16085910287346229111,3276135827921303346,16614674021916359933,18028717880126919617,17803538237612674928,3665863223916540461,3665880816115985917,1359943058791985870,4818837505066544633,8580533758178692208,17073358293110669798,7936151376733815519,16088034291696485436,4818728743194654018,4818680274941495252,16069738416153223031,15727378707493288258,4818652876907542960,16442074609669647868,17420426453857383437,3311425058931799085,11027922994362244869,16079308556524904633,103827983146283570,8133242739261177948,11840772229727333873,14218672560062292191,7290759765260569093,3313348461938823903,5971619371756347221,13118414324414885367,1104911801]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_7 : List (List Nat) := [[w9,w2,w0,w3,w4,w55,w1],[w2,w0,w3,w4,w394,w55,w1],[w2,w0,w3,w4,w55,w1,w395],[w396,w2,w0,w3,w4,w55,w1],[w397,w2,w0,w3,w4,w55,w1],[w17,w14,w2,w0,w3,w1],[w17,w6,w2,w0,w3,w1,w12],[w17,w2,w0,w3,w1,w26],[w17,w9,w6,w2,w0,w3,w1],[w86,w17,w6,w2,w0,w3,w1],[w17,w6,w50,w2,w0,w3,w1],[w17,w20,w6,w2,w0,w3,w1],[w17,w6,w2,w0,w3,w1,w65],[w60,w17,w6,w2,w0,w3,w1],[w17,w6,w2,w35,w0,w3,w1],[w2,w0,w116,w3,w31,w1,w5],[w14,w2,w0,w116,w3,w4,w1],[w2,w11,w0,w167,w4,w1,w5],[w85,w2,w0,w3,w31,w1,w5],[w85,w84,w2,w0,w3,w1,w5],[w85,w14,w2,w0,w3,w4,w1],[w14,w2,w0,w3,w4,w31,w1],[w9,w2,w0,w3,w31,w1,w5],[w14,w2,w0,w3,w31,w1],[w6,w2,w0,w3,w31,w1],[w84,w14,w2,w0,w3,w1],[w9,w14,w2,w0,w3,w4,w1],[w110,w14,w2,w11,w0,w3,w1],[w111,w14,w2,w11,w0,w3,w1],[w20,w14,w2,w11,w0,w3,w4],[w14,w2,w11,w0,w3,w4,w25],[w19,w14,w2,w11,w0,w3,w4],[w398,w14,w2,w0,w3,w4,w1],[w14,w2,w211,w0,w3,w4,w1],[w399,w14,w2,w0,w3,w4,w1],[w14,w212,w2,w0,w3,w4,w1],[w110,w14,w2,w0,w3,w1],[w14,w2,w0,w3,w4,w400,w1],[w111,w14,w2,w0,w3,w4,w1],[w111,w14,w2,w0,w3,w1],[w20,w14,w2,w0,w3,w4,w1],[w19,w14,w2,w0,w3,w4,w1],[w95,w2,w0,w3,w4,w5],[w23,w6,w2,w11,w0,w3,w1],[w13,w6,w2,w11,w0,w3,w1],[w20,w6,w2,w11,w0,w3,w4],[w60,w6,w2,w11,w0,w3,w4],[w6,w2,w11,w0,w3,w4,w25],[w19,w6,w2,w11,w0,w3,w4],[w401,w2,w11,w0,w3,w4,w5],[w68,w2,w11,w0,w3,w4,w5],[w2,w11,w0,w3,w4,w42],[w2,w11,w62,w3,w4,w1,w5],[w2,w11,w0,w62,w3,w4,w5],[w23,w6,w2,w0,w3,w1,w12],[w13,w6,w2,w0,w3,w1,w12],[w6,w2,w35,w0,w3,w4,w12],[w6,w2,w0,w3,w63,w1],[w402,w2,w0,w3,w4,w1,w26],[w2,w0,w3,w4,w1,w26,w403],[w404,w2,w0,w3,w4,w1,w26],[w405,w2,w0,w3,w4,w1,w26],[w2,w0,w3,w158,w1,w26],[w2,w0,w3,w4,w1,w26,w406]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_7 : LevelN true s27_T 6 s27_d_6_7 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 226 [3312600609502008348,17878714688904530837,16085798134705967839,17603536161368570706,15822505784366433037,12812269108868534111,7124419929976417784,3904048830876613169,16071735383537378015,7377704593581274466,8515730278266763446,7124511120710601574,4939194687097975880,8138584614302618079,7124567666494680564,15880501026499210746,3313913613072801267,517337672979549414,1120025184969023371,16107999571116519671,17431378135620647569,2823189145362074480,7166036011983685039,8277430495016574750,9740713641815863542,8133319446286651275,8028503557512048118,14655521587356955585,2157557454916267890,12881799834103898073,8277487664281548984,3205153854162677244,16111894606939720587,3314494155241148274,9430530051784719368,3311213417006494785,3313258753544232248,5721873842400345176,12629372022271787969,8]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_8 : List (List Nat) := [[w133,w2,w0,w3,w4,w1,w26],[w133,w2,w0,w3,w1,w26],[w9,w95,w2,w0,w3,w4,w5],[w22,w23,w6,w2,w0,w3,w1],[w22,w13,w6,w2,w0,w3,w1],[w22,w20,w6,w2,w0,w3,w4],[w22,w19,w6,w2,w0,w3,w4],[w22,w2,w0,w62,w3,w4,w5],[w9,w2,w0,w407,w4,w1,w5],[w9,w2,w0,w3,w408,w1,w5],[w233,w138,w0,w3,w4,w1,w5],[w234,w170,w0,w3,w4,w1,w5],[w9,w2,w0,w409,w4,w1,w5],[w9,w2,w0,w3,w4,w410,w1],[w9,w411,w0,w3,w4,w1,w5],[w9,w412,w0,w3,w4,w1,w5],[w9,w2,w62,w3,w4,w1,w5],[w9,w2,w0,w413,w4,w1,w5],[w23,w9,w6,w2,w0,w3,w1],[w13,w9,w6,w2,w0,w3,w1],[w9,w6,w2,w0,w3,w4,w65],[w9,w6,w2,w35,w0,w3,w4],[w9,w2,w121,w3,w4,w1,w5],[w6,w2,w0,w163,w4,w1],[w6,w2,w0,w414,w3,w4,w1],[w86,w6,w78,w0,w3,w4,w1],[w86,w23,w6,w2,w0,w3,w1],[w13,w86,w6,w2,w0,w3,w1],[w13,w6,w2,w78,w0,w3,w1],[w415,w6,w2,w0,w3,w1],[w6,w2,w54,w0,w3,w4,w1],[w6,w2,w54,w0,w3,w4],[w164,w6,w2,w0,w3,w4],[w6,w2,w0,w416,w3,w4,w1],[w117,w6,w50,w0,w3,w4,w1],[w13,w117,w6,w2,w0,w3,w1],[w23,w6,w50,w2,w0,w3,w1],[w13,w6,w50,w2,w0,w3,w1],[w6,w2,w0,w165,w4,w1],[w6,w2,w0,w3,w417,w1],[w6,w213,w2,w0,w3,w4,w1],[w23,w20,w6,w2,w0,w3,w1],[w23,w20,w2,w0,w3,w1],[w23,w6,w2,w0,w3,w1,w65],[w60,w23,w6,w2,w0,w3,w1],[w23,w6,w2,w35,w0,w3,w1],[w23,w2,w35,w0,w3,w1],[w6,w2,w0,w3,w4,w418,w1],[w6,w59,w0,w3,w4,w1],[w6,w79,w0,w3,w4,w1],[w6,w2,w0,w169,w4,w1],[w6,w2,w0,w3,w4,w235,w1],[w13,w6,w2,w59,w0,w3,w1],[w13,w6,w59,w0,w3,w1],[w13,w6,w79,w2,w0,w3,w1],[w13,w6,w79,w0,w3,w1],[w13,w6,w2,w0,w169,w1],[w13,w6,w2,w0,w3,w1,w168],[w13,w6,w2,w0,w3,w235,w1],[w13,w20,w6,w2,w0,w3,w1],[w13,w6,w2,w0,w3,w1,w65],[w60,w13,w6,w2,w0,w3,w1],[w13,w6,w2,w35,w0,w3,w1],[w20,w6,w2,w3,w4,w1,w153]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_8 : LevelN true s27_T 6 s27_d_6_8 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 304 [3034849746004950076,10054336679936230111,8140963173268058447,18118226951306141500,9430320455237736493,17492293955833688235,16087365979189477654,16076609518414449794,13655722838931782786,3312859518176835509,16572606176319484648,16112679728518380671,661452596860944258,16319712489350730463,3313719306080624114,2967293972950491657,14637485782352499423,850006248490373855,9443471384906313204,16130657051967618655,13567425911640077985,12949136317524451807,4952758503625140147,16282942433060916827,800630479879593869,10583208559720144668,18204076958666324183,16091412002942978349,11037743585912813426,16111893481516274399,3312598267861203602,16108121809518300089,14308744452635491745,13596979165599837681,1061665388687474208,8897911147857861387,13333886892399272121,18022836710818050232,10583384473997316831,10583190616035438079,3310340041169432765,3310887757342771994,10583276802768297786,17343889640308734909,13660225861255395885,9956891134727860459,835858294556435167,1953992213350506428,11736165237089084127,4331505105729271994,10583331090841899743,545743813448612025]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_9 : List (List Nat) := [[w20,w6,w2,w35,w0,w3,w4],[w20,w6,w2,w0,w3,w4,w65],[w19,w6,w2,w0,w3,w4,w65],[w159,w6,w2,w0,w3,w1],[w60,w6,w2,w35,w0,w3,w4],[w6,w2,w35,w0,w3,w134,w1],[w6,w2,w0,w3,w134,w1],[w419,w6,w2,w35,w0,w3,w1],[w6,w2,w35,w0,w3,w4,w25],[w19,w6,w2,w35,w0,w3,w4],[w56,w6,w2,w0,w3,w4,w1],[w56,w2,w0,w3,w4,w1],[w6,w2,w135,w0,w3,w4,w1],[w2,w135,w0,w3,w4,w1],[w68,w6,w2,w0,w3,w4,w1],[w6,w420,w2,w0,w3,w4,w1],[w421,w6,w2,w0,w3,w4,w1],[w6,w2,w0,w62,w3,w4,w1],[w160,w2,w0,w3,w4,w1],[w56,w68,w2,w0,w3,w4,w1],[w422,w2,w0,w3,w4,w1,w42],[w423,w2,w0,w3,w4,w1,w42],[w2,w424,w0,w3,w4,w1,w42],[w2,w0,w3,w4,w1,w42,w58],[w2,w0,w3,w4,w1,w58],[w223,w2,w0,w3,w4,w1,w42],[w56,w2,w0,w3,w4,w1,w42],[w161,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_9 : LevelN true s27_T 6 s27_d_6_9 := levelStep_fast (nl := 487) (nx := s27_x_5) (decHints s27_P 166 [18118226943747141403,4340395017230076461,18204358771951776223,17344500471875013482,17345812214650456861,800590208482736685,2057312896968482795,12889050343809215243,2020967789001556145,13308346569532028847,1953202339824394048,811803569224911627,12804930768203792564,7184050350363556017,13236056262813610422,17344510182805330832,805578578192059181,16092510282386561499,17932613395868941489,12889138503625969437,1656325067448454647,10220653206784903950,15091436573972542175,17929975187287510520,2020759404002207533,18280637601819597579,6728493]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := (((s27_d_6_0 ++ s27_d_6_1) ++ (s27_d_6_2 ++ (s27_d_6_3 ++ s27_d_6_4))) ++ ((s27_d_6_5 ++ s27_d_6_6) ++ (s27_d_6_7 ++ (s27_d_6_8 ++ s27_d_6_9))))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append (LevelN_append s27_l_6_0 s27_l_6_1) (LevelN_append s27_l_6_2 (LevelN_append s27_l_6_3 s27_l_6_4))) (LevelN_append (LevelN_append s27_l_6_5 s27_l_6_6) (LevelN_append s27_l_6_7 (LevelN_append s27_l_6_8 s27_l_6_9))))
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 604 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w2,w0,w91,w4,w1,w5],[w2,w0,w3,w136,w1,w5],[w49,w2,w0,w3,w4,w1,w5],[w43,w2,w0,w3,w4,w1],[w24,w0,w44,w3,w4,w1,w5],[w24,w0,w7,w4,w1,w5],[w24,w2,w0,w3,w4,w8,w1,w5],[w24,w2,w0,w3,w8,w1,w5],[w17,w24,w2,w0,w3,w1,w5],[w24,w2,w0,w3,w4,w1,w12,w5],[w9,w24,w2,w0,w3,w4,w1,w5],[w6,w24,w2,w0,w3,w4,w1],[w24,w2,w0,w3,w4,w1,w25,w5],[w19,w24,w2,w0,w3,w4,w1,w5],[w2,w0,w44,w3,w8,w1,w5],[w2,w11,w0,w44,w3,w4,w1,w5],[w2,w0,w44,w3,w4,w1,w12,w5],[w22,w2,w0,w44,w3,w4,w1,w5],[w9,w2,w0,w44,w3,w4,w1,w5],[w6,w2,w0,w44,w3,w4,w1],[w2,w0,w97,w3,w4,w1,w5],[w2,w0,w52,w4,w1,w5],[w2,w0,w64,w3,w4,w1,w5],[w34,w48,w0,w3,w4,w1,w5],[w34,w2,w0,w3,w4,w8,w1,w5],[w34,w2,w0,w3,w8,w1,w5],[w37,w34,w2,w0,w3,w4,w1,w5],[w34,w17,w2,w0,w3,w1,w5],[w34,w2,w11,w0,w3,w4,w1,w5],[w34,w2,w0,w3,w4,w1,w12,w5],[w22,w34,w2,w0,w3,w4,w1,w5],[w34,w9,w2,w0,w3,w4,w1,w5],[w34,w6,w2,w0,w3,w4,w1],[w34,w2,w0,w3,w4,w1,w25,w5],[w19,w34,w2,w0,w3,w4,w1,w5],[w2,w0,w3,w137,w1,w5],[w2,w0,w3,w4,w108,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 604) (nx := s27_x_6) (decHints s27_P 940 [16761892830224876003,1111843106124265985,713880978417461172,8872789986779990538,8147198668177283043,6898222769256752913,723392758726614893,13645658507455633930,5405815117698169787,13722713476631579528,2303325075627962801,16649234353409170999,2179303376650369583,2861952221070695202,13494187662352527291,1144852165413762159,13124328857362201376,2860461921540649723,18138088875273728635,7063436652924044033,9286197045478040032,180389443400601137,5693321989145523440,2243559314074825400,17350383511587856173,80792591152455896,12474726939886628127,5905397482804154736,1889651308639519,891713121468026790,2520642931948688118,7774041030284478048,13502320212787048206,12825846096504187679,12682242106827606815,15433099115464089707,432401620903675502,16001120201454669568,6268659109610778868,11281789488013311791,17704251108331842646,2463740528270713556,4878443461691815483,3417869572116639926,13425116199938844202,17802912267566298549,9725364246351525347,1441678624337966367,17302624443000988419,1883433150210065,234030049748205467,3430506652741775372,6864594347587834357,11466206404524987217,17463674370842994416,4596797676213707347,18208685663224473126,4661862996664545091,6004107888831442031,13578119157654762483,535947123044432004,3328760458010893088,137533737905993866,5040019962841413114,16745218710459364703,2484715549402728969,3022003662602064763,12880183876881349999,1989169603279108228,2205339399946350363,2522916979354259203,1256682443233288243,462195651362886007,1683227757569010432,17601952591389682545,2162148996022273765,1006624455528136287,17468071384729157554,11664436355395422775,18261864685323280544,17293940217056543943,17973696772998825671,15113877979341519987,9174659481285664596,17317815924464153093,12804594868252146773,13127847070572635681,13093190120611493303,9651818420914353598,9507703225707555167,16073698292496639583,11750227736946409249,1269456411981545296,17501665410959175959,16213769402395476765,2159440967342497313,7142131637064564819,2513041929074004448,485]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w2,w41,w0,w3,w4,w1,w5],[w2,w41,w0,w3,w4,w5],[w2,w109,w0,w3,w4,w1],[w48,w0,w7,w4,w1,w5],[w48,w2,w0,w3,w8,w1,w5],[w48,w2,w0,w3,w4,w1,w12,w5],[w9,w48,w2,w0,w3,w4,w1,w5],[w6,w48,w2,w0,w3,w4,w1],[w10,w0,w7,w4,w1,w5],[w47,w0,w7,w4,w1,w5],[w2,w33,w0,w7,w4,w1,w5],[w32,w2,w0,w7,w4,w1,w5],[w2,w0,w7,w4,w8,w1,w5],[w2,w0,w7,w8,w1,w5],[w37,w2,w0,w7,w4,w1,w5],[w17,w2,w0,w7,w1,w5],[w2,w11,w0,w7,w4,w1,w5],[w2,w0,w7,w4,w1,w12,w5],[w22,w2,w0,w7,w4,w1,w5],[w9,w2,w0,w7,w4,w1,w5],[w6,w2,w0,w7,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 604) (nx := s27_x_6) (decHints s27_P 867 [3842483108993565957,12804297176289871947,17452001163565629217,16187056226941984949,135774319475785577,16196055737431703358,151752061377044522,1054697970598494,12696555409997485046,738440783300591620,17490713400484585406,3323726758115730011,13838241673800343552,50657245181189616,17295511435062477892,459367827832242373,5735322433044986298,17311709404933127884,6626131423184395367,12835984744479927567,2610718047436184572,18352771297981882123,7071429849325396765,7547863842649718562,6790725509277545187,6480904095635807792,18064096400444489087,8008085588249914136,17874208441433747234,17355741222857214640,2172687900935233401,743620802195204898,9080157477729730635,358804450887861391,17522978796307346146,1005622453863655437,9624060512753082408,17428954875760614896,16407215295735507881,17908658604857499120,18154018214865977176,9274633409864541839,9455112865494278274,18066947258758748408,3316706665338951197,17346168704285592568,2652376350711545884,18101339380441641439,16211601885327524611,9615712949314637714,652935063338516608,10643054834974682361,14249606857379164011,13290649195170821813,650405722587191286,2088437676546850495,14955603829583376384,18275414844628357369,923213669847519148,18428112887982752223,1151682702711192556,844652825104629,16117164787545125000,13821441363506992513,17942617021954850818,5695309727976689913,17906839463359634952,11365317573542535048,15842420906868472283,14029469487993137977,12249187076448780239,2161655811162550152,9004366915235216376,17478996881014452335,14551922027017658118,6893791985144463839,16098431283564054271,5600225239490819985,12946629677580816205,9870326736106827834,1007319505870033375,16117144045478862661,1008719090185636497,4975908856532098885,3723069562915863355,12325105194486201515,15758106893313236987,1517144287135578804,13456155158664548831,2160244281483169018,12391968771967790057,17558143055824986591,12336250112366877213,13812603957542965069,4268098590478393103,14395692160541610207,17766424530120550650,18068265474415251260,5340694460830050589,17676874184291361247,17704347354185553165,17449656210612259357,18204077159268067869,18420249823335668253,6569377405358508829,2958367340042594895,17987136884131082843,8205361649085964152,9358374059604561811,17950776995169771004,17454577708482994655,121480306154949405]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w2,w0,w74,w7,w4,w1,w5],[w92,w2,w0,w7,w4,w1,w5],[w2,w0,w7,w4,w1,w25,w5],[w19,w2,w0,w7,w4,w1,w5],[w2,w425,w0,w3,w4,w1,w5],[w230,w2,w0,w3,w4,w1,w5],[w2,w11,w0,w3,w4,w81,w1,w5],[w2,w0,w3,w4,w81,w1,w12,w5],[w22,w2,w0,w3,w4,w81,w1,w5],[w9,w2,w0,w3,w4,w81,w1,w5],[w6,w2,w0,w3,w4,w81,w1],[w2,w0,w3,w4,w139,w1,w5],[w2,w0,w80,w4,w1,w5],[w16,w2,w11,w0,w3,w4,w1,w5],[w16,w2,w0,w3,w4,w1,w12,w5],[w22,w16,w2,w0,w3,w4,w1,w5],[w16,w9,w2,w0,w3,w4,w1,w5],[w16,w6,w2,w0,w3,w4,w1],[w2,w0,w51,w3,w4,w1,w5],[w21,w2,w0,w3,w4,w1,w5],[w2,w0,w69,w4,w1,w5],[w2,w0,w3,w113,w1,w5],[w10,w2,w0,w3,w4,w8,w1,w5],[w10,w2,w0,w3,w8,w1,w5],[w37,w10,w2,w0,w3,w4,w1,w5],[w17,w10,w2,w0,w3,w1,w5],[w10,w2,w11,w0,w3,w4,w1,w5],[w10,w2,w0,w3,w4,w12,w5],[w9,w10,w2,w0,w3,w4,w1,w5],[w9,w10,w2,w0,w3,w4,w5],[w6,w10,w2,w0,w3,w4,w1],[w10,w2,w0,w3,w4,w25,w5],[w19,w10,w2,w0,w3,w4,w1,w5],[w19,w10,w2,w0,w3,w4,w5],[w2,w0,w3,w8,w1,w98,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 604) (nx := s27_x_6) (decHints s27_P 1029 [5419154129600842895,12245816217787958448,14767531374558032351,12817004441691037168,12330275903823186611,9995882563856007648,3723085232289751040,12379020963485966251,977038898864070152,18063982214460255104,614929688249395741,15851179615401943552,16073259109964231424,16117164649064609425,578763154111045297,16112384169751915264,12898372259354492849,9800327431868653055,80945718428175024,2157500201243746078,12334798282971799417,5412783457853214720,16092882574717176712,4331884914517615297,5409165594784301329,5484811573986872200,3315242079109635925,8147013289783722721,3209973570299883798,1520740989218709361,14708181046855275889,15861098534123041149,18166941128914289119,12989547091680419618,2572183672726890048,13143687055018788,17738867449698219381,17504398810218974237,509214091664629021,2457587850493886737,3594237026373213746,16086046361439561822,2861705370510685393,3321941824233779835,16069126573805739536,2159706778225329105,17613882711683976525,17298358972916407581,4957156743822732573,15122941705502178486,13742087903422822327,4910149940329860277,12474393601055601675,18289645633792627167,2160232404222652330,1228952696280075261,13451976455132945905,5418766264001294769,6152048349775612808,17406658166983647238,4233147314643086877,10439175040445394531,7934768468959567345,9821093075678761183,12097195952893977419,11393538312189894560,11424191754738840187,12837431272512987296,16215949734725123639,4111220081910750706,17503292582807179487,1876323232850767389,4111214916111183662,1400926291763263535,14744785410328501745,13461786393432606156,13865360466351927398,17361903689431168693,17776463387572576029,3395134567919601933,2158334586521039040,17622830941518081871,16073877789745114909,16080368411060934641,17298053386617268721,12465971121663487773,722265871797411885,17865791628502842890,14924361756422885856,17307398079685713837,16276005265658531101,12398112764427699404,5975167737817669106,1135172704074071055,6542588824824705116,1007897021186527455,15933158250920611573,16275864596889461215,17726171566437890509,16126489034036875309,7695180981792010336,12442436378231254700,17321090247520743903,6558945233380253741,16078513950873027295,3312119209368876290,18361702739350608768,4273386040353094941,12949458316855049051,5023130836720638787,13092966360503661092,17428753665171909413,10389226009558789629,11953081056184894175,990510788639604592,18076044687538128158,16117640622474563629,17802908577842945026,17590778699715138937,2257901881320591405,31597726679309812,721384824668948639,449797837495926988,720596691982495216,7753961676756672286,281008]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w2,w426,w0,w3,w4,w1,w5],[w171,w2,w0,w3,w4,w1,w5],[w6,w2,w0,w3,w4,w1,w98],[w2,w0,w114,w3,w4,w1,w5],[w2,w231,w0,w3,w4,w1,w5],[w2,w0,w115,w4,w1,w5],[w36,w2,w0,w3,w4,w8,w1,w5],[w36,w2,w0,w3,w8,w1,w5],[w36,w37,w2,w0,w3,w4,w1,w5],[w36,w17,w2,w0,w3,w1,w5],[w36,w9,w2,w0,w3,w4,w5],[w36,w6,w2,w0,w3,w4,w1],[w36,w19,w2,w0,w3,w4,w5],[w2,w0,w118,w3,w4,w1,w5],[w131,w2,w0,w3,w4,w1,w5],[w47,w2,w0,w3,w8,w1,w5],[w47,w2,w11,w0,w3,w4,w1,w5],[w9,w47,w2,w0,w3,w4,w1,w5],[w6,w47,w2,w0,w3,w4,w1],[w18,w0,w3,w4,w1,w5],[w15,w0,w3,w4,w1,w5],[w2,w11,w0,w3,w4,w8,w1,w5],[w2,w0,w3,w4,w8,w1,w12,w5],[w22,w2,w0,w3,w4,w8,w1,w5],[w9,w2,w0,w3,w4,w8,w1,w5],[w6,w2,w0,w3,w4,w8,w1],[w30,w2,w0,w4,w1,w5],[w2,w0,w3,w4,w61,w1,w5],[w18,w2,w0,w3,w8,w1,w5],[w18,w0,w3,w8,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 604) (nx := s27_x_6) (decHints s27_P 943 [7443192666292880131,6981056756054425873,2333521041191677426,8149065099501711363,17295280530565833189,2450823371832750125,17448373081397394610,1359838798395105581,4261446566056979632,17678285648807281218,11028740821122773293,6273924091753337567,11028736808124997406,1618121046250349326,1016518661232883217,6149218970515344886,1056390959599670886,5900642985540329013,12399218602903987006,3312312292970980768,6321376709788166353,16225890106879707678,7737453956527947779,18044523390520129131,16073746588056076589,7729881153237159698,13835269190239575822,2462893268138077680,17730403667639812319,1531837336572020237,7074577024441215754,7122463561287036935,12698730667184267424,3242594824145010694,4249184590586389215,384594622794298669,16120931691620529488,2512747105786448784,13334589099403185655,16094653603804582111,6598105467719105570,6592092474946466742,3310675990039247675,6623653956329594834,9380419830482149902,361182967187562475,16068974680386434309,16596094366576946,6985086517948384783,17303724718751437568,13056743616265794349,1955500358213351556,13295945528265277979,12836197059527775860,2157752413064421601,2333554198169649317,17371193416233119744,10304406663896007469,12682349720961413124,3472446405419937273,12911256353600910047,3310990370295439136,3310714151201070915,3665871969367285715,12836303633819574831,2999154299398916931,16248491276014447406,16091909991931342386,3310782201954431042,11537681572814568244,12817616118082478240,207673569604141547,17817048697191875295,135552388867195949,17429526562230886750,5753086244319855661,12983314538270704351,4818592313888812076,16075343526274323926,17603569387470019906,18263272907421508653,1692605589303255005,9524536255500588913,1526140087475903644,17416575639649731653,16072040028602371420,4941625202939995202,12948046514550947398,12998555303740421047,9277046566665784128,729038471749953544,18105279342636042762,8864542015910560813,16258304846242963246,3476375251656501169,3313878428330314768,8668167813529045781,1246394016326250769,8602175354854029489,6631192307636529920,5095069672966744848,7742522012008669684,17370220397193138027,12640308027136741648,2286627306525816500,7057447735768772870,7742520225130477233,1220773928732848399,7756656470776950257,1108443766953038559,3313614543923384801,13123477417070092245,16214698043511628283,7060443231713890547,13527513597233722081,1567]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_4 : List (List Nat) := [[w15,w2,w0,w3,w8,w1,w5],[w15,w0,w3,w8,w1,w5],[w2,w11,w0,w3,w8,w1,w5],[w2,w0,w3,w8,w1,w12,w5],[w22,w2,w0,w3,w8,w1,w5],[w9,w2,w0,w3,w8,w1,w5],[w6,w2,w0,w3,w8,w1],[w30,w2,w0,w8,w1,w5],[w2,w0,w3,w61,w8,w1,w5],[w40,w2,w0,w3,w8,w1,w5],[w2,w0,w3,w4,w83,w1,w5],[w2,w0,w3,w4,w55,w1],[w37,w2,w0,w3,w4,w1,w12,w5],[w37,w9,w2,w0,w3,w4,w1,w5],[w37,w6,w2,w0,w3,w4,w1],[w17,w2,w11,w0,w3,w1,w5],[w17,w2,w0,w3,w1,w12,w5],[w22,w17,w2,w0,w3,w1,w5],[w17,w9,w2,w0,w3,w1,w5],[w17,w6,w2,w0,w3,w1],[w2,w11,w0,w116,w3,w4,w1,w5],[w85,w2,w11,w0,w3,w4,w1,w5],[w2,w11,w0,w3,w4,w31,w1,w5],[w2,w11,w0,w3,w31,w1,w5],[w2,w0,w3,w31,w1,w5],[w84,w2,w11,w0,w3,w1,w5],[w9,w2,w11,w0,w3,w4,w1,w5],[w9,w2,w11,w0,w3,w4,w5],[w14,w2,w11,w0,w3,w4,w1],[w14,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_4 : LevelN true s27_T 7 s27_d_7_4 := levelStep_fast (nl := 604) (nx := s27_x_6) (decHints s27_P 1110 [16856973800391536657,16068867857026384128,18084683966562824802,17293971131784501232,16073653090247510541,698228367129772785,7124431914779253520,17364455634928409013,3310435322323536397,17336094360443224421,698228415448196653,15433268999647924394,12799476389413544671,3310604083334352377,2169057208766292231,17429240680081879775,12709616505665034765,18181840017364393734,2823183066932364845,4919729185542599391,6973345067337478390,16080680771421965158,8205310516550354290,15433270030443875834,15406932001714074079,10307677478692719717,8587789036245429753,17397810841731965088,435798687707926424,17974674669051471536,16074743743091099258,16514125479931607922,17753407876735328991,1510905776525236749,11532606399497047054,16281724449620825866,3314458969473153487,11284914754875940854,2081210370408341702,18334962473414521567,18311603033015842605,16084656588754720813,16632994219648369794,8659848700456611312,15048360281374229215,3312207168921262576,517338237703490310,17447753102545777119,16097065792378938157,12731905796109985394,9430289188473663696,9430443112048488634,1567636012441444268,11140471912433987066,8006823862954077839,1916986488431717882,8277465679405440794,11592149583570349564,17429379356079218582,16077312599952324653,1008189946008802976,5509721009633127401,8794966516165979633,1229695015853916895,869610403410714847,11592118166179417585,13882915911216662199,17075574867955028240,3310521956412530911,11591992959280741655,16076057224811130360,16075775749823451010,4224622020025960608,11246933988001837104,9561303495859394391,2022426024678094923,11364332268242606875,16077370874081812431,17428872460672741778,15823920432314973369,3311864555305320772,15825000259688199737,16077359386822679993,3312277539194271122,17713663249823304841,4918428403157973517,7185413712944411174,12989517318264153812,7261005794158574064,1082705653956659119,11558165247231647488,3312597930286368266,891021730915735193,9869873697795824989,4272423515889887,17929632497355546669,3261887502044145965,7350138501354880982,17565802465752124064,2158280782777268525,4352216007882891176,11257325584909977389,6714023650272418830,9358229629558983328,8227510210035125755,3336202910922793686,13660226353215300717,13375044676423122108,1886428401271123453,18004096496963855071,17428678829852444701,15823920432851844285,13392519116165295606,262017137149675165,7204732657237372402,14385305806905037023,8413120627643977210,17738644028865568651,16033341780327873069,16097919419107075691,17442272173626911394,3182952437638412845,15841011437504946703,2157753149920124411,10025288966435769583,1256816380127350667,2375849645469731943,917923007393898742,17501478033981029644,5479907730811642144,11736106348260910614,11558008016935706375,3312597930286368266,16092922273104844506,12818909397514832546,12422809496022336852,7707319591588724575,18420531055538259631,11736214335089740589,7367089774115040756,3312858081284416470,11736219700253386426,3310905348644890222,12889120911494668091,7041591016741875190,11181866896969113149,12889174294604198623,15264467084736784588,13970037462399524339,13744970530179325432,3311902074991750654,7607388510360887204,10033243215989962475,16135249073256786749,3506]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_5 : List (List Nat) := [[w2,w11,w0,w3,w4,w12,w5],[w6,w2,w11,w0,w3,w4,w1],[w2,w11,w0,w3,w4,w25,w5],[w19,w2,w11,w0,w3,w4,w1,w5],[w19,w2,w11,w0,w3,w4,w5],[w6,w2,w0,w3,w4,w1,w12],[w2,w0,w3,w63,w1,w5],[w2,w0,w3,w4,w1,w26],[w22,w9,w2,w0,w3,w4,w5],[w22,w6,w2,w0,w3,w4,w1],[w22,w19,w2,w0,w3,w4,w5],[w233,w9,w2,w0,w3,w4,w1,w5],[w9,w2,w138,w0,w3,w4,w1,w5],[w234,w9,w2,w0,w3,w4,w1,w5],[w9,w170,w2,w0,w3,w4,w1,w5],[w9,w2,w0,w3,w4,w427,w1,w5],[w428,w9,w2,w0,w3,w4,w1,w5],[w9,w6,w2,w0,w3,w4,w1],[w19,w9,w2,w0,w3,w4,w1,w5],[w86,w6,w2,w0,w3,w4,w1],[w6,w2,w78,w0,w3,w4,w1],[w117,w6,w2,w0,w3,w4,w1],[w6,w50,w2,w0,w3,w4,w1],[w23,w6,w2,w0,w3,w1],[w6,w2,w0,w3,w4,w229,w1],[w13,w6,w2,w0,w3,w4,w1],[w13,w6,w2,w0,w3,w1],[w20,w6,w2,w0,w3,w4,w1],[w6,w2,w0,w3,w4,w1,w65],[w60,w6,w2,w0,w3,w4,w1],[w6,w2,w35,w0,w3,w4,w1],[w6,w2,w0,w3,w4,w1,w25],[w19,w6,w2,w0,w3,w4,w1],[w2,w120,w0,w3,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_5 : LevelN true s27_T 7 s27_d_7_5 := levelStep_fast (nl := 604) (nx := s27_x_6) (decHints s27_P 1085 [6155028659802456310,6225433112891840102,7548549871849287468,17420731552026833631,16093927670133697581,13133542937964472240,7378803036577738224,4561071047589193451,3209674512092095486,6642237106297460044,3311636853587572917,6108221140665076588,8166570036194257996,15793548236184280945,11253917981127001941,4752458189387410476,14035280888166060511,17921162962989452148,14042202662264130605,13172117277140332026,9880326657883094721,12852124347635773663,8277522716659080997,16964192757141286390,7353041960518253371,16123445352740103670,12618613232995794065,13976571758228259784,7543314292027758353,2242319694980577455,16252069256755397580,18090788862400274001,13473380006001500090,16518250285408313148,949696308890578417,16098978248144311007,13343589305770966594,17564515554857673189,13473379333138223034,3255526119767210767,15194948527529906911,14261543183121854037,17757939060787009114,16630401436015879949,10127582297019846129,4879570703766368806,16052593130380062902,15195018896342179681,12745179377569300153,15195123063099953005,8598907454097808730,17566243444908810069,17568498022845712925,16131082359054118189,18334045081821498578,11664095355149217069,4840792712822140401,18243504914835639151,12405761063390339807,16102270697860788636,3311521074472940258,7794776653290241118,17071839015607212827,7368083278516681531,16104359855914970220,1005606598614055138,8277512958347763707,8174573659399728637,2471475288428831455,16103565202127916891,6560411721322183650,16348011869169956276,16348047053481685549,9430356593622250943,1090484512218492401,6855077810320122413,1973362935679808039,802278603728597531,17500758551369478879,2895236557357101603,12902585273953612491,16081987316113191459,18208654104319895026,12935146417643552557,16078456444233822764,1973437947905439986,8912392729518125595,13775931498399742811,17500807743391685467,2157436287053419516,17618890689622006666,5104500205710272813,10317180208962264958,16131662958028502084,4463071491317956338,13285561609939574544,13898068436570840508,13600064794312846833,18069250924865239453,5322020793484279085,13898049205089602334,1964049102473471410,4464985554164611899,17441134329738234672,4922502518156705853,827360775817442228,4463276896868318011,13608222158948066416,12732873200472469684,4463265435063727168,16113947570837118848,13547918102793964291,16072168659652168640,3310412769973370371,16077494721243701119,4463370554220347139,13590730488615489313,6930460297167757244,14930241877213188831,3313456214098964971,13749122338637668237,4318085838978527781,1431934334209325947,16076970158312573124,13048017860805132018,1008702821798641342,9430522423968718652,11325974457190264309,16069193114935303453,801076378206123283,7506922627185033439,7040971395638010591,1432122121038543643,1432121640089873222,13092568533802335943,811694357478819534,17450137548665867,16969913035239003103,13259405839396090335,3183466193456999934,12755284364396010987,4465514828955401720,6567865329406438209,1953267841959140850,13336248403512243126,17603185417201466864,3039358564522803517,18164107592584708831,13924565657791549757,795995007495312351,12816983121760101343,16974117521747348981,16950473623697994331,8879762224141263030,811786205363731259,2475645253968929759,13237123889512707675,17731761397269836727,207038099399627069,16090286094867967482,12816966377081096914,1678585142125006333,6981061444311152158,14295927223543390091,20]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_6 : List (List Nat) := [[w68,w2,w0,w3,w4,w1,w5],[w2,w0,w3,w4,w1,w42],[w2,w0,w62,w3,w4,w1,w5],[w2,w121,w0,w3,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_6 : LevelN true s27_T 7 s27_d_7_6 := levelStep_fast (nl := 604) (nx := s27_x_6) (decHints s27_P 199 [8618846835627339779,17684560377659355409,12808728907286868541,1927786841427263921,3312892174546427804,6467488189325333868,15838493571737917889,4952849073598832121,4463601319268402241,13375054109156035970,2186430408558908493,18168611278379688927,4967820025699226173,3335438469385503809,13969887881053941313,1382038849459064304,17925135328766972897,5926166277912509741,6734954095742519371,1953310400219837815,13969887880912687501,1678585142129200625,6981061452332758558,16347897396101111612,2086506]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := ((s27_d_7_0 ++ (s27_d_7_1 ++ s27_d_7_2)) ++ ((s27_d_7_3 ++ s27_d_7_4) ++ (s27_d_7_5 ++ s27_d_7_6)))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append s27_l_7_0 (LevelN_append s27_l_7_1 s27_l_7_2)) (LevelN_append (LevelN_append s27_l_7_3 s27_l_7_4) (LevelN_append s27_l_7_5 s27_l_7_6)))
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 191 = s27_d_7.length := by decide +kernel
def s27_d_8_0 : List (List Nat) := [[w24,w2,w0,w3,w4,w1,w5],[w2,w0,w44,w3,w4,w1,w5],[w34,w2,w0,w3,w4,w1,w5],[w48,w2,w0,w3,w4,w1,w5],[w2,w0,w7,w4,w1,w5],[w2,w0,w3,w4,w81,w1,w5],[w16,w2,w0,w3,w4,w1,w5],[w10,w2,w0,w3,w4,w1,w5],[w2,w0,w3,w4,w1,w98,w5],[w36,w2,w0,w3,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_0 : LevelN true s27_T 8 s27_d_8_0 := levelStep_fast (nl := 191) (nx := s27_x_7) (decHints s27_P 844 [4051004921019040483,3548290131619525811,2176381241127024499,3706410761278659355,4111549025220817139,47865105965457262,17792993353503209999,16191281851972658850,14046730470278865058,15056132706784170224,13514295039954739,230531317396341507,10363614450111762238,577780960605656314,2517635405997689608,16148502744829808720,9454378342740271199,3546361182283117359,3689977744016488241,3922422189482160923,17302679066723221758,17892769382962360420,10732938980206252018,17340249037963567840,17447194610034077896,578717706936647728,8574872214455742539,12615127935648485856,10313245002559069711,5692553669697864510,3472328102148833339,14192531276767822594,2323823206678582518,1030115883484246830,12903921450405266179,17311869920761283507,17951157831339229176,14624239875175759621,9394368637495455547,17340811863682875551,12667210934734483638,3459612253575427004,2179795214830528256,3320629670270431712,5133881412109661759,5411097703238188846,16651902903648379009,12989526265123172677,1225279778364595009,12760973044085993729,4900216909438481588,8176135466498343348,8581452822372017015,3333683894726648567,5109085570556919407,8012803958801519918,5418818846908959551,8589229907877524299,4548408793992736819,6004956319566585678,2880121233788363605,17674365278481220479,17434263133248331607,17656936328554481503,3395449282220127621,217283242235982320,280688838832041987,3337168019479605301,9164308880032870879,9604867751099571718,3315026807588016608,5989314392738651730,6138933324660465493,5428391586616071499,5887301428931032395,16380487241864377627,684415165441026561,2662230991781647135,721109332539679986,2661665102662413914,130229949007]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_1 : List (List Nat) := [[w47,w2,w0,w3,w4,w1,w5],[w2,w0,w3,w4,w8,w1,w5],[w2,w0,w3,w8,w1,w5],[w37,w2,w0,w3,w4,w1,w5],[w17,w2,w0,w3,w1,w5],[w2,w11,w0,w3,w4,w1,w5],[w2,w0,w3,w4,w1,w12,w5],[w22,w2,w0,w3,w4,w1,w5],[w9,w2,w0,w3,w4,w1,w5],[w6,w2,w0,w3,w4,w1],[w2,w0,w3,w4,w1,w25,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_1 : LevelN true s27_T 8 s27_d_8_1 := levelStep_fast (nl := 191) (nx := s27_x_7) (decHints s27_P 921 [269934555262092629,72346785737113675,225209675430245175,3472275524213015299,4561586785390777136,17501768759394631693,2585159910976315575,10304244120915235410,1375692943334424591,17330967091522442687,16650343330187460727,5278746030495464436,5410918209458650926,11577612804698936497,1690845985362797728,5841656836636755831,8211157351344129041,2591194590103073871,18266337691828162140,7913942197281652711,10374032357653769540,17785960979340663024,16556234280735104105,15479287473933501506,76962809303077958,12790646576225136913,9939744892464689524,2158372228716147172,17294736263371228837,4654452862983076877,10333358812690030622,11537782780751462244,6646876425476498592,3386714955820518631,224905511702491141,2158789487724462564,723565711160631046,7052359260377079370,18229555545905694260,14280851697926392095,6147950898058728436,16102141065671197878,5482699467355059553,10117274506666409919,13122918400095099662,17852110348348346252,6185164078927103735,17926169901455599861,17675554298818133177,14468030148201215260,15203827735023708356,16487783021425262127,6088679584328971728,15124444271973651246,6165248982748459765,17505145939048620511,5429182478120013132,1546165630286056837,14260064295070788701,6004793838037965662,6292854164415012805,5645109650084978453,17752329729688804123,17137392704186503080,2098219881059450832,7029991435741812254,6156947555602259965,5903610871592112598,4475870987344026910,909507711477895637,13242083981832909279,14950196731654735812,14379827547902680857,17782113169396786895,17854464990995894178,11257300596162460693,7837947113379591551,2952463459370826782,8716311453977136959,12462276854132110677,14940019062339874428,7804991908530801099,13677194702608132597,14934977942062870753,2158624998507945470,18123012288665915272,3815602558324150194,17419715891267172719,13510697686230496486,7636344940675413235,7851128448094257231,3815591475697400527,17343164810707291963,16069027020191100930,2186602448353194704,1689036785361019185,16725789703647745911,14419948647139373793,12790586956945256823,3346586925478594580,12972933135743612788,18282034241]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_2 : List (List Nat) := [[w19,w2,w0,w3,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_2 : LevelN true s27_T 8 s27_d_8_2 := levelStep_fast (nl := 191) (nx := s27_x_7) (decHints s27_P 91 [1294205524078821649,5411101429436325361,17600546847942895383,16069044612379504834,6193045394467746768,8581451490456243007,5462722266138619127,8206866184502554414,12421329271]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8 : List (List Nat) := (s27_d_8_0 ++ (s27_d_8_1 ++ s27_d_8_2))
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := (LevelN_append s27_l_8_0 (LevelN_append s27_l_8_1 s27_l_8_2))
def s27_x_8 := toC16 s27_d_8
theorem s27_n_8 : 22 = s27_d_8.length := rfl
def s27_d_9 : List (List Nat) := [[w2,w0,w3,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9 : LevelN true s27_T 9 s27_d_9 := levelStep_fast (nl := 22) (nx := s27_x_8) (decHints s27_P 42 [5425490597964216335,17843535568355770127,5412794189020213105,4969655050674829086,3322342585247396975,12911664204928564111,2017]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 10 := lowSearch s27_B s27_l_9 (by decide +kernel)

def T_raw : Nat := 10199532993085650743
def wit : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s27_T) (V := 12) (p0 := 0) (p1 := 48) (p2 := 50) (p3 := 54) (by decide +kernel) (by decide +kernel) s27_B (by change LowN true s27_R s27_T 10; exact s27_L) h hlt

end PEqualNP.Outside.V_meta_128292__k12

theorem PEqualNP.Outside.V_meta_128292__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10199532993085650743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10199532993085650743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128292__k12.upper, PEqualNP.Outside.V_meta_128292__k12.lower⟩
