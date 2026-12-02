import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128097__k13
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
def w0 : Nat := 18446462603027742720
def w1 : Nat := 12297829382473034410
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18442521884633399280
def w6 : Nat := 18432388630850633676
def w7 : Nat := 18446727516610621680
def w8 : Nat := 18446639212082995360
def w9 : Nat := 6148820867675914240
def w10 : Nat := 12297818344407081120
def w11 : Nat := 11574427654092267680
def w12 : Nat := 264913582878960
def w13 : Nat := 18446742978492890880
def w14 : Nat := 1085086035472220160
def w15 : Nat := 281406257299440
def w16 : Nat := 6148909172203540560
def w17 : Nat := 47851476196393130
def w18 : Nat := 71777149870080240
def w19 : Nat := 18432372086636605632
def w20 : Nat := 3689345503322124336
def w21 : Nat := 18446744009285042160
def w22 : Nat := 67555025218437360
def w23 : Nat := 1085102528146640640
def w24 : Nat := 17348130476094714048
def w25 : Nat := 57421771435671756
def w26 : Nat := 18446650250148948650
def w27 : Nat := 1084258154755919628
def w28 : Nat := 18442240478376099840
def w29 : Nat := 5787213827046133840
def w30 : Nat := 17361376567555522560
def w31 : Nat := 17216961135462248174
def w32 : Nat := 723401728380766730
def w33 : Nat := 2459565876494606882
def w34 : Nat := 18397485201154441040
def w35 : Nat := 18374967890207113200
def w36 : Nat := 14757382013288497344
def w37 : Nat := 12297641735351828480
def w38 : Nat := 6872211557990727680
def w39 : Nat := 18432107379212156928
def w40 : Nat := 18398892232440938240
def w41 : Nat := 18229723555195321596
def w42 : Nat := 12295014589755599520
def w43 : Nat := 66992066674950382
def w44 : Nat := 1085350949055099120
def w45 : Nat := 187647121205930
def w46 : Nat := 18441865175543753386
def w47 : Nat := 4222124651642880
def w48 : Nat := 71776119077928960
def w49 : Nat := 11574990612635754658
def w50 : Nat := 17578658688232845552
def w51 : Nat := 18422818335611355050
def w52 : Nat := 6147507294877799760
def w53 : Nat := 18442520853841248000
def w54 : Nat := 17361640450346250240
def w55 : Nat := 18085043209519168250
def w56 : Nat := 18432388579311026112
def w57 : Nat := 18379188984066604800
def w58 : Nat := 12659248767391674286
def w59 : Nat := 3689292520605548544
def w60 : Nat := 18429010879589711808
def w61 : Nat := 18446473641093696010
def w62 : Nat := 12288259087233755784
def w63 : Nat := 17365863605790044400
def w64 : Nat := 18446463633819894000
def w65 : Nat := 18433514547937607632
def w66 : Nat := 18446479147241770764
def w67 : Nat := 18398892576038322000
def w68 : Nat := 14902075604643794638
def w69 : Nat := 13889366167627297008
def w70 : Nat := 12297829339523361440
def w71 : Nat := 3472328296227680304
def w72 : Nat := 18442428082547632800
def w73 : Nat := 18389322289388977968
def w74 : Nat := 18445883091680293104
def w75 : Nat := 15914838024376868060
def w76 : Nat := 18389305796714557488
def w77 : Nat := 17362220992485851136
def w78 : Nat := 18446743322090274640
def w79 : Nat := 18446463333172183210
def w80 : Nat := 1085097073538173450
def w81 : Nat := 71776849222369450
def w82 : Nat := 17723336826295808240
def w83 : Nat := 6144129543616877892
def w84 : Nat := 16204198715729174752
def w85 : Nat := 18420003542893920160
def w86 : Nat := 9757796331596458
def w87 : Nat := 1012762419733073422
def w88 : Nat := 12297828652328593920
def w89 : Nat := 12153149036796881064
def w90 : Nat := 18432283850828456064
def w91 : Nat := 71776806272696480
def w92 : Nat := 14757311369666396288
def w93 : Nat := 18446727310452191424
def w94 : Nat := 4503530908942320
def w95 : Nat := 3689327842416599072
def w96 : Nat := 18445336677350834170
def w97 : Nat := 17723071912712929280
def w98 : Nat := 6148914669761680720
def w99 : Nat := 6148914326164296960
def w100 : Nat := 2814792717434890
def w101 : Nat := 15046755950319947984
def w102 : Nat := 12659513689564487840
def w103 : Nat := 18398876083363901520
def w104 : Nat := 12295108391841366000
def w105 : Nat := 18436892299198529500
def w106 : Nat := 18446550907555369040
def w107 : Nat := 3689330050029789730
def w108 : Nat := 14355429974016048
def w109 : Nat := 18432123923426184972
def w110 : Nat := 11719105792155230368
def w111 : Nat := 18422818292661682080
def w112 : Nat := 11577242403860029600
def w113 : Nat := 18446687779573189836
def w114 : Nat := 868082074056920076
def w115 : Nat := 1080880403494997760
def w116 : Nat := 12249977906276641280
def w117 : Nat := 6151635617443676160
def w118 : Nat := 6149085781258793200
def w119 : Nat := 13775712468136176
def w120 : Nat := 17216698429492559872
def w121 : Nat := 15986934255957377024
def w122 : Nat := 18398611856975790080
def w123 : Nat := 18085032171453214960
def w124 : Nat := 5787390436101386480
def w125 : Nat := 17361553176610775200
def w126 : Nat := 11574515958619894000
def w127 : Nat := 1030792151280
def w128 : Nat := 17506321826814554866
def w129 : Nat := 18442417087431352480
def w130 : Nat := 18443366309563727856
def w131 : Nat := 18445055228143861760
def w132 : Nat := 12649678472152395660
def w133 : Nat := 39407098044088460
def w134 : Nat := 12659337080509235200
def w135 : Nat := 18422817605466914560
def w136 : Nat := 3689292726763978800
def w137 : Nat := 281251638476748
def w138 : Nat := 18429011085748142064
def w139 : Nat := 18389322083230547712
def w140 : Nat := 15986896717943201244
def w141 : Nat := 3689348801857008432
def w142 : Nat := 3689348595698578176
def w143 : Nat := 70932776479359228
def w144 : Nat := 18384537154654240546
def w145 : Nat := 18377781652132396810
def w146 : Nat := 18432388304433119104
def w147 : Nat := 18446743665687658400
def w148 : Nat := 6872316355192774480
def w149 : Nat := 6870909023258566490
def w150 : Nat := 280719062531920
def w151 : Nat := 6149008514797120170
def w152 : Nat := 18432294880304474760
def w153 : Nat := 4487038234521840
def w154 : Nat := 17213020425657839328
def w155 : Nat := 17216945682169913568
def w156 : Nat := 18401706982208700160
def w157 : Nat := 14355369844473890
def w158 : Nat := 18446650207199275680
def w159 : Nat := 1098596834357477376
def w160 : Nat := 18442256971050520320
def w161 : Nat := 68399450148765936
def w162 : Nat := 14754073788958179312
def w163 : Nat := 1085103558938791920
def w164 : Nat := 18446500132451983906
def w165 : Nat := 11038065953290
def w166 : Nat := 18446743708637331370
def w167 : Nat := 730144440490
def w168 : Nat := 17364456273855836410
def w169 : Nat := 3674993371882992384
def w170 : Nat := 9847833801217706154
def w171 : Nat := 17294086455919964160
def w172 : Nat := 17216875038547812512
def w173 : Nat := 18389322220669501216
def w174 : Nat := 11578649778743910560
def w175 : Nat := 49258808130601120
def w176 : Nat := 12299225719290962080
def w177 : Nat := 18441870690281762734
def w178 : Nat := 71776170617536524
def w179 : Nat := 17216960113260031488
def w180 : Nat := 6510615555426900570
def w181 : Nat := 17723341293061797120
def w182 : Nat := 18422801799987261600
def w183 : Nat := 3689292666634436642
def w184 : Nat := 1085086078421893130
def w185 : Nat := 18446556405113509200
def w186 : Nat := 18397485888349208560
def w187 : Nat := 6147694899049332720
def w188 : Nat := 4222167601315850
def w189 : Nat := 18443929259517280240
def w190 : Nat := 18446462645977415690
def w191 : Nat := 12299049110235709440
def w192 : Nat := 16544214028044
def w193 : Nat := 1084522862180368332
def w194 : Nat := 17348147020308742092
def w195 : Nat := 1085367441729519600
def w196 : Nat := 14757395207428033728
def w197 : Nat := 4223155443794160
def w198 : Nat := 18379190014858756080
def w199 : Nat := 3689348741727466274
def w200 : Nat := 6148914618222073156
def w201 : Nat := 13892690884632035520
def w202 : Nat := 262705969688302
def w203 : Nat := 275951648832250
def w204 : Nat := 17361652519204354810
def w205 : Nat := 18445899635894321148
def w206 : Nat := 3688504376926679856
def w207 : Nat := 18446743854666219468
def w208 : Nat := 13889313184910721216
def w209 : Nat := 18082228416801733360
def w210 : Nat := 11577242446809702570
def w211 : Nat := 768438411859724970
def w212 : Nat := 9982943851654580874
def w213 : Nat := 66991731667501216
def w214 : Nat := 18441958634032136106
def w215 : Nat := 18433233279119261696
def w216 : Nat := 281268818345936
def w217 : Nat := 18398787778836275200
def w218 : Nat := 18389217767064838176
def w219 : Nat := 18445066266209815050
def w220 : Nat := 18445071763767955210
def w221 : Nat := 12289385004320729740
def w222 : Nat := 18441953411351902954
def w223 : Nat := 9581324715297322
def w224 : Nat := 17732923536900096
def w225 : Nat := 18443365278771576576
def w226 : Nat := 18388478689092370416
def w227 : Nat := 6150322087595234650
def w228 : Nat := 18441957903887695616
def w229 : Nat := 18438018216285503456
def w230 : Nat := 18378907569219370766
def w231 : Nat := 3940709804408846
def w232 : Nat := 17216713882784894478
def w233 : Nat := 71776265106817058
def w234 : Nat := 18437172829282500352
def w235 : Nat := 17723248521768181920
def w236 : Nat := 57984729979158734
def w237 : Nat := 17709549861013353924
def w238 : Nat := 14757170666537746568
def w239 : Nat := 12297923141609127920
def w240 : Nat := 18442521541036015520
def w241 : Nat := 57421479377895560
def w242 : Nat := 67554681621053600
def w243 : Nat := 18442521197438631760
def w244 : Nat := 18442334280461866320
def w245 : Nat := 18420003886491303920
def w246 : Nat := 45037027076342000
def w247 : Nat := 14757170907055915200
def w248 : Nat := 18379172491392184320
def w249 : Nat := 281449206972410
def w250 : Nat := 18443647853259980800
def w251 : Nat := 264707424448704
def w252 : Nat := 18422818679208738810
def w253 : Nat := 14757958217511128270
def w254 : Nat := 17216958927849057516
def w255 : Nat := 47851433246720160
def w256 : Nat := 57421719896064192
def w257 : Nat := 5787214514240901360
def w258 : Nat := 17361640793943634000
def w259 : Nat := 17723342323853948400
def w260 : Nat := 11574427997689651440
def w261 : Nat := 12297829236444146312
def w262 : Nat := 17578661986767729648
def w263 : Nat := 13889313391069151472
def w264 : Nat := 18446478056320077326
def w265 : Nat := 18446463290222510240
def w266 : Nat := 176609055252640
def w267 : Nat := 6872316011595390720
def w268 : Nat := 18084767257870336000
def w269 : Nat := 14178673876263027908
def w270 : Nat := 12659529495044140800
def w271 : Nat := 12297652773417781770
def w272 : Nat := 17361464872083148880
def w273 : Nat := 14974414888423640832
def w274 : Nat := 17361658025352429564
def w275 : Nat := 5859552896077615184
def w276 : Nat := 18446738554676574970
def w277 : Nat := 3473172721158008880
def w278 : Nat := 18378908608601456640
def w279 : Nat := 17294087486712115440
def w280 : Nat := 12731870419501494448
def w281 : Nat := 16927600444109941482
def w282 : Nat := 4919131752989213764
def w283 : Nat := 12658122850304700330
def w284 : Nat := 11719107999768421026
def w285 : Nat := 17940362863843014904
def w286 : Nat := 6076574518398440532
def w287 : Nat := 18158790778715962368
def w288 : Nat := 17577817561837401072
def w289 : Nat := 17149969068787297792
def w290 : Nat := 3617008641903833650
def w291 : Nat := 18014673391583296000
def w292 : Nat := 17207390840222969548
def w293 : Nat := 5832250510525092080
def w294 : Nat := 11596945995831746800
def w295 : Nat := 14916149568230969088
def w296 : Nat := 13902824189954408688
def w297 : Nat := 14973571339666640844
def w298 : Nat := 6124988953138320640
def w299 : Nat := 18436881252542641616
def w300 : Nat := 18441958591082463136
def w301 : Nat := 17216960800454799008
def w302 : Nat := 18443349816889307376
def w303 : Nat := 54044088894226640
def w304 : Nat := 16131577063619354590
def w305 : Nat := 18400299993871875930
def w306 : Nat := 18436875754984501456
def w307 : Nat := 18432294845944736384
def w308 : Nat := 1098613533190328112
def w309 : Nat := 17352352600746356928
def w310 : Nat := 13527497718107952
def w311 : Nat := 15987459676486688222
def w312 : Nat := 2242545224836390656
def w313 : Nat := 17433980618889359616
def w314 : Nat := 66992006545408224
def w315 : Nat := 66991104602275854
def w316 : Nat := 1229764104815706096
def w317 : Nat := 17216961075332706016
def w318 : Nat := 17216698489622102030
def w319 : Nat := 17216699391565234400
def w320 : Nat := 18441958865960370144
def w321 : Nat := 18441957964017237774
def w322 : Nat := 16204198775858716910
def w323 : Nat := 18446743871846088656
def w324 : Nat := 13229323908481024
def w325 : Nat := 3399987921526140672
def w326 : Nat := 2459246803374112752
def w327 : Nat := 15987075543201579136
def w328 : Nat := 18424225667545563040
def w329 : Nat := 6148997476731166880
def w330 : Nat := 11574532451294314480
def w331 : Nat := 2531902737912897568
def w332 : Nat := 12659530182238908320
def w333 : Nat := 23926403818127600
def w334 : Nat := 6149102273933213680
def w335 : Nat := 18398893263233089520
def w336 : Nat := 17709544346275344576
def w337 : Nat := 18428729679490842624
def w338 : Nat := 18446743803126611904
def w339 : Nat := 281200098869184
def w340 : Nat := 13792205142556656
def w341 : Nat := 18442240684534530096
def w342 : Nat := 3658951359791052
def w343 : Nat := 18432107430751764492
def w344 : Nat := 18429010054955990784
def w345 : Nat := 17578657657440694272
def w346 : Nat := 4557377841657745152
def w347 : Nat := 12299236714407242400
def w348 : Nat := 18445055271093534730
def w349 : Nat := 18445634722311442188
def w350 : Nat := 13889365961468866752
def w351 : Nat := 6148920210269493850
def w352 : Nat := 6148925664877961040
def w353 : Nat := 12297834837081501600
def w354 : Nat := 6148915056308737450
def w355 : Nat := 6148915356956448240
def w356 : Nat := 1085103258291081130
def w357 : Nat := 2531906045037716258
def w358 : Nat := 49258851080274090
def w359 : Nat := 6869396808222965760
def w360 : Nat := 18446709855705096416
def w361 : Nat := 15453292334606
def w362 : Nat := 1022202216686
def w363 : Nat := 18374388447579140336
def w364 : Nat := 17153909778591706638
def w365 : Nat := 18446692194799571152
def w366 : Nat := 1085088243085410818
def w367 : Nat := 18302049378547658992
def w368 : Nat := 15983518966682279376
def w369 : Nat := 15987163847729205456
def w370 : Nat := 15987177248027172096
def w371 : Nat := 18401426606743552000
def w372 : Nat := 11601167776886005920
def w373 : Nat := 18446463676769566970
def w374 : Nat := 18445335603609009920
def w375 : Nat := 18085042135777344000
def w376 : Nat := 18446743021442563850
def w377 : Nat := 71776162027601930
def w378 : Nat := 18443928228725128960
def w379 : Nat := 778571665642490574
def w380 : Nat := 792363097690933770
def w381 : Nat := 61925439783567580
def w382 : Nat := 18424224980350795520
def w383 : Nat := 5826620925090222300
def w384 : Nat := 18446727173013237920
def w385 : Nat := 18446479138651836170
def w386 : Nat := 18445320141726740720
def w387 : Nat := 18446727559560294650
def w388 : Nat := 18446726829415854160
def w389 : Nat := 18443912766842859760
def w390 : Nat := 1130122761900851370
def w391 : Nat := 18445336634401161200
def w392 : Nat := 18389228770771053090
def w393 : Nat := 18389322229259435810
def w394 : Nat := 18379095568527895050
def w395 : Nat := 18379189027016277770
def w396 : Nat := 17365863648739717370
def w397 : Nat := 14178669461036646592
def w398 : Nat := 3544667365259161648
def w399 : Nat := 68962400102318320
def w400 : Nat := 1082287778378878720
def w401 : Nat := 6193857894752256240
def w402 : Nat := 18445898553562562304
def w403 : Nat := 18374967941746720764
def w404 : Nat := 18229722472863562752
def w405 : Nat := 18446743184651321136
def w406 : Nat := 71776325236359216
def w407 : Nat := 18433232179607633664
def w408 : Nat := 3530593616420352048
def w409 : Nat := 17347865768670265344
def w410 : Nat := 1084241610541891584
def w411 : Nat := 17361376773713952816
def w412 : Nat := 18442465603381939392
def w413 : Nat := 18442521678474969024
def w414 : Nat := 18379189035606212364
def w415 : Nat := 3743336746938728688
def w416 : Nat := 18445618178097414144
def w417 : Nat := 281457796907004
def w418 : Nat := 12297923184558800890
def w419 : Nat := 12297641778301501450
def w420 : Nat := 14757451540219101180
def w421 : Nat := 18446649562954181130
def w422 : Nat := 6148821211273298000
def w423 : Nat := 18445899429735890892
def w424 : Nat := 3688504170768249600
def w425 : Nat := 3689347710935314994
def w426 : Nat := 14757397466580831950
def w427 : Nat := 15987177093408349404
def w428 : Nat := 12297827174859843752
def w429 : Nat := 6148913587429921876
def w430 : Nat := 23925716623360080
def w431 : Nat := 18432388837009063932
def w432 : Nat := 45036726428631210
def w433 : Nat := 18433233055780962252
def w434 : Nat := 18085043166569495280
def w435 : Nat := 17361641137541017760
def w436 : Nat := 1085102571096313610
def w437 : Nat := 17361641524088074490
def w438 : Nat := 17361641274979971264
def w439 : Nat := 1085102579686248204
def w440 : Nat := 12659530225188581290
def w441 : Nat := 11574427697041940650
def w442 : Nat := 5788621201930014800
def w443 : Nat := 45036683478958240
def w444 : Nat := 11574251045037015040
def w445 : Nat := 70369817935872250
def w446 : Nat := 723390690314813440
def w447 : Nat := 17339123139398922400
def w448 : Nat := 1083695196212432650
def w449 : Nat := 18422537230001766400
def w450 : Nat := 281105609588650
def w451 : Nat := 17316604797659443280
def w452 : Nat := 47850746051952640
def w453 : Nat := 18374967589559402410
def w454 : Nat := 18229445395933298688
def w455 : Nat := 278159262022908
def w456 : Nat := 18388477864458649392
def w457 : Nat := 18446515585744318512
def w458 : Nat := 14974187289516638208
def w459 : Nat := 12297791853048793224
def w460 : Nat := 17361588498421825728
def w461 : Nat := 1085099281151364108
def w462 : Nat := 71776995251257548
def w463 : Nat := 9838301035402668714
def w464 : Nat := 12252792698994076170
def w465 : Nat := 67553994426286080
def w466 : Nat := 723578337436019370
def w467 : Nat := 18446740762289765628
def w468 : Nat := 11574438692158220970
def w469 : Nat := 12249978636421081770
def w470 : Nat := 18446744069414584320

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
def s0_d_1 : List (List Nat) := [[w31,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w31,w2],[w31,w2],[w33,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w4,w84],[w75,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w31,w2],[w33,w4,w2],[w11,w4,w2],[w29,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w1,w280],[w281,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w31,w2],[w282,w1,w2],[w1,w208,w2],[w71,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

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
def s3_d_2 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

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
def s4_d_2 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 434041037028460038
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8,16,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w55,w41],[w32,w114]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w1,w2,w41],[w32,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12306]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 241509215155913562
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,4,[2,1,3],false),(1085102592571150095,3,[0,3,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,2)]),(2,[]),(1,[(1,1,2)]),(0,[]),(1,[]),(3,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16,64,256,512]
def s6_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,4,0,1,7,5,8,9,6,3]]
def s6_d_2 : List (List Nat) := [[w41,w51,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [2]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w4,w2,w51,w5],[w115,w4,w2,w51],[w283,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 1) (nx := s6_x_2) (decHints s6_P 3 [548]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 3 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w4,w2,w3,w51],[w1,w4,w2,w3,w5],[w115,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 22 [1819461134880744227,6623349]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 16 [7518162891241965536,120]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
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
def s7_d_1 : List (List Nat) := [[w284,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w11,w1,w4],[w32,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 215050163612025596
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,64,128,512]
def s8_QM : List Nat := [1,2,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [2272]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 552825289704212396
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[3,2,0],true),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[1,3,0],false),(71777214294589695,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(3,[(0,1,2)]),(3,[]),(0,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(0,[(2,0,1)]),(4,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128,256,512,1024]
def s9_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,4,1,5,0,9,3,13,10,11,7,6,12,8,14,16],[17,18,19,15,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44]]
def s9_d_3 : List (List Nat) := [[w1,w209,w41,w3],[w1,w168,w41,w3],[w89,w285,w41,w3],[w143,w89,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [4]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 4 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w1,w4,w2,w128,w3],[w1,w4,w2,w3,w144],[w1,w4,w2,w3,w145],[w100,w1,w4,w2,w3],[w17,w32,w4,w2,w3],[w1,w4,w2,w209,w3],[w116,w1,w2,w41,w3],[w114,w116,w1,w2,w3],[w116,w1,w4,w2,w6],[w116,w1,w4,w2,w5],[w1,w4,w2,w168,w3],[w17,w1,w2,w41,w3],[w17,w114,w1,w2,w3],[w17,w1,w4,w2,w6],[w17,w169,w1,w4,w2],[w17,w1,w4,w2,w5],[w17,w115,w1,w4,w2],[w89,w1,w4,w2,w3],[w89,w4,w2,w3],[w143,w1,w4,w2,w3],[w89,w1,w2,w41,w3],[w89,w2,w41,w3],[w286,w2,w41,w3],[w1,w2,w287,w41,w3],[w143,w1,w2,w41,w3],[w62,w1,w4,w2,w3],[w27,w1,w4,w2,w3],[w170,w1,w4,w2,w3],[w170,w4,w2,w3],[w1,w4,w2,w288,w3],[w42,w1,w4,w2,w3],[w42,w4,w2,w3,w5],[w42,w4,w2,w3],[w52,w4,w2,w3,w5],[w210,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 4) (nx := s9_x_3) (decHints s9_P 66 [12916773663894017538,1885359681409389360,4932050877133636624,5911856349887284260,6710018]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 35 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w33,w1,w4,w2,w3],[w32,w1,w4,w2,w3],[w116,w1,w4,w2,w3],[w17,w1,w4,w2,w3],[w1,w4,w2,w41,w3],[w1,w2,w41,w3],[w114,w1,w2,w3],[w1,w4,w2,w3,w6],[w169,w1,w4,w2,w3],[w1,w4,w2,w3,w5],[w115,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 35) (nx := s9_x_4) (decHints s9_P 243 [3688538882145596208,8193511181293519362,1162495300572668693,6578410174773663115,8768792286824215915,13453152946467418929,13925167498849533115,72389660023921696,1230627439165571586,336438144639585340,89511774843429120,2167000746945536286,2440989633627777824,13993583580354257184,3293538783224409034,4597838557320577536,1518014349217828151,1230892410107810069,4648411061]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 11 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 11) (nx := s9_x_5) (decHints s9_P 26 [4252369033928718384,1707263405923283083,155]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 1076376735147101936
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,64,128,512,1024,2048]
def s10_QM : List Nat := [1,2,4,8,256,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2784]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 1934325555421256408
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[3,2,0],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[3,2,0],false),(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false),(71777214294589695,3,[1,2,0],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[3,0,1],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(1,0,1)]),(0,[(2,0,1)]),(5,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,6,7,9,11,12],[0,1,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,64,128,512,2048,4096]
def s11_QM : List Nat := [1,2,4,32,256,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 8 8 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,4,1,2,7,3,8,9,12,13,15,17,18,19,10,11],[14,16,20,5,6,21,22,23,24,25,26,27,28,29,30]]
def s11_d_3 : List (List Nat) := [[w32,w4,w101,w3],[w211,w29,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w32,w4,w31,w2,w3],[w1,w4,w84,w2,w3],[w1,w4,w289,w2],[w1,w4,w101,w2,w3],[w33,w4,w2,w55,w3],[w32,w33,w4,w2,w3],[w290,w1,w2,w3],[w1,w4,w171,w55,w3],[w1,w4,w2,w291],[w11,w1,w4,w2,w3],[w29,w1,w4,w171,w3],[w115,w29,w1,w4,w3],[w1,w292,w2,w3],[w293,w1,w4,w2,w3],[w294,w1,w4,w2,w3],[w89,w1,w4,w2,w3],[w212,w1,w4,w2,w3],[w1,w4,w295,w2],[w170,w1,w4,w2,w3],[w1,w296,w4,w2,w3],[w211,w1,w4,w2,w3],[w210,w1,w4,w2,w3],[w1,w297,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 28 [5996280532982641184,19196472649292683]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 23 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w1,w4,w31,w2,w3],[w33,w1,w4,w2,w3],[w11,w1,w4,w2,w3],[w1,w4,w2,w55,w3],[w32,w1,w4,w2,w3],[w29,w1,w4,w2,w3],[w116,w1,w4,w2,w3],[w298,w1,w4,w2,w3],[w1,w4,w2,w41,w3],[w71,w1,w4,w2,w3],[w169,w1,w4,w2,w3],[w1,w4,w171,w2,w3],[w115,w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 23) (nx := s11_x_4) (decHints s11_P 266 [2605054347075125760,3760540882103778130,3472442439012258635,2612739885035106372,6567094889281110658,811229718112258596,4766099580639118128,2460391603550957602,23497890648469940,1230913308411475013,12759015690875306544,3536733289333138220,5985586476635501091,2283926456825295083,1513227273141761072,5850228783170329637,14069293761588761617,1447110414533919795,17]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 13 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 13) (nx := s11_x_5) (decHints s11_P 24 [725461724638676832,8867916536250151019]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 12948046500200494
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32]
def s12_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 1943895850660535034
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s13_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 17213583384201326306
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s14_QM : List Nat := [1,4,8,16,256,4096]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w1,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 13052783572705136
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (57421771435671756,4,[4,0,2],false) := mkSlice (w := 2) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (3472328296227680304,3,[3,4,0],true) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (9838263505978427528,4,[3,4,2],false) := mkSlice (w := 3) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (14757395258967641292,6,[3,0,4,2],false) := mkSlice (w := 2) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (56294136361779,4,[2,3,0],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (187647121205930,4,[3,1,2],false) := mkSlice (w := 1) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (47851476196393130,3,[4,2,1],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (12297829382473034410,6,[4,1,3,2],false) := mkSlice (w := 1) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SliceProp true s15_R s15_T (3689348814741910323,7,[0,2,4,3],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SliceProp true s15_R s15_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_18 : SliceProp true s15_R s15_T (71777214294589695,7,[4,0,2,1],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_19 : SliceProp true s15_R s15_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_20 : SliceProp true s15_R s15_T (281470681808895,5,[3,1,2,0],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_21 : SliceProp true s15_R s15_T (17361641481138401520,4,[4,0,1,3],true) := mkSlice (w := 4) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_22 : SliceProp true s15_R s15_T (67555025218437360,3,[1,4,0],true) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_23 : SliceProp true s15_R s15_T (225176545447116,3,[3,2,0],false) := mkSlice (w := 2) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(4919131752989213764,4,[2,3,4],false),(23925738098196565,4,[1,2,4],false),(361700864190383365,4,[1,3,4],false),(57421771435671756,4,[4,0,2],false),(217020518514230019,4,[0,3,4],false),(2459565876494606882,4,[2,4,3],false),(3472328296227680304,3,[3,4,0],true),(71776119077928960,3,[0,1,2],false),(14355442858917939,3,[0,2,4],false),(9838263505978427528,4,[3,4,2],false),(14757395258967641292,6,[3,0,4,2],false),(56294136361779,4,[2,3,0],false),(187647121205930,4,[3,1,2],false),(6148914691236517205,5,[1,2,3,4],false),(47851476196393130,3,[4,2,1],false),(12297829382473034410,6,[4,1,3,2],false),(3689348814741910323,7,[0,2,4,3],false),(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,7,[4,0,2,1],false),(18446462603027742720,4,[0,1,2,3],false),(281470681808895,5,[3,1,2,0],false),(17361641481138401520,4,[4,0,1,3],true),(67555025218437360,3,[1,4,0],true),(225176545447116,3,[3,2,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_23
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,1,2),(1,3,0)]),(4,[(2,0,1)]),(0,[(1,0,1)]),(5,[(1,0,1)]),(6,[]),(7,[]),(8,[]),(1,[(0,0,2)]),(0,[(2,0,1)]),(9,[(1,0,2),(1,1,2)]),(4,[(1,0,1)]),(10,[(1,0,3),(1,2,3)]),(9,[(2,0,2)]),(2,[(1,0,1)]),(11,[]),(4,[]),(12,[]),(13,[]),(2,[(2,0,1)]),(4,[(0,0,2)]),(2,[(0,0,2)]),(14,[]),(15,[]),(10,[]),(10,[(3,2,3),(1,0,3)]),(10,[(3,2,3),(1,4,0)]),(15,[(1,2,3),(1,0,3)]),(16,[]),(5,[]),(3,[]),(17,[]),(18,[]),(9,[(1,0,2)]),(18,[(1,0,1),(0,4,2)]),(19,[]),(11,[(0,0,2)]),(12,[(1,0,1)]),(20,[]),(9,[(2,1,2)]),(15,[(1,2,3)]),(9,[(1,1,2)]),(9,[]),(18,[(0,0,2)]),(16,[(1,2,3),(0,4,0)]),(1,[(2,0,1)]),(10,[(1,2,3)]),(21,[]),(18,[(2,0,1),(1,0,2)]),(2,[(1,0,1),(0,3,2)]),(18,[(1,0,2),(0,4,3)]),(18,[(3,0,3),(3,4,2)]),(18,[(3,2,3),(3,0,2)]),(16,[(1,1,2),(0,4,0)]),(16,[(1,1,2),(2,4,0)]),(16,[(1,1,2),(0,4,3)]),(16,[(1,1,2),(2,4,3)]),(22,[]),(10,[(3,2,3)]),(23,[]),(5,[(2,0,1)]),(15,[(1,0,3)]),(10,[(1,0,3)]),(15,[(3,2,3)]),(16,[(2,0,3),(1,1,3)]),(16,[(2,0,3),(1,1,2)]),(16,[(2,0,3),(1,2,3)]),(16,[(1,1,3),(0,4,0)]),(15,[(3,2,3),(1,4,0)]),(15,[(3,2,3),(1,0,3)]),(5,[(3,0,1)]),(4,[(3,0,2)]),(18,[(2,0,1),(3,4,2)]),(18,[(3,1,2)]),(12,[(3,1,2)]),(18,[(1,1,2),(0,4,0)]),(16,[(2,0,1)]),(16,[(1,1,3),(2,4,2)]),(12,[(3,0,1)]),(18,[(3,1,2),(3,4,0)]),(18,[(3,1,2),(3,4,3)]),(16,[(2,0,3),(1,4,2)]),(2,[(3,0,2)]),(18,[(2,0,2),(1,0,1)]),(18,[(2,0,2)]),(18,[(1,0,2)]),(18,[(2,0,1)]),(18,[(1,0,1),(0,4,3)]),(18,[(1,0,1)]),(16,[(2,0,2)]),(18,[(2,0,2),(2,0,1)]),(18,[(0,2,3),(1,0,2)]),(16,[(1,1,3)]),(18,[(1,1,2)]),(16,[(3,1,3)]),(18,[(3,0,2)]),(16,[(1,1,2)]),(16,[(2,1,2)]),(18,[(0,2,3),(3,4,0)]),(16,[(1,2,3)]),(18,[(0,2,3),(3,0,2)]),(18,[(3,2,3),(1,4,1)]),(16,[(3,1,3),(3,4,0)]),(16,[(3,1,3),(1,4,2)]),(18,[(3,2,3),(3,4,0)]),(18,[(1,0,2),(2,4,1)]),(18,[(0,0,3),(1,4,1)]),(18,[(0,0,3),(3,4,2)]),(16,[(2,0,3)]),(16,[(2,0,1),(1,4,3)]),(16,[(2,0,1),(1,4,2)]),(16,[(2,0,2),(1,4,3)]),(16,[(0,0,3)]),(18,[(0,2,3)]),(18,[(3,2,3)]),(18,[(0,0,3)]),(16,[(3,2,3)]),(18,[(3,0,3)]),(18,[(3,1,3)]),(16,[(2,0,3),(2,4,2)]),(16,[(1,2,3),(2,4,0)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,8,9,10,11,12,14,17,18,19,21],[0,1,2,3,7,13,15,16,20,22,23,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,256,512,1024,2048,4096,16384,131072,262144,524288,2097152]
def s15_QM : List Nat := [1,2,4,8,128,8192,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 123 123 262143 13 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,68719738881]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,1,20,0,33,18,25,26,40,31,49,19,34,32,30,8],[17,7,44,59,37,9,5,24,16,61,45,35,87,42,98,64],[48,97,6,43,63,86,55,75,39,90,94,14,88,50,60,12],[101,23,11,52,95,29,65,27,28,58,21,79,22,123,127,36],[228,4,126,200,202,238,240,246,263,264,85,125,128,130,137,141],[143,149,162,197,198,199,201,203,239,270,124,129,140,142,144,146],[148,46,195,205,209,54,219,220,231,265,268,312,116,117,131,132],[133,139,147,150,153,41,167,189,194,212,218,222,229,235,236,244],[248,249,251,253,254,255,258,78,84,355,91,96,115,119,134,135],[145,38,165,166,170,173,184,186,187,188,190,191,192,204,206,208],[216,223,225,230,237,247,250,259,260,261,266,271,272,275,73,74],[299,311,81,369,379,512,99,136,138,151,152,154,158,161,169,171],[172,182,185,193,196,210,211,213,214,217,221,224,56,233,234,243],[245,252,256,257,262,267,269,273,274,276,284,287,298,301,346,357],[358,375,377,386,401,406,407,408,409,422,427,428,442,560,638,694],[160,163,168,177,178,180,181,183,226,232,66,277,278,279,281,286],[288,289,290,291,292,293,294,295,296,300,308]]
def s15_d_3 : List (List Nat) := [[w213,w4,w5,w8],[w90,w46,w5,w8],[w146,w214,w5,w8],[w38,w1,w19,w5],[w9,w10,w19,w5],[w9,w10,w56,w5],[w117,w1,w19,w5],[w1,w299,w5,w0],[w24,w35,w46,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 9 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w43,w4,w5,w0,w8],[w43,w4,w2,w8,w13],[w213,w4,w2,w3,w8],[w43,w4,w5,w8],[w43,w4,w2,w8,w147],[w4,w2,w3,w300,w8],[w4,w172,w3,w5,w8],[w91,w4,w31,w5,w8],[w4,w301,w2,w3,w8],[w1,w4,w63,w65,w0],[w1,w4,w215,w65,w7],[w216,w1,w4,w65,w7],[w1,w2,w85,w19,w0],[w17,w4,w28,w5,w8],[w47,w17,w4,w5,w8],[w25,w2,w40,w8],[w4,w2,w40,w5,w8],[w4,w40,w5,w8],[w9,w2,w6,w5,w8],[w9,w6,w5,w8],[w14,w1,w6,w5,w8],[w1,w2,w90,w5,w0],[w1,w90,w5,w0],[w1,w6,w28,w5,w8],[w47,w1,w6,w5,w8],[w1,w4,w57,w5,w8],[w4,w217,w5,w8],[w17,w92,w5,w8],[w17,w4,w129,w5,w8],[w1,w2,w90,w5,w8],[w1,w90,w5,w8],[w1,w6,w129,w5,w8],[w2,w3,w90,w46,w8],[w1,w3,w218,w302,w8],[w2,w3,w146,w214,w8],[w1,w146,w5,w8],[w1,w3,w173,w130,w8],[w303,w1,w3,w173,w8],[w91,w1,w4,w129,w5],[w38,w1,w6,w5,w7],[w38,w1,w2,w3,w19],[w17,w148,w4,w5,w0],[w15,w47,w17,w11,w4],[w17,w174,w4,w5,w0],[w14,w9,w11,w6,w5],[w11,w1,w19,w5,w0],[w1,w102,w6,w5,w0],[w149,w6,w5,w0],[w11,w6,w5,w131,w0],[w148,w1,w6,w5,w0],[w15,w47,w11,w1,w6],[w174,w1,w6,w5,w0],[w149,w304,w3,w5,w0],[w149,w4,w305,w5,w0],[w1,w6,w5,w219,w0],[w1,w2,w34,w19,w0],[w1,w2,w34,w306,w0],[w150,w175,w1,w4,w2],[w1,w132,w5,w0,w7],[w29,w1,w19,w5,w0],[w17,w4,w72,w5,w7],[w17,w176,w4,w5,w0],[w1,w36,w103,w5,w0],[w1,w2,w73,w103,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 9) (nx := s15_x_3) (decHints s15_P 100 [3462689834773061875,18139289541532169743,5418792957011540768,13527406229130558283,12343042404424305425,13118704562946685867,5457221406912984251,2247311603450755915,2183014426114744560,8138422881093488315,12343547508147685135,7763004067882597297,188075204103437]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w151,w2,w6,w5,w0],[w37,w2,w152,w5,w0],[w118,w1,w6,w5,w0],[w37,w1,w19,w5,w0],[w1,w6,w72,w5,w7],[w104,w1,w6,w5,w7],[w9,w42,w6,w5,w7],[w9,w1,w19,w5,w0],[w9,w10,w6,w5,w7],[w9,w1,w19,w5,w7],[w9,w10,w2,w3,w19],[w9,w10,w2,w3,w76],[w9,w10,w36,w3,w5],[w18,w9,w10,w4,w5],[w9,w1,w56,w5,w7],[w9,w10,w2,w3,w56],[w62,w1,w5,w74,w0],[w1,w2,w307,w5,w0],[w117,w1,w6,w5,w7],[w42,w1,w19,w5,w0],[w1,w6,w5,w220,w0],[w221,w1,w5,w0,w7],[w1,w176,w6,w5,w0],[w52,w1,w19,w5,w0],[w1,w24,w77,w5,w0],[w24,w2,w46,w5,w0],[w1,w6,w28,w5,w93],[w308,w1,w6,w5,w0],[w1,w309,w6,w5,w0],[w12,w58,w6,w5,w0],[w58,w6,w5,w0,w66],[w49,w6,w5,w0,w66],[w49,w77,w6,w5,w0],[w49,w6,w28,w5,w0],[w15,w49,w6,w5,w0],[w15,w27,w1,w60,w0],[w44,w1,w6,w5,w0],[w1,w30,w19,w5,w0],[w16,w10,w6,w5,w0],[w10,w1,w19,w5,w0],[w10,w19,w6,w5,w0],[w10,w19,w5,w0],[w10,w6,w28,w5,w0],[w16,w1,w19,w5,w0],[w16,w19,w6,w5,w0],[w16,w19,w5,w0],[w15,w1,w60,w6,w7],[w6,w46,w5,w0,w7],[w86,w6,w5,w0,w7],[w1,w19,w222,w5,w0],[w223,w1,w19,w5,w0],[w310,w1,w19,w5,w0],[w1,w19,w28,w5,w0],[w153,w1,w6,w5,w0],[w153,w1,w6,w28,w5],[w12,w6,w177,w5,w0],[w12,w6,w46,w5,w0],[w15,w224,w1,w2,w6],[w2,w60,w46,w5,w0],[w6,w46,w5,w74,w0],[w119,w6,w46,w5,w0],[w86,w6,w5,w74,w0],[w94,w1,w2,w6,w0],[w94,w1,w2,w6,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 9) (nx := s15_x_3) (decHints s15_P 44 [13479822406268465935,12695448350587220255,12331402972752491738,1102057094866993375,13523002823028044979,13453864751440181937,6]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_2 : List (List Nat) := [[w94,w1,w2,w6],[w15,w94,w1,w2,w6],[w24,w3,w46,w0,w7],[w1,w24,w35,w39,w0],[w12,w24,w3,w46,w0],[w178,w58,w2,w6,w0],[w27,w58,w35,w6,w0],[w58,w2,w35,w6,w0],[w178,w49,w2,w6,w0],[w49,w2,w6,w225,w0],[w27,w49,w35,w6,w0],[w1,w2,w19,w53,w0],[w2,w35,w6,w177,w0],[w2,w35,w6,w46,w0],[w2,w226,w6,w46,w0],[w1,w2,w76,w67,w0],[w16,w2,w76,w67,w0],[w25,w10,w2,w67,w0],[w227,w311,w2,w3,w0],[w10,w4,w67,w5,w0],[w10,w1,w56,w5,w0],[w10,w56,w5,w0],[w18,w10,w4,w60,w0],[w18,w1,w24,w56,w0],[w18,w1,w24,w73,w0],[w1,w24,w63,w56,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 9) (nx := s15_x_3) (decHints s15_P 19 [7772046766718009179,12763013004069428075,804961063412]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := (s15_d_4_0 ++ (s15_d_4_1 ++ s15_d_4_2))
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append s15_l_4_0 (LevelN_append s15_l_4_1 s15_l_4_2))
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 154 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := [[w43,w4,w2,w3,w0,w8],[w4,w172,w2,w3,w0,w8],[w4,w31,w3,w5,w0,w8],[w4,w31,w2,w3,w8,w13],[w43,w4,w2,w3,w8],[w4,w172,w2,w3,w8],[w4,w31,w3,w5,w8],[w4,w31,w2,w3,w8,w147],[w91,w4,w31,w2,w3,w8],[w43,w11,w4,w5,w0],[w43,w11,w4,w2,w0,w13],[w11,w4,w2,w3,w228,w0],[w11,w4,w120,w3,w5,w0],[w11,w4,w179,w2,w3,w0],[w45,w43,w4,w2,w5,w0],[w1,w4,w3,w229,w0,w7],[w1,w4,w84,w3,w0,w21],[w15,w1,w4,w84,w3,w0],[w18,w1,w4,w84,w3,w0],[w312,w1,w4,w2,w3,w0],[w12,w1,w4,w3,w230,w0],[w12,w231,w1,w4,w3,w0],[w15,w87,w1,w4,w3,w0],[w87,w1,w4,w3,w35,w0],[w1,w4,w2,w313,w3,w0],[w43,w42,w4,w2,w5,w0],[w43,w1,w4,w5,w0,w7],[w12,w43,w1,w4,w5,w0],[w43,w1,w4,w2,w0,w21],[w15,w43,w1,w4,w2,w0],[w314,w1,w4,w2,w3,w0],[w315,w1,w4,w2,w3,w0],[w43,w1,w4,w2,w35,w0],[w43,w23,w1,w4,w2,w0],[w316,w1,w4,w2,w3,w0],[w15,w1,w4,w120,w2,w3],[w1,w4,w154,w3,w0,w7],[w12,w1,w4,w154,w3,w0],[w1,w4,w155,w3,w5,w0],[w1,w4,w232,w3,w5,w0],[w1,w4,w317,w2,w3,w0],[w1,w4,w318,w2,w3,w0],[w1,w4,w319,w2,w3,w0],[w22,w1,w4,w155,w3,w0],[w1,w4,w2,w3,w320,w0],[w1,w4,w2,w3,w321,w0],[w1,w4,w322,w2,w3,w0],[w1,w4,w3,w65,w0,w7],[w1,w4,w2,w65,w0,w13],[w48,w1,w4,w2,w65,w0],[w1,w4,w65,w0,w7],[w1,w4,w2,w215,w65,w0],[w1,w4,w2,w65,w0,w323],[w216,w1,w4,w2,w65,w0],[w324,w1,w4,w2,w65,w0],[w325,w1,w4,w2,w3,w0],[w1,w4,w101,w63,w3,w0],[w233,w1,w4,w2,w5,w0],[w4,w121,w2,w3,w8],[w1,w4,w2,w234,w5,w0],[w326,w1,w4,w2,w3,w0],[w1,w4,w121,w3,w5,w7],[w4,w327,w2,w3,w8],[w33,w4,w3,w5,w26,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 216 [13489243090315178763,3616975380679471631,3539336532645052915,3526625336769852943,1085634926992298225,17307107976441437745,13500583395730980880,1156211447155505937,2248759935438639647,17423038344099667760,17435329032447528736,7916438053224299371,533356852359011025,937788864313085197,6774614777576827797,6869098654512516476,11026288813552997443,12989492627555035947,4017548641748383521,2177420945533248017,14988298491782480176,1460]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w33,w4,w2,w3,w72,w0],[w1,w2,w85,w6,w0,w7],[w14,w1,w2,w85,w6,w0],[w18,w1,w4,w2,w85,w0],[w1,w4,w2,w57,w85,w0],[w1,w4,w2,w3,w328,w0],[w4,w2,w3,w122,w8],[w17,w4,w5,w0,w8],[w329,w4,w2,w3,w0],[w4,w2,w3,w40,w8],[w9,w2,w3,w6,w8],[w25,w9,w2,w3,w8],[w9,w92,w2,w3,w8],[w95,w9,w2,w3,w8],[w9,w4,w2,w3,w5,w8],[w9,w4,w3,w5,w8],[w22,w9,w4,w3,w8],[w1,w2,w6,w5,w0,w8],[w1,w6,w5,w0,w8],[w14,w1,w2,w3,w6,w8],[w1,w2,w3,w90,w0],[w14,w95,w1,w2,w3,w8],[w14,w1,w4,w3,w5,w8],[w91,w1,w4,w2,w5,w0],[w1,w4,w3,w28,w5,w8],[w47,w1,w4,w3,w5,w8],[w1,w4,w2,w3,w57,w8],[w23,w1,w4,w2,w3,w8],[w92,w2,w3,w51,w8],[w95,w2,w3,w51,w8],[w4,w2,w3,w217,w8],[w17,w92,w2,w3,w8],[w17,w4,w5,w8],[w10,w92,w2,w3,w8],[w1,w2,w6,w5,w8],[w1,w6,w5,w8],[w1,w2,w3,w90,w8],[w1,w2,w3,w218,w8],[w1,w2,w3,w146,w8],[w1,w92,w3,w5,w8],[w1,w2,w3,w173,w8],[w95,w1,w2,w3,w5,w8],[w95,w1,w3,w5,w8],[w22,w95,w1,w3,w8],[w91,w1,w4,w2,w5,w8],[w1,w4,w2,w3,w129,w8],[w91,w1,w4,w5,w8],[w1,w4,w3,w129,w5,w8],[w38,w4,w2,w235,w3],[w1,w4,w2,w156,w5,w0],[w38,w1,w2,w6,w5,w0],[w38,w1,w2,w3,w6,w7],[w38,w1,w4,w3,w5,w7],[w38,w1,w4,w2,w3,w21],[w15,w38,w1,w4,w2,w3],[w20,w38,w1,w2,w3,w7],[w18,w38,w1,w4,w2,w3],[w23,w38,w1,w4,w2,w3],[w38,w1,w4,w2,w156,w5],[w38,w1,w2,w6,w5],[w38,w330,w1,w4,w2,w3],[w180,w2,w3,w6,w0],[w180,w4,w2,w3,w0,w13],[w11,w55,w6,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 546 [12842923853780267203,12835558088034685811,5457038162126396939,12974643978551721803,4431286676321546252,12759000047290725555,17384441994174155536,12914010098102243618,13912517676633670836,5418757563012041527,3797864565114528587,13527410438604895411,2517999275637666221,15551216146547690257,5855230047460262167,13486929544276473163,13525631161412662241,5452546283455362228,2068295119571039279,3671756660917621233,13453294126463541163,11196710768367301434,17816013580030639231,13020812278796432466,5412821746433962804,237339563327697678,3702225121021288945,4560845645256373067,13123381612215841976,9204156195525620459,3696101860520015038,12817608800828345243,13047415598026453275,13479761833343917908,4592358509821229537,5425440053376890041,17632502459491727167,13021407032790436855,62821756304667444,5418776553948505267,1008121180316194123,12818679353672682400,17634887454128551092,13066377333178059651,1004834104026641748,3873088042833326896,13527506767496656051,5428261123457239883,5428327714501933899,5425568153186172235,79292705626016597,1244325809134175408,9172470081164218911,1239446414916913406,13795086149484899168,4554604920194592822,5844464027524088666,1282143470950406965,463236873067]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w17,w11,w4,w28,w5,w0],[w17,w11,w4,w5,w0,w21],[w15,w17,w11,w4,w5,w0],[w47,w17,w11,w4,w5,w0],[w25,w11,w2,w40,w0],[w11,w4,w2,w40,w5,w0],[w11,w4,w40,w5,w0],[w9,w11,w2,w6,w5,w0],[w9,w11,w6,w5,w0],[w9,w11,w2,w3,w6,w7],[w14,w9,w11,w2,w3,w6],[w14,w9,w11,w4,w3,w5],[w20,w9,w11,w2,w3,w7],[w11,w1,w6,w5,w0,w7],[w14,w11,w1,w6,w5,w0],[w11,w6,w5,w96,w0],[w11,w1,w6,w28,w5,w0],[w11,w1,w6,w5,w0,w21],[w15,w11,w1,w6,w5,w0],[w47,w11,w1,w6,w5,w0],[w11,w1,w2,w3,w19,w0],[w1,w102,w2,w3,w6,w0],[w18,w11,w1,w4,w5,w0],[w1,w102,w4,w3,w5,w0],[w11,w1,w4,w57,w5,w0],[w15,w14,w11,w1,w4,w3],[w148,w1,w4,w2,w3,w0],[w149,w4,w3,w5,w0],[w11,w4,w3,w5,w131,w0],[w148,w1,w4,w3,w5,w0],[w15,w47,w11,w1,w4,w3],[w174,w1,w4,w3,w5,w0],[w331,w1,w102,w2,w3,w0],[w175,w1,w4,w2,w3,w0],[w1,w332,w4,w2,w3,w0],[w236,w29,w2,w3,w0],[w29,w68,w2,w3,w0,w13],[w15,w1,w68,w2,w3,w0],[w1,w2,w6,w5,w0,w61],[w1,w6,w5,w0,w61],[w1,w2,w97,w6,w5,w0],[w29,w4,w2,w181,w3,w0],[w1,w2,w237,w5,w0],[w32,w52,w6,w5,w0],[w32,w1,w6,w28,w5,w0],[w15,w32,w1,w6,w5,w0],[w1,w4,w3,w5,w219,w0],[w1,w75,w3,w5,w0,w7],[w1,w75,w2,w3,w0,w21],[w15,w1,w75,w2,w3,w0],[w18,w1,w75,w2,w3,w0],[w23,w1,w75,w2,w3,w0],[w1,w2,w34,w6,w0,w7],[w1,w2,w34,w6,w0,w78],[w25,w1,w2,w34,w0,w78],[w1,w2,w34,w105,w5,w0],[w1,w2,w34,w105,w0,w13],[w1,w2,w3,w105,w0,w78],[w133,w1,w2,w34,w0,w13],[w133,w1,w2,w3,w0,w78],[w1,w4,w34,w5,w0,w7],[w1,w4,w2,w34,w0,w21],[w15,w1,w4,w2,w34,w0],[w18,w1,w4,w2,w34,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 245 [11592066618435240975,6878673097134399732,15561257357418639864,1365912072809859857,17591002331761851153,1231372465556491443,14826151442613318075,2255076337929532408,17776051857978756119,1267190113651867473,17384165817004964715,13497500671035903042,16865411466760604849,5452528715507693233,4103758619436906175,5977278681931103152,49785250750788192,1005585847268274539,9652351306479013706,2482525234356199647,8897738713454458683,5475158523431531883,1277732641849127185,917346284787035099,630340443176484625,13793278234665880333,11293816998682236857,13357694982839836633,2604366743]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w88,w4,w2,w34,w0,w13],[w23,w1,w4,w2,w34,w0],[w1,w2,w34,w105,w0,w7],[w1,w2,w34,w105,w0,w78],[w133,w1,w2,w34,w0,w78],[w20,w1,w2,w34,w0,w7],[w150,w1,w4,w2,w34,w7],[w175,w1,w4,w2,w34,w0],[w88,w4,w2,w34,w0,w78],[w1,w2,w6,w5,w0,w106],[w1,w134,w2,w6,w5,w0],[w15,w1,w134,w4,w2,w3],[w37,w132,w2,w3,w0],[w1,w132,w2,w5,w0],[w1,w132,w2,w3,w0,w7],[w29,w1,w6,w5,w0,w7],[w29,w1,w2,w3,w19,w0],[w20,w1,w102,w2,w3,w0],[w10,w36,w2,w3,w51,w0],[w1,w36,w2,w3,w182,w0],[w20,w1,w2,w3,w182,w0],[w14,w1,w238,w2,w3,w79],[w14,w183,w1,w2,w3,w79],[w184,w183,w1,w2,w3,w0],[w114,w1,w4,w3,w79,w7],[w20,w1,w2,w3,w122,w7],[w17,w4,w5,w26,w7],[w17,w4,w2,w72,w5,w0],[w17,w4,w2,w5,w0,w185],[w17,w52,w4,w5,w0,w7],[w1,w4,w103,w5,w0,w7],[w17,w16,w4,w5,w0,w7],[w17,w1,w36,w5,w0,w7],[w17,w20,w1,w5,w0,w7],[w17,w1,w4,w28,w5,w7],[w15,w17,w1,w4,w5,w7],[w15,w47,w17,w1,w4,w2],[w1,w36,w2,w3,w103,w0],[w20,w1,w2,w3,w103,w0],[w17,w1,w2,w73,w0,w7],[w1,w123,w6,w5,w0],[w1,w2,w186,w6,w0],[w1,w4,w2,w186,w0,w13],[w124,w1,w6,w5,w0],[w23,w124,w1,w4,w3,w0],[w18,w1,w4,w2,w135,w0],[w333,w1,w4,w2,w3,w0],[w151,w2,w3,w6,w0],[w151,w4,w2,w3,w5,w0],[w37,w2,w6,w5,w0,w26],[w37,w2,w3,w152,w0],[w37,w4,w2,w3,w72,w0],[w187,w1,w2,w6,w5,w0],[w52,w37,w2,w6,w5,w0],[w37,w1,w6,w5,w0,w7],[w118,w1,w2,w3,w6,w0],[w37,w1,w2,w3,w19,w0],[w118,w1,w4,w3,w5,w0],[w334,w1,w4,w2,w3,w0],[w1,w239,w4,w2,w3,w0],[w20,w118,w1,w2,w3,w0],[w1,w4,w2,w3,w335,w0],[w1,w2,w6,w5,w26,w7],[w1,w6,w5,w26,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 204 [13383426211228735931,8906641527891664860,8869471590727199732,15842422937512709619,11073032953368271628,13779529663380192437,7561910156368015579,3726562642673449407,5404404435552351116,14696336625188922544,10304368920881394864,8499623849547453623,3800016878582069497,7758313934715740539,12804039085767990043,1273200475587197777,15418515147382412651,11040490150084590943,17498384307018055263,14123112251774071235,1491488437123316518,500432502738170187,1360310603]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := [[w14,w1,w2,w6,w5,w26],[w1,w125,w6,w5,w0],[w80,w1,w6,w5,w0],[w1,w2,w152,w5,w0],[w1,w2,w6,w72,w5,w0],[w1,w2,w6,w240,w0],[w23,w107,w1,w2,w3,w0],[w1,w4,w2,w3,w72,w7],[w1,w4,w3,w72,w5,w7],[w14,w1,w4,w2,w3,w72],[w241,w81,w1,w2,w5,w0],[w157,w81,w1,w2,w5,w0],[w81,w23,w1,w4,w2,w0],[w157,w242,w1,w2,w3,w0],[w188,w157,w1,w2,w3,w0],[w1,w2,w6,w243,w0],[w45,w4,w2,w40,w5,w0],[w45,w9,w2,w6,w5,w0],[w1,w2,w6,w244,w5,w0],[w1,w82,w6,w5,w0],[w1,w2,w336,w3,w0],[w1,w2,w245,w6,w0],[w126,w1,w6,w5,w0],[w23,w126,w1,w4,w3,w0],[w25,w1,w2,w40,w189,w0],[w246,w25,w1,w2,w40,w0],[w42,w4,w2,w40,w5,w0],[w1,w4,w40,w5,w0,w7],[w12,w1,w4,w40,w5,w0],[w18,w1,w4,w2,w40,w0],[w1,w4,w2,w35,w40,w0],[w104,w1,w2,w6,w5,w0],[w9,w42,w2,w6,w5,w0],[w9,w1,w2,w6,w5,w7],[w9,w1,w6,w5,w0,w7],[w9,w1,w6,w5,w7],[w12,w9,w1,w6,w5,w0],[w14,w9,w1,w2,w6,w5],[w9,w1,w2,w3,w19,w0],[w9,w10,w2,w3,w6,w7],[w9,w1,w2,w3,w19,w7],[w9,w1,w2,w35,w6,w0],[w9,w1,w2,w3,w76,w7],[w25,w9,w10,w2,w3,w7],[w104,w1,w4,w3,w5,w7],[w104,w1,w4,w2,w3,w7],[w14,w104,w1,w4,w2,w3],[w9,w42,w4,w3,w5,w7],[w9,w10,w4,w3,w5,w7],[w9,w1,w36,w3,w5,w7],[w20,w9,w1,w3,w5,w7],[w18,w9,w1,w4,w5,w7],[w9,w1,w247,w2,w3,w64],[w136,w9,w1,w2,w3,w64],[w9,w1,w4,w3,w248,w7],[w22,w9,w1,w36,w3,w7],[w22,w20,w9,w1,w3,w7],[w23,w9,w1,w4,w3,w7],[w9,w10,w36,w2,w3,w7],[w9,w10,w36,w2,w3],[w20,w9,w10,w2,w3,w7],[w9,w10,w4,w2,w3,w21],[w18,w9,w10,w4,w2,w3],[w9,w1,w2,w3,w56,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 201 [12344592793220486475,1993804982160284853,14870617743429407003,1969397659780954800,13779672719814668399,12759556036531783420,15416016392445800881,7758328228366848433,13454144988214139755,4254865571624236730,10760988244653183291,10484743944646261657,9867786004834106171,5425663209411122389,9868746732310982477,10329950556867719501,18104238585904624857,2248155978496683987,17397284378972756216,17402174748338106248,15024277581377249185,11671018028226262998,1117156829881465965,45561]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_5 : List (List Nat) := [[w9,w1,w2,w3,w73,w7],[w1,w239,w4,w2,w3,w7],[w1,w4,w19,w5,w0],[w16,w4,w24,w3,w0,w7],[w58,w4,w2,w3,w0,w66],[w12,w27,w58,w4,w3,w0],[w49,w4,w2,w3,w0,w66],[w49,w4,w2,w77,w3,w0],[w12,w27,w49,w4,w3,w0],[w10,w4,w2,w3,w19,w0],[w16,w4,w2,w3,w19,w0],[w27,w62,w1,w5,w0],[w62,w1,w6,w5,w0,w7],[w62,w1,w2,w39,w5,w0],[w27,w62,w1,w3,w0,w7],[w62,w1,w2,w3,w74,w0],[w83,w1,w6,w5,w0,w7],[w12,w83,w1,w6,w5,w0],[w83,w1,w2,w60,w5,w0],[w83,w1,w24,w3,w0,w7],[w83,w1,w2,w35,w6,w0],[w1,w2,w6,w5,w0,w158],[w117,w1,w2,w6,w5,w0],[w42,w1,w6,w5,w0,w7],[w12,w1,w6,w5,w96,w0],[w1,w2,w6,w5,w131,w0],[w249,w1,w2,w6,w5,w0],[w1,w2,w6,w5,w0,w190],[w1,w2,w6,w5,w250,w0],[w221,w1,w2,w5,w0],[w1,w2,w6,w5,w0,w185],[w1,w191,w2,w6,w5,w0],[w52,w1,w6,w5,w0,w7],[w12,w52,w1,w6,w5,w0],[w1,w2,w6,w5,w0,w93],[w159,w1,w2,w6,w5,w0],[w27,w1,w24,w5,w0],[w1,w24,w6,w5,w0,w7],[w14,w1,w24,w6,w5,w0],[w1,w24,w2,w39,w5,w0],[w1,w24,w6,w5,w0,w93],[w1,w6,w5,w0,w93],[w251,w1,w6,w5,w0],[w159,w1,w24,w6,w5,w0],[w1,w24,w39,w5,w0],[w1,w24,w6,w28,w5,w0],[w1,w24,w6,w5,w0,w21],[w15,w1,w24,w6,w5,w0],[w47,w1,w24,w6,w5,w0],[w58,w2,w6,w5,w0],[w49,w2,w6,w5,w0],[w1,w2,w6,w5,w0,w66],[w1,w2,w77,w6,w5,w0],[w27,w1,w30,w6,w5,w0],[w12,w27,w1,w6,w5,w0],[w27,w58,w6,w5,w0],[w27,w49,w6,w5,w0],[w49,w6,w5,w0],[w27,w1,w6,w5,w0,w66],[w1,w6,w5,w0,w66],[w192,w1,w6,w5,w0],[w27,w1,w77,w6,w5,w0],[w27,w1,w60,w5,w0],[w27,w1,w6,w28,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 367 [13454134479598704307,12876027406236170934,13238730477519943602,912870816036379318,13452618298638929083,13976843136488566986,12780013665978792811,12815974106217649853,13271921952381954900,16084308689673093876,7740303935235751872,13452464046635423179,5115170744373590970,15307468049572654077,1272532210212582580,7732934226613501265,3124290572529249131,13708793495050456251,3146797128151904950,13022919945144585547,14480399606862230714,16094375304409852747,3128677154507412784,7758449945945549739,1021098492726815531,13054630813838854389,14320241547881982802,13165915854576078256,1637505662298012860,7771824736361491262,3121756964693699547,18220919457138144555,7717963276506984354,12739195425537117099,12784429729700360422,13167323248665031670,13523108376152350230,10334627508534623147,6896434532282266622,15759978657142106987,10325543334783857080,5959717422262055611,14826677147150957483,43]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_6 : List (List Nat) := [[w15,w27,w1,w6,w5,w0],[w193,w1,w2,w6,w5,w0],[w1,w30,w6,w5,w0,w7],[w10,w2,w6,w5,w0],[w16,w2,w6,w5,w0],[w12,w1,w6,w5,w7],[w1,w2,w19,w6,w5,w0],[w1,w2,w19,w5,w0],[w10,w1,w6,w5,w0,w7],[w10,w6,w5,w0,w7],[w10,w6,w5,w0],[w16,w1,w6,w5,w0,w7],[w16,w6,w5,w0,w7],[w1,w60,w6,w5,w0,w7],[w1,w39,w6,w5,w0,w7],[w1,w19,w6,w5,w0,w7],[w1,w19,w6,w5,w0],[w1,w19,w5,w0,w7],[w1,w19,w5,w0],[w108,w1,w5,w0,w7],[w1,w6,w28,w5,w0,w7],[w1,w6,w28,w5,w7],[w15,w1,w6,w5,w7],[w1,w2,w109,w6,w5,w0],[w12,w14,w1,w6,w5,w0],[w12,w1,w109,w6,w5,w0],[w1,w109,w6,w5,w0],[w12,w1,w6,w160,w5,w0],[w12,w1,w6,w160,w0],[w12,w1,w60,w6,w5,w0],[w12,w1,w39,w6,w5,w0],[w12,w1,w6,w28,w5,w0],[w12,w47,w1,w6,w5,w0],[w1,w194,w2,w6,w5,w0],[w1,w2,w337,w6,w5,w0],[w1,w2,w6,w5,w0,w338],[w339,w1,w2,w6,w5,w0],[w224,w1,w2,w6,w5,w0],[w1,w2,w60,w39,w5,w0],[w1,w2,w60,w6,w0,w21],[w15,w1,w2,w60,w6,w0],[w2,w39,w6,w46,w5,w0],[w2,w6,w46,w5,w0],[w86,w2,w39,w6,w5,w0],[w86,w2,w6,w5,w0],[w1,w39,w6,w5,w74,w0],[w1,w6,w5,w74,w0],[w119,w1,w39,w6,w5,w0],[w119,w1,w6,w5,w0],[w137,w1,w2,w39,w5,w0],[w340,w1,w2,w6,w5,w0],[w1,w2,w6,w341,w5,w0],[w342,w1,w2,w6,w5,w0],[w15,w1,w2,w6,w28,w0],[w1,w2,w6,w28,w0,w21],[w1,w2,w6,w28,w21],[w70,w2,w6,w5,w0],[w98,w2,w6,w5,w0],[w1,w2,w343,w6,w5,w0],[w15,w47,w1,w2,w6,w0],[w15,w47,w1,w2,w6],[w1,w2,w60,w6,w0,w93],[w1,w24,w60,w6,w0,w7],[w58,w24,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_6 : LevelN true s15_T 5 s15_d_5_6 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 506 [6031774899871741211,7762866623817907637,13504970834209500091,7767525642954632043,5829546240284268875,7713940120739952309,7758410191912550315,13165348480409824013,13796479952288527060,13530703819779128253,13165909638492589558,13164420931079878331,13527524016192886452,15471191492587637579,13031288078500933970,13632232356242487028,13504971243629833206,17554797331813309227,17573291673072286500,12758933824619995090,12876555180538122458,12343147277864119124,13046765238044543757,16623031138348627638,18066593653508715700,5425700632594705206,5452628755350207807,15471752266827894187,13167316761274921182,1510593404624561851,2191930638023589151,13021268482373675851,14044108884212930228,6153875576031720720,12329361910082498783,12352049255955675825,6148739482364064949,6618965418408520619,894926989805972251,13066549366406336945,6249507128591341233,13066397428093793205,12032509093229823221,912837281876128171,868150138882476812,13669919157122587129,15791011290571412922,18065544856877357915,12352066919641189825,13072572147953274219,6536149520422992566,1953244725743283115,5425547941336787797,12747076247269108587,12760755393226991284,14318838450104637115,14525435619912888512,7738580212009741072,13429570723110106783,12878811374012832694,13373908804228035254,3862269653595830]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_7 : List (List Nat) := [[w1,w24,w2,w77,w3,w0],[w10,w24,w3,w6,w0,w7],[w16,w24,w3,w6,w0,w7],[w1,w24,w3,w39,w0,w7],[w1,w24,w3,w19,w0,w7],[w1,w24,w35,w6,w0],[w12,w1,w24,w3,w39,w0],[w24,w2,w3,w46,w0],[w58,w2,w3,w6,w0,w66],[w12,w27,w58,w3,w6,w0],[w12,w58,w2,w3,w6,w0],[w49,w2,w3,w6,w0,w66],[w49,w2,w77,w3,w6,w0],[w12,w27,w49,w3,w6,w0],[w178,w27,w1,w2,w6,w0],[w27,w1,w2,w6,w225,w0],[w27,w1,w2,w6,w53,w0],[w27,w1,w2,w35,w6,w0],[w12,w27,w1,w35,w6,w0],[w27,w1,w35,w6,w0],[w12,w1,w6,w53,w0],[w1,w2,w6,w53,w0,w7],[w1,w6,w53,w0,w7],[w1,w2,w344,w6,w53,w0],[w44,w1,w2,w3,w6,w0],[w1,w30,w2,w3,w19,w0],[w44,w1,w2,w3,w6],[w44,w1,w3,w6,w0],[w16,w10,w2,w3,w6,w0],[w10,w1,w2,w3,w19,w0],[w10,w2,w3,w19,w6,w0],[w10,w2,w3,w19,w0],[w16,w1,w2,w3,w19,w0],[w16,w2,w3,w19,w6,w0],[w16,w2,w3,w19,w0],[w2,w3,w6,w46,w0,w7],[w86,w2,w3,w6,w0,w7],[w1,w2,w3,w19,w222,w0],[w223,w1,w2,w3,w19,w0],[w1,w2,w35,w109,w6,w0],[w1,w2,w35,w252,w6,w0],[w14,w1,w2,w35,w6,w0],[w1,w2,w35,w39,w6,w0],[w12,w2,w3,w6,w177,w0],[w12,w2,w3,w6,w46,w0],[w2,w3,w6,w46,w74,w0],[w119,w2,w3,w6,w46,w0],[w86,w2,w3,w6,w74,w0],[w1,w2,w226,w39,w6,w0],[w10,w1,w2,w3,w76,w0],[w10,w2,w3,w76,w0],[w16,w1,w2,w3,w76,w0],[w16,w2,w3,w76,w0],[w25,w16,w10,w2,w3,w0],[w25,w1,w2,w67,w0,w7],[w25,w16,w2,w67,w0,w7],[w12,w110,w4,w50,w3,w0],[w15,w1,w4,w50,w3,w0],[w1,w4,w50,w3,w35,w0],[w12,w1,w4,w3,w130,w0],[w12,w161,w1,w4,w3,w0],[w110,w4,w3,w130,w0],[w161,w110,w4,w3,w0],[w110,w4,w50,w3,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_7 : LevelN true s15_T 5 s15_d_5_7 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 263 [8870388932206458715,13252848016602544207,18291738591746153917,11068356077556817044,16915027256999115691,17843204450157561072,8055731360392863625,8048763519852871093,11469290817873407773,14029752691372902135,2007397013413543357,15804792422826060603,6250378036570838491,16954739456781236639,18066646526372066645,17632920129693279497,13267405757151559553,7714256505747339446,13312288154084112495,12939750717643159958,15058189102307026167,13695257014582488027,3390643983416530173,13905513978651348955,12368841483631176619,17679913723067282767,3942541618738842513,13310028860413966067,3599211420638820022,12247995687097530699,10068759644678860619,13526762398232001467,10055266364076762806,10055268571192130986]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_8 : List (List Nat) := [[w1,w4,w345,w50,w3,w0],[w1,w4,w3,w138,w0,w7],[w1,w4,w2,w138,w0,w13],[w1,w69,w4,w3,w0,w21],[w15,w1,w69,w4,w3,w0],[w18,w1,w69,w4,w3,w0],[w23,w1,w69,w4,w3,w0],[w1,w69,w4,w138,w0,w13],[w346,w1,w69,w4,w3,w0],[w18,w1,w4,w2,w139,w0],[w1,w4,w2,w35,w139,w0],[w1,w162,w4,w3,w0,w7],[w12,w1,w162,w4,w3,w0],[w1,w4,w2,w3,w28,w158],[w117,w1,w4,w3,w5,w7],[w15,w117,w1,w4,w2,w3],[w227,w4,w2,w3,w0],[w42,w4,w2,w3,w131,w0],[w1,w347,w4,w2,w3,w0],[w1,w4,w3,w5,w220,w0],[w1,w4,w2,w3,w348,w0],[w15,w1,w253,w2,w3,w0],[w1,w140,w3,w5,w0,w7],[w12,w1,w140,w3,w5,w0],[w1,w140,w2,w3,w0,w21],[w15,w1,w140,w2,w3,w0],[w15,w1,w191,w4,w2,w3],[w1,w176,w4,w3,w5,w0],[w1,w4,w3,w5,w349,w0],[w44,w1,w4,w3,w5,w0],[w195,w1,w4,w2,w3,w0],[w15,w18,w1,w4,w2],[w16,w10,w4,w3,w5,w0],[w10,w1,w36,w3,w5,w0],[w18,w10,w1,w4,w5,w0],[w10,w36,w3,w5,w0],[w20,w10,w3,w5,w0],[w18,w10,w4,w5,w0],[w10,w4,w3,w28,w5,w0],[w1,w4,w67,w5,w0,w7],[w16,w4,w67,w5,w0,w7],[w1,w56,w5,w0,w7],[w153,w1,w4,w3,w5,w0],[w153,w1,w4,w3,w28,w5],[w12,w1,w4,w57,w5,w0],[w15,w195,w1,w4,w2,w3],[w70,w4,w2,w3,w28,w0],[w94,w1,w4,w2,w3,w0],[w94,w1,w4,w2,w3,w28],[w94,w1,w4,w2,w3],[w98,w70,w4,w2,w3,w0],[w70,w1,w196,w2,w3,w0],[w70,w196,w2,w3,w0],[w15,w94,w1,w4,w2,w3],[w136,w1,w350,w3,w0,w64],[w22,w10,w36,w3,w0],[w22,w20,w10,w3,w0],[w20,w1,w2,w3,w53,w0],[w18,w1,w4,w2,w53,w0],[w197,w1,w4,w2,w3,w0],[w44,w20,w1,w2,w3,w0],[w1,w30,w2,w3,w73,w0],[w1,w4,w2,w3,w198,w0],[w44,w1,w4,w2,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_8 : LevelN true s15_T 5 s15_d_5_8 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 161 [13206620466468061392,13519674341860291507,989661680050577686,3407777269254862091,12690615483639463129,9196903324688545524,5435153711284072448,10046241144481167903,10046312203510266538,13165904120004692923,5740542463451051704,12735651203432707249,7740306732856881652,13092217798316963163,17678236803866736054,13454211756279783344,11487428568019171510,12012992159538264742,269862724445976762]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_9 : List (List Nat) := [[w44,w16,w4,w2,w3],[w44,w20,w1,w2,w3],[w44,w1,w4,w2,w3,w198],[w197,w44,w1,w4,w2,w3],[w44,w10,w4,w3,w0],[w44,w20,w1,w3,w0],[w44,w1,w4,w3,w198,w0],[w197,w44,w1,w4,w3,w0],[w16,w4,w2,w3,w111,w0],[w1,w36,w2,w3,w111,w0],[w18,w1,w4,w2,w111,w0],[w351,w4,w2,w3,w0],[w16,w10,w36,w2,w3,w0],[w20,w16,w10,w2,w3,w0],[w10,w4,w2,w3,w67,w0],[w10,w1,w2,w3,w56,w0],[w4,w254,w2,w3,w8,w7],[w10,w36,w2,w3,w111,w0],[w18,w10,w4,w2,w111,w0],[w114,w10,w4,w3,w8,w7],[w10,w36,w2,w3,w8],[w10,w2,w3,w56,w0],[w10,w2,w3,w73,w0],[w352,w10,w4,w2,w3,w0],[w18,w10,w208,w4,w3,w0],[w18,w1,w4,w2,w67,w0],[w18,w16,w4,w2,w67,w0],[w16,w2,w3,w56,w0],[w16,w2,w3,w73,w0],[w16,w353,w4,w2,w3,w0],[w1,w24,w3,w56,w0,w7],[w18,w1,w2,w56,w0],[w108,w1,w2,w3,w56,w0],[w70,w36,w2,w3,w0],[w18,w1,w2,w73,w0],[w255,w256,w1,w2,w3,w0],[w108,w18,w1,w24,w3,w0],[w108,w18,w1,w2,w73,w0],[w1,w4,w2,w35,w57,w0],[w23,w195,w1,w4,w3,w0],[w23,w257,w1,w4,w3,w0],[w354,w4,w2,w3,w0],[w355,w1,w4,w2,w3,w0],[w199,w1,w54,w2,w3,w0],[w23,w199,w1,w2,w3,w0],[w356,w1,w4,w2,w3,w0],[w99,w4,w258,w2,w3,w0],[w1,w4,w54,w259,w3,w0],[w23,w260,w1,w4,w3,w0],[w23,w261,w4,w2,w3,w0],[w200,w4,w54,w2,w3,w0],[w23,w200,w4,w2,w3,w0],[w1,w4,w54,w262,w3,w0],[w23,w1,w263,w4,w3,w0],[w98,w4,w54,w2,w3,w0],[w141,w1,w54,w2,w3,w0],[w163,w1,w4,w2,w3,w0],[w163,w1,w4,w54,w3,w0],[w163,w1,w4,w3,w0],[w23,w163,w1,w4,w3,w0],[w23,w357,w1,w2,w3,w0],[w358,w23,w1,w4,w2,w0],[w112,w1,w201,w2,w3,w0],[w359,w112,w4,w2,w63,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_9 : LevelN true s15_T 5 s15_d_5_9 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 119 [13068072053556079499,4159011277491543732,10445305625510722203,5414650135425515647,13241907501660601347,7750959823754409145,3798980790674620299,4157441942475205406,7740451262444575903,9052053962513681305,13663740241859271515,17687662598515242424,13021614319610063655,3563348]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_10 : List (List Nat) := [[w112,w201,w2,w3,w0],[w1,w2,w63,w56,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_10 : LevelN true s15_T 5 s15_d_5_10 := levelStep_fast (nl := 154) (nx := s15_x_4) (decHints s15_P 20 [10062931321861594955,13093862558268091243,95794517]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := (((s15_d_5_0 ++ s15_d_5_1) ++ (s15_d_5_2 ++ (s15_d_5_3 ++ s15_d_5_4))) ++ ((s15_d_5_5 ++ (s15_d_5_6 ++ s15_d_5_7)) ++ (s15_d_5_8 ++ (s15_d_5_9 ++ s15_d_5_10))))
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append (LevelN_append s15_l_5_0 s15_l_5_1) (LevelN_append s15_l_5_2 (LevelN_append s15_l_5_3 s15_l_5_4))) (LevelN_append (LevelN_append s15_l_5_5 (LevelN_append s15_l_5_6 s15_l_5_7)) (LevelN_append s15_l_5_8 (LevelN_append s15_l_5_9 s15_l_5_10))))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 642 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w4,w31,w2,w3,w0,w8],[w4,w31,w2,w3,w8],[w43,w11,w4,w2,w3,w0],[w11,w4,w120,w2,w3,w0],[w11,w4,w31,w3,w5,w0],[w11,w4,w31,w2,w3,w0,w13],[w45,w43,w4,w2,w3,w0],[w45,w4,w31,w2,w3,w5,w0],[w1,w4,w2,w3,w229,w0],[w1,w4,w2,w3,w0,w360],[w1,w4,w84,w3,w5,w0],[w1,w4,w84,w3,w0,w7],[w1,w4,w84,w2,w3,w0,w13],[w1,w4,w2,w3,w230,w0],[w231,w1,w4,w2,w3,w0],[w87,w1,w4,w2,w3,w0,w264],[w1,w4,w2,w3,w0,w264],[w361,w1,w4,w2,w3,w0],[w87,w1,w4,w3,w5,w0],[w22,w87,w1,w4,w3,w0],[w87,w1,w4,w3,w0,w7],[w12,w87,w1,w4,w3,w0],[w87,w1,w4,w2,w3,w0,w13],[w362,w1,w4,w2,w3,w0],[w43,w1,w4,w2,w5,w0],[w43,w1,w4,w2,w3,w0,w7],[w12,w43,w1,w4,w2,w3,w0],[w43,w1,w4,w2,w0,w13],[w1,w4,w2,w363,w3,w0],[w1,w4,w2,w3,w228,w0],[w1,w4,w120,w2,w3,w5,w0],[w22,w1,w4,w120,w2,w3,w0],[w202,w1,w4,w2,w3,w5,w0],[w202,w22,w1,w4,w2,w3,w0],[w42,w4,w31,w2,w3,w5,w0],[w1,w4,w154,w2,w3,w5,w0],[w1,w4,w154,w2,w3,w0],[w1,w4,w31,w3,w5,w0,w7],[w12,w1,w4,w31,w3,w5,w0],[w1,w4,w31,w2,w3,w0,w21],[w15,w1,w4,w31,w2,w3,w0],[w1,w4,w364,w2,w3,w0],[w1,w4,w31,w2,w3,w0,w64],[w22,w1,w4,w31,w3,w0,w7],[w10,w4,w31,w2,w3,w0,w7],[w1,w4,w155,w2,w3,w0,w7],[w1,w4,w155,w2,w3,w0],[w18,w1,w4,w31,w2,w3,w0],[w1,w4,w232,w2,w3,w0],[w1,w4,w31,w2,w3,w35,w0],[w1,w4,w179,w2,w3,w0,w13],[w1,w4,w179,w2,w3,w0],[w23,w1,w4,w31,w2,w3,w0],[w1,w4,w128,w3,w0,w7],[w1,w4,w2,w128,w3,w0,w13],[w48,w1,w4,w2,w128,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1126 [3691636343048450082,3728120621344436751,1661571392053727263,16380494948328464907,3409258114245144825,4544729130508227840,3508504678825595699,18244980331603244643,4544488202986263011,807942291446772501,838567896978104883,1153219772744250207,1225806065014210667,1351391827688363264,17802448042171475007,1613186637748797267,2247610948599046706,3599391710403169043,8337663480389853696,4960699279017789243,13125213485973347204,8338198465805505712,11176604167857026971,14030232364400266011,5416495218650740052,821343987131741252,5584311562490201414,11188142275906548868,10055178684962120436,8266140573107970658,10043508871825689403,4297148425224500511,3115267697525074446,12262012653505002027,12911717545114919610,5432011881300669392,4664123151531588427,12871486410442520134,13436342407685792688,13410497796552831923,3118074838681956576,1953267130001236400,5488528564626000459,387204026505767723,6055286169870034475,3098629698324463680,9275878713212620981,821520662769600104,792643132183964555,288424646182664038,13059595079414783808,4268040974563392016,12731874789949928370,72815920756732082,1085673476758614708,3183031543090201590,1348687072474166047,11844326179286770161,4674564460631996735,4806500234764457411,3671649451458834575,9273676973249347069,7353827696697575016,10439317511235453151,7089406934258856220,4277077833353267979,9839143103204324279,17343562569817307675,1021010381853821749,1973113905596315451,9558772313120265755,10036150340359872394,11581492720313628036,12991108889868717067,3832461389322761752,4261445815443866826,7039607933251073851,10439213892018848795,7059592186939923455,8211207410496278751,7075988167453881805,7403891367885403963,1365893468359713386,2308571515902539103,8087181198050439739,12876268206510385920,16071288821288501682,7617405530783594048,6392964155810220864,14537683625618684934,12733510530274971835,809279808610545846,4283974119753560335,13152881208906728903,2951621792298415089,4753749969841928287,265751619850862731,4989144459191713968,820130737464390758,12983681832795108875,9346667930579439092,17560162908660478134,13127838669615270855,1973060978986336482,10032039106092099099,10039827599293452511,8612994099792280171,74476564994068488]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w1,w4,w2,w3,w65,w0],[w1,w4,w2,w65,w0],[w1,w4,w2,w3,w0,w365],[w1,w4,w101,w3,w0,w7],[w1,w4,w101,w2,w3,w0,w13],[w48,w1,w4,w101,w2,w3,w0],[w1,w4,w2,w3,w144,w0,w7],[w14,w1,w4,w2,w3,w144,w0],[w1,w4,w2,w3,w5,w0,w164],[w1,w4,w2,w3,w164,w7],[w14,w1,w4,w2,w3,w164],[w366,w1,w4,w2,w3,w0],[w233,w1,w4,w2,w3,w0],[w11,w4,w121,w2,w3,w0],[w1,w4,w2,w367,w3,w0],[w1,w4,w2,w3,w234,w0],[w1,w4,w121,w2,w3,w5,w0],[w1,w4,w121,w2,w3,w7],[w33,w4,w2,w3,w0,w8],[w33,w4,w2,w3,w8],[w33,w4,w2,w3,w0,w106],[w33,w29,w4,w2,w3,w0,w13],[w33,w4,w2,w3,w5,w0,w26],[w33,w4,w2,w3,w0,w26,w7],[w33,w4,w2,w3,w26,w7],[w14,w33,w4,w2,w3,w26],[w33,w4,w2,w3,w0,w26,w13],[w1,w4,w368,w2,w3,w5,w0],[w33,w52,w4,w2,w3,w5,w0],[w33,w1,w4,w3,w5,w0,w7],[w33,w1,w4,w2,w3,w0,w21],[w15,w33,w1,w4,w2,w3,w0],[w1,w4,w369,w2,w3,w0,w7],[w33,w16,w4,w2,w3,w0,w7],[w18,w33,w1,w4,w2,w3,w0],[w33,w1,w4,w2,w3,w57,w0],[w1,w4,w370,w2,w3,w0,w13],[w23,w33,w1,w4,w2,w3,w0],[w33,w1,w4,w2,w63,w3,w0],[w11,w68,w2,w3,w0],[w11,w4,w2,w97,w3,w0],[w1,w4,w2,w3,w0,w61],[w1,w2,w85,w6,w0],[w1,w4,w2,w3,w85,w0,w7],[w14,w1,w4,w2,w3,w85,w0],[w1,w4,w2,w3,w0,w147],[w1,w4,w2,w3,w0,w265],[w1,w4,w2,w3,w265],[w1,w4,w2,w3,w371],[w38,w1,w4,w2,w3],[w38,w1,w4,w2,w3,w8],[w9,w11,w4,w2,w3,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 931 [13950256510101525657,13364778733085073044,4920568639355559490,16828185684063897841,5519511288306802243,16088065541801297385,10083754041701957280,13382891279632171673,5136149334491347859,2315378267367643931,8598996035690579906,13007210075303921500,5310899860781708366,4877643898035870143,6181130186180103947,1772299672813128313,1966713269283995871,698623643820669631,11202593688319118171,5148864177812553803,13096107626336057122,10644103454368481456,12243958575942644153,4879494852583253536,3141561694652306602,804211568515160767,2961408783619861439,13373041233519304722,12144391228224912275,10481080416430307456,4283971737768976994,12805737644751415543,9346815625929035889,144265274466287498,14372593578133162786,3641172801517799541,6855089682338685218,13059082349846802486,2171264324344034227,3467269852020956707,1504219875836637486,16824209709874112030,12950447605522601905,865700175830720519,6598484657476859283,49647351053486859,13860672810834200512,14265371489183713479,16190478052567400928,49548670614052352,10788689569679523504,8903741483680842419,17633784969886220805,2988544463611912117,13885643709688017846,14588434926274369799,10935313271639554487,8338829738059077499,4255332597756303735,8880578651110938519,5620774008331843554,1612626432060563937,8336503922850074624,1950540526465849147,16364692478942392865,12912729686548569937,4854422091503705619,12756147640696004378,13125214637938710257,8770544167550169369,2751172816598574758,3979901917930074422,18311947322677878343,4747729902603723776,3539321216208855390,4749078938043433448,3539321215135115294,4747684345565815268,16290122531441074462,1361233754968895668,15312478750]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w9,w11,w4,w2,w3,w8],[w4,w2,w3,w51,w0,w8],[w17,w4,w2,w3,w0,w8],[w37,w4,w2,w3,w0,w8],[w9,w4,w2,w3,w0,w8],[w9,w4,w2,w3,w8],[w10,w4,w2,w3,w0,w8],[w10,w4,w2,w3,w0],[w1,w2,w3,w6,w0,w8],[w25,w1,w2,w3,w0,w8],[w1,w92,w2,w3,w0,w8],[w95,w1,w2,w3,w0,w8],[w1,w4,w2,w3,w5,w0,w8],[w1,w4,w3,w5,w0,w8],[w22,w1,w4,w3,w0,w8],[w1,w4,w2,w3,w8,w7],[w14,w1,w4,w2,w3,w8],[w1,w4,w2,w3,w8,w13],[w48,w1,w4,w2,w3,w8],[w91,w1,w4,w2,w3,w0],[w4,w2,w3,w51,w8],[w17,w4,w2,w3,w8],[w10,w4,w2,w3,w8],[w1,w2,w3,w6,w8],[w25,w1,w2,w3,w8],[w1,w92,w2,w3,w8],[w95,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 890 [2531904940910260892,86552537617998112,5425488119689580800,12817563836140007441,2355912140410196401,2461374474539311666,954499464534627147,1311147488595502654,3680411737260821282,12912419461608248219,4157679299004866740,7352981469394607003,703092653801806257,1855687072926403484,17854555018959716898,580746320633381777,12725767104541817631,13885409168958003984,3331478119521651497,1577107585090285057,13106370007771644643,1328363512299487732,10050687420565887023,16362053651240523193,5996322142458606770,13059123582336914225,4116091129704813236,6438210475891702033,13021405367984304609,12943901371695602484,2176739778124553161,11212638544389362871,3797628824676182859,4039618082249094462,13001709284429110078,13022643983463463351,8001523261583309234,1991878513137036114,11214157383883340431,76794225722720760,17418598451730511025,4921110285784519042,13023160300211384801,4485941800066868212,5412777130691789061,4907546034960524561,144681004919966469,3843148647668948123,1203599225044310837,5994486817708355995,3171063417476107,8022378718745854132,2168218530523419380,13380504321945309851,2006622581642449753,1302017145535312305,5994487487394816283,2166426107526558900,7069273801179730187,4879497051600800550,1274837695106495624,1404050036006955249,1006487657818296595,76579908703531901,14330773013061632257,16422643094066967081,3391210649320108821,16291457407004007947,136166763512347074,18150372789416419344,16365536027928891777,17518460573765159761,3688981439913845606,1238792345148322533,16221495136116355347,16103804870214243633,4160252059376891856,3698958804253810556,13382926456751650131,4482539804468166196,1510130120942040431,13021154853719344885,309689]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := [[w1,w4,w2,w3,w5,w8],[w1,w4,w3,w5,w8],[w22,w1,w4,w3,w8],[w1,w4,w2,w3,w8,w147],[w91,w1,w4,w2,w3,w8],[w1,w4,w2,w3,w0,w8],[w1,w4,w2,w3,w8],[w266,w9,w4,w2,w3,w0],[w9,w38,w11,w4,w2,w3],[w1,w4,w2,w3,w156,w0],[w38,w1,w2,w3,w6,w0],[w38,w1,w4,w2,w3,w5,w0],[w38,w1,w4,w2,w3,w7],[w38,w1,w4,w2,w3,w13],[w38,w1,w4,w2,w3,w156],[w38,w1,w2,w3,w6],[w25,w38,w1,w2,w3],[w38,w1,w4,w2,w3,w5],[w180,w4,w2,w3,w0],[w11,w2,w55,w3,w6,w0],[w11,w4,w55,w3,w5,w0],[w11,w4,w2,w55,w3,w0,w13],[w11,w4,w2,w3,w51,w0,w7],[w11,w4,w2,w3,w122,w0],[w17,w11,w4,w5,w0],[w11,w4,w2,w235,w3,w0],[w11,w4,w2,w82,w3,w0],[w11,w4,w2,w3,w40,w0],[w9,w11,w2,w3,w6,w0],[w25,w9,w11,w2,w3,w0],[w9,w11,w4,w2,w3,w5,w0],[w9,w11,w4,w3,w5,w0],[w22,w9,w11,w4,w3,w0],[w9,w11,w4,w2,w3,w0,w7],[w9,w11,w4,w2,w3,w7],[w14,w9,w11,w4,w2,w3],[w9,w11,w4,w2,w3,w0,w13],[w11,w1,w2,w6,w5,w0],[w11,w1,w6,w5,w0],[w11,w1,w2,w3,w6,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 969 [9042383899460613,3824111273999944479,4950603961759495477,11212815169918093615,4785147621609483,1085386206205817585,6608221083631595801,4905822650193671611,4560821759898496532,85010941032365646,16250943371816476510,12763519281906393585,3834141467445631433,12759217764405679003,3008768567296498457,4662549783694759243,12760019225044652443,1851279793674450100,2747804630277820977,4283966936073711798,1954021709713774391,14258984530963730865,4908419137340120649,2316872258164969025,2450260709304671243,13982288160657568267,12760428513370054665,2200653011845856115,10635587086854531201,3995567054697225099,1375204964143034190,17917601031750017822,17356786071630344007,144748800043679873,5989323576330357506,1087694978528775667,1234304613792128795,3351891206467703633,6481615896361116033,17662616929510821697,13902926385968929696,5985620240194482449,1377558212090389278,1558048792405807891,144678158010462456,4702957936003780373,5035057783532393537,16445238416621123870,6122559688330858261,12912236922661852131,5788333078074726333,9323858873136881,7005643113719198794,3614295978944803330,12682735880660587313,6919268505233764353,16191282057375959008,5729975790644620209,17460186504371266105,16289801333183275831,13309160795880304225,1612896396065678950,11885440943992556334,1615280543486156595,16391721350797664779,13038827053224180113,3668717347634530033,11041024895182531353,11988362245094634673,50941609783228922,9939774423212149151,10445168921515436561,459895003925297937,12889321639078776833,12939045895286079988,4034502934417770944,11241180523391939455,6910474561221865483,1346946899618339318,2274079153857544635,12817727178327168753,1996708010651642651,13501256625215639377,4472161853787720721,13530772481340793275,11525549957716858299,15897975758922965499,853212692954479]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := [[w14,w11,w1,w2,w3,w6,w0],[w11,w1,w4,w3,w5,w0,w7],[w14,w11,w1,w4,w3,w5,w0],[w11,w1,w4,w2,w3,w0,w21],[w15,w11,w1,w4,w2,w3,w0],[w11,w4,w3,w5,w96,w0],[w11,w1,w4,w3,w28,w5,w0],[w11,w1,w4,w3,w5,w0,w21],[w15,w11,w1,w4,w3,w5,w0],[w47,w11,w1,w4,w3,w5,w0],[w16,w11,w4,w2,w3,w0,w7],[w20,w11,w1,w2,w3,w0,w7],[w18,w11,w1,w4,w2,w3,w0],[w1,w102,w4,w2,w3,w0],[w11,w1,w4,w2,w3,w57,w0],[w267,w1,w4,w2,w3,w0,w13],[w267,w1,w4,w2,w3,w0],[w99,w11,w4,w2,w3,w0,w13],[w23,w11,w1,w4,w2,w3,w0],[w372,w1,w4,w2,w3,w0],[w11,w1,w4,w2,w63,w3,w0],[w1,w2,w55,w6,w5,w0],[w1,w2,w268,w3,w6,w0],[w203,w1,w2,w3,w6,w0],[w203,w25,w1,w2,w3,w0],[w15,w1,w4,w2,w55,w3,w0],[w1,w4,w2,w3,w0,w373],[w1,w4,w2,w3,w374,w0],[w1,w4,w2,w375,w3,w0,w13],[w1,w68,w2,w3,w0,w61],[w1,w68,w2,w97,w3,w0],[w29,w68,w2,w3,w0],[w236,w1,w2,w3,w0],[w1,w68,w2,w3,w5,w0],[w1,w68,w2,w3,w0,w7],[w14,w1,w68,w2,w3,w0],[w1,w68,w2,w3,w0,w13],[w48,w1,w68,w2,w3,w0],[w1,w269,w2,w3,w0,w61],[w29,w4,w2,w3,w145,w0],[w1,w4,w2,w145,w5,w0],[w1,w4,w2,w3,w0,w376],[w1,w4,w2,w3,w0,w190],[w1,w2,w3,w6,w0,w61],[w25,w1,w2,w3,w0,w61],[w1,w4,w2,w3,w5,w0,w61],[w1,w4,w3,w5,w0,w61],[w22,w1,w4,w3,w0,w61],[w1,w4,w2,w3,w61,w7],[w14,w1,w4,w2,w3,w61],[w80,w1,w4,w2,w3,w0,w61],[w377,w1,w4,w2,w3,w0],[w1,w2,w97,w3,w6,w0],[w1,w4,w2,w97,w3,w5,w0],[w1,w4,w2,w97,w3,w7],[w1,w4,w2,w3,w378,w0],[w32,w29,w2,w3,w6,w0],[w32,w29,w4,w2,w3,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelN true s15_T 6 s15_d_6_4 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1068 [6572714193596395903,3170764986605829743,11590560965660990991,18316027468075569791,17454089638742301673,17433680014672567111,1635107723179786473,18027052653172825967,13447470067410859072,6858749164466019828,9580476013759733691,2880625983532891039,11178001337282788927,17356762534769134347,12732374598717541874,17634054756845887920,49739870765883209,4268103756016520004,1973779757920230903,17744783166305595759,1984687706983757079,4791656884388700527,7185338940547735992,12761831428589729450,15068465578876723489,2741392693215989602,9827900523770755915,1950659047995806134,2903426745966387467,7740374194016555926,13672284915473690897,7771835366242693810,11066350869553966043,16076543951076275509,2204432267331616064,5412010865280121723,13668963060540971851,13372233718313826484,1966748243007446675,123293421666810265,4295092416104478235,13380224187107079095,16096536036705526192,9241464756034190656,1386581084496573982,16247590105147601715,3680412285062357537,8879165652851034032,8905788793918306233,4013687592050997627,16156579529963305851,8897771738118532885,8868465263259017907,4013687172078827443,2168131199687582075,556918659732078848,516632687147035435,11947960407385243904,10061177534015349216,16188091722840632171,8906466434790564001,1912640774977757705,2355118765386937312,1876320077942429993,8264836633706228497,4674488055395648183,12912160851727421724,2441391429215533875,3565464494232707074,4899933989736965632,1946031216699089410,2747673214600651009,11175196797120524566,8338198189540778513,2454938001701340160,12760895766056375091,1274830068859361464,3653460207580967795,13355801512599173427,18132794389497453329,1260147782340092086,16145404990458632960,2317102015558259779,738661440574503434,9223384278622749195,7358998622895519928,1952790556815356850,10634085250764970786,13094411135616529715,12831620875072680209,9223454957813533936,11940653077524849154,1595999062673852996,12834848039679783857,3688898160005161393,8878767170847454075,44176225262868757]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := [[w1,w2,w237,w3,w0],[w32,w1,w2,w6,w5,w0],[w32,w1,w6,w5,w0],[w379,w1,w2,w3,w0],[w15,w32,w1,w4,w2,w3,w0],[w32,w52,w4,w3,w5,w0],[w32,w1,w4,w3,w28,w5,w0],[w15,w32,w1,w4,w3,w5,w0],[w1,w4,w2,w181,w3,w0,w13],[w1,w4,w2,w181,w3,w0],[w380,w1,w4,w2,w3,w0],[w381,w1,w2,w3,w0],[w1,w75,w2,w3,w5,w0],[w1,w75,w2,w3,w0,w7],[w1,w75,w2,w3,w0,w13],[w1,w2,w34,w6,w0],[w25,w1,w2,w34,w0],[w1,w2,w3,w34,w105,w0],[w133,w1,w2,w3,w34,w0],[w1,w4,w2,w34,w5,w0],[w1,w4,w2,w3,w34,w0,w7],[w1,w4,w2,w34,w0,w13],[w1,w4,w2,w3,w34,w0,w78],[w1,w4,w2,w3,w0,w78],[w150,w1,w4,w2,w3,w0],[w1,w2,w34,w105,w0],[w133,w1,w2,w34,w0],[w1,w4,w2,w34,w0,w7],[w1,w4,w2,w34,w0,w78],[w150,w1,w4,w2,w34,w0],[w17,w4,w2,w3,w0,w106],[w1,w2,w3,w6,w0,w106],[w25,w1,w2,w3,w0,w106],[w1,w4,w2,w3,w5,w0,w106],[w1,w4,w2,w3,w382,w0],[w1,w134,w2,w3,w6,w0],[w1,w134,w4,w2,w3,w5,w0],[w29,w4,w2,w3,w135,w0],[w29,w37,w2,w3,w6,w0],[w25,w29,w37,w2,w3,w0],[w1,w132,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelN true s15_T 6 s15_d_6_5 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 960 [13669235951917871075,1360996605632232888,14968576805333723982,10156018417494569402,1638103806819521249,9086510287220555185,1715608790999609787,13505006359008759710,4148778278514904878,3594630553417362329,4474670622705030033,2355577982664005301,16221106871309655281,17395997997572212321,14919028231674794428,11308867267790680508,7233926090156892770,7071128268472589073,1232656319324306214,8601472734333115163,3458836955790696087,4934108274018178614,9154485716463076020,820608421648395509,14382128402403804486,17487675312924897141,12877539782597487447,13700477031018895250,10932403097513930928,8905790728626076539,1950370678116685753,13239956123214487163,3593814484505311155,10932380969960590512,12818670971166562201,16694932740777385468,5922760559274064784,2160798635752862667,13821489238268234547,16823118873071558332,18209515505605762647,5025091609555567885,13993211077777797552,17384251111472076116,13344692378891732071,17850392906718639616,13304510645173068903,12906736067112188441,5989210474993639520,14059661909544376249,1732584818711771147,18226404000844871169,7616301311808909791,2826980411068255074,12805530040672500266,12804924767718570419,13380670265336994625,12734403694443674800,8905790728154101680,16094030634967340985,17662690216618803761,3593814888302367517,16824215182468041918,18212330255368998927,6080059634876679437,16103631714917364191,810843527481634881,2157510080327704331,6932198643244680228,11471195892442598240,13560865420021840251,10405017947205316784,12978464390990691275,2160809389101723824,8897717634079591188,5407427872227852390,13237875570527821899,4128454753618737076,12922317461742139321,8884224699317967672,11041581328618846135,5860641706267462475,16114048014591138643,7098132174994031681,5352312050309103458,11066350757182054026,12805342872043108531,6304850491060238199,17893960142698097045,1225174674846016541,3690618946058321971,5437003581724261243,16797786227030068091,1231375282476751156,10634005424912438169,10899238009741112187,4294528790495984531,9520031616489088953,14237037260750847157,242765058145469]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := [[w29,w1,w2,w6,w5,w0],[w29,w1,w2,w3,w6,w0,w7],[w383,w1,w2,w3,w0],[w29,w1,w4,w3,w5,w0,w7],[w29,w1,w4,w2,w3,w0,w21],[w15,w29,w1,w4,w2,w3,w0],[w1,w102,w4,w2,w3,w0,w7],[w20,w29,w1,w2,w3,w0,w7],[w18,w29,w1,w4,w2,w3,w0],[w1,w270,w4,w2,w3,w0,w13],[w1,w270,w4,w2,w3,w0],[w29,w88,w4,w2,w3,w0,w13],[w23,w29,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w384],[w1,w4,w2,w3,w0,w385],[w10,w4,w2,w3,w51,w0,w7],[w1,w36,w2,w3,w51,w0,w7],[w20,w1,w2,w3,w51,w0,w7],[w1,w4,w2,w3,w182,w0,w7],[w1,w4,w2,w3,w386,w0],[w1,w4,w2,w3,w0,w387],[w1,w4,w2,w3,w0,w388],[w1,w238,w2,w3,w0,w79],[w183,w1,w2,w3,w0,w79],[w1,w4,w2,w3,w79,w7],[w14,w1,w4,w2,w3,w79],[w184,w1,w4,w2,w3,w0,w79],[w184,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w389,w0],[w1,w4,w2,w3,w122,w7],[w17,w4,w2,w5,w0,w26],[w17,w4,w2,w3,w26,w7],[w17,w14,w4,w2,w3,w26],[w17,w52,w4,w2,w5,w0],[w17,w1,w4,w5,w0,w7],[w17,w1,w4,w2,w28,w5,w0],[w17,w1,w4,w2,w5,w0,w21],[w15,w17,w1,w4,w2,w5,w0],[w47,w17,w1,w4,w2,w5,w0],[w1,w4,w2,w3,w103,w0,w7],[w1,w4,w2,w3,w103,w0],[w17,w16,w4,w2,w3,w0,w7],[w17,w1,w36,w2,w3,w0,w7],[w17,w20,w1,w2,w3,w0,w7],[w390,w1,w4,w2,w3,w0],[w1,w2,w123,w3,w6,w0],[w25,w1,w2,w123,w3,w0],[w1,w4,w123,w3,w5,w0],[w1,w4,w2,w3,w391,w0],[w1,w4,w2,w123,w3,w0,w13],[w1,w4,w2,w3,w186,w0],[w124,w1,w2,w3,w6,w0],[w124,w1,w4,w3,w5,w0],[w124,w1,w4,w2,w3,w0,w13],[w4,w2,w3,w135,w0,w26],[w1,w4,w2,w3,w135,w0,w7],[w151,w4,w2,w3,w0],[w37,w2,w3,w6,w0,w26],[w37,w4,w2,w3,w5,w0,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelN true s15_T 6 s15_d_6_6 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1099 [888700250470028981,17673283776099664351,7740521230516704285,10782776329037483227,6431667331439664633,2160111399786518517,16801732393127809972,7491370395860950610,1892038556018930827,3247622594470786431,17298305219592020886,11242745948415955741,14131721016818028720,17679074134213379764,13807908260051469341,13416750974634268193,8642607959797825976,1953167141133580091,17834080465302814904,11219344039898450807,16099209911277244256,1204191869786438705,4906561240341107633,2612399021650895972,837976549779117606,17747297524267050084,2158544395858859037,3799237765164382676,1490827437058154363,1231439957789368075,6582997166227329547,122133826569190161,7040844761607200795,12050352471664216938,152566152050639015,13203273955058234918,800245570492056644,13346755266182368068,11191535094843260092,12914454105136150197,5899604728336724796,13380847463701402865,2317105546038588092,2205439228913774747,2646340528622288971,3361138513429028,2157314243773271944,11179374595438298133,1948435172070679050,16187828994438183563,6596466160733151266,16720311203980335931,9223411905075061169,13092762018797191816,15193038754106646005,63824889055854722,16081296562002545409,5404513104472229457,2158543903018190000,12691708946230206549,17361376610942496782,3530729416867599,2158034338288158304,936757870220815477,16071466764240060224,12627536254390175825,15356707732978998771,8426428424133693919,13836181008287903788,13883678442060278258,5899580242697067266,800517858176343550,18208135808188021071,5230119464827029021,7833478701454655490,14629727282810106059,2612758168601788928,12644860961973341083,5406041365082913203,4980411345869420909,5445522510221013923,14635403683527784371,12826291009729542971,3462349695395935841,12818242430372645683,1276125850657246998,12905443753220059569,3545233079049369013,1239353476191949675,42037744315882331,16497084560497057281,12804326384635435793,2315941508123597601,4630830434592294,1306909694401446,8336466795826602594,5401014086339413819,1520865621549103745,10626016485053850079,3679822363068183947,333620078824330677,9819066620603093536,7052434153517724847,1766009191219278103,1394720750806590987,4149537030714974687,16577944502618075283,3871308002272449425,3557422641555898856,7052538189125490995,15428760249187425052,16072328783639474659,28257]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := [[w37,w1,w2,w6,w5,w0],[w37,w1,w2,w3,w6,w0,w7],[w187,w1,w4,w2,w3,w5,w0],[w187,w1,w4,w2,w3,w0],[w52,w37,w4,w2,w3,w5,w0],[w37,w1,w4,w3,w5,w0,w7],[w37,w1,w4,w2,w3,w0,w21],[w15,w37,w1,w4,w2,w3,w0],[w118,w1,w4,w2,w3,w0,w7],[w118,w1,w4,w2,w3,w0],[w20,w37,w1,w2,w3,w0,w7],[w18,w37,w1,w4,w2,w3,w0],[w23,w37,w1,w4,w2,w3,w0],[w1,w2,w6,w5,w0,w26],[w1,w2,w3,w6,w26,w7],[w14,w1,w2,w3,w6,w26],[w1,w125,w2,w3,w6,w0],[w80,w1,w2,w3,w6,w0],[w1,w2,w3,w152,w0],[w1,w2,w3,w392,w0],[w25,w1,w2,w3,w26,w7],[w25,w14,w1,w2,w3,w26],[w25,w80,w1,w2,w3,w0],[w1,w2,w3,w393,w0],[w107,w1,w2,w3,w5,w0],[w22,w107,w1,w2,w3,w0],[w107,w1,w2,w3,w0,w7],[w12,w107,w1,w2,w3,w0],[w107,w1,w2,w3,w0,w13],[w1,w4,w2,w3,w5,w26,w7],[w1,w4,w3,w5,w26,w7],[w14,w1,w4,w2,w3,w5,w26],[w1,w4,w125,w3,w5,w0],[w80,w1,w4,w3,w5,w0],[w81,w1,w4,w2,w5,w0],[w1,w4,w2,w3,w72,w5,w0],[w1,w4,w2,w3,w72,w0],[w188,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w64,w26],[w1,w4,w2,w3,w394,w0],[w22,w1,w4,w3,w26,w7],[w22,w80,w1,w4,w3,w0],[w10,w4,w2,w3,w0,w26],[w1,w4,w125,w3,w0,w7],[w80,w1,w4,w3,w0,w7],[w10,w4,w2,w3,w26,w7],[w1,w36,w2,w3,w26,w7],[w20,w1,w2,w3,w26,w7],[w271,w4,w2,w3,w0,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelN true s15_T 6 s15_d_6_7 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1078 [12779796349821825505,2098503562164288274,17367883412041216481,13294364123016054301,9185991329615484349,17734597106560605688,2427917642602587746,1233430613522596891,8205326554682665504,17552257768734883588,6560344188693669661,8591502910953653935,2159601224371298875,17703799670457113494,14521861885581272861,13358203758517119736,3060181152886027153,17369271131996813862,17370630885803673117,14238117828566666106,2157442704010059248,14032778691726842327,895080658995561136,12919435951763820907,5451358810846219060,5466326874916162635,3698357662913363019,13744722029013846859,13093476012228195774,13670599261647916485,17586364927461668791,8896714945246595101,8205348468635677525,11041018248245761372,6591993850213665563,10076555645319484723,8904623150382943083,4141965550971850227,5827600174458692063,1007884173629136377,8925091350729096085,5461542309367200635,3129600101068274555,8761107338354616606,6592280425301981081,3797479358517181531,5862379719054659147,9515531783037629745,17365616268996729651,10932931994192272219,11048197518382537534,16334573343139924843,1005627286174506641,2173864857059161861,7146134177456822092,13020155825433029475,10883964014691676852,12879537556176659321,13536644769903131056,6655277135565673714,6447318168638278475,13117687619103273145,12876038422790190260,7365524463522460345,13380961628614340787,12734403699459478480,15345512400790139568,12875985611086863259,831745395041415648,5899516520396356308,17632952294700266197,2182938892054538013,12746510215740803840,17624819872726036864,774073450448925,6180941947655602278,12818389460540146100,13141980602778782137,2159676915735073201,17415905442540514263,4954723208972163101,1253708669179448267,2159003092200934219,3198711563174393079,7052463715621457247,7438666426719728334,9358281338524907035,12855006315086037428,10052641898572789619,145435031760058987,9231987033849399730,10026176349002642436,521137419101546016,1984709785015771568,12703252329416368714,1319434093596148,11558148711804587595,4087210183161561243,13885463014718726674,50139797414555195,13062140301960929291,11172102595461887316,7387040878953841739,7749300119231574964,11169009576832449194,5412934549837185200,14393541801246568928,12747922280033858743,13382386617192592821,6464272649380648116,11190120695324236213,12942092209198169243,4583355680966810425,2765793140867283386,2469099804349116171]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := [[w12,w80,w1,w4,w3,w0],[w1,w4,w2,w3,w240,w0],[w1,w4,w125,w2,w3,w0,w13],[w1,w4,w2,w3,w395,w0],[w80,w1,w4,w2,w3,w0,w13],[w88,w4,w2,w3,w0,w26],[w23,w1,w4,w2,w3,w0,w26],[w81,w1,w4,w2,w0,w13],[w241,w81,w1,w2,w3,w0],[w157,w81,w1,w2,w3,w0],[w242,w81,w1,w4,w2,w3,w0],[w1,w4,w2,w396,w3,w0],[w188,w81,w1,w4,w2,w3,w0],[w1,w2,w204,w3,w6,w0],[w25,w1,w2,w204,w3,w0],[w1,w272,w2,w3,w6,w0],[w1,w4,w2,w3,w243,w0],[w45,w4,w2,w3,w40,w0],[w45,w9,w2,w3,w6,w0],[w45,w9,w4,w2,w3,w5,w0],[w45,w1,w2,w6,w5,w0],[w1,w4,w2,w3,w244,w5,w0],[w45,w23,w1,w4,w2,w3,w0],[w1,w397,w2,w82,w3,w0],[w398,w1,w2,w82,w3,w0],[w1,w2,w82,w3,w6,w0],[w25,w1,w2,w82,w3,w0],[w1,w4,w82,w3,w5,w0],[w22,w1,w4,w82,w3,w0],[w1,w4,w2,w3,w189,w0],[w399,w1,w4,w2,w3,w0],[w1,w4,w2,w82,w3,w0,w13],[w1,w4,w2,w3,w245,w0],[w126,w1,w2,w3,w6,w0],[w126,w1,w4,w3,w5,w0],[w126,w1,w4,w2,w3,w0,w13],[w25,w1,w2,w40,w0],[w1,w4,w2,w40,w5,w0],[w1,w4,w2,w3,w40,w189,w0],[w246,w1,w4,w2,w3,w40,w0],[w400,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w40,w0,w7],[w12,w1,w4,w2,w3,w40,w0],[w9,w1,w2,w6,w5,w0],[w9,w1,w2,w3,w6,w0,w7],[w9,w1,w2,w3,w6,w7],[w12,w9,w1,w2,w3,w6,w0],[w14,w9,w1,w2,w3,w6],[w25,w9,w1,w2,w3,w7],[w104,w1,w4,w2,w3,w5,w0],[w104,w1,w4,w2,w3,w0],[w9,w42,w4,w2,w3,w5,w0],[w9,w42,w4,w2,w3,w0],[w9,w1,w4,w2,w3,w5,w7],[w9,w1,w4,w3,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelN true s15_T 6 s15_d_6_8 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1096 [13021402614535184560,1105112677525795908,4932487482358373876,581391255760232886,10043698187760440342,7040845486340127627,12660199374197509003,17344227528543470128,123294982206403426,8655347535306678123,13141980564013402955,8655348596245902257,2204432550392740113,6578575274979802293,13374763715975569305,18210447889016265107,11036971574158399517,12766768935948681695,7041970983674175312,8823597561726543387,12805530053688085451,12214289318235189249,10022393611751207883,8905084805709896523,3115131101462081883,1966783529359741667,3545339592743131921,1910052998725491742,6177103962327593393,1540901774723994801,2614123476790444511,828857238137451035,12795173363467884555,3614286455223743285,12797316837115289467,7052523889202503223,2054168886926946843,12806850518136744750,16265614184983682838,5425449674104905201,1955718753214832463,8626057542916682251,13450945160815417739,12950550958572919720,8904623218604222390,10061804309592054139,10031690760484397867,2159676929554757945,1971269847814474728,9187870436520332171,4260004306716686203,7744945297683092409,6583008573328372201,11575435564719762203,9358351845239974400,1973062739737097918,690854491890759195,12804552550435561675,7749404554741589057,12158214480738892347,8337210411550153634,5236027642129119115,11541418575723924356,16089097996704158880,1973780857365024913,11041018181224513974,12805229702944388379,10607482032688166833,6159652522961436505,14646185492321244597,6462463109603804324,2158372818314873237,11119157233650755881,10511182856262867870,9941589598140742836,3199342570437194433,14648400559346933548,5072297482557398196,15765830794278297992,14646992277274766411,4284958558080363035,12286296662735199146,8905224038376983499,17730702109326645935,12635715750073577946,13727498790064013515,13889860673131729094,13038221814264149680,1210221312078519407,16073641794098557196,2161325261790772369,17957186218926137337,5425484747404728605,16082610238382660437,16081730974974685857,17430541105208942225,2159812960964065821,5995236654468088138,13104449674125096371,2161374593605916085,17706116226969820938,18234612363164342813,15192826404513760127,10511230122890474930,4284958606513282554,11214556001437069750,11664193421173540850,13339088265648660393,2454743491520668127,9952383705340353382,13451984432630116525,150466091633416]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_9 : List (List Nat) := [[w9,w1,w4,w3,w5,w7],[w12,w9,w1,w4,w3,w5,w0],[w14,w9,w1,w4,w2,w3,w5],[w9,w1,w4,w2,w3,w0,w21],[w15,w9,w1,w4,w2,w3,w0],[w401,w1,w4,w2,w3,w0],[w9,w1,w4,w2,w3,w0,w64],[w9,w1,w4,w2,w3,w64],[w22,w9,w1,w4,w3,w0,w7],[w22,w9,w1,w4,w3,w7],[w9,w10,w4,w2,w3,w0,w7],[w9,w10,w4,w2,w3,w0],[w20,w9,w1,w2,w3,w0,w7],[w9,w1,w4,w2,w3,w7,w13],[w18,w9,w1,w4,w2,w3,w0],[w9,w10,w4,w2,w3,w7],[w9,w10,w4,w2,w3],[w9,w1,w36,w2,w3,w7],[w20,w9,w1,w2,w3,w7],[w9,w1,w4,w2,w3,w7,w21],[w18,w9,w1,w4,w2,w3,w7],[w9,w1,w4,w2,w3,w35,w0],[w23,w9,w1,w4,w2,w3,w0],[w15,w1,w4,w2,w41,w3,w0],[w1,w4,w2,w3,w402,w0],[w1,w4,w2,w3,w403,w0],[w1,w4,w2,w404,w3,w0,w13],[w1,w4,w2,w3,w0,w405],[w406,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w407,w0],[w15,w71,w1,w4,w2,w3,w0],[w18,w71,w1,w4,w2,w3,w0],[w71,w1,w4,w2,w3,w57,w0],[w1,w4,w273,w2,w3,w0,w13],[w1,w4,w273,w2,w3,w0],[w408,w1,w4,w2,w3,w0],[w1,w4,w6,w5,w0,w7],[w12,w1,w4,w6,w5,w0],[w1,w4,w2,w6,w28,w5,w0],[w15,w1,w4,w2,w6,w5,w0],[w1,w4,w2,w3,w0,w93],[w1,w4,w24,w3,w0,w7],[w27,w58,w4,w2,w3,w0],[w27,w49,w4,w2,w3,w0],[w49,w4,w2,w3,w0],[w27,w1,w4,w2,w3,w0,w66],[w1,w4,w2,w3,w0,w66],[w192,w1,w4,w2,w3,w0],[w27,w1,w4,w2,w77,w3,w0],[w27,w1,w4,w3,w0,w7],[w12,w27,w1,w4,w3,w0],[w1,w4,w2,w6,w53,w0],[w193,w1,w4,w2,w3,w0],[w10,w4,w2,w3,w6,w0,w7],[w16,w4,w2,w3,w6,w0,w7],[w1,w4,w2,w3,w19,w0,w7],[w1,w4,w2,w3,w19,w0],[w1,w4,w2,w35,w6,w0],[w1,w4,w2,w3,w109,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelN true s15_T 6 s15_d_6_9 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1080 [549966564404579147,14996897745319616286,6569957910656505050,16081510781215096667,13471059538794286753,11105305129657687883,7430359538253629855,12855004128641759586,7357539800866599864,12682774412252551963,15294395006266116280,11664091231782044370,6557323557465693695,16090803679881265872,12817010472147670848,3605976697150020355,802315980344778782,2167040738147377820,12816986943256253689,10073127644624347156,11664177902406114093,7718595480690420466,12686551329068234691,11252720715712028432,6789706532014530098,6581337245616242737,16094490643384205165,6565111042643838641,6582902687925242971,13093574676651662220,4092945043730815417,16130237969645154783,12817186394056537009,12886120007504431880,16042349204986136773,5433718153472105202,18051102481343176546,815634581920098589,4283966868280205835,7093646288134423879,6144395587286805346,7089353796135074229,8338303913536727851,12878521122376890155,4284941346586912290,3106207326581508228,7073918250499435307,3128721596947835746,7743687888975996068,13093573164443334555,13166109799859581873,12877827027652454259,1977564578598003634,8587084338731296539,1957705858985507643,7722366171187214107,13164388178895506701,7734570300899814171,2191860398123871067,12817081447866919771,3337472239476008637,26384797649581483,6104010636483974325,13092726264422483405,13065701961215208273,2314857561711116529,13059202335130629670,5136148962003598195,2158033755654806299,14372495307512825067,16135069548049446005,8904235783990148432,849941881014597555,12914668395264192991,8866494728844523447,18017401289488655203,2178109634361564189,16419600607027575403,16077310672333103893,6316485716958117809,5436890640460505698,6564941055298677323,16265378024208638634,1962227052656147360,13969897400991136186,11937535708013903538,7744070988123691850,12068076399098629212,11914887956257921210,6076433676918374879,426693341048821893,4274970156908359248,6564870862226699755,12855006734770193333,1965667560479374003,13069082762116021051,14319401488625284442,11766812886103722811,13238748466906242867,13437435197023526390,10596395711296445943,5095201448195044747,12349541616331828088,4299595272165305227,12370011223748225819,13668952271379802955,8336641961124984506,4259930283632842564,5428162785610808789,4273305015364468181,12349500583780267067,12804777913021016870,8384212990489244090,552173893817408372]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_10 : List (List Nat) := [[w1,w4,w194,w2,w3,w0],[w86,w4,w2,w3,w0],[w1,w4,w2,w3,w74,w0],[w1,w4,w2,w274,w3,w0],[w62,w1,w2,w6,w5,w0],[w27,w62,w1,w2,w3,w0],[w62,w1,w2,w3,w6,w0,w7],[w14,w62,w1,w2,w3,w6,w0],[w62,w1,w2,w3,w39,w0],[w83,w1,w2,w6,w5,w0],[w83,w1,w24,w2,w3,w0],[w83,w1,w2,w3,w6,w0,w7],[w12,w83,w1,w2,w3,w6,w0],[w42,w1,w2,w6,w5,w0],[w1,w2,w6,w5,w96,w0],[w100,w1,w2,w6,w5,w0],[w52,w1,w2,w6,w5,w0],[w1,w24,w2,w6,w5,w0],[w1,w24,w6,w5,w0],[w27,w1,w2,w6,w5,w0],[w27,w1,w6,w5,w0],[w1,w30,w2,w6,w5,w0],[w1,w2,w6,w5,w0,w7],[w1,w6,w5,w0,w7],[w12,w1,w2,w6,w5,w0],[w12,w1,w6,w5,w0],[w14,w1,w2,w6,w5,w0],[w1,w2,w60,w6,w5,w0],[w1,w2,w39,w6,w5,w0],[w137,w1,w2,w6,w5,w0],[w1,w2,w6,w28,w5,w0],[w1,w2,w6,w5,w0,w21],[w15,w1,w2,w6,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelN true s15_T 6 s15_d_6_10 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1120 [1993717201909210091,1034608950686473019,5148770215199996583,3557348798073891691,2747390068025852392,4277077535489058230,1968550124471350199,13203273958728090741,8366374309834958526,12775609406082703687,1346876507078855702,13970073527499033617,15658078963628896534,12941009396419010047,14607722995955366807,12913987799437490045,16117164172323241399,14389980718128019905,12365791626799315768,13094848662762912567,10627223206756038526,8879189408980613043,12370170046263640543,7762889310239111865,6246705007920114619,1346877258630630587,1273195620660460331,15861108117740437983,8877500533279509657,3709615322307459891,16914881081783318395,10631935740980502000,3717629048021303775,15838066914709336985,12766320774874247905,2098098040063773723,17370782961641789105,12885325276140779805,12784346530620095421,12889701309603408662,1348032027370003958,1636444797127171569,18163382520024754961,15122831164380197372,1638103761097006615,2003064886195500721,888549090902741262,11321469750415056652,13616265596970852108,13867110378685664268,11300058943393435872,15802106062885215001,15933160622466184533,2160238338121735669,16275816509384865277,13668799540036050513,12739481247613105435,2160233360168562891,16086327857355902205,12352843769817552097,13453017217657165099,2160005846579147970,16275741232509083566,5959034034772686524,17776751520934638261,13167328912384716317,13822074658331930822,12750217396565584722,5791466029802528246,18137881301180225205,15122994430026530589,12805623469076296911,2159114221321657846,3128908803797540735,13478265895267290155,12878590552392383244,2157992448263242422,5898333133444443055,14924354306663865781,13046679585420658373,13167978983577476959,12810803564672982518,2159107416156741110,5829541203814768639,13900002355813675487,3107534280440602451,7717880495017241451,17352606591934098203,2159113950512266269,16090137840812851133,16074194655727451537,3310545309744886786,7727191995566972768,15327078853831908203,13848000418994466288,972528990000317151,12687449322912875231,7717880494023374006,15788071546799201131,18109557801984808213,17711907312284120571,17701385920050437917,17662473266177323309,1359877278142389789,17636015957491133941,13601398484780129447,13672033328176111101,13256366256331551924,14793000487941920205,13956987249225241311,3110697737434896048,17677110908188103391,16275738702196468706,6571083863400965809,13889396039040284341,14606752188469091828,12352084785633106772,16104922787880759775,16225903289980311570,18188678808427500255,17704988390620116283,1998390640657769005,3310517558416957196,5515816563592322914,16093933086742279861,12889829262154922530,16080994909179223546,17639512184112150786,3110811062462304557,14030056123317542747,12326564116008414708,17428767466932018677,7778048560865664855,12374690195224800757,16094646033210616747,2076064821944695842,6553264734281449740,1976131555266657051,85004355793320955,16081176889799611103,16624689201612021538,7722532286361710064,1635707024821370671,7754668543041301260,12836067819588897566,5506542603795349446,2191884323873021803,13170015220640344940,5962505182019433649,11487394001057034975,5458114236764904699,17777028323751979851,16099079129421263405,1932391986]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_11 : List (List Nat) := [[w47,w1,w2,w6,w5,w0],[w1,w24,w2,w60,w6,w0],[w27,w1,w24,w2,w3,w0],[w1,w409,w2,w3,w6,w0],[w1,w24,w2,w3,w6,w0,w93],[w1,w2,w3,w6,w0,w93],[w251,w1,w2,w3,w6,w0],[w159,w1,w24,w2,w3,w6,w0],[w159,w1,w2,w3,w6,w0],[w1,w24,w2,w3,w6,w0,w7],[w1,w24,w3,w6,w0,w7],[w12,w1,w24,w3,w6,w0],[w14,w1,w24,w2,w3,w6,w0],[w1,w24,w2,w3,w39,w0],[w27,w58,w2,w3,w6,w0],[w58,w2,w3,w6,w0],[w27,w49,w2,w3,w6,w0],[w49,w2,w3,w6,w0],[w410,w1,w2,w3,w6,w0],[w27,w1,w2,w3,w6,w0,w66],[w1,w2,w3,w6,w0,w66],[w192,w1,w2,w3,w6,w0],[w27,w1,w2,w77,w3,w6,w0],[w1,w2,w77,w3,w6,w0],[w27,w1,w30,w2,w3,w6,w0],[w27,w1,w3,w6,w0,w7],[w12,w27,w1,w2,w3,w6,w0],[w12,w27,w1,w3,w6,w0],[w12,w1,w30,w3,w6,w0],[w1,w30,w2,w6,w53,w0],[w1,w2,w6,w53,w0],[w193,w1,w2,w3,w6,w0],[w14,w1,w30,w2,w3,w6],[w1,w30,w2,w3,w6,w0,w7],[w1,w30,w2,w3,w6,w7],[w1,w30,w3,w6,w0,w7],[w10,w1,w2,w3,w6,w0,w7],[w10,w2,w3,w6,w0,w7],[w10,w2,w3,w6,w0],[w16,w1,w2,w3,w6,w0,w7],[w16,w2,w3,w6,w0,w7],[w16,w2,w3,w6,w0],[w12,w1,w2,w3,w6,w7],[w14,w1,w3,w6,w0,w7],[w1,w2,w3,w39,w6,w0,w7],[w1,w2,w3,w19,w6,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_11 : LevelN true s15_T 6 s15_d_6_11 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1083 [12877229957219528897,16099209781266792386,6583050091222186977,10769001669411671659,13050071990830156219,12345973528522458618,6166322846478193996,8909015029881555637,3313156074990434219,13066356468229813171,8888194212151762426,1968323404148085587,3843078279193605403,2158830971866242939,4090596309503165758,13677959263942841163,8698514987163721204,5452551946644444507,5438861317491084203,5828701471746134869,2160238306526567195,12354997433266201950,6260530514362234295,8481888563824792491,6536822790269817271,6080105706453056965,4358141616516871515,10075975069544213355,17926805648819649205,4364883029355643693,13094419039824862012,5827610698768629429,14375264470507400701,17753435289263887733,12958480482249802797,6148492480426508125,13098090394814469467,13236978575957777274,6605504651504922106,12342975333707721486,12357347390131396523,3314142309396482987,13164834763878126868,12379156688475131388,12336535834163601275,12894333135468002268,4912856218281359034,8905788795418540907,13365443116752419195,18210512771576744855,13236987719944205837,13373873762118188487,4013687881153777148,13167031171625235323,4818758394884525562,18065822545708186294,17920724153576144669,2157523425632683053,15789112187372302814,12890179625745636235,12806185321733127061,13453859275356091315,3310679808433108670,12364085171673292596,3115779240052612011,5471343553545847519,6293983565515780575,12805055030154745015,12370109929337762997,13743494277675850419,13454744382149473201,1039112701491197620,6603981248283205596,17428716680191357663,15894209325567965368,18311063631638001131,6596625234017280223,1971269718461061902,13675939918213772571,16081145003913860061,13093856061548966129,8481888576684279989,13315109768652617911,15616074377730635960,4818618247894972595,10041390129869053365,4818749334942116843,3312600624099468030,3340403886551916356,6148453514434272091,6824455317581247835,4818663987412817243,6175873230448225119,16995280688144276309,15878527748086160619,18112143853534665691,3310236845220017435,12849578272873116949,13096114454078906035,13076011960590385077,6132560443588325818,13614909351802926939,4274168613515998554,5971734465924150619,6106302610756466864,10055233666685263707,6175936288340357861,3311471413754902709,16089969881659628309,11008122807563671122,17821552110066589515,11664124265193484333,16108086670585572850,10055345195215008770,10022956045629819723,4085790903820178143,16073629636935070603,12818122040017886961,2175767696517675197,10058599412840215948,5443862067674481375,207037400511632095,5443598313732880567,10073298697341050507,10050861386830729951,8905790796066425723,10932905462000752569,18210516138831104891,10037269972045772301,12819413586912524697,17921383722306453085,1048025395270866343,5421079470258477915,6623540901472602971,17848879326088585099,12960852712510689325,207100909129490298,13310261100281181642,1482]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_12 : List (List Nat) := [[w1,w2,w3,w19,w6,w0],[w1,w2,w3,w19,w0,w7],[w1,w2,w3,w19,w0],[w108,w1,w2,w3,w0,w7],[w12,w1,w2,w35,w6,w0],[w1,w2,w35,w6,w0],[w12,w1,w2,w3,w109,w6,w0],[w1,w2,w3,w109,w6,w0],[w12,w14,w1,w2,w3,w6,w0],[w12,w14,w1,w2,w3,w6],[w12,w14,w1,w3,w6,w0],[w12,w1,w2,w3,w39,w6,w0],[w1,w194,w2,w3,w6,w0],[w2,w3,w39,w6,w46,w0],[w2,w3,w6,w46,w0],[w86,w2,w3,w39,w6,w0],[w86,w2,w3,w6,w0],[w1,w2,w3,w39,w6,w74,w0],[w1,w2,w3,w6,w74,w0],[w119,w1,w2,w3,w39,w6,w0],[w119,w1,w2,w3,w6,w0],[w137,w1,w2,w3,w39,w0],[w1,w2,w274,w3,w6,w0],[w1,w411,w2,w3,w6,w0],[w1,w2,w3,w76,w0,w7],[w1,w2,w3,w76,w0],[w25,w10,w1,w2,w3,w0,w7],[w25,w10,w2,w3,w0,w7],[w25,w10,w2,w3,w0],[w25,w16,w1,w2,w3,w0,w7],[w25,w16,w2,w3,w0,w7],[w25,w16,w2,w3,w0],[w1,w4,w2,w3,w412,w5,w0],[w1,w4,w2,w3,w413,w0],[w1,w4,w2,w3,w414,w0],[w23,w1,w4,w2,w3,w0,w113],[w110,w4,w2,w50,w3,w0],[w110,w4,w2,w3,w0],[w275,w4,w2,w50,w3,w0],[w1,w4,w50,w3,w5,w0],[w22,w1,w4,w50,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_12 : LevelN true s15_T 6 s15_d_6_12 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1036 [207072521062421395,8698609959172962993,1962192485455997787,13022922846972586811,13281923691772687818,13498096823619104248,13547636418986454520,10037269627721873080,8698078959624697134,12978803173270457163,17321653045230931371,17632915742727542317,17929396225659574813,10064293560243179565,13309465883410672476,13022918887072840378,13098919398427243706,10031984468156597942,16108086670585968563,17201708477290429954,15805581597622186672,16095254956496739765,16092864246333526626,6754754394066345282,13681289969872854859,11664124349098237437,4818659962884156500,13106651377031929296,13068834466773000020,15945921739145471155,13142312220844253919,12363319220610608637,2390835097939653499,6293598762221887403,4274955856643797429,3313159176830284261,5418162372904935221,3341025866121173173,5432799058814231947,16567436101876943691,3312304463306698225,4818670564436597622,13234930842376681777,6590830818538795953,13744628441120772831,7124513926631256549,12347598779272539640,4014314456421349835,16126041953836694318,18211537505452162144,16695743506391221773,7124665121082161552,16094593592472475063,8879294955621497952,8897768407843713915,11974497166516477747,3870194803122330587,1292029185536777131,3311748689803289311,17429808050131950581,6593883357847717421,3876123594886327131,7749448309964978489,10023673959084174219,8698609740809942299,8843014386229409163,13093549810063598303,6196104615219665210,17687196470747667227,13090650591797958157,13219672111996679509,12370194304154842995,12370143063075171163,16941393820714232683,7735907994973155765,6903953474972783467,6176534793263624629,17635742876869307221,15433262787041647133,17739105804845280107,1034514776822877035,4275476439856024427,5430037315956684117,13054575579049057099,3124186102624899762,13570821408479688491,7776296783547491039,7740433278607764979,16930365131540294588,5434590669558543071,1399295169981914731,14318269996090682161,6778780767099105595,7124573532877188093,8956310951248211454,10860864939150570207,8277605317403392363,12784319861181892786,13167595014956955830,1146583363767023804,5434498933922905264,2307897222467668843,8338198472635930150,4919533567969870517,3126169417767476011,1977558225267407659,6078552476975740343,13592764620843733431,10063490414887019235,1781754965490901178,3557333737883238411,3596038408713076782,12932985316593611294,12913703490728204951,11136184383583194024,3143541138862443275,13024659412914516923,1957706246508925618,11651576581727154618,8897767367165773140,9418481841758123347,13081550139673642379,292512551602]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_13 : List (List Nat) := [[w12,w1,w4,w50,w3,w0],[w1,w4,w2,w3,w130,w0],[w161,w1,w4,w2,w3,w0],[w1,w4,w2,w50,w3,w0,w13],[w110,w4,w50,w3,w0],[w275,w4,w50,w3,w0],[w1,w4,w50,w3,w130,w0],[w161,w1,w4,w50,w3,w0],[w1,w4,w50,w3,w0,w13],[w1,w4,w2,w3,w138,w0],[w1,w69,w4,w3,w5,w0],[w1,w69,w4,w3,w0,w7],[w1,w69,w4,w2,w3,w0,w13],[w1,w69,w4,w3,w138,w0],[w1,w69,w4,w3,w0,w13],[w1,w4,w2,w3,w139,w0,w7],[w12,w1,w4,w2,w3,w139,w0],[w1,w162,w4,w2,w3,w5,w0],[w1,w162,w4,w2,w3,w0],[w59,w1,w4,w3,w5,w0,w7],[w12,w59,w1,w4,w3,w5,w0],[w59,w1,w4,w2,w3,w0,w21],[w15,w59,w1,w4,w2,w3,w0],[w415,w1,w4,w2,w3,w0],[w59,w1,w4,w2,w3,w0,w64],[w22,w59,w1,w4,w3,w0,w7],[w59,w10,w4,w2,w3,w0,w7],[w18,w59,w1,w4,w2,w3,w0],[w59,w1,w4,w2,w3,w35,w0],[w23,w59,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w5,w0,w158],[w117,w1,w4,w2,w3,w5,w0],[w42,w4,w2,w3,w96,w0],[w42,w1,w4,w3,w5,w0,w7],[w42,w1,w4,w2,w3,w28,w0],[w42,w1,w4,w2,w3,w0,w21],[w15,w42,w1,w4,w2,w3,w0],[w47,w42,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w158],[w12,w1,w4,w3,w5,w96,w0],[w15,w1,w4,w2,w3,w96,w0],[w1,w4,w2,w3,w5,w131,w0],[w249,w1,w4,w2,w3,w5,w0],[w1,w253,w2,w3,w5,w0],[w1,w4,w2,w3,w5,w0,w190],[w1,w4,w2,w3,w5,w250,w0],[w100,w52,w4,w2,w3,w0],[w100,w1,w4,w2,w3,w28,w0],[w15,w100,w1,w4,w2,w3,w0],[w1,w140,w2,w3,w5,w0],[w1,w4,w2,w3,w5,w0,w185],[w1,w191,w4,w2,w3,w5,w0],[w52,w1,w4,w3,w5,w0,w7],[w12,w52,w1,w4,w3,w5,w0],[w52,w1,w4,w2,w3,w0,w21],[w15,w52,w1,w4,w2,w3,w0],[w12,w1,w4,w3,w5,w205,w0],[w15,w1,w4,w2,w3,w205,w0],[w1,w4,w2,w3,w5,w416,w0],[w417,w1,w4,w2,w3,w5,w0],[w12,w206,w1,w4,w3,w5,w0],[w15,w206,w1,w4,w2,w3,w0],[w22,w1,w4,w5,w0,w7],[w22,w1,w4,w2,w28,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_13 : LevelN true s15_T 6 s15_d_6_13 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1003 [3311703010210985907,3976098687835354455,8277431757189698571,13486991742435012086,3145384072611345082,13203281127112657934,13414929362220624754,13203299729539832739,1957789797513934706,13310338940830778042,8277487657662145208,11864070922193013527,4307099017629119971,8277488052838501166,16071952026824215465,13237059208890333810,12932985316284511031,12932985315965745079,3128697770307390263,11798071660239518395,5480365795944642483,3130766276803504939,11724684984708151851,10031688676640219048,3144271982316189109,3312599641703864504,12876558923339828119,13435045876929605112,6291777949535533872,2198522472477175287,6107643478823404587,13206572004540117941,16088067825128381297,12898314322375261554,3122299336107195191,16085723466995946828,827316198550048626,14431818319602340987,13775233384263342165,13651218903801393843,16087912594301471297,4920098459593228674,5488573785327186987,9417733666222994773,17848745232794776511,4048160178412660781,12819544204396276523,3119435113706519346,3312216457530868447,6040930963148188504,7073831690955027167,4284959245544962914,12988864127628441387,9430324500141679537,15831674611775843830,8659848631738402224,13203308364865447373,7131219062886986678,3106141751018239270,4259045336747300727,6137092974098856772,13009619171035941675,8339747941191941461,16071145816520858453,6354003304560243842,17830804070997891915,108895235261220365,17418310043141217776,5370158592953606056,17424953815666373455,16113992339243440173,14424449068676750210,16069319113087169546,17735951668624689825,16081264314598066221,16112510310123976000,2171055677687855746,11185555657596215963,1226674547511768891,2161308766045319451,14424452156573478973,9955682559126740470,840586663756339988,13437377558683189504,32289542946689719,661460607518248976,12229114278009708026,11216395912653769505,1043440395384260774,144439212231365088,17343916516260622608,3657682396893874477,8753074993815008822,17407220761698708267,17551335939830917421,15122990043809663277,9954265974900307113,10583275703324450288,10583358771611301553,1278210793078595062,14780233453455728404,15577370842314805983,5273135060141717856,10583348705509027855,14568963743644462581,5234231381295003060,15367876928182376890,4973218203455174012,1953342491790976164,172079172]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_14 : List (List Nat) := [[w15,w22,w1,w4,w2,w5,w0],[w1,w4,w30,w3,w5,w0,w7],[w1,w4,w30,w2,w3,w0,w21],[w15,w1,w4,w30,w2,w3,w0],[w10,w4,w2,w3,w5,w0],[w16,w4,w2,w3,w5,w0],[w20,w1,w2,w3,w5,w0],[w12,w1,w4,w3,w5,w7],[w18,w1,w4,w2,w5,w0],[w1,w4,w2,w3,w28,w7],[w15,w1,w4,w2,w3,w7],[w10,w1,w4,w3,w5,w0,w7],[w10,w4,w3,w5,w0,w7],[w10,w4,w3,w5,w0],[w16,w1,w4,w3,w5,w0,w7],[w16,w4,w3,w5,w0,w7],[w1,w36,w3,w5,w0,w7],[w20,w1,w3,w5,w0,w7],[w18,w1,w4,w5,w0,w7],[w1,w4,w3,w28,w5,w0,w7],[w1,w4,w3,w28,w5,w7],[w15,w1,w4,w3,w5,w7],[w12,w14,w1,w4,w3,w5,w0],[w12,w1,w4,w3,w160,w5,w0],[w12,w1,w4,w3,w160,w0],[w12,w1,w4,w3,w28,w5,w0],[w12,w47,w1,w4,w3,w5,w0],[w1,w4,w2,w57,w5,w0],[w15,w14,w1,w4,w2,w3,w0],[w15,w14,w1,w4,w2,w3],[w15,w1,w4,w2,w3,w28,w0],[w1,w4,w2,w3,w28,w0,w21],[w1,w4,w2,w3,w28,w21],[w70,w4,w2,w3,w5,w0],[w98,w4,w2,w3,w5,w0],[w141,w1,w2,w3,w5,w0],[w15,w1,w4,w2,w3,w21],[w70,w1,w4,w2,w3,w0,w21],[w70,w4,w2,w3,w0,w21],[w70,w4,w2,w3,w0],[w98,w1,w4,w2,w3,w0,w21],[w98,w4,w2,w3,w0,w21],[w1,w196,w2,w3,w0,w21],[w141,w1,w2,w3,w0,w21],[w23,w1,w4,w3,w0,w21],[w18,w1,w4,w2,w0,w21],[w15,w47,w1,w4,w2,w3,w0],[w15,w47,w1,w4,w2,w3],[w15,w1,w418,w4,w2,w3,w0],[w15,w419,w1,w4,w2,w3,w0],[w15,w1,w4,w420,w2,w3,w0],[w1,w4,w2,w3,w0,w421],[w22,w136,w1,w2,w3,w0],[w422,w1,w4,w2,w3,w0,w64],[w1,w247,w2,w3,w0,w64],[w136,w1,w4,w2,w3,w0,w64],[w136,w1,w2,w3,w0,w64],[w22,w16,w4,w2,w3,w0],[w22,w20,w1,w2,w3,w0],[w1,w4,w3,w248,w0,w7],[w22,w10,w4,w3,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_14 : LevelN true s15_T 6 s15_d_6_14 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1055 [3314070841073447348,11037758315282602889,11664358373353825307,11775525369387510538,11578765680052350467,3200485602181647259,8905506248684702571,792716129335969721,13198771517610047930,13077107188079242162,11215569822539459410,17921406216813428827,7710315025958888871,12806190166832810795,5412953602037353377,839934151753317034,9837133221477440395,11838197882525747386,12280062357167912091,47619825163217082,3310338893529754955,17418737182973288377,10583453578175830317,11594152215145311147,3313078857685138027,11736284634825163001,52383044920282016,72340168794767616,16235527172920315921,844060677021279921,16115209988241219840,5420918537413243554,16072045445812248493,1925620844807631778,12295080656423062379,837874087612955275,13497815349062580747,12579362641490676724,6155131282074941114,11942044887357413995,1039017991149566555,17922755777299406731,16117184194409121053,13448516133958889362,11868588873702136741,5621300937905367808,15649444251371808954,11736280255173373434,13295951711050935793,10046311056702512632,12297284007727469279,13022959361493695051,13167028127237121188,12158217122942627320,17994266649021308718,4921104064708096301,6274322745438549243,5449687576321999902,12767132797569215992,13308614854383904760,13275234595971735201,11736280131759024289,16859941718417148840,5425478529301526714,13092301525296492026,17921717009207217070,13449079628344533805,2165284602399350696,7715003909079237122,3310146417623827363,7667574915291789978,10860065682042350380,12156538015688669563,3131340820301068811,8878762806857151159,13414899069423856427,7749474757048441774,16080782598529921514,7699517038572469666,11791543324767906699,1577348569091324579,7900122032969220835,10860626960235592602,13442024960889027482,11141803084729212841,13442024955582319514,8879466491075586985,12297565366535301043,12230241302143019579,18058096003802434411,11975880145662617901,10064046132849324767,17921722125531194319,2749055778805216045,1886998545626012571,32571086677893602,5960270091229291620,6464120485633030967,13066503081187159019,11203707281650768050,13067398396717801951,13094697196550612345,3312597041041421656,12817133743660305179,13742060628836842288,10044532068562679993,698233866648271200,10073145029002562315,13066411156014705520,13054575579099405138,1953986873909794136,10055280725954207371,626012485894286920,3111416356928391936,10021550269017197451,2225]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_15 : List (List Nat) := [[w22,w10,w4,w3,w0],[w22,w16,w1,w4,w3,w0,w7],[w22,w16,w4,w3,w0,w7],[w22,w1,w36,w3,w0,w7],[w22,w20,w1,w4,w3,w0,w7],[w22,w20,w1,w3,w0,w7],[w12,w1,w4,w3,w53,w0],[w1,w4,w2,w3,w53,w423,w0],[w424,w1,w4,w2,w3,w53,w0],[w1,w4,w2,w3,w53,w0,w7],[w1,w4,w3,w53,w0,w7],[w20,w1,w30,w2,w3,w0,w7],[w20,w1,w30,w2,w3,w0],[w44,w1,w4,w2,w3,w0,w7],[w44,w1,w4,w2,w3,w0],[w1,w4,w30,w2,w3,w7,w13],[w18,w1,w4,w30,w2,w3,w0],[w16,w4,w30,w2,w3,w7],[w20,w1,w30,w2,w3,w7],[w44,w1,w4,w2,w3,w7],[w44,w1,w4,w2,w3],[w10,w4,w30,w3,w0,w7],[w20,w1,w30,w3,w0,w7],[w44,w1,w4,w3,w0,w7],[w44,w1,w4,w3,w0],[w23,w1,w4,w30,w2,w3,w0],[w1,w4,w2,w3,w111,w0,w7],[w10,w4,w2,w3,w0,w276],[w16,w10,w4,w2,w3,w0,w7],[w16,w10,w4,w2,w3,w0],[w10,w1,w36,w2,w3,w0,w7],[w10,w1,w36,w2,w3,w0],[w20,w10,w1,w2,w3,w0,w7],[w10,w1,w4,w2,w3,w0,w21],[w18,w10,w1,w4,w2,w3,w0],[w10,w4,w254,w2,w3,w0,w7],[w10,w4,w2,w3,w111,w0,w7],[w10,w4,w2,w3,w8,w7],[w16,w4,w2,w3,w0,w7],[w10,w36,w2,w3,w0,w7],[w10,w36,w2,w3,w0],[w20,w10,w2,w3,w0,w7],[w20,w10,w2,w3,w0],[w14,w10,w4,w3,w0,w7],[w14,w10,w4,w2,w3,w0],[w10,w4,w2,w3,w0,w21],[w18,w10,w4,w2,w3,w0],[w10,w4,w2,w3,w0,w7],[w10,w4,w2,w3,w0,w13],[w48,w10,w4,w2,w3,w0],[w425,w1,w2,w3,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_15 : LevelN true s15_T 6 s15_d_6_15 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1037 [12758484508070647776,1005622406239737012,13308331214587211892,13596904600680795640,17634043744931368972,16767661035840416541,6576862232128828752,13093576712547302747,10051254943206429160,4995251443149812447,2188541470734026798,4270885068067694660,3311558795870623723,18124088950485828683,5429946192480694714,4951062745088873183,6072176902195689604,6581926054561971535,6825401907565393591,6103186002677037877,12690660331418400043,12855002354112716624,17416620994893952883,9511723641490873133,6162390136615421952,4937146181635727176,12334788233193715844,17618561952019035466,13308137657135225645,12731881952718621350,16115381031737317558,16160120819813145778,3313046618897571747,2184774184717747403,13741291545522909668,17677160829937786376,7710356206117016877,12685233100152326987,6587359204698959353,2187425175716621131,9821026005987549083,792844309393768932,11194630246279891726,307574881819607775,3311471030002780939,793839169096048412,17705091048135131312,12978070679570441517,5489311539127431337,12682244002532220691,13550042013519064560,1202754672847958195,16103796879500894347,2788626126929443010,153140777354990080,16070532773361455616,432517135400108994,10583185543348281212,12817134131809558027,14682784421483772581,5489319194843124661,14319613196172372845,2159677071542369227,8978941240809319892,18143528313646085727,11203703098523371821,14671474340078793183,12843070633301029343,16069894743977499488,10583348202306057666,13591929373299846653,4378307237319586723,13559758698797870577,3310317915813708976,17992179147321592812,2163051200314080301,49544756758950043,10932955849788142080,1011903299532077691,17704177466992208587,12012992166866091053,10064009281125649315,15755516448468286107,11199761152033552566,13164548814855455455,7713872296149432998,18053730907758234556,13433572152654424365,13165915394560199593,3312311624902944440,10024636439245339276,3590177723648805802,16108242468092969982,13382651470521803698,12834696781391508665,39312654802673849,10020521725945126914,49551052914950411,16114674274238593456,4308374103181933408,13442025158742784570,12951344873704305321,11532464790269506360,16090107871491063834,17922653658263976369,700794303396121133,13593753429775616768,11604369628828246947,3940949982912186545,12757309172991726491,13404598362642129168,7740457477742856960,3508501702235367307,11578957752595527226,45239074040778251]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_16 : List (List Nat) := [[w1,w426,w2,w3,w0,w7],[w165,w16,w4,w2,w3,w0],[w165,w1,w36,w2,w3,w0],[w1,w4,w2,w3,w67,w0,w7],[w16,w1,w36,w2,w3,w0,w7],[w20,w16,w1,w2,w3,w0,w7],[w16,w1,w4,w2,w3,w0,w21],[w18,w16,w1,w4,w2,w3,w0],[w16,w4,w427,w2,w3,w0,w7],[w16,w4,w2,w3,w67,w0,w7],[w16,w36,w2,w3,w0,w7],[w16,w36,w2,w3,w0],[w20,w16,w2,w3,w0,w7],[w20,w16,w2,w3,w0],[w12,w16,w4,w2,w3,w7],[w16,w4,w2,w3,w0,w21],[w18,w16,w4,w2,w3,w0],[w12,w16,w4,w2,w3,w0],[w16,w4,w2,w3,w0,w13],[w1,w2,w3,w56,w0,w7],[w20,w1,w2,w3,w0,w7],[w1,w36,w2,w3,w0,w21],[w18,w1,w36,w2,w3,w0],[w428,w4,w2,w3,w0,w7],[w429,w4,w2,w3,w0,w7],[w18,w20,w1,w4,w2,w3,w0],[w20,w1,w50,w3,w0,w7],[w1,w2,w3,w73,w0,w7],[w12,w20,w1,w2,w3,w7],[w14,w20,w1,w3,w0,w7],[w14,w20,w1,w2,w3,w0],[w20,w1,w2,w3,w0,w21],[w18,w20,w1,w2,w3,w0],[w12,w20,w1,w2,w3,w0],[w1,w2,w3,w73,w0],[w20,w1,w2,w3,w0,w13],[w48,w20,w1,w2,w3,w0],[w12,w14,w1,w4,w3,w7],[w1,w4,w3,w57,w0,w7],[w1,w4,w54,w3,w0,w7],[w23,w1,w4,w3,w0,w7],[w18,w1,w4,w2,w0,w13],[w70,w4,w2,w3,w0,w7],[w98,w4,w2,w3,w0,w7],[w141,w1,w2,w3,w0,w7],[w255,w18,w1,w4,w2,w3,w0],[w430,w18,w1,w4,w2,w3,w0],[w256,w18,w1,w2,w3,w0],[w108,w18,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_16 : LevelN true s15_T 6 s15_d_6_16 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 1076 [13404887854001291776,16188091722303452856,16071939732541644961,12682304779841476290,13599928286920624904,11216982930945980090,17631795651963223195,3312319560160812077,1990762030073629482,10935548571490735538,14042096761410721722,12828076472887519160,14462416160686106113,13374296333645085753,2823187156796406679,13101780329921640377,14042113120221837744,8910009817316965543,13311137130745669818,13036070640473336233,11208238714909789096,14530504342646705051,11216419632588913080,11419907890998718954,10063487018437432031,11212709258368126458,13402719135369048139,12165030781829949112,8910294328301500593,11003992320151030698,49733761569961913,10042233255884426154,8905306097466452494,3110176055888251,6967596450526203376,556611907573822987,13380723056032397834,949688577462049780,17921712783977322681,6393373003052960301,13453859252190164315,12478903614803851480,13534125758075472811,12949353845329909112,13437518302498404553,10028287875922352984,13378410866785545557,12230241301071050424,10055195719965055341,6177431650684876636,10055321005993153973,8874257312426728362,12086718803669026315,626459534463903655,7719229367060050096,10063196161958131898,10028287875838774027,13309675466554440203,13165628882026419894,8879472050358511032,16553644160594978739,2159680794814816944,15194981571902786342,13166223892663711665,13166469115049731768,3312037653686433458,13072590082662935517,7735629580719273139,10041738152087541131,11194642365438107227,13237052834246797915,13065705273832397623,6175943223919687093,11785259112168077915,11216420101517162419,8878630442592860346,13086101152837817211,10078262087366138034,8878660536973896299,6042232788677383035,8878197838800309067,12932991997797676979,10028942299317369655,3132784293423303531,16337469930959745719,8442968038314259888,16336162628574885811,13080779919967040949,13261875328062604424,2200208208402362552,5309897362058546059,11212635156474320053,5379631842596308043,12013557222532422459,11176609688592223006,12228312820195466123,6967103945890130362,11803140751975222176,626459534463902627,2309045568948711600,12085826978909305451,14631645024160889467,12072861336255302570,12944344352336295847,2209502201179175735,6642236234249976363,16078955876241321291,17111636617934365906,10059332024446148491,6581266947392255413,5827529530697018219,2340345533]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_17 : List (List Nat) := [[w108,w18,w1,w2,w3,w0],[w1,w4,w2,w3,w35,w252,w0],[w1,w4,w2,w3,w35,w431,w0],[w14,w1,w4,w2,w3,w35,w0],[w1,w4,w2,w35,w0,w13],[w12,w1,w4,w2,w3,w57,w0],[w12,w14,w1,w4,w2,w3,w13],[w14,w44,w1,w4,w2,w3],[w12,w44,w1,w4,w3,w0],[w12,w1,w4,w3,w57,w0],[w12,w23,w1,w4,w2,w3,w0],[w12,w23,w1,w4,w3,w0],[w432,w1,w4,w2,w3,w57,w0],[w1,w4,w2,w3,w57,w433,w0],[w1,w4,w2,w434,w3,w0,w13],[w257,w1,w4,w2,w3,w0,w13],[w88,w4,w2,w3,w0,w166],[w88,w1,w4,w2,w3,w0,w21],[w23,w88,w1,w4,w2,w3,w0],[w199,w1,w2,w3,w0,w13],[w1,w4,w54,w2,w3,w0,w166],[w23,w1,w4,w2,w3,w0,w166],[w1,w4,w435,w2,w3,w0,w13],[w436,w1,w4,w2,w3,w0,w13],[w1,w4,w2,w437,w3,w0,w13],[w1,w4,w258,w2,w3,w0,w13],[w167,w99,w4,w2,w3,w0],[w167,w23,w1,w4,w2,w3,w0],[w1,w4,w2,w259,w3,w0,w13],[w260,w1,w4,w2,w3,w0,w13],[w99,w1,w4,w54,w2,w3,w0],[w99,w1,w4,w2,w3,w0,w21],[w127,w99,w1,w4,w2,w3,w0],[w23,w99,w1,w4,w2,w3,w0],[w261,w4,w2,w3,w0,w13],[w200,w4,w2,w3,w0,w13],[w1,w4,w54,w2,w3,w0,w207],[w23,w1,w4,w2,w3,w0,w207],[w1,w4,w438,w2,w3,w0,w13],[w439,w1,w4,w2,w3,w0,w13],[w1,w4,w2,w262,w3,w0,w13],[w1,w263,w4,w2,w3,w0,w13],[w142,w1,w4,w54,w2,w3,w0],[w142,w1,w4,w2,w3,w0,w21],[w127,w142,w1,w4,w2,w3,w0],[w23,w142,w1,w4,w2,w3,w0],[w23,w1,w4,w54,w2,w3,w0],[w1,w4,w54,w2,w3,w0,w21],[w1,w4,w54,w3,w0,w21],[w48,w1,w4,w54,w2,w0,w13],[w70,w4,w2,w3,w0,w13],[w98,w4,w2,w3,w0,w13],[w141,w1,w2,w3,w0,w13],[w127,w23,w1,w4,w2,w3,w0],[w127,w23,w1,w4,w3,w0],[w48,w23,w1,w4,w2,w0,w13],[w23,w1,w440,w4,w2,w3,w0],[w23,w441,w1,w4,w2,w3,w0],[w48,w112,w4,w2,w3,w0],[w48,w277,w1,w2,w3,w0],[w112,w1,w4,w2,w63,w3,w0],[w112,w4,w2,w63,w3,w0],[w112,w4,w2,w3,w0],[w442,w4,w2,w63,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_17 : LevelN true s15_T 6 s15_d_6_17 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 659 [3314599708323449837,12933066260385598222,13308902952245573810,3311844148263826100,17561121492834263094,5443078295959313965,11190839999195275999,4259070138415102388,1984713243598893492,11189090880223556319,578787639607293067,9511755832330049624,4991466406844664644,2181066810517140555,6150592766576735563,16112653069656015336,12990779749590938338,8480474425846707380,1966654985156508507,16071961560330843302,12733416722387768546,803297556247023616,3312996426382980655,16096818995879684926,795868495089350370,16099856248909728555,8655346612658964706,11215125962928821344,6968368443630314506,17409031793796008378,10245109781330239021,1922524611387375375,13703877610621743690,10813167216206226966,7359271937729814395,12760864311264599969,3130766326699831993,1851280499057662727,8753074815364370843,859675129460679391,16009716318350289675,5142797275368387947,13421771126199696219,5358069570628946713,5022819468207906619,18315563228424368863,8482168551735909236,17500888884323923933,16091909983326286256,5425601267180106482,6858412363119303579,12759015708085361483,12797841569638226742,8904941034279756057,795916376013141945,8266123107347860379,11214793063764833067,17488244480303751866,6858409330549145389,2786122107587349403,2778490041372172139,12912015918364619002,8147213903093348870,6603881771538262827,13126633210323360587,12732695591167069060,18044699653858872160,12733568078120730413,4657119123704736,1153734137702579745,7713271062005159136,7749423544122710682,10064613540326148875,123066]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_18 : List (List Nat) := [[w1,w201,w2,w63,w3,w0],[w277,w1,w2,w63,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_18 : LevelN true s15_T 6 s15_d_6_18 := levelStep_fast (nl := 642) (nx := s15_x_5) (decHints s15_P 57 [11140388095691191007,13615190413122604635,13081731354424222181,10046188326633190741,11940651998601786275,11723635889729657739,11083]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := ((((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ s15_d_6_3)) ++ ((s15_d_6_4 ++ s15_d_6_5) ++ (s15_d_6_6 ++ (s15_d_6_7 ++ s15_d_6_8)))) ++ (((s15_d_6_9 ++ s15_d_6_10) ++ (s15_d_6_11 ++ (s15_d_6_12 ++ s15_d_6_13))) ++ ((s15_d_6_14 ++ s15_d_6_15) ++ (s15_d_6_16 ++ (s15_d_6_17 ++ s15_d_6_18)))))
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_0 s15_l_6_1) (LevelN_append s15_l_6_2 s15_l_6_3)) (LevelN_append (LevelN_append s15_l_6_4 s15_l_6_5) (LevelN_append s15_l_6_6 (LevelN_append s15_l_6_7 s15_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_9 s15_l_6_10) (LevelN_append s15_l_6_11 (LevelN_append s15_l_6_12 s15_l_6_13))) (LevelN_append (LevelN_append s15_l_6_14 s15_l_6_15) (LevelN_append s15_l_6_16 (LevelN_append s15_l_6_17 s15_l_6_18)))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 907 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := [[w11,w4,w31,w2,w3,w0],[w45,w4,w31,w2,w3,w0],[w1,w4,w84,w2,w3,w0],[w87,w1,w4,w2,w3,w0],[w43,w1,w4,w2,w3,w0],[w1,w4,w120,w2,w3,w0],[w202,w1,w4,w2,w3,w0],[w1,w4,w31,w2,w3,w5,w0],[w22,w1,w4,w31,w2,w3,w0],[w1,w4,w31,w2,w3,w0,w7],[w12,w1,w4,w31,w2,w3,w0],[w1,w4,w31,w2,w3,w0,w13],[w1,w4,w2,w128,w3,w0],[w1,w4,w101,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 902 [2442699477377825570,3689277066709246755,10617574303915349542,17753224015219942291,360657616365545072,13340571532797276427,7143589387701478243,5733989644245754398,7522703482721745215,12757291125641965598,16589966230772124432,3347756117856303995,4734484098202682982,16452762454934699844,804813858534602226,4284706908565385702,17920300888752850151,15562200723695467207,16597143967170012735,2278872522893979771,3670523830535859972,13122188259937422091,16661976304164682595,4806219373050246067,9274089270568597094,16102060798628721894,4551753731976101472,820206189557781175,4282466616274580145,12567030206139098038,6590863811496605288,9865126498216031719,7357624566140745800,7376476934514143926,4264473128697815990,12732814222461809675,4604397404214583473,10439110077411450480,5787228923243335163,10439097667434795349,2162325046587434557,4322394798964878123,12877268265309270967,1020939544033501090,8039170633100277567,10661756872578741803,17370666348993109803,13168369114013667163,4284901521440794144,11592031272329151492,194020587012100,5959072359323272453,12876270871780197440,197191771871572402,13046377286650425600,2754865006703657184,6630903665114767542,13212562637608205116,10035462119684792128,17345626108849368843,7002992649319976827,16190452790984439307,446419353313156880,5071123840003977830,1177955186571784294,49540351999869104,3386900725974762814,795871278854261571,16190769486077372664,6706249493413302768,17344593015510601259,3101584979420449621,11957259368245868607,4826082771626533087,12824578215245799606,2954961581815761680,7582696813518072210,7438625491821078825,17573149620294808503,13333356515466152717,13769965972911397009,2757243540439903865,4285501777180369474,16664136001927997287,1005500859476965267,17601223046957023035,1460407575895098555,190782655]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w1,w4,w2,w3,w144,w0],[w1,w4,w2,w3,w0,w164],[w1,w4,w121,w2,w3,w0],[w33,w11,w4,w2,w3,w0],[w33,w29,w4,w2,w3,w0],[w33,w4,w2,w3,w0,w26],[w45,w33,w4,w2,w3,w0],[w33,w1,w4,w2,w3,w5,w0],[w33,w1,w4,w2,w3,w0,w7],[w14,w33,w1,w4,w2,w3,w0],[w33,w1,w4,w2,w3,w0,w13],[w48,w33,w1,w4,w2,w3,w0],[w32,w11,w4,w2,w3,w0],[w32,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 925 [10531987244797039335,2995487023317095346,8338264716523726737,137244783295051638,544655817678557441,10491584559256665183,2964092662985137784,10801717934042624658,7438669472590625143,12746868854934073447,12823429608507032560,502463179817290521,9491401259416757479,9379072957505171238,8535367372804489768,5226577967509829982,537928953793315256,12836640581614634799,153797915660401443,3324696761613816802,16326102937533572667,3860457014887527313,16615500950237348665,2989028487277484321,4268056077663807867,8906262344080712294,1087021705552442089,12869362666902522648,10932935143709049495,7184995572135852846,17946564187371496374,3391744908484194497,4268042619053280024,3324697634654004146,10988256691604561440,10595724284767963443,18770863014142003,10882696711396596484,17354041255165101978,7062240155319402610,3098488773277704034,13818089478955275457,319491759474998387,12682149371038337792,472666857608773696,9227417805996623759,13328808240015767951,54598513325309961,13860672751672648194,8337222498839152067,12685265779817826107,826269848074530576,2334659776455678105,809371449112637618,18211073932758800,882436183308394244,2805936082082859136,3096983707234784,1278106507272040721,8762763627193926065,17378002388309113201,1251203973031407488,3131047631547730699,12757309153211920135,8581776873044279568,8337201614303944882,1202474195598669579,1232778972323973950,12731969789599201307,1202754717648366352,2175026629598471777,7053396735545189990,4819715693379838566,2466607166070776852,1956363492720276087,2462394919905534482,10608590887860711016,289356555302287665,481]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := [[w1,w4,w2,w3,w85,w0],[w443,w1,w4,w2,w3,w0],[w444,w1,w4,w2,w3,w0],[w11,w1,w4,w2,w3,w0,w8],[w11,w1,w4,w2,w3,w8],[w1,w4,w2,w3,w0,w8],[w1,w4,w2,w3,w8],[w266,w1,w4,w2,w3,w0],[w38,w11,w1,w4,w2,w3,w0],[w38,w11,w1,w4,w2,w3],[w38,w1,w4,w2,w3,w0],[w38,w1,w4,w2,w3],[w11,w4,w2,w55,w3,w0],[w11,w4,w2,w3,w51,w0],[w17,w11,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelN true s15_T 7 s15_d_7_2 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 886 [2455061177890386482,4986630556378866097,8303251439691436849,4702906190275228593,8016494480287079190,9300225638384345638,2603708573919982050,17878777871065014802,16362108640508919309,8246718868272283202,1955161616840532914,1288907238216366114,3616990965222612611,12832145897963000386,17901612948036658048,16362536698768401106,7233594722631243153,2603698657087872532,2670376134224519458,15201304692287267378,1459697700690604516,4043988439062680804,2455199769993298434,2664372526003565471,2477184371173499727,6710136143102670347,4274819102793218831,16101278338495148255,1558039103427343088,7252748907087633220,6123119885215349915,1197846566544542481,17506040537469111067,7634292897388438417,5999726660722118433,4008014161342952212,15489223801103228725,11465723860658949953,4765849035300609577,18234830916178485682,5633825156538508000,1505350452958585630,7353078718286400286,3666526127618864018,1508901459693027890,17344736632454132258,17446402777241818102,2176073088727314964,2464069552357380580,4819469669127758372,4832893594243306466,4288032154361021460,7244106547984889976,3594465725850288568,2357671865939526194,3870266580626786434,4905750354023954568,9806596928459563512,9551606243118973106,2388069037698548095,4889209118202811201,11485338365153329791,3667687400871830574,5054790549644562233,16575041162241645812,2767059764697550609,17001390277760459035,1806950137508996943,6994108928364850787,1595975247236890958,2457595070617359902,7377426170917298610,2428115719699624674,2172598872757639982,11609700396781737443,1971680]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := [[w11,w37,w4,w2,w3,w0],[w9,w11,w4,w2,w3,w0],[w11,w1,w2,w3,w6,w0],[w25,w11,w1,w2,w3,w0],[w11,w1,w4,w2,w3,w5,w0],[w11,w1,w4,w3,w5,w0],[w22,w11,w1,w4,w3,w0],[w11,w1,w4,w2,w3,w0,w7],[w14,w11,w1,w4,w2,w3,w0],[w11,w1,w4,w2,w3,w0,w13],[w48,w11,w1,w4,w2,w3,w0],[w1,w2,w55,w3,w6,w0],[w25,w1,w2,w55,w3,w0],[w1,w4,w2,w55,w3,w5,w0],[w1,w4,w2,w55,w3,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelN true s15_T 7 s15_d_7_3 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 960 [17645778877770953186,2455554728154882617,16145407838471284322,16588564001972428308,2514927368492481010,17901563470082904626,8001738692852076498,10595555182241878943,107224841921168275,13614853298272925903,10309638618916729009,16389570132266655295,14555404327541789171,1499626319643725619,17662609634737900785,16365539068688568861,11050022812068690833,10453797399703164305,1230356883853915033,11357896914153831183,4112790526835102553,4630229412286106361,1964766922117760325,17603250747557596356,4701789845277802425,14917646166079307792,4123346505754236229,4966613147677103076,4688260277885644555,13912095629837091137,1157729423945830732,2157505769502737167,437147276987662753,2147965994684846097,4952653051314550046,16074224412481494548,4735002037955981873,16435293534988540742,17601223129155429379,85010941033148249,296694301739962206,12990831058521183316,5814346001561207033,10156145479855129600,17674091921793886671,5989210893594235421,3094266791470585843,2335103261044055537,17384098192800746338,4919414310297471747,9532553655468377711,17343889978974798008,1459364529846726572,1950369848050658065,2387047994891410200,17956378458007927217,17501319040824484637,1255151756650877628,14059662077041129785,1203068104126542097,13124072199227781599,856561290409748064,1948675114446753972,13294932103718771473,1203271488595079440,8897872310481777457,1383611772578272147,3709731447682228107,13338390562001902459,8320817555217962935,17849939075440031673,11320309595978142749,4294626133480551291,12795252748917912041,15679593911769846102,10538950453758598041,4917962627550911769,12705411469729071616,4123445045218900150,1953155554905964800,174058951398850570,18017570190897388386,144190230818927645,12685244913098121824,720711882865546936,9226469017697432580,171336897090551984,4710264301666]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := [[w445,w1,w4,w2,w3,w0],[w1,w4,w2,w268,w3,w0],[w203,w1,w4,w2,w3,w0],[w1,w4,w2,w55,w3,w0,w13],[w11,w1,w4,w2,w3,w0],[w32,w1,w68,w2,w3,w0],[w1,w68,w2,w3,w0],[w32,w1,w269,w2,w3,w0],[w1,w4,w2,w3,w145,w0],[w100,w1,w4,w2,w3,w0],[w446,w1,w4,w2,w3,w0],[w32,w1,w4,w2,w3,w0,w61],[w1,w4,w2,w3,w0,w61],[w165,w1,w4,w2,w3,w0],[w32,w1,w4,w2,w97,w3,w0],[w1,w4,w2,w97,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelN true s15_T 7 s15_d_7_4 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 860 [8896777196500050358,7357476615291419543,4496844246214445062,11085532948273417824,11319763009850145693,10932775061000446129,17850430795131631739,9260577894184846365,17877916683165631108,7055001386169685021,4628459598598355294,12682148652555182080,17850434489633996385,10932904965470491677,797927759689539707,11325157831358964238,800414383358949789,7214186613628738461,798838493450472288,2820293927269097649,12835841795776985895,1117423638510771745,2765841712564805221,4123381442222637542,3404477372224651588,1306626781194894130,9520031417122026018,13002129629382626,8931748698579357185,12860916808829237170,209316356282612519,16072293596229485023,3405248114315959617,2387507183062512430,568116705131355938,10633870854461822434,1311165546298871811,2455061177137229856,10029536239126978993,12786127514641699603,6980367632745839379,1274537396207030335,1306759711326018310,2173005594881890350,2466630240050815547,9377133369057481248,16153903194125240034,2821349189204712981,2459283919944790962,1577242972261982747,16082884639850503811,2386943338515408705,2450559083381210657,7205760749075128930,2314888842271908196,6967667522920390945,17515351132267219746,12926771223959917853,11201361599685434160,599505919523451707,17343427009079497183,14203777106592183581,5899604577425136406,1098365188786821907,4268042946884025130,17447422290812411938,13002129531724482,17519762253444894209,3389838490817692701,7062737178092183852,100315125436195426,805901492126081280,1302217739248732930,8663662735856379938,6583107197127328696,5899441203140898435,9345505814740762895,2198357069759865311]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := [[w32,w29,w4,w2,w3,w0],[w32,w1,w2,w3,w6,w0],[w25,w32,w1,w2,w3,w0],[w32,w1,w4,w2,w3,w5,w0],[w32,w1,w4,w3,w5,w0],[w22,w32,w1,w4,w3,w0],[w32,w1,w4,w2,w3,w0,w7],[w32,w14,w1,w4,w2,w3,w0],[w32,w1,w4,w2,w3,w0,w13],[w48,w32,w1,w4,w2,w3,w0],[w1,w75,w2,w3,w0],[w1,w4,w2,w3,w34,w0],[w1,w4,w2,w34,w0],[w1,w4,w2,w3,w0,w106],[w1,w134,w4,w2,w3,w0],[w17,w29,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelN true s15_T 7 s15_d_7_5 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 933 [10672959028078441990,2400945277765719986,9106945165861323264,10633941165398004196,8876085456202194499,3995224050416824755,5899490336951972663,7052423978867962677,2167831299020135986,16226813319892021731,8511224038116892209,3700079729865069497,4150367482329976723,5899452942000525595,10633933206645838134,2168119743198892947,18181044073239609412,12803736291272301312,12805457940842224417,1445464023751581441,12251662518985950208,19021074766173872,18017570190896664580,76579889927128605,1180254271427318043,76707557309264310,6991294167532962049,12617873467598528991,7762916492868001301,16116801827408707771,4629810781490293601,1967514777379147776,2080826983658401792,12683334887308514622,10016009715928276470,2159476274621352112,5090791776560775686,13404584023592797184,4657746294691501752,9386780467412339520,12683339992461085538,10016011846233103862,9800031929354979504,52129573393293490,10016075958337976497,16080979949610338923,1232591111423336001,2159952252265674779,15428765395725718069,4123346048098038033,1228093676079850513,2414367426252681768,810852756487300642,6582875020504249569,1261302022289862833,6808851172530458801,12972370186253328863,12858303649646411586,7040927333623947442,18214729225613063230,13237330410772969245,4293996555938773911,8905790711915770335,14719113869610961988,813024936434148379,850080473476175462,2160805879146739726,10707224555457874887,10934302150535274363,2158574725377800571,9358207475384366327,7543369302936543409,5294902641239679158,8883383221213853625,12950513817275307961,4662427055598466167,828858335501762740,12732151932299975470,4289546169891946080,2159506276290381860,10707224990915790952,4749181440376299387,16736647557828608479,2306572751993987170,2730882327267141120,7543360167475044790,4124393237735094630,763633328185]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := [[w29,w37,w4,w2,w3,w0],[w29,w1,w2,w3,w6,w0],[w25,w29,w1,w2,w3,w0],[w29,w1,w4,w2,w3,w5,w0],[w29,w1,w4,w2,w3,w0,w7],[w29,w1,w4,w2,w3,w0,w13],[w45,w4,w2,w3,w51,w0],[w1,w4,w447,w2,w3,w0],[w448,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w51,w0,w7],[w12,w1,w4,w2,w3,w51,w0],[w1,w4,w2,w3,w449,w0],[w450,w1,w4,w2,w3,w0],[w1,w4,w2,w168,w3,w0],[w1,w4,w451,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelN true s15_T 7 s15_d_7_6 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 993 [2766911521070932070,17302831968076638131,4123390045694629917,4123392362822664671,3709694579445536224,10624519065281698707,8609536380812070523,8897877570407529337,3999723665528947167,4015295938715417491,9358261752077826508,1574041041181053850,14260681160239840204,4013687809503238557,13347437300793578425,14524593781304180371,11065821137107099132,16813038413532135903,6129937544814107841,17673256112410926673,14130910588649604893,16087161450598263548,289427024938747265,3172223153524965580,4916023509112454341,12613250225497117716,9796811348572184057,2159601224423556420,4918128997718246647,306257315757154120,7088668682705830068,10634570919272859147,2179902608679443955,5013033161644356619,795772768740303028,13236022177936006491,821919076043567280,12613281518731243702,16496979107994385146,7088888954397379595,5309536786963023371,2531323022787943855,1950641044991377705,7140760208729564694,12690687456959501102,13323484011400923904,13003083221294605921,13365303908832790339,12980522133366406039,1461493166147322945,1973053489393046756,1835137071203456534,12691162557967645499,3343941533431699473,1808117715890200161,11534001290977196411,10016207958169227440,10511155998708916400,2025630806050219548,10636818284395147445,4662382422898843123,12808712333034523402,2274844581156323777,1297043338635075766,486863788299150854,12686928653557433371,1004303475771387392,487462642062748899,9273113943081878532,7522730334096855782,13365443141696677403,8663667307982821655,5190994472696943080,9333754326327342312,12950494471269901960,1229677592002919287,287774839590165268,13365303908838905785,3620350807207148439,1946032227640943154,144680345743241824,3563256632298188848,2459927704160267165,1947250493300448512,1860408859007250560,7213401291768345245,12970932084431528994,2181786985851995971,12979975916822580273,16088056011403191361,1577610363128791713,836044]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_7 : List (List Nat) := [[w452,w1,w4,w2,w3,w0],[w17,w1,w4,w2,w3,w0,w79],[w1,w4,w2,w3,w0,w79],[w167,w1,w4,w2,w3,w0],[w17,w1,w4,w2,w3,w122,w0],[w1,w4,w2,w3,w122,w0],[w17,w4,w2,w3,w0,w26],[w45,w17,w4,w2,w3,w0],[w17,w1,w4,w2,w5,w0],[w17,w1,w4,w2,w3,w0,w7],[w17,w14,w1,w4,w2,w3,w0],[w45,w37,w4,w2,w3,w0],[w45,w1,w4,w2,w3,w0],[w1,w4,w2,w123,w3,w0],[w124,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelN true s15_T 7 s15_d_7_7 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 918 [153750376630432226,16286954150961496610,2162264594845934211,2386943137791747560,12831355682476395326,7039719321259156012,230690622212454675,3616991253794328926,802215924585333250,16082460585658200498,11182634751434502992,3725499296908643827,17007644010349836727,16929224900382142480,8799457534799747904,2215966646438765023,4273395750195825435,2603678865573442162,3328545219496649234,144733328931427808,135683180215710226,7039719269719544354,13105537832945066162,14925812219526912865,9692223663759884803,9809552619723260338,13273715252099504944,1161086376892663683,2157761095008122952,9829136451251595434,2989026427949058077,15456550508271394848,4124956325127469409,1063148235289519673,6948387779436920651,7040922501938196766,10241662857106302502,2531698510334663456,3328545195525826126,16162293223310366688,7707348225686167617,6919321274843893254,18155383366211248607,13816968872730804155,17294097575590289851,16080979818364996381,12700155692372198321,2159476408374112384,144706854080086698,626809980107141599,2158954990788460363,16109870386432116331,10024436162142009265,12685283420094274563,12693430741660451248,12682286092890349040,12613184024785995022,4116860044713689102,5620968126095035283,12442320807323021323,496024219847536640,2459367968701047266,16725808162872899174,2466608269971579493,1955161616840532482,4120338899969385702,9358630900118796601,2306444593070180352,432950338824314882,6558085517278315010,2013978969135856387,2461317493435785051,9799982322952560384,7501589663134450096,2890943584411059136,13003145821987161666,4922348490177389091,2531909490148926491,2182029341811286594,9599481226706497861,13970034507538095940,2066]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_8 : List (List Nat) := [[w1,w4,w2,w3,w135,w0],[w37,w4,w2,w3,w0,w26],[w37,w1,w2,w3,w6,w0],[w25,w37,w1,w2,w3,w0],[w37,w1,w4,w2,w3,w5,w0],[w37,w1,w4,w2,w3,w0,w7],[w37,w1,w4,w2,w3,w0,w13],[w1,w2,w3,w6,w0,w26],[w25,w1,w2,w3,w0,w26],[w107,w1,w2,w3,w0],[w1,w4,w2,w3,w5,w0,w26],[w22,w1,w4,w2,w3,w0,w26],[w1,w4,w2,w3,w0,w26,w7],[w1,w4,w2,w3,w26,w7],[w12,w1,w4,w2,w3,w0,w26],[w14,w1,w4,w2,w3,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelN true s15_T 7 s15_d_7_8 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 1046 [2492775310916989490,1304656452968911393,1374542575161295327,12936365291880518417,4673361960326140037,1766011938310846481,13269435949757401217,2576586213460969511,4123428217593915016,16581835307419295545,16574969018113449731,3584652230644866689,12912685564104400691,17501967946597479217,1288992794360391709,16094490889435225585,2175767696467933633,6570348557716100025,3536270831031367097,1232637271148191505,2159820252644487443,16256045614110053304,4972730453121426865,12808764281402285824,3292658681411383313,2092979618253238304,13969992742208405760,2157711307243909228,16073364663231385996,13970144182585527745,16106139203468265615,945184848007103681,2747240337276785119,13356440772387299510,13969940446101190069,17432341180858796045,17896041271475584285,1981895187315092253,7100066697093175432,17360283581195817314,4123380940926373149,4141965550977562553,8897872310488014323,4016861138579750593,15873901287025002419,10932924730268176863,1491141837566475131,17040243953546001227,11155943005263213435,13396294879977634711,11041587771175808663,6600481301755403769,2158549897206043881,3356762621995600845,11032576300876222943,17575049507591983545,16275775537638014237,17501514865999486448,12877165582638333469,12676523269234488000,2102063655326983727,11443301208390634540,17492743103179412371,13106001655001779741,3190767210174750196,712095598935335391,17496134627419406768,14691269242078670365,3217367588137737714,663034537475695071,9227561037023734784,16122049269334279179,851709108767416289,15183089392180587709,2158543704185249275,17428856907891998735,10444041113298715057,12864704412114766603,6582961615773048313,13886017789015837515,13343635665624019123,577785353397834649,4662335979527387147,11212568377339801786,5411551363128331019,171337794498638304,52951422369555554,11244093040569879342,13885161382583672988,17925646465553431561,14538953106642464029,8006828158579945657,16275736313759308699,4632813262942903797,5408272969782791068,11190208790417574667,162164821976682396,9841272897580172902,7350477794440185008,3097032986920548,5815637280840779784,338862745065425675,17428661194822287368,9273615340341867705,9275335016705996832,50224594609627147,9803168836018178862,2160108631448239880,4470847365638478717,4614853646742330864,11787]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_9 : List (List Nat) := [[w1,w4,w125,w2,w3,w0],[w80,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w26,w13],[w81,w1,w4,w2,w3,w0],[w37,w1,w4,w2,w3,w0],[w1,w4,w2,w204,w3,w0],[w1,w4,w272,w2,w3,w0],[w1,w4,w2,w3,w453,w0],[w45,w9,w4,w2,w3,w0],[w45,w1,w2,w3,w6,w0],[w45,w25,w1,w2,w3,w0],[w45,w1,w4,w2,w3,w5,w0],[w45,w1,w4,w2,w3,w0,w7],[w45,w1,w4,w2,w3,w0,w13],[w1,w4,w2,w82,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_9 : LevelN true s15_T 7 s15_d_7_9 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 993 [2188861569623261670,8904149126150046644,7474140948115018207,1964777740133577830,4937143994545140196,2180852585702416863,10801333130027458315,13431532586907695931,10078525979155626161,147545411454241563,17850434489633799780,10932905828758953245,11669353343030894715,12734475361529749408,13271838771103342064,17428819681331385520,15039125218914951790,4129270827972604085,17343568812507372345,1738373921430888221,17344683437364130232,820131979614849191,12891021089801904422,8896777173243977617,4828667197531488991,16275815736637841355,2219344088919329981,10932905429090835218,1709533425234996347,5407675394585386988,6971222200325049163,153750376630432354,16580883978789208610,10608573315937855013,2531909094378432561,2316541420596371970,8303233649407557664,16099067043434148784,4468171372862584578,121597237212078091,12907511193249646084,2603753633445195808,793196621843857986,17515031613682434996,2459822125269483565,4907591299321774516,12773405584506774628,2387472960915114768,1302133006952112658,12768005321552617264,1166629165248223027,12685233960841723920,1590247723549925920,2532643530610187030,16578333016792641321,4117106585010366002,2198701764413176121,16086354189843705328,1376755696077583874,8871589026188079923,16073822256624767971,14174162498958204162,3104028107525402941,8083381970395183379,16797038137656430867,4562040111643620594,3572361190540949811,5429966854253253521,4634251295595780939,144707829595439105,13838400767932768442,443076798014562814,2090478487264747264,1320517760160657,291327359100500408,12685233531522121904,820220696530790848,2747239755309318326,5736342054249717942,9836002343858682175,797332331723168177,1950352281724194993,1324258517982425371,2887230746321951586,12698243371147601441,6996491658300940041,11087422062907596590,4251730048026646907,10885532315278874491,9778179967389196155,17312168994461354363,11653266898544120109,9347908418821034719,10052366387118095528,8]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_10 : List (List Nat) := [[w126,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w40,w0],[w9,w1,w2,w3,w6,w0],[w25,w9,w1,w2,w3,w0],[w9,w1,w4,w2,w3,w5,w0],[w22,w9,w1,w4,w2,w3,w0],[w9,w1,w4,w2,w3,w0,w7],[w9,w1,w4,w2,w3,w7],[w12,w9,w1,w4,w2,w3,w0],[w14,w9,w1,w4,w2,w3],[w9,w1,w4,w2,w3,w0,w13],[w89,w1,w4,w2,w3,w0],[w1,w4,w2,w41,w3,w5,w0],[w1,w4,w2,w41,w3,w0,w7],[w14,w1,w4,w2,w41,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_10 : LevelN true s15_T 7 s15_d_7_10 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 959 [7377939026822252006,2601748290376516020,71605761362639940,13085792418338738660,9100388222169086855,16081905977767681928,4495074452757703953,8906285629682877151,4294108658471377181,15098735047554602875,16090431080395517425,14645744331012308754,3615812307440968415,1953751353243756136,17849939588111565233,13376022910229618989,4015270759945590705,10634352348819339159,3709720997831873403,3310657755709388729,17705817511818239298,6589379739966722605,8888717881468527327,13396304097384675251,1987663667509821079,1953188523370552729,15118966298088804761,1217582833700920081,4984125098610241883,1359879048933538348,2098080588871418299,7002528064173644571,802449571273950886,16077853699492663056,13862860473037093922,4768733459533455106,16073646206927576349,1382027566888386082,3311046086554170079,311643358775101507,14988141433555412484,9225398296714801281,16072173146852363224,122109363518178578,2097833813173849886,662837849681301504,16106150198584544128,832303950597947938,16114774411224842424,3311752894480542514,10634610079035841362,3314406194017414643,9429749129191393411,795135120690589169,620450406592978076,49551819542142084,2308939992489003471,801652846251422431,10113683666237763740,6596808280284472031,2607013287409304287,15650816857968094704,3310940960236341378,496224998594150468,379110546407133798,5189369820659435521,612498915441389048,1382030827585493768,9404785429854453888,3350875934398775854,17296919550272745092,6557434618754105516,1034563673319125083,9275380096223620592,1359955227130050603,13614690121373831612,4132929391439218699,17308228304099270457,4259966673375224877,2748236164738822887,2860386213266174491,2860597731817060386,16239420497872780126,10633843489471352833,6031820471174186309,3117974557717411643,13066397289308070581,4274961868557235121,11940241857949315511,13884609745907040991,4991531728749869256,8823597560384293700,11915211472136461141,8337635728999941541,12878653880756681594,13076049457766282312,9760905351868560307,4806951254946461047,4997768465638686724,11913247267654157381,9162603398565]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_11 : List (List Nat) := [[w143,w1,w4,w2,w3,w0],[w1,w4,w2,w454,w3,w0],[w455,w1,w4,w2,w3,w0],[w1,w4,w2,w41,w3,w0,w13],[w48,w1,w4,w2,w41,w3,w0],[w212,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w456,w0],[w1,w4,w2,w3,w0,w457],[w1,w4,w458,w2,w3,w0],[w71,w1,w4,w2,w3,w5,w0],[w71,w1,w4,w2,w3,w0,w7],[w14,w71,w1,w4,w2,w3,w0],[w71,w1,w4,w2,w3,w0,w13],[w48,w71,w1,w4,w2,w3,w0],[w62,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_11 : LevelN true s15_T 7 s15_d_7_11 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 903 [4268100881439161123,13059123581803541479,8464609313363949425,12932991998930432798,9102873636575345463,8878762133705661995,16752044482620844072,4500142175395149169,16517941759578754677,9818655885749672065,13149142151067016072,13061911364953908071,6431948759865047891,8878762532134132565,5653563959810930611,1348218627063724005,16336194916326617355,13423614987561825203,16093783879570338481,8266174276910406210,10604617418143370795,9620915464900655929,16336162603111315243,13092721341160928688,9345728653024408546,2194012461940103979,2748923870959691579,2459442732685439547,6783615266950619771,2196718091086791143,18171586757735482372,12841929914281375668,2195420685142795111,12819280248545011708,12988917871835067059,12949004701088789570,3326884101460017586,2195520399212409528,8897766732806240180,8537456446889506739,8341709840065182846,12989142648050105207,12949041466009039945,11176574570823625605,14136234844547138271,4862557749092975847,4285325109595158451,4270792726803625847,4818712754578293704,4806584656996305037,4919408812716737668,6875661498604788507,4120793934034398016,13203240518199563337,3117690189144996722,4818688166041399988,7729782544975021502,2163334982944900788,6648795721758905091,8554371385361390677,3128642037150245995,4148725951813862111,12996046533529154485,289431229059902962,596080898537178196,5022739909002478622,12805335603177261844,13198775261627265714,16081073027783981490,10633945585040617810,4263603912228802091,13000563001285622621,9417789549942203062,13270845118932015991,3131043758936242034,1021010095505685367,3106176484412272817,3124138606906055467,6569392152016280334,8192530904697482027,2603687180605531931,8872691265253388827,13106173441158382114,2814177407658892919,8078098919]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_12 : List (List Nat) := [[w1,w4,w2,w6,w5,w0],[w1,w4,w24,w2,w3,w0],[w27,w1,w4,w2,w3,w0],[w1,w4,w30,w2,w3,w6,w0],[w1,w4,w2,w3,w6,w0,w7],[w12,w1,w4,w2,w3,w6,w0],[w14,w1,w4,w2,w3,w6,w0],[w1,w4,w2,w3,w39,w0],[w137,w1,w4,w2,w3,w0],[w62,w1,w2,w3,w6,w0],[w83,w1,w2,w3,w6,w0],[w1,w2,w6,w5,w0],[w1,w24,w2,w3,w6,w0],[w27,w1,w2,w3,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_12 : LevelN true s15_T 7 s15_d_7_12 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 1058 [13113449410229092293,194411575933056699,13478353446829275980,1967052438248604940,18175213916601431310,18182371724506180411,5506571021656083499,3311629164715773467,13054593899387710293,7290750229957362771,4773866692429406059,12932991997371105862,4283406049139456823,8464326277391129460,4916597857307440206,4937146430297228315,12989671249841231348,3312311976074089970,16081038013101729445,8194047851802360914,4299560142756884575,3313896020862784437,17834363238417824485,12932991998930052869,6881060836001151799,5958613400180567664,17490334081673997818,4122460429840493331,13211093262547290889,6824619669494119251,7124689463876629851,8594967354175239507,4991489999064922805,14107626281317522261,4091732123797669317,8891845062719529695,6646340375386274907,5421224042621065397,4285376510484503627,5971522878779636619,11865105812563603908,5829264696513060700,13302396905971630517,12356320893695569402,4148753646092627450,4268101233888441269,1969645536202267477,16117071849205290011,49631765181782626,4493325057816220939,16099334943499662667,3311224644539077970,4079024884485018918,8482377837850243993,13457234823264581047,6590885519353938357,13744622903308246955,16959249581469600517,6623488124816583515,13088767198311111659,8122107468514155349,2916986427658449694,16746853115116415080,1978126377536674673,8611699542653104567,3312476876054871851,9347286454879406294,12841864290654718011,1953285960598190951,16954279868372054455,13036783124166370015,8192808265126162866,12932991998930432846,16102452302344321847,3109157608330524272,12853162472061508443,3709615031384929714,8192957240351340467,12962339612410458995,16073764052150989623,15782633940425187170,1663841665819964127,3709722438853850910,12915078753886091193,10606957419612959601,3688012109254988691,5129028714307762489,8277467066304852191,8587791037707853429,16707255590695966684,17631578376316636401,5498039922499641178,17974674834473644767,16108282932998678317,3311309970689881553,16085719620181483463,9430265138144984946,5201080888098041329,18179971114421551839,9812768300841520187,9430441060150206284,8877575059557330427,16679986888902685563,6302641682690551282,4274958097830619931,9116094275156795179,1814370738513653237,5273138550855511541,8277358814133425653,3311244232499486557,16093211806426592744,1581528005751994258,3683515216956579627,8915207479366967163,8635984285535171451,12338643737018364599,9430381157070123103,16138981311067958142,17483782006939234466,8878762532181064237,13237059184031641079,10085580404690778290,16710656956573069631,3311732181999169010,3130106713104113514,2091983745343]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_13 : List (List Nat) := [[w1,w30,w2,w3,w6,w0],[w1,w2,w3,w6,w0,w7],[w12,w1,w2,w3,w6,w0],[w14,w1,w2,w3,w6,w0],[w1,w2,w3,w39,w6,w0],[w137,w1,w2,w3,w6,w0],[w25,w1,w30,w2,w3,w0],[w25,w1,w2,w3,w0,w7],[w12,w25,w1,w2,w3,w0],[w25,w14,w1,w2,w3,w0],[w459,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w5,w0,w113],[w22,w1,w4,w2,w3,w0,w113],[w1,w4,w2,w3,w0,w113,w7],[w12,w1,w4,w2,w3,w0,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_13 : LevelN true s15_T 7 s15_d_7_13 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 1001 [13669967844047838005,6619424950553869149,13072975748344306652,6531028681357131697,17003390923882303227,11736200009144514391,18157194845708049100,16130255544108670645,6596135138725068450,6628167646298546911,13310707416873823067,16107999401152617976,13969998016221135218,17663926203546727609,17416228109247537709,4264332202588449581,10055230845971783547,2056781832619393759,10045610976580934795,16130255548403649372,17921159150254816930,16413284040717335341,14461542964795848880,5443495091084834993,16117026241946541131,3312599336968125362,17781539380762467354,17671482502966621515,16946470016964594221,1976037265342914412,3312211971149788443,13050389334539296524,4457239185258667453,3311470352943734589,9430375133282223474,4429622240602713172,11736195510995398133,4336388935011529912,14041975472067494623,6592104602795291829,6565257794175622267,6564994454211300123,3314287979387589343,10023605106317941612,8277488213875743883,9015641054800428722,3312600626929556444,13742895752291257176,12889174359028381886,5489311539127922167,16999781667183533659,3709619962075657051,3714394334823414651,17832983128939545311,17489645019616196397,12844032095760342819,14712692372089089525,10583278719285969631,12889120845004463998,4299560142285581816,4551861278223309611,14042067779602555890,16695749265462353535,15195122229868933937,12813550090672011952,8192808286600999346,12932991997374874335,17489645019616213815,8241353285194407717,7425863950556457758,8241564413664211639,6148454613688238815,5861805649615512891,12818685291090615897,4491695565911227217,6036297198003676507,6580255776162141531,13054645847021278645,6040135435394660019,13094411362433854315,17952156647858970100,13173837451307863341,10173061449336843158,6246990883990393567,13094414601325729205,5893155510639047096,6438266562228337438,6132589148757499473,7812702322136048956,16531682182763862859,6573942315691652534,6175942874802402603,6582949519101221662,4349170014018573745,16508804645953149787,6596555936286291633,13072631291035377499,2194068535472665942,4765506742269437755,4262131146319143346,3325823534616683442,13218450225606894203,3151318102166216304,3110628357693477819,6901049234824047436,5425445755331874347,9417504772129964724,3124138789312175003,11039824287689550711,6464964910567093171,6175197562982974792,5958795758005301373,1969291659819963691,49640318608022315,13094138646783177483,13093011437433238709,9621178966483614579,13094357640646342068,2185568229818481081,5132788248568617787,4268101241880680759,4268081716282045832,12685236845797656437,9604920737346663760,13380447059631753301,349625]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_14 : List (List Nat) := [[w1,w4,w460,w2,w3,w0],[w461,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w113,w13],[w462,w1,w4,w2,w3,w0],[w463,w1,w4,w2,w3,w0],[w1,w4,w2,w50,w3,w0],[w1,w4,w50,w3,w0],[w1,w69,w4,w2,w3,w0],[w1,w69,w4,w3,w0],[w1,w4,w2,w3,w139,w0],[w59,w1,w4,w2,w3,w5,w0],[w22,w59,w1,w4,w2,w3,w0],[w59,w1,w4,w2,w3,w0,w7],[w12,w59,w1,w4,w2,w3,w0],[w59,w1,w4,w2,w3,w0,w13],[w42,w1,w4,w2,w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_14 : LevelN true s15_T 7 s15_d_7_14 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 996 [12906830832550953447,8607425052678519607,4734495374693754683,4878599180249715423,6569419547611530299,13196505366573308715,17704128111219256947,13284241398889696557,12932985624293233589,9112949712804346679,6176041661812107099,1202842817255922523,9836626907130729227,13093982217598360379,3160733046380278450,3106123763689423544,1962177642032028459,12805769328476731195,4263627050560500273,6561229272608139067,3115130962950190123,4013687147178175291,3134074003446543227,2187375214561965943,8336698433282452267,1955725692073294638,2748923870422640562,16682989413615265595,9302325802685359893,8877575059546207175,8934347808255714171,4013658220444234294,6805998723369777275,16662296572456287291,3327585209665858389,9503403714678369067,3312596412438524600,13278085750237899614,2194316807687561091,10245117077580819955,16662324902077609907,3312928449037759429,16107192434375011246,16673491732960295906,8878762295903863873,8607420019040073656,12978041848212701620,3347756117802630211,4918691950920332356,13826859582335410911,8878762133764420738,12974639577984153528,8898864890775789378,16671613522197477422,4013612935790426929,15529391757625354162,4259969529354616437,12983362560822033195,16105631704320716274,3136888498803307250,9345727557824710699,11724043193681100859,13682744095463826143,16114643813904069297,16091130514096485602,12879093935792018930,12877129314671868219,13074714134182871986,17500722256219077714,16109144936737091062,5400624280414489074,6285682935164532037,6625603754296425335,16092122685784177928,5886964139230057186,5959760620710865749,9259603543224953646,10296037200664101979,16191945378759897823,8866342554722759552,4288984146113207899,8011331288612420443,3310911571811431135,3731326363724884879,9816571029323731865,579706865869336053,17889573420462867544,13065136825548947245,6337373390274549077,16107171902500931672,18438545602807461602,4578051649219272493,3124253026266326002,12949867029538244622,17439968879539125,5776710958607510408,1953159377858965824,1170355828056343553,85020358836502000,17294387925277613569,16073777176460902957,1157425332955854144,4464478861920568287,141003625586528]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_15 : List (List Nat) := [[w42,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w5,w96,w0],[w100,w1,w4,w2,w3,w5,w0],[w52,w1,w4,w2,w3,w5,w0],[w1,w4,w2,w3,w5,w205,w0],[w206,w1,w4,w2,w3,w5,w0],[w22,w1,w4,w2,w5,w0],[w1,w4,w30,w2,w3,w5,w0],[w1,w4,w2,w3,w5,w0,w7],[w1,w4,w3,w5,w0,w7],[w12,w1,w4,w2,w3,w5,w0],[w12,w1,w4,w3,w5,w0],[w14,w1,w4,w2,w3,w5,w0],[w1,w4,w2,w3,w28,w5,w0],[w1,w4,w2,w3,w28,w0],[w1,w4,w2,w3,w5,w0,w21],[w1,w4,w2,w3,w0,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_15 : LevelN true s15_T 7 s15_d_7_15 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 1049 [12853901325815230946,1955161616842627873,2531729025496117794,4405328980898357294,2160089642767888734,11962409294223155698,13166681290036718790,72819741751344022,11579403396844594145,4466093352755594207,5768552429744163536,7638757936472064252,72058959584837104,1635109990895321630,1152985511180792543,1432041412756507152,3116840529707772579,12772505530754123052,7629530159956673,14272997025501803202,676067304382664178,11559157952241516748,14703176138645115871,556611942337966815,582054454324433153,12734512747278889136,8878762806857151158,12877129314577679024,13054575716566288978,4465903913715772242,12399500140513387953,12694487630855607263,3116967804493562550,12949346138270145307,13167318814233376434,3110758877503372210,13819954250700761932,4464950568333038262,5093610621051295217,4878490985729114158,2181396160521035806,4905051063429740005,20884390047530484,9430532484363509828,4734685203472334416,17652790800073124972,4464514048471614013,160389821626466,1018622061061386251,9384932265570745850,12791031681581296235,13054805732264400566,4465517540858388386,16090029014571985426,1991077136553388579,12404003585497365131,12257568625992268218,13793193637371845404,11664057075673810677,17803819674240940223,3311472707254344733,17455373684762132466,4463405739018302431,3310643061303569187,12275522979665570600,13182844711186688859,12984967804149251574,5443527635285963208,3737859166675147659,17634555947783503349,13448225407921455933,289534663075346593,18104950353413035092,6076837902632133883,4950269896773787500,3737787733671363659,4684870923732091977,4463547392148063557,11690769312040345507,5404438301445255196,337912075082808816,17781709823290716895,4464570008487675949,3311635972728247729,13313553032570750079,13045287687047476404,4465523656145654450,14601146871198755555,787272597874838145,3665787288760093440,11919738865238718130,4464374183442990773,16137310036577371283,18133213867119968323,5782044403799470559,18114935587970735883,12877246399774294751,2467409369872318133,14714349881031505147,4464813116403724726,12978242847469985651,13926220746102816255,3764431236880836294,7505422551387030495,16555148554350913576,18095049352626584448,1983914918834358302,10356057298591539080,1377525243023214619,18061127612383492282,11727554041094377789,7757500904386151391,11724325569036003854,14601992612277011423,4466077959757473978,12052722887325638436,7751529622980184234,10023918256546030255,16083249244856566239,7684335004995758147,7740636486399418154,10024004639099939754,17561427150250941291,16102255131205817405,11899600556220186179,13382656590967777947,7825854541093975225,476127]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_16 : List (List Nat) := [[w15,w1,w4,w2,w3,w5,w0],[w15,w1,w4,w2,w3,w0],[w47,w1,w4,w2,w3,w5,w0],[w47,w1,w4,w2,w3,w0],[w464,w1,w4,w2,w3,w0],[w465,w1,w4,w2,w3,w0],[w22,w1,w4,w2,w3,w0,w64],[w1,w4,w2,w3,w0,w64],[w127,w1,w4,w2,w3,w0],[w22,w1,w4,w2,w3,w278,w0],[w1,w4,w2,w3,w278,w0],[w22,w1,w4,w2,w3,w0,w7],[w22,w1,w4,w3,w0,w7],[w12,w22,w1,w4,w3,w0],[w22,w14,w1,w4,w2,w3,w0],[w466,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_16 : LevelN true s15_T 7 s15_d_7_16 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 932 [14144489982181688000,13000796193280012726,2530454169325944305,278989109614830047,11618709880368545271,7812821961134265055,161549112112443407,5449607007170415468,14061328119293817823,8376125459577829062,16080580017797807610,13380833575303865171,12947865944131452403,5054128516499205193,12805058220150954907,10334617717624290809,16083513146574045434,5434837920397523041,1099773284594991583,5468546356609297904,3312883166729674348,13124579254122335135,4467346390859791865,13865540483681045252,10061545853265072290,3593867699973665759,828730448306736035,7740500484338135226,4463888066195864155,17389488509737929683,9491380643572491581,9848396141278496647,6605723314520973496,16320634432072574990,2572595693393945521,2455054578411004443,2891916052392976818,2176420890870424686,16214088957561155121,8391397161530966593,16437584782313800628,6195639300821360129,296820055258439301,10033536958905734148,17921201203686181044,12989660369621644605,10055202834839538497,5797804272491662107,2159951607377182724,12828277998611198190,14214860605925302377,17500805313242878401,13076680601604406107,10036189572370873843,11176606839417882804,11176979398822835260,1989215112921816139,12980610407216716939,14143205965306480451,14218396590995152385,4952193451067461206,14462337428729708608,16540399826484544577,4733785359224882242,12806180928230212635,288301500994961640,13296458464084668427,6582791187698321536,4749178004134148187,9346240022175069323,9347370854532810779,2182144292288575660,9555312691477037120,16108071863498492084,16108054635110288467,5238832323913600339,5238170915056159534,17921429601679065156,10054484679414518333,2019029212300828588,3665649660536228016,4467381572627279352,2755623958266022662,16092686977581826501,7196568257059314930,10037269351101775348,12804829451658169115,3333141891635223361,16459605878117254171,2182924578976292996,4919414310230411444,14162446790204623690,12682211599737991601,12817882854460769368,4783493653381719843,7089266263366640050,9647293299188507266,4632008854784394036,34653880384]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_17 : List (List Nat) := [[w12,w1,w4,w30,w3,w0],[w12,w1,w4,w2,w3,w0],[w1,w4,w30,w2,w3,w53,w0],[w1,w4,w2,w3,w53,w0],[w14,w1,w4,w30,w2,w3],[w14,w1,w4,w2,w3,w0],[w1,w4,w30,w2,w3,w0,w7],[w1,w4,w30,w2,w3,w7],[w1,w4,w30,w3,w0,w7],[w1,w4,w30,w2,w3,w0,w13],[w10,w1,w4,w2,w3,w0,w7],[w10,w1,w4,w2,w3,w0],[w10,w4,w2,w3,w0,w7],[w10,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w7,w276],[w165,w1,w4,w2,w3,w0,w7],[w16,w1,w4,w2,w3,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_17 : LevelN true s15_T 7 s15_d_7_17 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 968 [136266909481154788,11736192909299542046,16457910007559116120,4878564309944512130,4930387924357957447,2162260113677894068,6149319307162845192,13382594608358524248,18110193751577068681,5072143089546142431,5210181266140625726,288301500994938910,801747051303927984,3314567160143022982,13046641537237121846,8675022753209138675,12992801704407225784,17970452411620540863,9819052691537831485,9349386788326145019,2162264693185741950,16092872480507445316,9693578772419533986,9495984642629057410,793834319369652251,13294819661355958448,6582791187698321536,9532014065937934427,16176938932557055022,3311365378000597171,18114567585077233114,5238977459374048829,4464446284549578568,4465464750696084546,16139584115849071606,16162926773984837747,16874413128074870262,3980609105436734949,629000607243727839,9272923746849566731,4661419177083269150,13112843798374103176,16094551932254717365,16090944368180479603,13381516005084100467,12685241643323114681,13068133025665723264,12432329402843110277,5926161552047857580,1130941148472753652,12051052370014002176,704818568552810672,2158033921818691083,26773081024934089,8349569200477057759,969364391645421611,16121845625786654652,9502379451627732595,1202473324222078768,2170737785799017439,2459007331303846459,17448670855253072678,2459847368584859600,2459284392927830563,3665681757138525729,1153734137702788603,481946998801306848,4465794616637251374,4467345291471614040,13548631144445239239,12889115413969943722,11212673943576901297,16102688619243631327,10970191911396288643,4463333578726081503,4465882355192564469,13311378120784083640,1934364184321243577,158243912736300939,16080189979251315202,17515550290188565298,14104208412342233901,16068900505245315131,14428953730146635875,795757512988638705,795836094153482144,13378342415622374367,795795778575170455,49693126282906475,12307017396731383307,10379986951965579,16112203397563359,11171372986750993349,18014433831394411439,4466000090139478333,792829112793408345,5815766565077430689,13308337645098322084,13164585228767566976,10019278541688660976,16193187106069274379,13175067389380725184,3312335698062712928,8905749376682614587,17380481108629387193,16125998331149162045,726889445779]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_18 : List (List Nat) := [[w16,w4,w2,w3,w0,w7],[w16,w4,w2,w3,w0],[w1,w36,w2,w3,w0,w7],[w1,w4,w2,w3,w0,w7,w467],[w20,w1,w4,w2,w3,w0,w7],[w20,w1,w2,w3,w0,w7],[w20,w1,w2,w3,w0],[w12,w1,w4,w2,w3,w0,w7],[w12,w1,w4,w2,w3,w7],[w14,w1,w4,w2,w3,w0,w7],[w14,w1,w4,w3,w0,w7],[w1,w4,w2,w3,w0,w7,w13],[w48,w1,w4,w2,w3,w0,w7],[w1,w4,w2,w3,w0,w7,w21],[w18,w1,w4,w2,w3,w0,w7],[w18,w1,w4,w2,w3,w0],[w271,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_18 : LevelN true s15_T 7 s15_d_7_18 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 997 [837870400868441867,831771515135508431,18191128560835169180,11487452293828171581,17753998333499275937,12734131162221071149,4466888993936554425,17959783253194291945,17920442902961497055,11172048855421822525,12734413603586810847,1007163912358333944,5349706482329815990,13365443143707763679,13365449139934670327,16105503367301659543,17763286596671372371,1005890270145497661,10041520098361281462,11194694659659895263,16074523503398154719,4465182553510116979,10922319095688501896,13066549907257398239,6391669356265456981,6303418745678574939,13067816908503596538,15615591490215327061,11808310188524691368,8878762705404253529,11578767467781687226,14580043934236124127,10063192073352750931,13308904543725770165,49733364665072296,10041696451746509994,12949353377223629931,12928489590275556806,13419719030314072887,7749405628504423589,11923970260700273563,16552236423481092924,6653446391923651248,13464142181730835563,16094996720168514502,14318836272540859826,10511307329267545027,17922270292367767732,3312881250374200605,4463920717804789699,10655299546198040472,12155395576627591096,4465976804656821215,16112585607606427574,17416510065277382563,3137684697095277373,4268841468328361466,18007636779069595547,8878762532134148925,10537845573920962483,11808374717356528607,4463825566781095415,4990059063831112555,17994097724939863109,4465803800465394237,9820296760036445003,5448118921928088459,2180270239652921412,17677844477470701280,2584860552705992011,9852372646071578186,5240091572035913739,848996673847692100,6581369504674144432,10063488753468814606,13450203369830647882,11186370302641194056,9275310632703608296,13092492687718681480,16551265253925268981,9852372616882109938,11177145786172128760,11808327219815683039,13021232214592981765,4465796998971644341,7196553516605355371,12300420865308793743,13302376264126929828,4465799180932200881,14535960550851709131,9259603260441140033,9923761530686953563,10655317810024827784,6578452127340499121,13237169243714956062,12806138572339446964,17528818557759304116,10655423089111341117,854344698312253353,7749470921812844720,4466000360699198059,18103901416081630507,10068709509739292858,13441843276571976138,12689924195006192553,17710608616887353520,5226631998205188909,17632077119637534890,16734805235978945581,4196783908007676811,13376781110291106797,11796017640499968184,10037269751236124555,377733421018618654,12829697576864434827,4467239376480624488,16085800102462700332,14461542960501060803,13858666266904725681,1984755591153824945,13128520601133735917,10023918255441049784,17141595135729193439,12817746738259397515,10055393573692817112,521838976239870943,13597457215518362507,12858465484330545608,2455054588943147555,7937068966452011442,4842533058582101540,4629704884825035235,7696]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_19 : List (List Nat) := [[w1,w4,w30,w2,w3,w0],[w12,w1,w4,w2,w3,w35,w0],[w1,w4,w2,w3,w35,w0],[w1,w4,w2,w3,w0,w7],[w12,w14,w1,w4,w2,w3,w0],[w12,w14,w1,w4,w2,w3],[w12,w14,w1,w4,w3,w0],[w12,w1,w4,w2,w3,w0,w13],[w12,w48,w1,w4,w2,w3,w0],[w468,w1,w4,w2,w3,w0],[w14,w1,w4,w2,w3,w57,w0],[w1,w4,w2,w3,w57,w0],[w14,w1,w4,w2,w3,w0,w13],[w88,w1,w4,w2,w3,w0,w13],[w88,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w13,w166],[w167,w1,w4,w2,w3,w0,w13],[w99,w1,w4,w2,w3,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_19 : LevelN true s15_T 7 s15_d_7_19 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 1012 [16149422564257710560,16461847715210600065,1954071754445927761,5205677676639309748,6792911755216545822,6144000930493019211,3333987804130762571,9924161461073243211,288306266328570779,458309371754972864,6144390792240719026,18099393822279560276,8557929162885871301,5760912428274856885,12988863754395731652,12989643830776775092,5425549247829111988,12689819303535201051,13261694284710808320,1150737814548646336,5073373107190784186,12953790948639987035,6315088755648977800,4740680148112075579,9924161064050903580,16437165690790222731,4991466406947315585,578858285856448324,4951879580266289240,3311365393758814276,5424924260228760876,13457845889739489764,4919969269457831048,4464290265746161216,136266911532680331,4995965529724412958,326297636795447326,4465401788993131524,9839736125706987659,9272923730337268804,9634806316622263582,6569392151572033886,13382661656545008520,11176556903712010681,12689766728816925851,6464155627187538688,5236628609473137469,4465810253988607131,5448119184963161084,12876554056604783048,13295947389588322437,9837185708897042560,5430016631475051396,2172644095212959819,2459007331303846459,2746669871702088486,16285827907523150374,590960106150552082,828865196037507102,16761058576643622328,792827633041377459,5378904733848745995,17344967858001054282,13308339967890492376,954189223860157120,6596466687493038258,13458368441529422559,12949457639795045816,3737859647100795000,12810684547021191358,17992970726697120184,10064488045863738429,829930861598786024,9998476849199626264,49681156944726043,16107224490963610635,12819649758304176835,1356673197028348184,1953297490966205407,12762267953875258136,1230065771187122457,17320067843847304751,16289813493493886269,2450558784698262449,12853866119867511362,2450769855417293601,1577141879531580961,5565879261180330723,8904941034190277473,12875985629589387193,17994617006262664688,4463261547189214525,9154493191247933885,16074949243496975898,11173625417172982995,4465795196690412012,11169942171818070509,1228093676085657072,16419855252073418251,9347253028916162736,17346301018406132507,6992695065790100253,10507424407203026443,17574135560630942075,16190734324018925117,272]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_20 : List (List Nat) := [[w1,w4,w2,w3,w0,w13,w207],[w142,w1,w4,w2,w3,w0,w13],[w1,w4,w54,w2,w3,w0,w13],[w1,w4,w54,w2,w3,w0],[w1,w4,w2,w3,w0,w13,w21],[w127,w1,w4,w2,w3,w0,w13],[w23,w1,w4,w2,w3,w0,w13],[w23,w1,w4,w2,w3,w0],[w48,w1,w4,w2,w0,w13],[w469,w1,w4,w2,w3,w0],[w48,w1,w4,w2,w63,w3,w0],[w1,w4,w2,w63,w3,w0],[w48,w1,w4,w279,w2,w3,w0],[w1,w4,w279,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_20 : LevelN true s15_T 7 s15_d_7_20 := levelStep_fast (nl := 907) (nx := s15_x_6) (decHints s15_P 766 [823663894424401843,11181078321082577073,3130766087857842987,11402544407638171435,3152024901795898335,3124138231724727054,1419396610280626987,3156528493637995275,12806015788569715679,4013599372345027457,8266123586287918459,18320079113871530795,6561229120308573151,17296937146966039339,6569444735615798589,4464631002378795819,1982068699659213806,18157296178201229339,5709994453861637019,4463330782598875572,2166160733990026079,12996827655082107940,6896508446032217923,4734484954202891342,3337084071337794372,15266955326340641759,4465795386400422325,5440135017507392367,13096436790944557899,10321680466950927833,13446428240045667295,1052588438659022329,16842534479423314763,6561938932571420353,16090125598656768811,128838237601511619,6464155626967527579,11474601979704046559,13020163485168033691,12876554056604782825,12806015823197616565,17785804886813958017,12420432991315008829,2251226667007568812,11214794163819883692,17572935379265209311,16117467439339063482,12019894042897202163,13233663933931273718,10023783307212202934,13410502024593377964,8068777035630591473,14464910726136723125,18442767471367207626,13167019762307297325,3312037688315136710,10064604741198900189,16121547437591362220,14464093858675162819,16743832813683056266,2187375587271762097,17572935362643096040,12858465484330295739,2455054588875645475,3612364511750332850,3711834584831366882,9275305374796750344,5441672060319676427,859974175010868100,12877395190963298481,5425580101796314612,1983865439897983880,16072195815740312456,16077856025731972657,6967814140212408580,13261724363631297759,13165628897688780976,4277146666018927541,12808736206335375211,12155752348325032389,10054369355348347676,11653094417491937819,13297076602640026428,4936442962610192512,12731969821486475339,9634525294844293813,12806128140668940728,7215925523923240116,13006404648819778596,14219079965159933763,7800711624630228310,1964769846990320708,37353401539128388]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := ((((s15_d_7_0 ++ s15_d_7_1) ++ (s15_d_7_2 ++ (s15_d_7_3 ++ s15_d_7_4))) ++ ((s15_d_7_5 ++ s15_d_7_6) ++ (s15_d_7_7 ++ (s15_d_7_8 ++ s15_d_7_9)))) ++ (((s15_d_7_10 ++ s15_d_7_11) ++ (s15_d_7_12 ++ (s15_d_7_13 ++ s15_d_7_14))) ++ ((s15_d_7_15 ++ (s15_d_7_16 ++ s15_d_7_17)) ++ (s15_d_7_18 ++ (s15_d_7_19 ++ s15_d_7_20)))))
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_0 s15_l_7_1) (LevelN_append s15_l_7_2 (LevelN_append s15_l_7_3 s15_l_7_4))) (LevelN_append (LevelN_append s15_l_7_5 s15_l_7_6) (LevelN_append s15_l_7_7 (LevelN_append s15_l_7_8 s15_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_10 s15_l_7_11) (LevelN_append s15_l_7_12 (LevelN_append s15_l_7_13 s15_l_7_14))) (LevelN_append (LevelN_append s15_l_7_15 (LevelN_append s15_l_7_16 s15_l_7_17)) (LevelN_append s15_l_7_18 (LevelN_append s15_l_7_19 s15_l_7_20)))))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 325 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := [[w1,w4,w31,w2,w3,w0],[w33,w1,w4,w2,w3,w0],[w11,w1,w4,w2,w3,w0],[w1,w4,w2,w55,w3,w0],[w32,w1,w4,w2,w3,w0],[w29,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w51,w0],[w17,w1,w4,w2,w3,w0],[w37,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w26],[w45,w1,w4,w2,w3,w0],[w9,w1,w4,w2,w3,w0],[w1,w4,w2,w41,w3,w0],[w71,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelN true s15_T 8 s15_d_8_0 := levelStep_fast (nl := 325) (nx := s15_x_7) (decHints s15_P 964 [11412701323111833147,4283736567400066847,1109680046146303803,7040868902273508967,2446218071843954975,12733153082493547327,8337884999062337008,17805962438646194039,8610178213587941169,1365169285238076991,2463295695889757734,4283736571695031583,3388218752619186014,9508821907803684628,1956363492653478834,17960110887229646833,10439283523160432392,2951476207212924717,17754899412099147551,2639354995356594795,3797649556119906143,3834027348521333061,11958206615650276852,1004859129680498164,13365448832619636235,13797788337897356135,4568824287468306328,774348450879631464,17733886427502065163,15807365753230222952,6860022890010452153,7184295146742964092,1954385406943408742,3446364809848620786,17430727101444692215,4345745364551361153,4345756073558875953,1805674205533977679,3959089519687418352,2193183609549205990,8027133517435910971,10333053810869965556,5648674048143484522,16629812577431349279,1007074550171138881,14147764091094662013,13605162315976445772,2169361063053569632,10932887420536021430,8519515698546744187,16628123383375828921,1948764446072240370,8027209623492736539,12930524177926043239,16073170245192220451,17388205687072469984,7089274937551286918,13118453430478075378,17511724823849869537,17574749936974816781,1016464353575298573,15128187202303989488,4549677352715234063,17356591966219984649,7039496694109641506,14480804008595448422,463060577500422754,9493858174905693619,9247288685302416819,17790945800323425528,13365440035872466489,8905788340686519191,8519515698546567097,859225423134616054,17777098304878410319,13749048809050269382,1110594025144327008,8247000407370494571,954532288011379635,12813571032243449391,7090107475615180385,15128262190457381474,3400568802992845286,285119906001712383,1725172229018291743,7185042913500225713,17733888489087082342,17502906758441887271,13365443142828680883,15607145872313936375,17875314144690773233,11496302125585129276,12932987616503759327,8878415066195681143,4284018048689190835,5545477309985961787,8582583048156959413,14949549220929432823,8609421423895820152,13195049326500345462,15922325967444168561,16408648894388238199,4013687172078205760,6790147185545460603,17074368793477754695,248618253725483]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := [[w1,w4,w2,w3,w6,w0],[w1,w2,w3,w6,w0],[w25,w1,w2,w3,w0],[w1,w4,w2,w3,w0,w113],[w59,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w5,w0],[w22,w1,w4,w2,w3,w0],[w1,w4,w30,w2,w3,w0],[w1,w4,w2,w3,w0,w7],[w12,w1,w4,w2,w3,w0],[w14,w1,w4,w2,w3,w0],[w1,w4,w2,w3,w0,w13],[w48,w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelN true s15_T 8 s15_d_8_1 := levelStep_fast (nl := 325) (nx := s15_x_7) (decHints s15_P 836 [4013616819447729723,8604111823628540795,16408599415980798823,4259062997657205616,3593620832336983822,16081915778402673072,5989224344853541425,9183369265036014047,17924181344628209526,8616263436801511313,11525550852064031199,16072814576247353790,18316667257326369841,4257060465506513693,4746638159513525006,17550279512099273587,1089338383789596571,16077317462334338300,2158985498815493185,8878762132806441844,2159330025512056755,16408652192207562628,16110534695304510326,4746710573040974401,4746563647782745532,8194118291361231550,8578859233350982519,8338198196982867815,17430959285496569630,2159224737046152477,12915044877703018341,13274281266052823863,4284018046671745763,3135945663601126158,13050860539659755000,10808572237913770027,8048486753386755215,18181558478616781237,18397731617698207005,2271215468366913525,1953154609186610430,1995971983735643931,4322454407539850270,18431335380259332575,17501478873955267869,17825774381854311965,16497162319803942429,16120104877440310811,2161272485182307425,6987322211580370934,6289087437861679204,8205349331719297851,8205353401471933939,4972887719049915126,5693079569615029647,16092454058165718793,16496933616821951041,9172268795747896859,792827177778748921,316614397409661940,4271665037019492416,3593683752909518197,13329322417603157491,13039924224743917653,8205349072140770801,17597848497883824051,9358277844380435997,10014007887298829813,6864598301580729848,14884328576184087493,18036728430085473521,2158296799900630905,9358383397392736136,18248541838334500347,13876118183652812829,17565585818310603715,2041289464096088060,4365428346729914172,12954368061774343995,10511200448356621811,8205412241718833605,2158774392381632970,12671718333246779240,12186162032444710396,14492004921874964252,16129956464311493087,17634688155471511185,6031719707938414616,11664295675750471495,17593907817916341056,16121473446112421661,7999519134557602721,17627403335448423430,16092238832895743415,4746607941780459585,9664152375136595804,18063910746247174132,14893221577442320314,8036851516012371446,4290138099388276912,18280052560594700123,10353681113934215709,729012147383355519,858514006433794907,13261870483508343407,14941730931005437168,2158967906760455605,6583007868740393748,10001494077593221832,16089705594147764399,17715098301682611617,18113471164173467445,18333983598085881730,18348192484783267607,2160935121001576989,16263254020988458523,15803658162040337875,2158268582186578869,10511252125313513275,16089987013553036794,2160991008410432945,12817116025324691323,12807985668512014777,16072054459765588193,9490693581732285361,10210187893699473887,17419837458972801151,17344821265707178779,9358955785361230605,2440770321473080075,9358964203169505726,17357357342210626015,924443]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (s15_d_8_0 ++ s15_d_8_1)
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := (LevelN_append s15_l_8_0 s15_l_8_1)
def s15_x_8 := toC16 s15_d_8
theorem s15_n_8 : 27 = s15_d_8.length := rfl
def s15_d_9 : List (List Nat) := [[w1,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelN true s15_T 9 s15_d_9 := levelStep_fast (nl := 27) (nx := s15_x_8) (decHints s15_P 42 [8138038868981190459,1955107798363796239,6862137784673760063,4312182483703034804,12979157603689018943,17680906675787080433,441101331562184514]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)

def s16_T : Nat := 19239572345412170
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12),(4,0,16),(5,16,48)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (4294967295,10,[1,3,4,0,2],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(4294967295,10,[1,3,4,0,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,6,12,16,17,24,35,50],[0,2,4,5,13,19,26,28,39,48,49,51,56,58])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,64,4096,65536,131072,16777216,34359738368,1125899906842624]
def s16_QM : List Nat := [1,4,16,32,8192,524288,67108864,268435456,549755813888,281474976710656,562949953421312,2251799813685248,72057594037927936,288230376151711744]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 16383 8 14 16384 (ofL [72061992352890881,274894685184]) (ofL [1152921504606846975,4503599627370495]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_10 : List (List Nat) := [[w1,w4,w2,w3,w0,w470]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_10 : LevelN true s16_T 10 s16_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [208864]) s16_cfg (LevelN_nil true s16_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 11 := lowSearch s16_B s16_l_10 (by decide +kernel)

def T_raw : Nat := 18427504501364139445
def wit : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s16_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 20) (p3 := 22) (by decide +kernel) (by decide +kernel) s16_B (by change LowN true s16_R s16_T 11; exact s16_L) h hlt

end PEqualNP.Outside.V_meta_128097__k13

theorem PEqualNP.Outside.V_meta_128097__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427504501364139445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427504501364139445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128097__k13.upper, PEqualNP.Outside.V_meta_128097__k13.lower⟩
