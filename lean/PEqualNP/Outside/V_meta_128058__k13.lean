import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128058__k13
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
def w2 : Nat := 18446462603027742720
def w3 : Nat := 18374966859414961920
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18446744069414584320
def w6 : Nat := 14699973487531969536
def w7 : Nat := 47851476196393130
def w8 : Nat := 4294901760
def w9 : Nat := 13889313184910721216
def w10 : Nat := 225176545447116
def w11 : Nat := 57421771435671756
def w12 : Nat := 4919131752989213764
def w13 : Nat := 18446742978492890880
def w14 : Nat := 11574427654092267680
def w15 : Nat := 17197820544983690922
def w16 : Nat := 18446727516610621680
def w17 : Nat := 18432388630850633676
def w18 : Nat := 6144129543616877892
def w19 : Nat := 18422818335611355050
def w20 : Nat := 17294086455919964160
def w21 : Nat := 18446744073709486080
def w22 : Nat := 17216961135462248174
def w23 : Nat := 2497847057451721386
def w24 : Nat := 9838263505978427528
def w25 : Nat := 3732415143318664140
def w26 : Nat := 18229723555195321596
def w27 : Nat := 9857404096456984780
def w28 : Nat := 876173328588
def w29 : Nat := 3746770585305219072
def w30 : Nat := 54044020174749888
def w31 : Nat := 14757394382794312704
def w32 : Nat := 6148914689804861440
def w33 : Nat := 6124988953138320640
def w34 : Nat := 18446475848706886668
def w35 : Nat := 18429010879589711808
def w36 : Nat := 264913582878960
def w37 : Nat := 723401728380766730
def w38 : Nat := 868082074056920076
def w39 : Nat := 17307597460963651632
def w40 : Nat := 4919131756126601028
def w41 : Nat := 18442521884633399280
def w42 : Nat := 3526372316402430192
def w43 : Nat := 278159262022908
def w44 : Nat := 211930866303168
def w45 : Nat := 13541967763579255790
def w46 : Nat := 4291624908
def w47 : Nat := 3472328296227680304
def w48 : Nat := 14703351238792891404
def w49 : Nat := 17361641477096079360
def w50 : Nat := 67555025218437360
def w51 : Nat := 18446463633819894000
def w52 : Nat := 18446674533894045888
def w53 : Nat := 18374686483949813760
def w54 : Nat := 281406257299440
def w55 : Nat := 4899991162510656512
def w56 : Nat := 3435973836
def w57 : Nat := 2459565876494606882
def w58 : Nat := 14757394434333920268
def w59 : Nat := 18446463479201071308
def w60 : Nat := 922126094231669964
def w61 : Nat := 2516987647930278638
def w62 : Nat := 12297829379609722880
def w63 : Nat := 3746770585886794410
def w64 : Nat := 6148914690950186052
def w65 : Nat := 17361641532678009084
def w66 : Nat := 1080880403494997760
def w67 : Nat := 18446744073692839680
def w68 : Nat := 18446744072277895850
def w69 : Nat := 12297829383618359022
def w70 : Nat := 6872316418017198080
def w71 : Nat := 18446744072837188608
def w72 : Nat := 12316969972951591662
def w73 : Nat := 70932776479359228
def w74 : Nat := 71777149870080240
def w75 : Nat := 1152640029898506240
def w76 : Nat := 14738254668489084040
def w77 : Nat := 12297829383899119530
def w78 : Nat := 71777214277877760
def w79 : Nat := 17940362863843014904
def w80 : Nat := 17361640656504680496
def w81 : Nat := 18446687779573189836
def w82 : Nat := 18446726485818470400
def w83 : Nat := 15944111868638190916
def w84 : Nat := 13474975696904305408
def w85 : Nat := 18216212550151634124
def w86 : Nat := 18446528831423462460
def w87 : Nat := 4340410370284600380
def w88 : Nat := 17365019232399323388
def w89 : Nat := 18446515585744318512
def w90 : Nat := 14757382013288497344
def w91 : Nat := 9946914504871414282
def w92 : Nat := 12297829383903576046
def w93 : Nat := 1244138381106221380
def w94 : Nat := 4004179626
def w95 : Nat := 15948897015967042560
def w96 : Nat := 14699973487545339084
def w97 : Nat := 11596945995831746800
def w98 : Nat := 12297641736783462400
def w99 : Nat := 14757170082422194176
def w100 : Nat := 18394107449893519172
def w101 : Nat := 18384537154654240546
def w102 : Nat := 18446463685359501564
def w103 : Nat := 1082331758844
def w104 : Nat := 13889312360277000192
def w105 : Nat := 14974414888423640832
def w106 : Nat := 71776995251257548
def w107 : Nat := 18446743030032498444
def w108 : Nat := 3377751260921868
def w109 : Nat := 14757183328101338124
def w110 : Nat := 18446743854666219468
def w111 : Nat := 281251638476748
def w112 : Nat := 4919281870686178508
def w113 : Nat := 12297641735351828480
def w114 : Nat := 17050888365133589664
def w115 : Nat := 17723342341202247680
def w116 : Nat := 17197820544402115584
def w117 : Nat := 16186184042337591456
def w118 : Nat := 13546752910908107434
def w119 : Nat := 11578931322440163504
def w120 : Nat := 9838263507123752140
def w121 : Nat := 4008636142
def w122 : Nat := 17361641481391042800
def w123 : Nat := 17361641477096141040
def w124 : Nat := 1085102592318504960
def w125 : Nat := 12321755117702348800
def w126 : Nat := 12321755119997454540
def w127 : Nat := 6148914690945729536
def w128 : Nat := 3746770585318588620
def w129 : Nat := 14719114078010526788
def w130 : Nat := 18374966855136706560
def w131 : Nat := 12259548201515919906
def w132 : Nat := 12249977906276641280
def w133 : Nat := 13889313391069151472
def w134 : Nat := 4557430618215890688
def w135 : Nat := 3689348595698578176
def w136 : Nat := 1085102528146640640
def w137 : Nat := 18378344610675883788
def w138 : Nat := 14754017507706719424
def w139 : Nat := 18442505391958978800
def w140 : Nat := 3689292520605548544
def w141 : Nat := 3674993371882992384
def w142 : Nat := 18446480126494314480
def w143 : Nat := 1148435428713435120
def w144 : Nat := 11574427654260695200
def w145 : Nat := 11574427654260697770
def w146 : Nat := 13546752910912563950
def w147 : Nat := 15924971278159633664
def w148 : Nat := 15982393049595305420
def w149 : Nat := 8594125124872206148
def w150 : Nat := 14699749188032200704
def w151 : Nat := 71776123356119040
def w152 : Nat := 18446744070559908932
def w153 : Nat := 14757395255531667456
def w154 : Nat := 2863311530
def w155 : Nat := 66992066674950382
def w156 : Nat := 1075813776603614958
def w157 : Nat := 18392683496435871792
def w158 : Nat := 18175679535020571708
def w159 : Nat := 18391855615719571260
def w160 : Nat := 868083104849071356
def w161 : Nat := 1085086035472220160
def w162 : Nat := 12297642456906334376
def w163 : Nat := 18446463427661463744
def w164 : Nat := 824633721024
def w165 : Nat := 71776943711649984
def w166 : Nat := 18229722472863562752
def w167 : Nat := 18388477864458649392
def w168 : Nat := 280427004755724
def w169 : Nat := 18446462654567350284
def w170 : Nat := 18446686954939468812
def w171 : Nat := 224351911726092
def w172 : Nat := 14757170907055915200
def w173 : Nat := 17361588498421825728
def w174 : Nat := 17361429550272098352
def w175 : Nat := 57421719896064192
def w176 : Nat := 18379132960513182732
def w177 : Nat := 14699973539071577100
def w178 : Nat := 18432387806216912652
def w179 : Nat := 868082898690641100
def w180 : Nat := 17578661986767729648
def w181 : Nat := 13889313236450328780
def w182 : Nat := 18374967684048682944
def w183 : Nat := 17348130476094714048
def w184 : Nat := 18374967890207113200
def w185 : Nat := 71209853409623292
def w186 : Nat := 17578658688232845552
def w187 : Nat := 1080863910820577280
def w188 : Nat := 17294102948594384640
def w189 : Nat := 17577817561837401072
def w190 : Nat := 17294103979386535920
def w191 : Nat := 1152641060690657520
def w192 : Nat := 280375465148160
def w193 : Nat := 17361640450346250240
def w194 : Nat := 17361377598347673840
def w195 : Nat := 17294087486712115440
def w196 : Nat := 16095829195782933504
def w197 : Nat := 11574427651397386240
def w198 : Nat := 6867812749670350848
def w199 : Nat := 17651002172675260404
def w200 : Nat := 12731870416548659376
def w201 : Nat := 12150897202622933152
def w202 : Nat := 14699973488400990156
def w203 : Nat := 9809552620260591650
def w204 : Nat := 9871759539308103816
def w205 : Nat := 4899991164805762252
def w206 : Nat := 4919056697290326016
def w207 : Nat := 14757395257826773196
def w208 : Nat := 6144129546477961164
def w209 : Nat := 18226345803934399728
def w210 : Nat := 12288259088664297420
def w211 : Nat := 18432107379212156928
def w212 : Nat := 17197820540979511296
def w213 : Nat := 12302614527228248064
def w214 : Nat := 12249977906561858304
def w215 : Nat := 723401728448138766
def w216 : Nat := 11574427655434465440
def w217 : Nat := 9838263507119295624
def w218 : Nat := 4957412933946328268
def w219 : Nat := 18374686483966525440
def w220 : Nat := 14699973488387620608
def w221 : Nat := 12249977907702726400
def w222 : Nat := 4971768376792990788
def w223 : Nat := 6148820870539182080
def w224 : Nat := 14699973488113544874
def w225 : Nat := 12321755120565660330
def w226 : Nat := 17197820544988147438
def w227 : Nat := 18446744072850558156
def w228 : Nat := 16204198715729174752
def w229 : Nat := 15914838024376868060
def w230 : Nat := 5787213827046133840
def w231 : Nat := 17506321826814554866
def w232 : Nat := 9982943851654580874
def w233 : Nat := 3617008641903833650
def w234 : Nat := 18085043209519168250
def w235 : Nat := 18403677745132797798
def w236 : Nat := 17363893315312349432
def w237 : Nat := 7378697629483820646
def w238 : Nat := 8102099357864587376
def w239 : Nat := 1012762419733073422
def w240 : Nat := 18413248040372076424
def w241 : Nat := 38281180957114504
def w242 : Nat := 12288259087233755784
def w243 : Nat := 3458817291183992832
def w244 : Nat := 13902824189954408688
def w245 : Nat := 18062524867779689130
def w246 : Nat := 1085311212017667276
def w247 : Nat := 14974187289516638208
def w248 : Nat := 18432951804142485504
def w249 : Nat := 13889326430589865164
def w250 : Nat := 18446462860725780540
def w251 : Nat := 18446506755291555880
def w252 : Nat := 13889313442608759036
def w253 : Nat := 18410996206198128512
def w254 : Nat := 16888756304609340
def w255 : Nat := 66228395719740
def w256 : Nat := 18229511624329018428
def w257 : Nat := 2893606913523066920
def w258 : Nat := 9404222468949967490
def w259 : Nat := 14106118461138862080
def w260 : Nat := 185439508015272
def w261 : Nat := 187647121205930
def w262 : Nat := 18446532078418738992
def w263 : Nat := 9259542123273814144
def w264 : Nat := 3038287259199220266
def w265 : Nat := 12297818344407081120
def w266 : Nat := 3038287808955034282
def w267 : Nat := 14716862243836578876
def w268 : Nat := 1085103558938791920
def w269 : Nat := 14757395465126071548
def w270 : Nat := 18446743803126611904
def w271 : Nat := 281200098869184
def w272 : Nat := 4543075445939912460
def w273 : Nat := 18446687728033582272
def w274 : Nat := 225125005839552
def w275 : Nat := 18432372086636605632
def w276 : Nat := 18432388579311026112
def w277 : Nat := 14699974312165690560
def w278 : Nat := 13245679143948
def w279 : Nat := 18374967735588290508
def w280 : Nat := 18158790778715962368
def w281 : Nat := 14700029562624999168
def w282 : Nat := 18432332555757604044
def w283 : Nat := 17601471200872430796
def w284 : Nat := 4919281836326440132
def w285 : Nat := 17523466571760
def w286 : Nat := 12297641778301501450
def w287 : Nat := 768438411859724970
def w288 : Nat := 1081145317077876720
def w289 : Nat := 263882790727680
def w290 : Nat := 67818908009165040
def w291 : Nat := 18374702976624234240
def w292 : Nat := 18379188984066604800
def w293 : Nat := 17361376567555522560
def w294 : Nat := 71776119077928960
def w295 : Nat := 3527498233539736564
def w296 : Nat := 2350914877925372908
def w297 : Nat := 5642533481369980494
def w298 : Nat := 12749885093078610160
def w299 : Nat := 16474418816602924192
def w300 : Nat := 5623392890891423242
def w301 : Nat := 5696858980630938624
def w302 : Nat := 17721934944843857920
def w303 : Nat := 6872316419611057920
def w304 : Nat := 11574427655686127520
def w305 : Nat := 723401731681996494
def w306 : Nat := 11596945996000502000
def w307 : Nat := 3526372316453744880
def w308 : Nat := 5714873654022784068
def w309 : Nat := 14920371757255805952
def w310 : Nat := 1244138381685568460
def w311 : Nat := 13541967761295291340
def w312 : Nat := 2488276762502116300
def w313 : Nat := 8637191452306977740
def w314 : Nat := 11574427655439708400
def w315 : Nat := 1011636506414739114
def w316 : Nat := 18226345799690747904
def w317 : Nat := 2260560030845632512
def w318 : Nat := 16186184042573127840
def w319 : Nat := 16186184042573131434
def w320 : Nat := 2497847061163999214
def w321 : Nat := 8646761748105549124
def w322 : Nat := 9799982325602888362
def w323 : Nat := 17055392033481485488
def w324 : Nat := 14920371753833201664
def w325 : Nat := 17723060863361111364
def w326 : Nat := 18226345803113352192
def w327 : Nat := 12745381424545181920
def w328 : Nat := 16190687710685487280
def w329 : Nat := 12964935256505103340
def w330 : Nat := 1390507602412835660
def w331 : Nat := 723401731075648170
def w332 : Nat := 2497847057741394926
def w333 : Nat := 11574427655691108332
def w334 : Nat := 1395855708255944780
def w335 : Nat := 4899991162515113028
def w336 : Nat := 17149969068787297792
def w337 : Nat := 4966983228044738798
def w338 : Nat := 2368929550993203424
def w339 : Nat := 17721934948970067440
def w340 : Nat := 14757395256672535552
def w341 : Nat := 6182410724573992396
def w342 : Nat := 8598910271345406720
def w343 : Nat := 11596945995291721920
def w344 : Nat := 17651002172490708212
def w345 : Nat := 12731870419501494448
def w346 : Nat := 3526372316128747680
def w347 : Nat := 220398269758046730
def w348 : Nat := 1248923528439529540
def w349 : Nat := 1248904475960082432
def w350 : Nat := 1011636502646099466
def w351 : Nat := 15948897016252259584
def w352 : Nat := 2488276762212442760
def w353 : Nat := 3732415142449643520
def w354 : Nat := 14714328926964940800
def w355 : Nat := 11574427654361755824
def w356 : Nat := 3526372315593965760
def w357 : Nat := 11574427655170220256
def w358 : Nat := 11592442327483850976
def w359 : Nat := 9838263505982884044
def w360 : Nat := 11574427654097510640
def w361 : Nat := 12249977907417509376
def w362 : Nat := 6196766167144350924
def w363 : Nat := 9838263507974946696
def w364 : Nat := 14738254669346963370
def w365 : Nat := 2521772794962771968
def w366 : Nat := 2521772795535434274
def w367 : Nat := 18446744070840669440
def w368 : Nat := 18374966856277574656
def w369 : Nat := 18374966857988876800
def w370 : Nat := 18394107446756131908
def w371 : Nat := 13527612320708082432
def w372 : Nat := 6124988955990490880
def w373 : Nat := 12316969970097193164
def w374 : Nat := 6187195870766432460
def w375 : Nat := 12297829383613902506
def w376 : Nat := 12316969970083823616
def w377 : Nat := 6148914689809317956
def w378 : Nat := 12316969974092459758
def w379 : Nat := 9857404096452528264
def w380 : Nat := 52636623814918314
def w381 : Nat := 13527612320434006698
def w382 : Nat := 2497847056881287338
def w383 : Nat := 12297829383618341546
def w384 : Nat := 12297829382478604970
def w385 : Nat := 18446744071705233544
def w386 : Nat := 18446744069425725610
def w387 : Nat := 3689348813882916864
def w388 : Nat := 1145324612
def w389 : Nat := 13527612317570695168
def w390 : Nat := 4919131755279862988
def w391 : Nat := 14757395257822316680
def w392 : Nat := 14757395256676992068
def w393 : Nat := 3422604288
def w394 : Nat := 18446744069427953868
def w395 : Nat := 17216961134316923562
def w396 : Nat := 57421774858276044
def w397 : Nat := 14757395258954271744
def w398 : Nat := 12297829380182385186
def w399 : Nat := 14757395255545037004
def w400 : Nat := 18389322302270537472
def w401 : Nat := 14757170083281174528
def w402 : Nat := 2863267840
def w403 : Nat := 1431633920
def w404 : Nat := 3435921408
def w405 : Nat := 16711680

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
def s0_d_1 : List (List Nat) := [[w4,w228],[w229,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w22,w1],[w57,w4,w1],[w14,w4,w1],[w230,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 12306273760625339080
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s2_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9867537350239750384
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,32,64,128,2048,32768]
def s3_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9845019008500271264
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [32,128,2048,32768]
def s4_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 4095 4 12 4096 68736258049 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9870352142957185274
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s5_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 9838377958266957984
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(47851476196393130,3,[1,2,4],false),(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(71777214294589695,4,[0,1,2,4],false),(17361641481138401520,4,[0,1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[5,12,14,15,23,27],[1,3,4,6,8,11,21,25,26,28])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [32,4096,16384,32768,8388608,134217728]
def s6_QM : List Nat := [2,8,16,64,256,2048,2097152,33554432,67108864,268435456]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[5,4,1,2,3,0,6]]
def s6_d_3 : List (List Nat) := [[w36,w0,w99,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w99,w1,w3,w2],[w36,w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 2 [0]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 2 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w0,w4,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 2) (nx := s6_x_4) (decHints s6_P 12 [74084178215717]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 9114861777597660798
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1],[0,1],[0,1,0],[0],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,64]
def s7_QM : List Nat := [1,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 6 2 4 1365 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,4,8,1,5,3,2,11,6,7,14,17]]
def s7_d_2 : List (List Nat) := [[w24,w22,w1],[w0,w4,w231],[w232,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 3 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w24,w0,w4,w1],[w0,w4,w22,w1],[w37,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 3) (nx := s7_x_2) (decHints s7_P 4 [8448]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 12 [205163978892336]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 3073753647438899880
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,128,512,2048,8192]
def s8_QM : List Nat := [1,2,4,16,64,256,1024,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [53216]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 10995706271387654296
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [1,2,4,32,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,2,1]]
def s9_d_1 : List (List Nat) := [[w233,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w4,w234],[w47,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 2893606913523066920
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,32]
def s10_QM : List Nat := [1,2,4,16,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,3,2]]
def s10_d_1 : List (List Nat) := [[w24,w14],[w37,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w24,w0,w1],[w37,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [4896]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 1072436025342693090
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true),(71777214294589695,3,[2,0,1],false),(6148914691236517205,4,[1,2,3],false),(1085102592571150095,3,[3,0,1],false)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(0,[]),(2,[]),(0,[(3,1,2)]),(3,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[2]],[1,5,6,7,9,10,11],[0,2,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,32,64,128,512,1024,2048]
def s11_QM : List Nat := [1,4,8,16,256,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[3,5,1,6,2,0,4,10,9,7,8]]
def s11_d_2 : List (List Nat) := [[w73,w22,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w73,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 1) (nx := s11_x_2) (decHints s11_P 1 [3]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w4,w1,w26,w3],[w11,w0,w4,w1,w3],[w0,w4,w1,w3,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 7 [23085861]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 17 [11612956150278784000,33]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 10272304543006887566
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,128]
def s12_QM : List Nat := [1,16,32,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 48414434739880108
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,128]
def s13_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 48603550739901612
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(18374966859414961920,4,[0,1,2,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,3,5,7,10,18],[0,1,6,12,20,26])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,128,1024,262144]
def s14_QM : List Nat := [1,2,64,4096,1048576,67108864]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 6 6 64 1090785345 68719476735 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w4,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 7668058320836127338
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,64]
def s15_QM : List Nat := [1,4,16,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,3,1,2,5]]
def s15_d_1 : List (List Nat) := [[w0,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 1 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w0,w9,w4],[w0,w9],[w38,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 1) (nx := s15_x_1) (decHints s15_P 1 [0]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 3 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 3) (nx := s15_x_2) (decHints s15_P 5 [274960]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 48690824475376652
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,2,6),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s16_B s11_B s11_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,11,13,14,19,21,23],[0,5,6,9,17,20,22,27,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,2048,8192,16384,524288,2097152,8388608]
def s16_QM : List Nat := [1,32,64,512,131072,1048576,4194304,134217728,536870912,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 7 10 1024 (ofL [1127000493261825,1]) (ofL [1152921504606846975,1023]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_6 : List (List Nat) := [[w0,w4,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [126944]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 9863033681891854560
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [32,64,128,2048,32768]
def s17_QM : List Nat := [1,2,4,8,16,256,512,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,0,4,2,6,3,9,8,7,10,5]]
def s17_d_2 : List (List Nat) := [[w50,w131,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w42,w0,w4,w3],[w50,w132,w0,w4],[w131,w4,w1,w3],[w7,w50,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 1) (nx := s17_x_2) (decHints s17_P 2 [37]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 4 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w24,w0,w4,w1,w3],[w132,w0,w4,w1,w3],[w7,w0,w4,w1,w3],[w50,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 4) (nx := s17_x_3) (decHints s17_P 13 [2660955651778561]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 20 [3971613712957051669,4317238]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 544380911551907726
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false),(12297829382473034410,3,[3,2,1],true),(71777214294589695,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[0]],[1,2,3,7,8,9,10],[0,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,128,256,512,1024]
def s18_QM : List Nat := [1,16,32,64,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 9 9 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,2,0,3,4,9,10,17,8,11,12,13,16,15,28,20],[14,6,18,7,21,29,5,33,34,35,36,19]]
def s18_d_2 : List (List Nat) := [[w7,w79,w17],[w24,w1,w235]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 2 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w24,w22,w79,w3],[w0,w79,w3,w17],[w7,w4,w79,w3],[w0,w4,w236,w3],[w237,w24,w1,w3],[w238,w24,w22,w3],[w239,w24,w1,w3],[w155,w24,w1,w3],[w7,w24,w1,w17],[w37,w4,w1,w100]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 2) (nx := s18_x_2) (decHints s18_P 4 [22101]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 10 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w24,w0,w4,w79,w3],[w0,w4,w79,w3],[w0,w4,w1,w3,w240],[w241,w0,w4,w1,w3],[w24,w22,w1,w3],[w24,w0,w1,w3,w17],[w7,w24,w4,w1,w3],[w155,w0,w4,w1,w3],[w0,w4,w1,w3,w101],[w0,w4,w1,w101],[w7,w12,w4,w1,w3],[w7,w0,w4,w1,w17],[w242,w0,w4,w1,w3],[w131,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 10) (nx := s18_x_3) (decHints s18_P 32 [6579771333212195666,3582493727506760368,922827571]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 14 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w24,w0,w4,w1,w3],[w0,w4,w22,w1,w3],[w57,w0,w4,w1,w3],[w0,w4,w1,w3,w19],[w7,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 14) (nx := s18_x_4) (decHints s18_P 112 [1914348993745387571,6576428889411881776,3148051538116292779,3540791517296794369,12928483231213500343,13668953738871571388,3720272465436487694,110351569964794619,25250577]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 5 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 5) (nx := s18_x_5) (decHints s18_P 18 [2171029281992456549,505510769]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 4457505747329891804
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (17361641481138401520,4,[1,3,0],true) := mkSlice (w := 4) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s19_B s9_B s9_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[1,3,0],true),(6148914691236517205,5,[1,2,3],false),(3689348814741910323,4,[2,3,0],false),(18374966859414961920,4,[1,2,0],true)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(1,[(1,0,2)]),(2,[]),(3,[]),(4,[]),(1,[(1,1,2)]),(4,[(1,0,2)]),(1,[]),(2,[(0,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[2]],[2,3,4,6,7,8,10,11,12,13],[0,1,5,9,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,64,128,256,1024,2048,4096,8192]
def s19_QM : List Nat := [1,2,32,512,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 10 10 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[3,4,1,8,5,10,9,2,11,13,14,0,6,7,18,15],[19,12]]
def s19_d_2 : List (List Nat) := [[w156,w4,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [11]) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 1 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w156,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 1) (nx := s19_x_2) (decHints s19_P 1 [5]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w4,w22,w20,w1,w3],[w243,w0,w4,w1,w3],[w0,w244,w4,w1,w3],[w47,w0,w4,w20,w3],[w4,w20,w1,w245,w3],[w0,w4,w1,w85,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 11 [2315055540050]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 6 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w4,w22,w1,w3],[w47,w0,w4,w1,w3],[w0,w4,w20,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 6) (nx := s19_x_4) (decHints s19_P 58 [2338132736056627200,1373901026348831490,5058111939868513169,4891830262125644566,3]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 3 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 3) (nx := s19_x_5) (decHints s19_P 17 [7755552056446682368,835]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 200976200024851146
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,64,128,512]
def s20_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,1,3]]
def s20_d_3 : List (List Nat) := [[w37,w4,w1,w3],[w11,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 4 [12816]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 12033776811688104
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (47851476196393130,5,[1,2,4],false) := mkSlice (w := 1) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (281470681808895,6,[1,2,0,3],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (11574427654092267680,3,[4,3,1],true) := mkSlice (w := 5) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (264913582878960,3,[1,0,3],false) := mkSlice (w := 4) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (225176545447116,3,[2,0,3],false) := mkSlice (w := 2) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false),(47851476196393130,5,[1,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(281470681808895,6,[1,2,0,3],false),(12297829382473034410,7,[1,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(9838263505978427528,3,[4,3,2],true),(187647121205930,4,[1,2,3],false),(11574427654092267680,3,[4,3,1],true),(264913582878960,3,[1,0,3],false),(225176545447116,3,[2,0,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_10
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3),(3,4,1)]),(0,[(2,1,3),(3,4,2)]),(1,[]),(0,[(1,1,3),(0,1,3)]),(2,[(2,0,2)]),(3,[(2,0,3),(3,4,1)]),(2,[(2,1,3)]),(2,[]),(0,[]),(4,[]),(0,[(2,1,2)]),(0,[(3,1,2)]),(1,[(0,0,1),(1,0,1)]),(5,[(2,0,2)]),(6,[]),(0,[(1,1,2),(0,1,2)]),(0,[(0,1,2)]),(1,[(0,0,1)]),(7,[]),(0,[(2,1,2),(1,4,3)]),(1,[(2,0,1),(1,3,2)]),(8,[]),(3,[(2,2,3),(2,0,3)]),(0,[(1,1,2)]),(1,[(2,0,1)]),(0,[(1,1,3)]),(1,[(1,0,2)]),(0,[(2,1,3)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(1,[(2,0,2)]),(3,[(2,2,3),(0,0,3)]),(1,[(0,0,2)]),(0,[(0,2,3)]),(3,[]),(3,[(2,1,3),(3,4,0)]),(3,[(0,0,1)]),(9,[]),(10,[]),(5,[]),(5,[(2,1,3)]),(1,[(3,0,1),(1,3,2)]),(1,[(2,1,2),(3,3,0)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(1,[(1,0,1)]),(4,[(1,0,1)]),(3,[(2,2,3)]),(4,[(0,0,1),(1,4,2)]),(4,[(0,0,1),(1,4,3)]),(4,[(2,0,3),(0,4,1)]),(4,[(1,0,1),(0,0,1)]),(4,[(1,1,3),(0,0,1)]),(4,[(0,0,1),(2,0,3)]),(4,[(1,0,1),(2,4,3)]),(4,[(2,0,1),(1,4,3)]),(3,[(2,0,3)]),(1,[(3,0,1)]),(4,[(3,0,1),(2,0,3)]),(4,[(2,0,3),(1,1,3)]),(4,[(1,1,3),(0,4,0)]),(4,[(2,1,3),(3,4,0)]),(3,[(0,0,3)]),(4,[(1,0,3)]),(4,[(2,0,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[1]],[3,5,7,14,15,17,19,21],[1,2,4,6,8,10,11,12,13,16,18,22,23,25,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32,128,16384,32768,131072,524288,2097152]
def s21_QM : List Nat := [2,4,16,64,256,1024,2048,4096,8192,65536,262144,4194304,8388608,33554432,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 65 65 524287 8 19 524288 (ofL [144115462954287105,18014432869285888,8192]) (ofL [1152921504606846975,1152921504606846975,4294967295]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[7,8,39,34,2,9,38,16,13,4,18,27,36,37,56,40],[43,17,25,10,30,47,21,71,6,22,67,69,14,65,70,26],[66,0,74,86,93,23,24,64,68,72,73,75,77,80,15,83],[84,55,78,110,112,89,91,94,79,117,28,124,44,116,87,88],[92,95,85,81,96,126,151,35,157,50,53,1,106,82,90,11],[99,19,105,123,125,32,150,153,49,51,63,107,118,5,76,98],[113,115,119,131,129,136,148,171,179,41,198,46,52,60,97,103],[101,108,109,111,130,132,133,135,120,138,141,142,145,165,167,169],[175,183,104,193,196,197,137,59,3,204,12,100,102,122,140,152],[154,155,158,159,161,163,176,181,185,186,326,190,121,127,128,134],[45,114,58,205,61,207,211,219,241,242,139,31,143,162,164,168],[170,172,180,184,187,188,191,192,332,336,144,147,291,54,57,178],[195,200,213,62,202,222,224,225,230,232,243,240,253,252,29,267],[270,274,268,276,283,284,33,279,149,160,166,173,174,177,182,331],[337,146,201,48,289,294,306,307,319,347,189,194,199,214,216,210],[226,228,208,209,220,235,20,238,244,251,257,258,249,264,265,266],[271,273,281,292,156,315,318,323,330,42,335]]
def s21_d_2 : List (List Nat) := [[w10,w7,w157],[w7,w246,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 2 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w7,w9,w158,w2],[w7,w4,w157,w2],[w10,w7,w30,w16],[w7,w9,w159,w2],[w7,w9,w3,w86],[w7,w9,w2,w102],[w103,w7,w9,w2],[w43,w7,w9,w13],[w7,w104,w26,w2],[w10,w7,w9,w51],[w10,w7,w74,w9],[w7,w160,w4,w2],[w7,w31,w1,w34],[w7,w58,w1,w34],[w7,w48,w247,w1],[w10,w7,w105,w1],[w7,w48,w1,w248],[w7,w48,w99,w16],[w7,w249,w39,w2],[w10,w7,w161,w39],[w7,w58,w1,w51],[w7,w31,w65,w2],[w10,w7,w133,w13],[w0,w9,w3,w250],[w10,w19,w35,w16],[w0,w9,w3,w251],[w9,w3,w19,w86],[w162,w9,w3,w2],[w0,w252,w3,w2],[w43,w134,w0,w3],[w10,w0,w253,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 2) (nx := s21_x_2) (decHints s21_P 5 [190536494124]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 31 = s21_d_3.length := rfl
def s21_d_4_0 : List (List Nat) := [[w7,w9,w48,w1,w2],[w7,w30,w9,w26,w2],[w7,w30,w48,w1,w2],[w7,w4,w1,w2,w163],[w164,w7,w4,w1,w2],[w7,w30,w4,w2,w16],[w10,w7,w30,w1,w2],[w7,w11,w1,w2,w52],[w7,w165,w4,w1,w2],[w44,w7,w11,w1,w2],[w44,w7,w4,w1,w13],[w7,w87,w9,w3,w2],[w7,w73,w9,w2],[w43,w7,w9,w3,w2],[w7,w9,w26,w2,w13],[w7,w11,w9,w88,w2],[w7,w11,w9,w39,w2],[w7,w9,w4,w2,w51],[w28,w7,w9,w1,w2],[w7,w11,w9,w2,w16],[w10,w7,w50,w9,w2],[w10,w7,w9,w3,w16],[w7,w106,w9,w1,w2],[w10,w7,w9,w1,w13],[w7,w104,w4,w1,w2],[w7,w4,w1,w2,w102],[w103,w7,w4,w1,w2],[w43,w7,w4,w1,w13],[w7,w31,w1,w26,w2],[w7,w4,w1,w166,w2],[w10,w7,w1,w167,w2],[w7,w4,w1,w2,w107],[w168,w7,w4,w1,w2],[w7,w11,w1,w2,w89],[w7,w4,w1,w34,w13],[w7,w11,w4,w1,w34],[w7,w11,w1,w89],[w7,w4,w1,w34,w107],[w7,w38,w4,w39,w2],[w7,w38,w4,w2,w51],[w28,w7,w47,w1,w2],[w10,w7,w47,w1,w13],[w7,w4,w105,w1,w2],[w7,w38,w31,w1,w2],[w7,w11,w4,w1,w169],[w108,w7,w4,w39,w2],[w7,w4,w1,w2,w170],[w171,w7,w4,w1,w2],[w7,w48,w99,w1,w2],[w7,w161,w4,w39,w2],[w7,w48,w4,w2,w16],[w10,w7,w39,w1,w2],[w28,w7,w4,w1,w59],[w10,w7,w11,w1,w59],[w10,w7,w4,w1,w59],[w10,w7,w4,w1,w51],[w7,w172,w4,w1,w2],[w7,w11,w4,w65,w2],[w7,w11,w4,w80,w2],[w28,w7,w31,w1,w2],[w28,w7,w4,w65,w2],[w28,w7,w4,w80,w2],[w7,w58,w4,w1,w2],[w7,w58,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_0 : LevelN true s21_T 4 s21_d_4_0 := levelStep_fast (nl := 31) (nx := s21_x_3) (decHints s21_P 54 [14830282885287603244,14753457916417455040,12956790234302887879,10195337481180663500,14324210810150375471,17713254770242560502,14794197374158901204,34537976]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_1 : List (List Nat) := [[w10,w7,w50,w4,w16],[w7,w11,w173,w1,w2],[w7,w11,w174,w1,w2],[w10,w7,w11,w1,w16],[w7,w175,w4,w1,w2],[w7,w4,w1,w176,w2],[w7,w11,w90,w1,w2],[w10,w7,w74,w4,w1],[w7,w177,w4,w1,w2],[w7,w4,w1,w178,w2],[w7,w109,w4,w1,w13],[w10,w7,w4,w80,w2],[w10,w7,w31,w1,w13],[w10,w7,w135,w1,w13],[w7,w31,w1,w2,w110],[w7,w179,w4,w1,w2],[w7,w4,w65,w2,w13],[w7,w58,w1,w2,w13],[w7,w4,w180,w2,w13],[w7,w181,w1,w2,w13],[w9,w26,w19,w35,w2],[w73,w0,w9,w35,w2],[w254,w0,w9,w3,w2],[w4,w19,w35,w2,w16],[w10,w0,w3,w35,w16],[w10,w1,w19,w35,w2],[w10,w0,w1,w35,w13],[w0,w9,w158,w3,w2],[w10,w30,w0,w3,w16],[w43,w0,w9,w3,w52],[w255,w0,w9,w3,w2],[w0,w9,w256,w3,w2],[w4,w1,w182,w19,w2],[w257,w0,w9,w3,w2],[w258,w0,w9,w3,w2],[w0,w9,w3,w159,w2],[w87,w0,w9,w3,w86],[w0,w9,w3,w2,w86],[w0,w9,w3,w86],[w87,w0,w9,w259,w3],[w87,w9,w3,w19,w2],[w0,w9,w3,w2,w102],[w103,w0,w9,w3,w2],[w260,w0,w9,w3,w2],[w43,w9,w3,w19,w2],[w261,w43,w0,w9,w3],[w43,w0,w9,w3,w13],[w0,w104,w26,w3,w2],[w134,w0,w26,w3,w2],[w0,w9,w4,w3,w262],[w111,w0,w9,w3,w16],[w10,w0,w9,w3,w51],[w11,w74,w0,w9,w2],[w10,w263,w0,w3,w16],[w10,w264,w0,w3,w16],[w10,w9,w3,w19,w16],[w10,w265,w0,w9,w3],[w10,w74,w0,w9,w3],[w266,w4,w1,w3,w2],[w162,w4,w1,w3,w2],[w160,w0,w4,w3,w2],[w0,w31,w1,w3,w34],[w0,w58,w1,w3,w34],[w10,w0,w105,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_1 : LevelN true s21_T 4 s21_d_4_1 := levelStep_fast (nl := 31) (nx := s21_x_3) (decHints s21_P 44 [140472970144094715,3399107956039561100,918132006322028466,17062903158767664603,12493249785141984461,12803938314424077]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_2 : List (List Nat) := [[w10,w0,w183,w3,w16],[w0,w267,w1,w3,w2],[w0,w58,w1,w3,w51],[w0,w31,w65,w3,w2],[w10,w11,w74,w0,w1],[w10,w0,w133,w3,w13],[w268,w0,w4,w3,w2],[w136,w0,w269,w3,w2],[w28,w0,w133,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_2 : LevelN true s21_T 4 s21_d_4_2 := levelStep_fast (nl := 31) (nx := s21_x_3) (decHints s21_P 5 [172194650441487]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4 : List (List Nat) := (s21_d_4_0 ++ (s21_d_4_1 ++ s21_d_4_2))
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := (LevelN_append s21_l_4_0 (LevelN_append s21_l_4_1 s21_l_4_2))
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 137 = s21_d_4.length := by decide +kernel
def s21_d_5_0 : List (List Nat) := [[w7,w30,w9,w4,w1,w2],[w7,w30,w4,w1,w2],[w7,w4,w1,w3,w2,w52],[w44,w7,w4,w1,w3,w2],[w7,w9,w26,w3,w2],[w7,w11,w9,w4,w1,w2],[w7,w11,w9,w1,w2],[w7,w9,w4,w3,w2,w16],[w10,w7,w9,w1,w3,w2],[w7,w9,w4,w1,w2,w13],[w7,w73,w4,w1,w2],[w43,w7,w4,w1,w3,w2],[w7,w4,w1,w26,w2,w13],[w7,w4,w1,w137,w2],[w7,w4,w1,w3,w2,w34],[w7,w4,w1,w3,w34],[w7,w11,w38,w4,w1,w2],[w7,w11,w47,w1,w2],[w10,w7,w47,w1,w3,w2],[w7,w38,w4,w1,w2,w13],[w7,w30,w11,w4,w1,w2],[w7,w11,w4,w1,w88,w2],[w108,w7,w11,w4,w1,w2],[w7,w11,w4,w39,w1,w2],[w7,w48,w4,w1,w2],[w7,w11,w4,w1,w2,w59],[w7,w4,w1,w2,w59],[w28,w7,w11,w4,w1,w2],[w28,w7,w4,w1,w2],[w7,w11,w1,w2,w81],[w10,w7,w11,w4,w1,w2],[w10,w7,w11,w1,w2],[w7,w11,w4,w1,w2,w16],[w10,w7,w50,w4,w1,w2],[w10,w7,w4,w1,w3,w16],[w7,w90,w4,w1,w3,w2],[w7,w106,w4,w1,w2],[w7,w109,w4,w1,w3,w2],[w28,w10,w7,w4,w1,w2],[w10,w7,w4,w1,w13],[w7,w31,w4,w1,w2,w13],[w7,w31,w4,w1,w2],[w7,w4,w1,w2,w13,w110],[w28,w7,w4,w1,w2,w13],[w7,w136,w4,w1,w2,w13],[w30,w0,w4,w1,w35,w2],[w0,w9,w26,w3,w35,w2],[w11,w0,w9,w1,w35,w2],[w11,w0,w4,w1,w35,w2],[w0,w4,w3,w35,w2,w16],[w10,w0,w1,w3,w35,w2],[w0,w4,w1,w35,w2,w13],[w0,w4,w1,w3,w2,w270],[w271,w0,w4,w1,w3,w2],[w0,w9,w48,w1,w3,w2],[w30,w0,w9,w26,w3,w2],[w30,w0,w48,w1,w3,w2],[w0,w4,w1,w3,w2,w163],[w164,w0,w4,w1,w3,w2],[w30,w0,w4,w3,w2,w16],[w10,w30,w0,w1,w3,w2],[w44,w0,w4,w1,w3,w52],[w0,w9,w26,w3,w2,w52],[w10,w0,w9,w1,w3,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 137) (nx := s21_x_4) (decHints s21_P 402 [5731951294803407553,17567621232585359870,17852482211387796603,9452805051862945206,15960055401341803581,1636693742797657917,14900604516616434385,13328557429280536023,15726843432624934282,18198849560759028432,2128440321118393755,10348389383616057736,8698849309859581869,18068217374840518673,13526768127000846161,17735043942545750155,6878192287108653003,8751054206737338032,11965908051711443705,7205125608258531615,3261167222795992975,10224570689478686609,1260932904532840337,17002547687981701183,1707198432648230447,3453089918996466923,800779609841774871,1105050425962266093,14928581809606283216,18045717488126639827,13372300892440862505,8940002161156230032,17442383752360335407,14966574055895853842,8042598374775715285,10131180999078300555,14121950438250183231,13237943363347764383,2179580585961926896,3886746251411715784,11173863818036266799,1874903991242198939,2279371442394496831,17996691766678061306,17343557324155944803,12896795309433790228,801598908374163361,2257978802550299407,17317118527389263356,13843995975904222364,6705801833287000816,7388202847]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 : List (List Nat) := [[w0,w4,w3,w41,w2,w52],[w11,w0,w1,w3,w2,w52],[w10,w0,w4,w1,w3,w52],[w165,w0,w4,w1,w3,w2],[w44,w0,w9,w26,w3,w2],[w44,w0,w9,w4,w3,w16],[w0,w4,w1,w3,w182,w2],[w44,w0,w4,w3,w41,w2],[w44,w11,w0,w1,w3,w2],[w44,w0,w4,w1,w3,w13],[w87,w0,w9,w3,w2],[w73,w0,w9,w3,w2],[w43,w0,w9,w3,w2],[w0,w9,w26,w3,w2,w13],[w272,w0,w9,w1,w3,w2],[w0,w9,w3,w17,w2,w16],[w10,w0,w9,w3,w41,w2],[w111,w0,w9,w1,w3,w2],[w11,w0,w9,w88,w3,w2],[w11,w0,w9,w39,w3,w2],[w0,w9,w4,w3,w2,w51],[w28,w0,w9,w1,w3,w2],[w11,w0,w9,w3,w2,w16],[w10,w50,w0,w9,w3,w2],[w10,w0,w9,w4,w3,w16],[w10,w0,w9,w3,w16],[w106,w0,w9,w1,w3,w2],[w0,w9,w4,w3,w184,w2],[w10,w0,w9,w1,w3,w13],[w0,w104,w4,w1,w3,w2],[w134,w0,w4,w1,w3,w2],[w0,w4,w1,w3,w2,w102],[w103,w0,w4,w1,w3,w2],[w43,w0,w4,w1,w3,w13],[w0,w31,w1,w26,w3,w2],[w0,w4,w1,w166,w3,w2],[w11,w0,w4,w1,w137,w2],[w10,w0,w1,w3,w167,w2],[w0,w4,w1,w3,w2,w107],[w168,w0,w4,w1,w3,w2],[w10,w0,w4,w1,w3,w34],[w11,w0,w1,w3,w2,w89],[w0,w4,w1,w3,w34,w13],[w11,w0,w4,w1,w3,w34],[w44,w0,w4,w1,w3,w34],[w11,w0,w1,w3,w89],[w0,w4,w1,w3,w34,w107],[w38,w0,w4,w39,w3,w2],[w38,w0,w4,w3,w2,w51],[w28,w47,w0,w1,w3,w2],[w10,w47,w0,w1,w3,w13],[w0,w4,w105,w1,w3,w2],[w38,w0,w31,w1,w3,w2],[w10,w0,w183,w1,w3,w2],[w10,w0,w1,w3,w17,w16],[w0,w4,w1,w3,w2,w273],[w274,w0,w4,w1,w3,w2],[w0,w138,w1,w3,w2,w81],[w10,w0,w138,w1,w3,w2],[w0,w90,w1,w3,w17,w2],[w111,w0,w4,w1,w3,w16],[w0,w4,w1,w3,w275,w2],[w30,w0,w4,w88,w3,w2],[w11,w0,w4,w1,w3,w169]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 137) (nx := s21_x_4) (decHints s21_P 193 [18280159111020529132,6856713740215132053,18419481661679333386,5706892299178893108,3411459173047465215,15789370970524079068,878035211309807203,5721646421006682864,3388201340690750821,15200294296679534348,15141233829013942829,31797324042689828,17926718388310048819,6866695104625593301,17586289156272885550,195330085764811621,24758424661076721,17997878694928120786,17946622479705268149,501341305966903232,17297815870613352923,13510541555139550946,2247119694999790333,14407018457925142519,5694889019464204531,4560735951050235128,7]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_2 : List (List Nat) := [[w108,w0,w4,w39,w3,w2],[w0,w4,w1,w3,w2,w170],[w171,w0,w4,w1,w3,w2],[w0,w48,w4,w3,w2,w16],[w10,w0,w39,w1,w3,w2],[w28,w0,w4,w1,w3,w59],[w10,w11,w0,w1,w3,w59],[w10,w0,w4,w1,w3,w59],[w10,w0,w4,w1,w3,w51],[w0,w172,w4,w1,w3,w2],[w11,w0,w4,w65,w3,w2],[w11,w0,w4,w80,w3,w2],[w28,w0,w31,w1,w3,w2],[w28,w0,w4,w65,w3,w2],[w28,w0,w4,w80,w3,w2],[w0,w58,w4,w1,w3,w2],[w0,w58,w1,w3,w2],[w10,w50,w0,w4,w3,w16],[w11,w0,w173,w1,w3,w2],[w11,w0,w174,w1,w3,w2],[w10,w11,w0,w1,w3,w16],[w175,w0,w4,w1,w3,w2],[w0,w4,w1,w3,w176,w2],[w11,w0,w90,w1,w3,w2],[w11,w74,w0,w4,w1,w2],[w10,w74,w0,w4,w1,w3],[w0,w4,w1,w3,w276,w2],[w0,w177,w4,w1,w3,w2],[w0,w4,w1,w3,w178,w2],[w0,w109,w4,w1,w3,w13],[w0,w277,w4,w1,w3,w2],[w10,w0,w4,w65,w3,w2],[w10,w0,w4,w80,w3,w2],[w10,w0,w31,w1,w3,w13],[w10,w135,w0,w1,w3,w13],[w0,w31,w1,w3,w2,w110],[w179,w0,w4,w1,w3,w2],[w0,w4,w65,w3,w2,w13],[w0,w58,w1,w3,w2,w13],[w28,w135,w0,w1,w3,w2],[w0,w4,w180,w3,w2,w13],[w0,w181,w1,w3,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_2 : LevelN true s21_T 5 s21_d_5_2 := levelStep_fast (nl := 137) (nx := s21_x_4) (decHints s21_P 88 [11367358411317638319,15344378772463875631,4541650774969376127,2521311167338477565,10732095319414102047,2808574737780961311,18234853849905982572,11816617492161838994,17348975397075941967,5738991511886516165,17536977327841338363,2299071662642900979,12635685822591369008,12893963491432458230,9963515855]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5 : List (List Nat) := (s21_d_5_0 ++ (s21_d_5_1 ++ s21_d_5_2))
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append s21_l_5_0 (LevelN_append s21_l_5_1 s21_l_5_2))
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 170 = s21_d_5.length := by decide +kernel
def s21_d_6_0 : List (List Nat) := [[w7,w9,w4,w1,w3,w2],[w7,w4,w1,w26,w3,w2],[w7,w38,w4,w1,w3,w2],[w7,w11,w4,w1,w2],[w7,w4,w1,w3,w2,w81],[w10,w7,w4,w1,w3,w2],[w7,w4,w1,w2,w13],[w0,w9,w4,w1,w3,w35,w2],[w0,w4,w1,w3,w35,w2],[w30,w0,w9,w4,w1,w3,w2],[w30,w0,w4,w1,w3,w2],[w0,w9,w4,w1,w3,w2,w52],[w0,w4,w1,w3,w2,w52],[w44,w0,w9,w4,w1,w3,w2],[w44,w0,w4,w1,w3,w2],[w0,w9,w26,w3,w2],[w0,w9,w4,w3,w41,w2],[w11,w0,w9,w4,w1,w3,w2],[w11,w0,w9,w1,w3,w2],[w0,w9,w4,w3,w2,w16],[w10,w0,w9,w4,w1,w3,w2],[w10,w0,w9,w1,w3,w2],[w0,w9,w4,w1,w3,w2,w13],[w73,w0,w4,w1,w3,w2],[w43,w0,w4,w1,w3,w2],[w0,w4,w1,w26,w3,w2,w13],[w0,w4,w1,w3,w137,w2],[w0,w4,w1,w3,w2,w34],[w0,w4,w1,w3,w34],[w11,w38,w0,w4,w1,w3,w2],[w10,w38,w0,w4,w1,w3,w2],[w11,w47,w0,w1,w3,w2],[w10,w47,w0,w1,w3,w2],[w38,w0,w4,w1,w3,w2,w13],[w10,w0,w1,w3,w17,w2],[w0,w138,w4,w1,w3,w2],[w0,w4,w1,w3,w17,w2,w16],[w10,w0,w4,w1,w3,w41,w2],[w111,w0,w4,w1,w3,w2],[w30,w11,w0,w4,w1,w3,w2],[w11,w0,w4,w1,w88,w3,w2],[w108,w11,w0,w4,w1,w3,w2],[w11,w0,w4,w39,w1,w3,w2],[w0,w48,w4,w1,w3,w2],[w11,w0,w4,w1,w3,w2,w59],[w0,w4,w1,w3,w2,w59],[w28,w11,w0,w4,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 170) (nx := s21_x_5) (decHints s21_P 1132 [17895997730493740139,13408842459255380240,13203559702472535503,14803174330405283580,13962430253809596670,9299821941886077073,11605121526748858540,13568154402620584696,10052320208490314680,9812742748179762045,10055272398772013754,4939143782460946616,14251376111994033221,2299984939909591288,17999547318353853395,1108163521216117120,12199384399644453785,13365412239554200778,13015257421045218519,12370132008508071418,11147886373375776689,1287898499787736219,10492273618295263408,5619537596655573931,12365355090420108043,18064143392459387066,15547908458625608564,8426492991405684177,17998142242700620282,3539260215103503049,2158932722207029407,17405700828158181232,8552381948622839171,2679489407185549487,74766198782947617,8218943413284726513,3214153065637805779,12785555881753573261,2244467689594493176,17951254612311504696,2806763952801963776,17086378406577308527,12834684795196932018,17955625431876090175,1369953150778982941,17738335393891480045,17613300094973451168,4545929393709471200,14046180899153871356,2007397052004233661,17419429795183917615,2165702563425361121,7043856453537484319,4556815367414882076,16171088323576452088,15010322683917252081,17370984557681797987,146219857660252957,2157830142514290434,1526505434885789635,2346113799783100416,13167152960738373410,17400168436666382198,17456479581824044947,17757449381946863123,1150654738022472448,145627135782007227,3616867806200328706,18379121840862277474,18401534502290793456,17361868882445271217,17517655595341459200,1953249360002440980,18320415826831850767,15055620991111654773,17312363802290794992,81646435303380310,6267544772823392048,7359477740906483116,7003699059636916879,2951602623150561631,2117394559327485728,9165621416708927567,13531268149003958258,2664075054733314008,3350431901182685579,15955451743730618162,2474399429091506987,2529671358809365291,3398813655706653151,15141859738115596796,13173559343548578742,13176321654031570651,3160233902910422571,2905348555154698203,1662438912180562734,1097585219599840754,5419043230663684904,16929033351035678892,7588275222414479,7070442454331290655,7998397952083523312,8571247305521306375,14048648042898716237,14264551837983264547,7759637415401430512,11196119145374549521,243388149044020143,2483571828278520624,4422402837241200912,440775073173829410,2621621694286331775,6857345068268780275,3797854552415232557,2465190775834957211,17993581503079233046,17920492206270972010,17489719322132315986,9161719602664672321,5699571620575650748,14248364249318506744,1655874114050112459,6408832487494058007,13905066959883432691,17506546603603065871,13026582418058850803,15777600796524526551,16085504582367821487,12886520310179689329,18434344828202390455,5833216152810011661]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := [[w28,w0,w4,w1,w3,w2],[w11,w0,w1,w3,w2,w81],[w10,w11,w0,w4,w1,w3,w2],[w10,w11,w0,w1,w3,w2],[w11,w0,w4,w1,w3,w2,w16],[w10,w50,w0,w4,w1,w3,w2],[w10,w0,w4,w1,w3,w16],[w0,w90,w4,w1,w3,w2],[w106,w0,w4,w1,w3,w2],[w44,w10,w0,w4,w1,w3,w2],[w278,w10,w0,w4,w1,w3,w2],[w0,w109,w4,w1,w3,w2],[w0,w4,w1,w3,w279,w2],[w28,w10,w0,w4,w1,w3,w2],[w10,w0,w4,w1,w3,w13],[w0,w31,w4,w1,w3,w2,w13],[w0,w31,w4,w1,w3,w2],[w0,w4,w1,w3,w2,w13,w110],[w28,w0,w4,w1,w3,w2,w13],[w136,w0,w4,w1,w3,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 170) (nx := s21_x_5) (decHints s21_P 397 [16105435047504074139,16115882753012149952,11172035652729858929,12631554931201907723,8864103533002497530,18190565817869618299,17393765130997665974,5706361100717585256,11212555793390702075,12914947086916843807,10347930062513877168,2462327707190473655,13797053501164061151,7318182404488556803,17595343494071659695,339096415579193157,2289223551327077552,5428514014681089269,5425430500249849675,5926645910094427327,428474325020922431,12903586743537840162,1953220810456052145,1382970489824550386,12754308622538801631,17671979031244510131,16085512195444760677,13143807374809871489,10877648176046780861,8010520523264726773,13677677341024826041,14029472787050181394,3163530187979470534,6222198633148354347,2990916900573572959,17910552935149222694,17524701759086038968,1224998228840275939,13208788992634100635,6624989378459531705,8210964496343162624,6494057582022094867,2305277456411482655,2483158743027679194,11957920338607571423,214078800871283807,2161040879961966271,18343028199480866329,4591968591848356125,45208605040119]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (s21_d_6_0 ++ s21_d_6_1)
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append s21_l_6_0 s21_l_6_1)
def s21_x_6 := toC16 s21_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_6 : 67 = s21_d_6.length := by decide +kernel
def s21_d_7 : List (List Nat) := [[w7,w4,w1,w3,w2],[w0,w9,w4,w1,w3,w2],[w0,w4,w1,w26,w3,w2],[w38,w0,w4,w1,w3,w2],[w0,w4,w1,w3,w17,w2],[w11,w0,w4,w1,w3,w2],[w0,w4,w1,w3,w2,w81],[w10,w0,w4,w1,w3,w2],[w0,w4,w1,w3,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 67) (nx := s21_x_6) (decHints s21_P 556 [18425847588471526884,12338751008166502726,13497185805860598241,16552151789762031898,6566844582856448848,1657327008702213182,3671307907061578988,2462659768966020381,121681998282426112,11493452814255979279,13975900397239448061,17302304064820940658,284219629658722307,126170180698357823,4607091929001248,7136745258746921200,1221128961689043743,1306814791859329826,1095252299129758258,12758449396701179905,18136765081358110971,923390901221505808,3326575857763414059,6792194272053109631,17302342977926218721,17428981204682662066,17735984800509857873,13543853242208083,1244212117959099376,3396029846899225841,17930869932644455664,13925940792754150787,1084470639990006813,8021738022780277017,9795908886066127606,12618837731208978747,932807109389561631,17316340914895986234,3328193317525905584,15416353118580146043,4536800497262339,11938141838127656976,6856410573357436005,10515922039381358114,12447963443636672157,11803033894820563660,436577339925381603,445688091106128703,859367227440431923,16443550501333708595,6072011396811599381,2662805171260576836,3959349317564510689,2166498575670774063,10733642568400433635,1386566089079497970,69937]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 9 = s21_d_7.length := rfl
def s21_d_8 : List (List Nat) := [[w0,w4,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 9) (nx := s21_x_7) (decHints s21_P 29 [2151871095308995045,15551280037185700033,14069434556797725]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 2920628923610441864
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s15_B s15_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[3,7,11,13],[0,1,2,4,5,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,128,2048,8192]
def s22_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [2272]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 1072669113217901280
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12249977906276641280,4,[2,4,1],true) := mkSlice (w := 9) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (723401728380766730,4,[3,4,1],false) := mkSlice (w := 1) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (1080880403494997760,3,[4,0,1],false) := mkSlice (w := 8) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (1085102592571150095,6,[3,4,0,1],false) := mkSlice (w := 0) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_13 : SliceProp true s23_R s23_T (71777214294589695,4,[2,0,4,1],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_14 : SliceProp true s23_R s23_T (281470681808895,4,[2,0,3,1],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_15 : SliceProp true s23_R s23_T (71776119077928960,3,[2,0,1],false) := mkSlice (w := 16) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_16 : SliceProp true s23_R s23_T (280375465148160,3,[2,0,1],false) := mkSlice (w := 8) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_17 : SliceProp true s23_R s23_T (1085086035472220160,3,[3,0,1],false) := mkSlice (w := 16) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(12249977906276641280,4,[2,4,1],true),(723401728380766730,4,[3,4,1],false),(6148820867675914240,4,[1,2,3],false),(3689348814741910323,6,[0,2,3,4],false),(4919131752989213764,4,[2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(18374966859414961920,6,[0,1,2,4],false),(1080880403494997760,3,[4,0,1],false),(6148914691236517205,5,[1,2,3,4],false),(2459565876494606882,5,[2,3,4],false),(6124988953138320640,4,[1,2,4],false),(12297829382473034410,7,[1,2,3,4],false),(1085102592571150095,6,[3,4,0,1],false),(71777214294589695,4,[2,0,4,1],false),(281470681808895,4,[2,0,3,1],false),(71776119077928960,3,[2,0,1],false),(280375465148160,3,[2,0,1],false),(1085086035472220160,3,[3,0,1],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_17
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2),(2,3,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(1,1,2),(2,4,3)]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[]),(3,[(0,2,3)]),(11,[]),(12,[]),(6,[(1,1,2)]),(13,[]),(14,[]),(15,[]),(11,[(1,0,1),(0,2,3)]),(12,[(2,0,3)]),(6,[(2,1,2)]),(16,[]),(12,[(0,0,1)]),(11,[(0,2,3),(2,4,1)]),(11,[(3,1,3),(3,4,2)]),(17,[]),(4,[(0,1,2)]),(11,[(3,1,2),(0,2,3)]),(11,[(0,2,3),(1,4,0)]),(6,[(1,1,3)]),(6,[(1,2,3)]),(11,[(0,2,3),(1,4,1)]),(12,[(2,2,3)]),(11,[(1,0,1)]),(5,[(1,1,2)]),(11,[(3,1,2)]),(3,[(3,1,2)]),(11,[(0,2,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[],[3]],[5,6,9,13,14,15,17,21,22,25,26,27],[1,4,10,11,12,16,18,19,20,24,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,64,512,8192,16384,32768,131072,2097152,4194304,33554432,67108864,134217728]
def s23_QM : List Nat := [2,16,1024,2048,4096,65536,262144,524288,1048576,16777216,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 40 40 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[3,6,15,4,5,17,10,11,14,9,1,2,18,19,13,40],[12,41,43,8,42,47,16,24,50,44,46,23,48,21,53,34],[0,7,49,20,22,45,55,25,26,27,28,29,30,31,32,33],[54,35,56,36,59,60,63,37,38,39,51,61,52,64]]
def s23_d_4 : List (List Nat) := [[w185,w22,w1,w3,w2],[w66,w0,w4,w186,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [92]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w187,w57,w4,w1,w3,w2],[w57,w4,w188,w1,w3,w2],[w66,w57,w4,w1,w53,w2],[w57,w4,w1,w3,w139,w2],[w185,w0,w4,w1,w3,w2],[w66,w0,w4,w186,w3,w2],[w0,w4,w1,w189,w53,w2],[w66,w140,w0,w4,w1,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 14 [8893226923216535738,440500]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 8 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w66,w57,w4,w1,w3,w2],[w57,w4,w1,w53,w3,w2],[w0,w4,w1,w280,w3,w2],[w0,w4,w1,w26,w53,w3,w2],[w0,w4,w1,w189,w3,w2],[w0,w281,w4,w1,w3,w2],[w66,w140,w0,w4,w1,w3,w2],[w141,w0,w4,w1,w53,w2],[w187,w0,w4,w1,w3,w2],[w0,w4,w188,w1,w3,w2],[w66,w0,w4,w1,w53,w2],[w0,w4,w1,w53,w3,w282,w2],[w0,w4,w1,w53,w3,w139,w2],[w0,w4,w1,w3,w139,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 8) (nx := s23_x_5) (decHints s23_P 299 [813931585801852521,6590907530026318859,809367014797175145,13668629065968892475,232103138860678768,4986430024440820226,1435299195603038644,232103133167950661,12691710834952581377,2177658206215582785,3463553103062762560,12874724306696080467,4922505037943478138,4263589778764282708,13043322377487891499,9902250423809168732,2689286835031519369,1251938512620405265,8618496967478231618,2094678688629173035,13066372078482076981,9910588025987744033,1315686272595210288,290]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 14 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w57,w4,w1,w3,w2],[w0,w4,w1,w26,w3,w2],[w141,w0,w4,w1,w3,w2],[w66,w0,w4,w1,w3,w2],[w0,w4,w1,w53,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 14) (nx := s23_x_6) (decHints s23_P 246 [14174926762577651848,6919511956962455732,7379260560038037200,16324987898889789032,3762708230008183605,7522818669273396020,158539350995437160,16590708880250712832,16234915141268151825,8206028127738180289,10030986075104127145,10035507273018515744,2166762092828141501,3110823088848283559,8206080878784422651,8482348984310426971,4747087681468990905,18232202122810302023,1093893891640591283,16220930990721266256,1472136195993390514,1]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 5 = s23_d_7.length := rfl
def s23_d_8 : List (List Nat) := [[w0,w4,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 5) (nx := s23_x_7) (decHints s23_P 29 [72627899903291880,13997885974201254043,1318577]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 3080509149960743616
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s24_B s15_B s15_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [64,128,512,2048,8192]
def s24_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1248]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 614917271139688448
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[13,19,23,27],[3,5,9,12,17,18,21,25,29,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8192,524288,8388608,134217728]
def s25_QM : List Nat := [8,32,512,4096,131072,262144,2097152,33554432,536870912,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 1023 4 10 1024 1074791425 1099511627775 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w0,w4,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [3296]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 11004713608083445944
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,16,32,128,2048,4096,32768]
def s26_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 845536742742946608
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (11574427654092267680,4,[3,4,1],true) := mkSlice (w := 5) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (9838263505978427528,4,[4,2,3],false) := mkSlice (w := 3) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (1085102592571150095,4,[4,0,3,1],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (71777214294589695,4,[4,0,2,1],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (5787213827046133840,3,[4,1,3],true) := mkSlice (w := 4) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (17361641481138401520,5,[4,3,1,0],true) := mkSlice (w := 4) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (18374966859414961920,5,[4,2,1,0],true) := mkSlice (w := 8) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (93823560602965,4,[2,3,1],false) := mkSlice (w := 0) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (6148914691236517205,7,[2,3,1,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (12297829382473034410,7,[1,4,2,3],false) := mkSlice (w := 1) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (187647121205930,4,[2,3,1],false) := mkSlice (w := 1) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (12249977906276641280,4,[2,4,1],true) := mkSlice (w := 9) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_17 : SliceProp true s27_R s27_T (6124988953138320640,3,[4,1,2],true) := mkSlice (w := 8) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(13889313184910721216,4,[0,3,4],false),(11574427654092267680,4,[3,4,1],true),(1229782938247303441,5,[2,3,4],false),(9838263505978427528,4,[4,2,3],false),(14699973487531969536,4,[0,2,4],false),(1085102592571150095,4,[4,0,3,1],false),(71777214294589695,4,[4,0,2,1],false),(2459565876494606882,5,[2,3,4],false),(5787213827046133840,3,[4,1,3],true),(17361641481138401520,5,[4,3,1,0],true),(18374966859414961920,5,[4,2,1,0],true),(93823560602965,4,[2,3,1],false),(6148914691236517205,7,[2,3,1,4],false),(12297829382473034410,7,[1,4,2,3],false),(14757395258967641292,5,[0,2,3,4],false),(187647121205930,4,[2,3,1],false),(12249977906276641280,4,[2,4,1],true),(6124988953138320640,3,[4,1,2],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_17
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[]),(7,[]),(2,[(0,0,1),(1,0,1)]),(1,[(3,0,2)]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(2,[(2,0,2)]),(14,[]),(2,[(1,0,2)]),(12,[(0,0,1),(1,4,2)]),(13,[(0,2,3),(1,4,0)]),(7,[(0,0,1)]),(13,[(0,2,3),(1,4,1)]),(12,[(0,0,1),(1,4,3)]),(12,[(0,0,1)]),(12,[(2,1,3),(0,4,0)]),(13,[(0,2,3),(2,4,1)]),(15,[]),(12,[(1,0,1),(0,0,1)]),(16,[]),(12,[(1,1,3),(0,0,1)]),(12,[(2,0,3),(0,0,1)]),(13,[(3,1,2),(0,2,3)]),(12,[(1,0,1),(2,4,3)]),(12,[(2,0,1),(1,4,3)]),(12,[(3,0,1),(2,0,3)]),(12,[(2,0,3),(1,1,3)]),(12,[(1,1,3),(0,4,0)]),(17,[]),(13,[(3,1,2),(3,4,3)]),(12,[(2,0,3),(3,4,1)]),(12,[(2,1,3),(3,4,0)]),(13,[(3,1,3),(3,4,2)]),(2,[(2,1,2),(3,3,0)]),(13,[(1,0,1)]),(13,[(0,2,3)]),(12,[(1,0,1)]),(12,[(2,0,1)]),(2,[(0,0,2)]),(12,[(2,0,3)]),(12,[(1,0,3)]),(13,[(3,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[2]],[4,5,8,9,12,13,14,15,16,17,19,20,21,23,24,25,27],[0,1,3,6,7,10,11,18,22,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,256,512,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,134217728]
def s27_QM : List Nat := [1,2,8,64,128,1024,2048,262144,4194304,67108864,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 53 53 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[12,7,13,14,0,18,1,5,15,4,16,30,3,6,8,53],[54,25,2,57,23,55,56,58,59,60,62,64,65,17,50,9],[61,24,68,63,20,28,66,35,46,52,11,19,75,26,27,29],[31,32,33,34,67,36,42,43,69,89,49,72,73,70,10,21],[22,80,85,86,37,38,39,40,41,44,45,90,47,48,93,94],[51,96,97,100,102,77,78,74,71]]
def s27_d_2 : List (List Nat) := [[w112,w20,w142],[w36,w283,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 2 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w60,w0,w190,w2],[w54,w60,w75,w0],[w113,w4,w20,w142],[w143,w112,w20,w2],[w54,w284,w20,w2],[w54,w112,w20,w2],[w36,w112,w20,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 2) (nx := s27_x_2) (decHints s27_P 3 [5983051]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 7 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w60,w75,w0,w41,w2],[w54,w60,w0,w20,w2],[w60,w191,w0,w3,w2],[w54,w0,w4,w20,w82],[w285,w0,w4,w20,w2],[w0,w4,w20,w190,w2],[w54,w75,w0,w4,w20],[w0,w4,w20,w2,w142],[w143,w113,w4,w20,w2],[w54,w286,w4,w20,w2],[w54,w287,w4,w20,w2],[w54,w113,w4,w20,w2],[w36,w113,w4,w20,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 7) (nx := s27_x_3) (decHints s27_P 14 [13018599527056890699,944010476474]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 13 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w0,w1,w85,w3,w2,w82],[w75,w0,w1,w85,w3,w2],[w60,w0,w1,w3,w2,w82],[w60,w75,w0,w1,w3,w2],[w60,w0,w20,w41,w2],[w60,w0,w20,w1,w2,w13],[w0,w4,w20,w41,w2,w82],[w75,w0,w4,w20,w41,w2],[w143,w0,w4,w20,w2],[w54,w0,w4,w20,w2],[w191,w0,w4,w20,w3,w2],[w0,w4,w20,w2,w16,w13],[w36,w0,w4,w20,w2,w13],[w36,w192,w0,w4,w20,w2],[w36,w288,w0,w4,w3,w2],[w0,w4,w193,w3,w2,w16],[w0,w4,w194,w3,w2,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 13) (nx := s27_x_4) (decHints s27_P 86 [4256666122440088443,5495593057203295153,14246094484798393463,14629658113686830151,8531097435584650059,39348518898845276,989584329460467300,3307154186411]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 17 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w43,w0,w4,w1,w3,w2],[w0,w4,w1,w3,w2,w89],[w0,w20,w1,w85,w3,w2],[w0,w1,w85,w3,w2],[w60,w0,w20,w1,w3,w2],[w0,w4,w20,w1,w3,w2,w82],[w0,w4,w1,w3,w2,w82],[w289,w0,w4,w1,w3,w2],[w75,w0,w4,w20,w1,w3,w2],[w0,w4,w20,w41,w2],[w0,w4,w20,w1,w2,w13],[w36,w0,w4,w20,w3,w2],[w54,w0,w4,w1,w3,w2],[w0,w4,w1,w3,w2,w51],[w36,w66,w0,w4,w3,w2],[w290,w0,w4,w1,w3,w2],[w0,w4,w1,w3,w2,w16,w13],[w36,w0,w4,w1,w3,w2,w13],[w0,w4,w193,w1,w3,w2],[w36,w0,w4,w1,w3,w184,w2],[w36,w0,w4,w1,w291,w3,w2],[w0,w4,w194,w1,w3,w2],[w36,w192,w0,w4,w1,w3,w2],[w0,w4,w1,w292,w2],[w0,w4,w195,w1,w3,w2],[w0,w4,w195,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 17) (nx := s27_x_5) (decHints s27_P 639 [1158922124424552888,10759577530614819073,12109477569562775552,1460456096959962024,13194268530819305488,10668917858598942641,10584685581076534388,12962800204499928900,6189105124942136033,13004518066010319198,1115550303005391634,11004910416684140949,13144719351121408468,13844823951302687412,11216400056086612406,194411386077779226,6275915247765647874,15193376215226455893,12394504976292106963,16592997700333188531,2180276914652996821,15812239459185722507,6704465187587362487,3613058554155633501,3099041700136509683,514016403749357426,308346864119830224,10208154624570128176,7205792534635041160,12734246933874476685,12153188447552326848,8104071558069852683,5392508401909506592,12135747729271816740,9763694176457098,7136848829855542322,793207146374265868,2045638016767627043,5839938339741939975,2340095004571244881,248457171061929922,14825128931825351695,16210514795529349288,9066510219608064887,13578412435421463047,2189701467626137142,3594538814793458144,3594077576761157643,3468337007700300043,806341291425014528,10511598390614209374,16293515349111988766,561]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 26 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w0,w4,w1,w26,w3,w2],[w47,w0,w4,w1,w3,w2],[w0,w4,w1,w3,w2,w81],[w140,w0,w4,w1,w3,w2],[w0,w4,w20,w1,w3,w2],[w0,w4,w1,w3,w41,w2],[w50,w0,w4,w1,w3,w2],[w0,w4,w293,w1,w3,w2],[w0,w4,w1,w3,w2,w16],[w36,w0,w4,w1,w3,w2],[w294,w0,w4,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 26) (nx := s27_x_6) (decHints s27_P 671 [1890282046744529121,16235781295813245806,3843018906539002119,11795350867414398293,2690089428377999898,18308070736794064213,290843783507032833,16280783000173559876,11797768674202883002,4986684484692827105,16222781236820771557,1520106823353610625,10760547932837315925,16433940215211511777,7529392157785546289,6919400975051238858,9063049389025927691,4990422796153304385,8883266986689773712,16968926449866121764,17079620262067962716,7062192566039150791,9268548900034190948,135703932278273696,1130966586430129409,7881312264389278,1320207880227562114,3612656705856367394,2172424285623904523,2594144535984611083,8102571674145428526,4235132092849004064,3906369102203599464,19475877921514339,2536437253014376404,3458888140163511075,7052670432950026291,9268549320882593582,1167632000629121184,5621404993233883216,157070866786680275,9494615692468039740,16965960376946868600,3458907386161864719,3906369102276867644,3189326991732389436,3719136567201285172,3037716556675232224,17302303261824460842,3666688734455267985,16191297309439472395,2175768714310459025,13282]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 11 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w0,w4,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 11) (nx := s27_x_7) (decHints s27_P 30 [13932752625509901032,15837906150301441040,18239510319884841487,146870016]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 7250906040436129792
def s28_R : List Nat := [0,1,2,3,4,5]
def s28_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,33,37),(3,16,24),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (225176545394688,4,[2,3,0],false) := mkSlice (w := 34) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (71777214294589695,6,[0,2,4,1,5],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (252645135,6,[4,0,1,3],false) := mkSlice (w := 0) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (13889313184910721216,6,[4,5,0,3],false) := mkSlice (w := 6) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (280375465082880,4,[2,1,0],false) := mkSlice (w := 40) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (361695345157406720,4,[1,3,5],false) := mkSlice (w := 16) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (263882790727680,4,[5,0,1],false) := mkSlice (w := 12) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (12297829382473034410,5,[2,4,5,1,3],false) := mkSlice (w := 1) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (264913582817280,4,[0,1,3],false) := mkSlice (w := 36) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (211930866303168,4,[5,0,3],false) := mkSlice (w := 6) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (14757395258967641292,7,[2,4,5,3,0],false) := mkSlice (w := 2) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (18374966859414961920,7,[2,4,5,1,0],false) := mkSlice (w := 8) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (361700864190383365,6,[1,3,4,5],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (5787213827046133840,6,[1,3,4,5],false) := mkSlice (w := 4) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_14 : SliceProp true s28_R s28_T (3689348814741910323,6,[0,2,4,3,5],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_15 : SliceProp true s28_R s28_T (17294086455919964160,6,[4,5,0,1],false) := mkSlice (w := 12) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_16 : SliceProp true s28_R s28_T (4042322160,6,[4,0,1,3],false) := mkSlice (w := 4) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_17 : SliceProp true s28_R s28_T (1085086035472220160,7,[1,3,5,0],false) := mkSlice (w := 16) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_18 : SliceProp true s28_R s28_T (17361376567555522560,7,[5,0,1,3],false) := mkSlice (w := 20) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_19 : SliceProp true s28_R s28_T (13889101254044418048,4,[0,3,5],true) := mkSlice (w := 22) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_20 : SliceProp true s28_R s28_T (5787125522518507520,4,[1,3,5],false) := mkSlice (w := 20) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_21 : SliceProp true s28_R s28_T (1085102592571150095,9,[4,1,3,5,0],false) := mkSlice (w := 0) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_22 : SliceProp true s28_R s28_T (17361641481138401520,9,[4,5,0,1,3],false) := mkSlice (w := 4) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_23 : SliceProp true s28_R s28_T (14757170078986272768,4,[2,3,0],false) := mkSlice (w := 50) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_24 : SliceProp true s28_R s28_T (17293822573129236480,4,[0,1,5],true) := mkSlice (w := 28) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_25 : SliceProp true s28_R s28_T (252641280,5,[0,1,3],false) := mkSlice (w := 16) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_26 : SliceProp true s28_R s28_T (281470681808895,6,[5,2,1,3,0],false) := mkSlice (w := 0) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_27 : SliceProp true s28_R s28_T (18446462603027742720,9,[2,5,1,3,0],false) := mkSlice (w := 16) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_28 : SliceProp true s28_R s28_T (18374686479671623680,4,[2,1,0],false) := mkSlice (w := 56) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_29 : SliceProp true s28_R s28_T (4042260480,5,[0,1,3],false) := mkSlice (w := 20) s28_B s7_B s7_L (by decide +kernel)
def s28_Z : List SliceD := [(225176545394688,4,[2,3,0],false),(71777214294589695,6,[0,2,4,1,5],false),(252645135,6,[4,0,1,3],false),(13889313184910721216,6,[4,5,0,3],false),(280375465082880,4,[2,1,0],false),(361695345157406720,4,[1,3,5],false),(263882790727680,4,[5,0,1],false),(12297829382473034410,5,[2,4,5,1,3],false),(264913582817280,4,[0,1,3],false),(211930866303168,4,[5,0,3],false),(14757395258967641292,7,[2,4,5,3,0],false),(18374966859414961920,7,[2,4,5,1,0],false),(361700864190383365,6,[1,3,4,5],false),(5787213827046133840,6,[1,3,4,5],false),(3689348814741910323,6,[0,2,4,3,5],false),(17294086455919964160,6,[4,5,0,1],false),(4042322160,6,[4,0,1,3],false),(1085086035472220160,7,[1,3,5,0],false),(17361376567555522560,7,[5,0,1,3],false),(13889101254044418048,4,[0,3,5],true),(5787125522518507520,4,[1,3,5],false),(1085102592571150095,9,[4,1,3,5,0],false),(17361641481138401520,9,[4,5,0,1,3],false),(14757170078986272768,4,[2,3,0],false),(17293822573129236480,4,[0,1,5],true),(252641280,5,[0,1,3],false),(281470681808895,6,[5,2,1,3,0],false),(18446462603027742720,9,[2,5,1,3,0],false),(18374686479671623680,4,[2,1,0],false),(4042260480,5,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_29
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[(1,0,3),(0,0,1)]),(2,[]),(3,[]),(4,[(0,0,2)]),(5,[]),(6,[]),(2,[(1,2,3),(0,2,3)]),(3,[(1,1,2),(2,4,3)]),(0,[]),(7,[(0,3,4)]),(8,[(0,1,2)]),(8,[]),(9,[]),(10,[]),(11,[(0,3,4),(3,5,2)]),(12,[(1,0,1),(0,0,1)]),(13,[(0,0,1),(1,0,1)]),(3,[(1,2,3)]),(14,[(1,0,3),(0,0,1)]),(15,[(3,2,3)]),(16,[(0,2,3),(1,2,3)]),(4,[]),(2,[(3,1,3),(3,4,2)]),(12,[(0,0,1)]),(12,[]),(15,[]),(0,[(2,0,1)]),(17,[]),(14,[(3,0,3)]),(2,[(2,1,2),(3,4,3)]),(3,[(2,1,3)]),(18,[]),(18,[(3,1,3),(0,4,2)]),(17,[(2,0,3),(0,4,1)]),(1,[(2,2,4)]),(3,[(3,2,3)]),(18,[(3,1,3),(3,4,2)]),(17,[(2,1,3),(3,4,0)]),(19,[]),(15,[(1,2,3)]),(11,[]),(1,[(3,0,3)]),(10,[(1,3,4)]),(10,[(3,3,4)]),(15,[(3,1,3)]),(20,[]),(18,[(3,1,2),(0,2,3)]),(17,[(2,0,3),(0,0,1)]),(21,[]),(22,[]),(14,[(2,3,4)]),(21,[(0,1,2),(1,1,2)]),(3,[(0,1,2)]),(23,[]),(0,[(1,0,1)]),(12,[(3,1,3),(3,4,0)]),(12,[(3,0,3),(3,4,1)]),(16,[]),(0,[(3,0,2)]),(3,[(2,1,2)]),(2,[(0,2,3)]),(11,[(2,3,4)]),(17,[(0,0,1),(1,0,1)]),(13,[(0,0,1)]),(18,[(0,2,3),(1,4,1)]),(17,[(0,0,1),(1,4,3)]),(14,[(1,2,4)]),(1,[(1,2,4)]),(3,[(2,2,3)]),(14,[(1,0,3)]),(11,[(0,3,4)]),(1,[(1,3,4)]),(13,[]),(1,[(2,3,4)]),(14,[(1,3,4)]),(14,[(2,2,4)]),(19,[(3,1,2)]),(14,[(0,0,1)]),(14,[(0,1,4)]),(14,[(2,3,4),(1,5,0)]),(4,[(2,0,1)]),(24,[]),(2,[(2,2,3),(1,4,1)]),(25,[]),(2,[(1,1,2)]),(26,[]),(13,[(2,2,3)]),(12,[(2,2,3)]),(27,[(2,2,4),(3,5,3)]),(12,[(0,1,3),(3,4,2)]),(1,[]),(2,[(0,1,2)]),(27,[]),(14,[]),(12,[(1,0,3)]),(12,[(2,1,3)]),(7,[]),(13,[(2,1,3)]),(12,[(3,1,3)]),(12,[(3,1,3),(3,4,2)]),(11,[(1,3,4)]),(11,[(3,3,4)]),(27,[(0,2,3),(1,5,4)]),(2,[(1,1,3)]),(12,[(2,0,1)]),(13,[(2,0,1)]),(2,[(3,1,2)]),(1,[(1,0,3)]),(27,[(2,3,4),(0,5,2)]),(12,[(1,0,1)]),(2,[(3,1,2),(1,4,3)]),(2,[(3,1,3)]),(10,[(2,3,4)]),(22,[(3,2,4),(3,5,3)]),(27,[(2,3,4),(3,5,2)]),(16,[(3,1,2),(3,4,3)]),(2,[(3,1,2),(3,4,3)]),(2,[(2,1,2)]),(25,[(3,0,2),(3,3,1)]),(12,[(0,1,3)]),(27,[(2,2,4),(0,2,3)]),(16,[(3,1,2)]),(12,[(2,1,3),(1,4,0)]),(12,[(3,1,3),(1,4,0)]),(21,[(0,1,2)]),(2,[(1,2,3)]),(21,[(2,1,2),(1,5,4)]),(28,[]),(2,[(2,2,3)]),(15,[(2,1,2)]),(16,[(0,2,3)]),(21,[(0,1,2),(1,5,4)]),(3,[(0,2,3)]),(15,[(0,2,3)]),(12,[(3,0,3)]),(2,[(2,1,3)]),(25,[(1,0,1)]),(25,[(2,0,2)]),(25,[(3,0,2)]),(27,[(0,3,4),(3,5,2)]),(13,[(0,1,3)]),(12,[(1,1,3)]),(12,[(2,0,3)]),(12,[(0,0,3)]),(10,[(0,3,4)]),(25,[(0,0,1)]),(27,[(2,2,4)]),(27,[(1,2,4),(1,3,4)]),(21,[(2,1,4),(1,2,4)]),(27,[(2,2,4),(1,3,4)]),(21,[(2,1,3),(1,5,4)]),(21,[(0,1,2),(1,2,4)]),(27,[(0,2,3),(1,3,4)]),(21,[(1,2,4),(0,5,1)]),(27,[(1,3,4),(0,5,2)]),(21,[(1,1,4),(2,5,3)]),(15,[(0,1,3)]),(21,[(2,0,3),(1,1,4)]),(27,[(3,2,4),(1,5,3)]),(27,[(3,3,4),(3,5,2)]),(21,[(2,1,4),(0,5,2)]),(22,[(0,3,4),(2,5,2)]),(21,[(2,1,4),(1,5,2)]),(27,[(2,2,4),(1,5,3)]),(22,[(3,2,3),(3,5,4)]),(21,[(2,1,4),(3,5,2)]),(12,[(3,0,1)]),(21,[(2,2,4),(3,5,1)]),(21,[(2,1,4),(1,5,3)]),(22,[(3,2,3),(1,5,1)]),(21,[(2,1,4),(2,5,3)]),(27,[(2,2,4),(2,3,4)]),(21,[(2,1,4),(1,3,4)]),(21,[(2,1,4),(0,1,2)]),(22,[(3,2,3),(0,3,4)]),(21,[(2,1,2),(2,2,4)]),(27,[(2,2,3),(2,3,4)]),(21,[(1,2,3),(2,1,4)]),(22,[(3,1,3),(3,2,4)]),(21,[(2,1,3),(2,2,4)]),(25,[(3,0,1)]),(22,[(3,2,3),(2,0,1)]),(21,[(2,1,4),(2,0,3)]),(27,[(0,2,4)]),(27,[(0,2,3)]),(21,[(1,1,2)]),(21,[(2,1,2)]),(21,[(0,1,2),(1,3,4)]),(22,[(0,3,4),(1,1,2)]),(21,[(1,3,4),(0,5,1)]),(22,[(1,1,2),(0,5,3)]),(21,[(2,0,3),(1,3,4)]),(22,[(0,3,4),(1,5,2)]),(27,[(0,2,3),(3,5,4)]),(21,[(0,1,2),(1,5,3)]),(22,[(0,3,4),(1,5,1)]),(27,[(0,2,3),(1,5,1)]),(21,[(0,1,2),(2,5,3)]),(25,[(0,1,2)]),(27,[(0,2,3),(3,5,1)]),(27,[(0,2,3),(1,2,3)]),(21,[(0,1,2),(1,2,3)]),(21,[(2,1,3),(0,1,2)]),(22,[(3,1,3),(0,3,4)]),(22,[(0,3,4),(2,0,1)]),(21,[(0,1,2),(2,0,3)]),(21,[(1,1,2),(2,5,4)]),(27,[(1,2,3),(2,5,4)]),(21,[(1,1,2),(2,5,3)]),(21,[(2,0,3),(1,1,2)]),(27,[(2,2,3),(1,5,4)]),(21,[(2,1,2),(1,5,3)]),(21,[(2,1,3),(3,1,2)]),(21,[(2,0,3),(2,1,2)]),(21,[(1,1,3),(2,5,4)]),(27,[(1,1,2),(2,5,4)]),(21,[(1,2,3),(0,5,1)]),(22,[(3,1,3),(1,5,2)]),(27,[(3,1,2),(1,5,4)]),(21,[(2,2,3),(3,5,1)]),(22,[(3,1,4),(3,5,3)]),(21,[(2,1,3),(2,0,3)]),(29,[]),(27,[(1,1,4)]),(27,[(3,1,4)]),(27,[(1,1,2)]),(27,[(3,1,3)]),(21,[(2,1,4)]),(21,[(1,1,4)]),(27,[(1,2,4)]),(27,[(3,3,4)]),(22,[(3,2,3)]),(21,[(1,3,4)]),(22,[(1,1,2)]),(22,[(0,3,4)]),(27,[(1,2,3)]),(27,[(2,2,3)]),(21,[(2,1,3)]),(21,[(1,1,3)]),(22,[(3,1,3)]),(27,[(3,1,2)]),(22,[(2,0,1)]),(21,[(2,0,3)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[],[1,2,1]],[17,18,19,21,22,23,24,25,26,28,29,30,37,39,42,45,46,55,61,62],[1,2,3,4,5,6,7,9,10,11,12,13,14,16,20,27,31,33,34,35,36,38,40,41,43,44,47,49,51,52,54,56,57,60,63])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [131072,262144,524288,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,1073741824,137438953472,549755813888,4398046511104,35184372088832,70368744177664,36028797018963968,2305843009213693952,4611686018427387904]
def s28_QM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,65536,1048576,134217728,2147483648,8589934592,17179869184,34359738368,68719476736,274877906944,1099511627776,2199023255552,8796093022208,17592186044416,140737488355328,562949953421312,2251799813685248,4503599627370496,18014398509481984,72057594037927936,144115188075855872,1152921504606846976,9223372036854775808]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 244 244 34359738367 20 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824,32]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[9,94,25,2,13,14,41,84,22,3,6,91,26,5,86,49],[97,50,93,73,39,24,12,10,28,32,7,61,76,16,62,107],[88,58,105,42,43,82,92,125,46,54,99,20,44,101,132,147],[185,70,143,85,103,110,0,52,29,31,64,120,71,253,11,35],[60,245,57,74,121,246,248,115,144,151,249,75,250,252,304,306],[129,142,247,251,254,255,257,262,277,284,287,288,289,296,298,302],[308,325,343,113,126,186,187,223,244,4,18,256,259,264,53,279],[285,294,297,300,301,303,69,305,310,318,322,324,327,339,109,128],[184,193,355,258,261,265,373,267,272,273,274,276,283,286,67,335],[338,348,349,89,114,127,131,135,161,168,263,372,270,275,280,291],[295,307,311,312,317,323,326,328,329,330,332,333,334,336,337,340],[341,342,345,346,347,350,104,112,130,365,368,370,377,136,228,233],[238,19,23,27,260,371,375,271,278,281,290,292,299,309,313,314],[316,319,320,321,331,344,87,90,95,100,102,266,268,459,116,122],[124,352,354,361,384,394,404,406,351,415,380,426,165,181,182,183],[194,199,205,206,218,224,15,356,30,36,40,269,51,56,282,293],[83,96,106,117,353,357,360,362,364,366,369]]
def s28_d_3 : List (List Nat) := [[w12,w196,w19,w21],[w70,w45,w6,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 2 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w12,w196,w19,w2,w5],[w12,w70,w6,w19,w21],[w295,w40,w0,w2,w5],[w197,w45,w6,w2,w5],[w29,w0,w83,w1,w21],[w23,w29,w18,w1,w21],[w18,w198,w0,w6,w21],[w18,w70,w0,w6,w21],[w70,w45,w6,w2,w5],[w14,w45,w6,w5,w21],[w8,w14,w45,w6,w5],[w25,w70,w0,w6,w21],[w91,w92,w6,w2,w5],[w296,w0,w6,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 2) (nx := s28_x_3) (decHints s28_P 4 [988107963695]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 14 = s28_d_4.length := rfl
def s28_d_5_0 : List (List Nat) := [[w12,w70,w6,w19,w2,w5],[w12,w14,w6,w19,w5,w21],[w8,w12,w14,w6,w19,w5],[w61,w0,w114,w3,w2,w5],[w61,w29,w0,w1,w3,w21],[w8,w297,w0,w6,w3,w5],[w8,w0,w298,w4,w3,w5],[w8,w55,w144,w4,w3,w5],[w8,w0,w4,w299,w3,w5],[w8,w300,w0,w4,w3,w5],[w8,w55,w0,w4,w115,w3],[w8,w301,w0,w4,w3,w5],[w8,w55,w145,w4,w3,w5],[w8,w27,w0,w4,w302,w3],[w8,w27,w144,w4,w3,w5],[w8,w27,w0,w4,w115,w3],[w8,w27,w145,w4,w3,w5],[w12,w303,w0,w6,w2,w5],[w40,w0,w6,w199,w2,w5],[w40,w0,w200,w6,w2,w5],[w40,w14,w0,w6,w2,w5],[w37,w40,w0,w6,w2,w5],[w12,w304,w0,w6,w2,w5],[w305,w33,w0,w6,w2,w5],[w8,w306,w0,w6,w4,w5],[w8,w12,w144,w6,w3,w5],[w8,w307,w12,w0,w3,w5],[w8,w12,w0,w6,w115,w3],[w8,w308,w0,w6,w3,w5],[w8,w12,w145,w6,w3,w5],[w8,w12,w0,w309,w3,w5],[w310,w0,w6,w1,w2,w5],[w46,w0,w6,w116,w1,w2],[w0,w311,w6,w1,w2,w5],[w62,w45,w6,w1,w2,w5],[w25,w197,w0,w6,w2,w5],[w63,w201,w4,w3,w2,w5],[w312,w0,w6,w1,w2,w5],[w313,w0,w6,w1,w2,w5],[w25,w314,w0,w6,w2,w5],[w18,w6,w15,w49,w2,w5],[w18,w6,w15,w1,w5,w21],[w8,w18,w6,w15,w1,w5],[w93,w0,w6,w49,w2,w5],[w93,w0,w6,w1,w5,w21],[w8,w93,w0,w6,w1,w5],[w315,w0,w6,w17,w2,w5],[w91,w4,w15,w2,w5,w67],[w8,w201,w4,w15,w3,w5],[w8,w0,w4,w15,w316,w3],[w8,w91,w4,w15,w3,w5],[w94,w317,w0,w4,w3,w2],[w94,w8,w0,w4,w117,w3],[w8,w0,w4,w318,w3,w5],[w8,w0,w4,w15,w115,w3],[w8,w0,w4,w319,w3,w5],[w23,w118,w1,w17,w2,w5],[w29,w0,w83,w1,w2,w5],[w23,w0,w202,w1,w2,w5],[w23,w29,w18,w1,w2,w5],[w23,w29,w0,w1,w17,w21],[w0,w6,w83,w1,w5,w21],[w8,w0,w6,w83,w1,w5],[w23,w18,w6,w1,w5,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 14) (nx := s28_x_4) (decHints s28_P 39 [1007634303187410223,3162364481096356624,12718180702729928634,917524565841686780,1130683949778668303,252686591]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1 : List (List Nat) := [[w8,w23,w18,w6,w1,w5],[w320,w0,w6,w1,w2,w5],[w23,w146,w1,w3,w2,w5],[w321,w0,w6,w1,w2,w5],[w29,w18,w0,w6,w1,w21],[w29,w0,w92,w6,w1,w2],[w46,w322,w0,w6,w1,w2],[w18,w0,w6,w323,w2,w5],[w18,w198,w0,w6,w2,w5],[w18,w119,w0,w6,w5,w21],[w8,w18,w119,w0,w6,w5],[w18,w0,w6,w114,w2,w5],[w18,w70,w0,w6,w2,w5],[w18,w14,w0,w6,w5,w21],[w8,w18,w14,w0,w6,w5],[w18,w0,w6,w324,w2,w5],[w42,w18,w0,w6,w5,w21],[w8,w42,w18,w0,w6,w5],[w18,w0,w6,w325,w2,w5],[w18,w0,w6,w326,w2,w5],[w25,w14,w45,w6,w2,w5],[w25,w0,w327,w6,w2,w5],[w14,w45,w6,w2,w5],[w0,w45,w6,w49,w2,w5],[w0,w45,w6,w1,w5,w21],[w8,w0,w45,w6,w1,w5],[w25,w0,w6,w328,w2,w5],[w25,w203,w14,w6,w2,w5],[w14,w0,w329,w6,w2,w5],[w330,w14,w0,w6,w2,w5],[w25,w70,w0,w6,w2,w5],[w25,w14,w0,w6,w5,w21],[w8,w25,w14,w0,w6,w5],[w331,w25,w0,w6,w2,w5],[w332,w0,w6,w1,w2,w5],[w42,w0,w92,w6,w2,w5],[w333,w0,w6,w2,w5],[w46,w0,w6,w114,w2,w5],[w46,w91,w0,w6,w2,w5],[w8,w0,w6,w114,w17,w5],[w8,w91,w0,w6,w17,w5],[w14,w146,w6,w3,w2,w5],[w334,w0,w6,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 14) (nx := s28_x_4) (decHints s28_P 63 [18139368725965115220,14495981027913706540,1005571503963094418,10333787243061980177,8212629621848371702,1012689318887617295,657422131635810847,13689731204205526987,18087569981261675453,251]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := (s28_d_5_0 ++ s28_d_5_1)
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append s28_l_5_0 s28_l_5_1)
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 107 = s28_d_5.length := by decide +kernel
def s28_d_6_0 : List (List Nat) := [[w335,w204,w0,w1,w3,w2,w5],[w0,w6,w22,w1,w19,w5,w21],[w8,w0,w6,w22,w1,w19,w5],[w0,w76,w22,w1,w3,w5,w21],[w8,w0,w76,w22,w1,w3,w5],[w27,w0,w22,w1,w3,w5,w21],[w8,w27,w0,w22,w1,w3,w5],[w12,w14,w6,w19,w2,w5],[w12,w0,w6,w1,w19,w5,w21],[w8,w12,w0,w6,w1,w19,w5],[w8,w12,w14,w4,w3,w19,w5],[w120,w0,w336,w1,w3,w2,w5],[w337,w0,w4,w1,w3,w2,w5],[w0,w4,w95,w1,w19,w2,w5],[w61,w0,w15,w1,w3,w2,w5],[w338,w61,w0,w6,w3,w2,w5],[w61,w14,w0,w6,w3,w2,w5],[w61,w29,w0,w1,w3,w2,w5],[w61,w0,w6,w49,w3,w2,w5],[w61,w0,w6,w1,w3,w5,w21],[w8,w61,w0,w6,w1,w3,w5],[w29,w0,w6,w4,w1,w19,w21],[w8,w14,w0,w6,w4,w19,w5],[w8,w42,w0,w6,w4,w19,w5],[w8,w14,w0,w76,w4,w3,w5],[w121,w8,w14,w0,w4,w3],[w0,w96,w147,w1,w2,w5],[w8,w55,w0,w4,w122,w3,w5],[w8,w55,w0,w4,w123,w3,w5],[w8,w55,w14,w0,w4,w3,w5],[w8,w37,w55,w0,w4,w3,w5],[w8,w55,w0,w4,w49,w3,w5],[w8,w124,w55,w0,w4,w3,w5],[w205,w0,w148,w1,w3,w2,w5],[w8,w97,w0,w4,w148,w3,w5],[w206,w0,w84,w4,w1,w3,w5],[w8,w27,w0,w4,w339,w3,w5],[w8,w27,w97,w0,w4,w3,w5],[w27,w14,w4,w3,w2,w5,w68],[w27,w98,w0,w4,w1,w3,w5],[w8,w27,w0,w4,w122,w3,w5],[w8,w27,w0,w4,w123,w3,w5],[w8,w27,w14,w0,w4,w3,w5],[w8,w37,w27,w0,w4,w3,w5],[w8,w27,w0,w4,w49,w3,w5],[w8,w124,w27,w0,w4,w3,w5],[w97,w0,w340,w4,w3,w2,w5],[w14,w0,w207,w3,w2,w5],[w341,w0,w125,w4,w1,w2,w5],[w12,w33,w0,w6,w1,w5,w21],[w8,w12,w33,w0,w6,w1,w5],[w12,w14,w6,w3,w2,w5,w68],[w63,w12,w0,w1,w3,w2,w5],[w12,w98,w0,w6,w1,w3,w5],[w12,w0,w95,w1,w3,w2,w5],[w12,w342,w0,w1,w3,w2,w5],[w12,w14,w0,w6,w2,w5,w67],[w40,w0,w6,w1,w2,w5],[w12,w77,w6,w1,w2,w5],[w56,w33,w14,w0,w6,w2,w5],[w56,w37,w33,w0,w6,w2,w5],[w8,w12,w0,w6,w122,w3,w5],[w8,w12,w0,w6,w123,w3,w5],[w8,w12,w14,w0,w6,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_0 : LevelN true s28_T 6 s28_d_6_0 := levelStep_fast (nl := 107) (nx := s28_x_5) (decHints s28_P 183 [10532438175131927621,18243988690704230649,11598475194985090408,1099055279638639659,17949971087178292186,10596883015898554225,5336708317072109812,16481973814247879869,17139571931244061427,2300035447850393069,10516484718528332273,2453881519919407327,17488620694915693087,2368633895714209713,13517824902601175813,5823403581149780798,978672824905081528,4568414695301548117,13597864674787632370,10127693735284973068,16126181878966126784,15916561867800378656,13016576200536992655,659362]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_1 : List (List Nat) := [[w8,w37,w12,w0,w6,w3,w5],[w8,w12,w0,w6,w49,w3,w5],[w8,w124,w12,w0,w6,w3,w5],[w12,w149,w0,w1,w3,w5,w21],[w8,w12,w149,w0,w1,w3,w5],[w8,w11,w33,w97,w0,w4,w5],[w8,w11,w33,w14,w0,w4,w5],[w97,w0,w126,w4,w3,w2,w5],[w14,w0,w126,w4,w3,w2,w5],[w343,w0,w126,w4,w3,w2,w5],[w40,w0,w4,w344,w3,w2,w5],[w40,w0,w345,w4,w3,w2,w5],[w40,w0,w4,w199,w3,w2,w5],[w40,w0,w200,w4,w3,w2,w5],[w40,w14,w0,w4,w3,w2,w5],[w37,w40,w0,w4,w3,w2,w5],[w0,w6,w116,w1,w17,w2,w5],[w208,w0,w6,w1,w2,w5],[w25,w62,w0,w6,w1,w2,w5],[w46,w62,w0,w6,w1,w2],[w63,w0,w4,w209,w3,w2,w5],[w42,w63,w0,w4,w3,w2,w5],[w346,w63,w0,w4,w3,w2,w5],[w347,w63,w0,w4,w3,w2,w5],[w63,w14,w0,w4,w3,w2,w5],[w37,w63,w0,w4,w3,w2,w5],[w0,w6,w95,w1,w17,w2,w5],[w210,w0,w6,w1,w2,w5],[w25,w32,w0,w6,w1,w2,w5],[w0,w4,w15,w1,w3,w71,w21],[w0,w150,w4,w15,w1,w3,w5],[w29,w0,w4,w15,w1,w3,w21],[w14,w0,w6,w15,w17,w2,w5],[w18,w6,w15,w1,w2,w5],[w0,w6,w117,w15,w17,w2,w5],[w93,w0,w6,w1,w2,w5],[w0,w6,w15,w49,w17,w2,w5],[w0,w6,w15,w1,w211,w2,w5],[w46,w0,w6,w15,w1,w2,w5],[w0,w6,w15,w1,w17,w5,w21],[w8,w0,w6,w15,w1,w17,w5],[w64,w6,w15,w1,w3,w2,w5],[w42,w0,w4,w15,w2,w5,w67],[w348,w0,w6,w1,w3,w2,w5],[w8,w0,w4,w15,w209,w3,w5],[w8,w42,w0,w4,w15,w3,w5],[w349,w0,w4,w15,w1,w3,w5],[w8,w0,w4,w212,w15,w1,w3],[w94,w0,w4,w117,w3,w2,w5],[w94,w8,w0,w4,w15,w1,w3],[w8,w0,w4,w15,w122,w3,w5],[w8,w0,w4,w15,w123,w3,w5],[w8,w14,w0,w4,w15,w3,w5],[w8,w37,w0,w4,w15,w3,w5],[w8,w0,w4,w117,w15,w3,w5],[w8,w350,w0,w4,w15,w3,w5],[w8,w0,w4,w15,w49,w3,w5],[w8,w124,w0,w4,w15,w3,w5],[w23,w127,w4,w1,w3,w2,w5],[w23,w0,w4,w1,w3,w71,w21],[w23,w118,w4,w1,w3,w2,w5],[w23,w0,w150,w4,w1,w3,w5],[w23,w29,w0,w1,w17,w2,w5],[w23,w29,w0,w4,w1,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_1 : LevelN true s28_T 6 s28_d_6_1 := levelStep_fast (nl := 107) (nx := s28_x_5) (decHints s28_P 305 [3166608856122457871,5752486716749423375,5434520537644463358,13164531108612348699,13399887554150079732,11300316857484780532,4550591402775357173,3185156279829283523,10682495376915821024,18088130525712286875,17294737341549854715,16084317358417247027,17778117385043359536,10498857526541881132,13535880077081260255,10330371008337877814,1151607884178501646,17429206602804563893,885433825964756796,13387809075605455803,14749812957669543100,6052609071863609544,2146875681615426143,10127693734792711115,16005532423503937311,11213735335571355900,6048610962843081540,3406123358560929019,867495000260743089,3808747812980223211,8019782202573994127,4519150824067375861,17446869305131224496,13172380401114264370,4674459043603156475,6848762031438954162,318694012032912883,9448450812411115839,52364995]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_2 : List (List Nat) := [[w0,w6,w83,w1,w2,w5],[w23,w18,w6,w1,w2,w5],[w23,w0,w6,w1,w211,w2,w5],[w46,w23,w0,w6,w1,w2,w5],[w23,w0,w6,w1,w17,w5,w21],[w8,w23,w0,w6,w1,w17,w5],[w0,w6,w4,w351,w1,w2,w5],[w23,w64,w6,w1,w3,w2,w5],[w23,w128,w0,w1,w3,w2,w5],[w42,w127,w0,w4,w3,w2,w5],[w0,w118,w6,w1,w17,w2,w5],[w0,w6,w202,w1,w2,w5],[w29,w18,w0,w6,w1,w2,w5],[w46,w29,w0,w6,w1,w2],[w29,w0,w6,w1,w17,w21],[w18,w0,w6,w83,w1,w2,w5],[w18,w119,w0,w6,w2,w5],[w18,w0,w213,w6,w1,w2,w5],[w18,w14,w0,w6,w2,w5],[w42,w18,w0,w6,w2,w5],[w18,w0,w6,w49,w2,w5],[w18,w0,w6,w1,w5,w21],[w8,w18,w0,w6,w1,w5],[w352,w25,w0,w6,w1,w2,w5],[w25,w0,w45,w6,w1,w2,w5],[w0,w45,w6,w1,w2,w5],[w93,w25,w0,w6,w1,w2,w5],[w25,w203,w0,w6,w1,w2,w5],[w353,w25,w0,w6,w1,w2,w5],[w25,w0,w6,w354,w1,w2,w5],[w25,w14,w0,w6,w2,w5],[w25,w0,w6,w49,w2,w5],[w25,w0,w6,w1,w5,w21],[w8,w25,w0,w6,w1,w5],[w0,w92,w6,w1,w2,w5],[w46,w14,w0,w6,w2,w5],[w46,w42,w0,w6,w2,w5],[w8,w14,w0,w6,w17,w5],[w8,w42,w0,w6,w17,w5],[w64,w355,w0,w6,w3,w2,w5],[w64,w214,w0,w6,w1,w2,w5],[w64,w14,w0,w6,w3,w2,w5],[w42,w64,w0,w6,w3,w2,w5],[w0,w146,w6,w1,w3,w2,w5],[w356,w128,w0,w6,w3,w2,w5],[w128,w14,w0,w6,w3,w2,w5],[w14,w0,w69,w6,w3,w2,w5],[w37,w0,w69,w6,w3,w2,w5],[w357,w0,w69,w6,w3,w2,w5],[w215,w0,w69,w6,w3,w2,w5],[w8,w18,w119,w0,w4,w3,w5],[w8,w18,w14,w0,w4,w3,w5],[w8,w14,w0,w72,w4,w3,w5],[w8,w14,w72,w4,w3,w5],[w8,w358,w0,w72,w4,w3,w5],[w11,w14,w0,w77,w4,w2,w5],[w11,w216,w0,w77,w4,w2,w5],[w359,w360,w0,w4,w3,w2,w5],[w217,w216,w0,w4,w3,w2,w5],[w215,w361,w0,w4,w3,w2,w5],[w8,w0,w69,w4,w49,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_2 : LevelN true s28_T 6 s28_d_6_2 := levelStep_fast (nl := 107) (nx := s28_x_5) (decHints s28_P 577 [10145374299118472395,3170609096457535246,14632466580253178687,14036382807092898972,3415693616157552872,3024646853501324789,4559044767769117424,3405271416413579004,13310460028771457109,9294503416111530996,18361192034896491567,2163227897501966464,17335468339699169135,12682200254150897571,16118643573221509631,14965738617215975134,955009390970363649,5621442292434864239,14491841098932013964,11082159411239329426,3227772457126146527,16810170682781727087,7636306973718000322,14750488126566640684,1021209967320861170,17602539911782542489,10821873896161218352,3184311892121350857,1508955250080367660,3441863096116767788,17672014552857246128,9723277032547721062,4943631056674790299,17464678859018531871,11284965560033427282,15482453895539355595,13659150548198284470,17786632495033005404,1727443852260740505,5309824981006236875,14692708720592810623,1007007360155751519,2663139500292628452,1094649171276330111,17585982046901109827,18405930859464966367,16839609486430716930,16839130097665455601,19161122558660160,364211044887053439,14627705539838069707,14649862418398492287,16157209514696725765,14685108068279106513,2232509921176632827,8286538716642262461,18426922387581760271,1117159953589311879,13366477652346519480,12989647910991756111,13813743335109242447,14691586084098682703,4545554730804427094,17975548913659508221,17055620788848937776,13973249026993074608,16135177719110236842,15123293189328452400,4952632287247264696,2184]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6 : List (List Nat) := (s28_d_6_0 ++ (s28_d_6_1 ++ s28_d_6_2))
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := (LevelN_append s28_l_6_0 (LevelN_append s28_l_6_1 s28_l_6_2))
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 189 = s28_d_6.length := by decide +kernel
def s28_d_7_0 : List (List Nat) := [[w8,w218,w0,w4,w1,w3,w5],[w151,w24,w0,w4,w1,w3,w5],[w362,w0,w4,w1,w3,w2,w5],[w363,w0,w4,w1,w3,w2,w5],[w24,w77,w4,w1,w3,w2,w5],[w204,w0,w4,w1,w3,w2,w5],[w24,w0,w4,w1,w219,w3,w5],[w0,w6,w22,w1,w19,w2,w5],[w0,w76,w22,w1,w3,w2,w5],[w8,w0,w4,w22,w1,w3,w19,w5],[w27,w0,w22,w1,w3,w2,w5],[w12,w0,w6,w1,w19,w2,w5],[w8,w12,w0,w4,w1,w3,w19,w5],[w120,w0,w22,w1,w3,w2,w5],[w120,w0,w4,w1,w3,w19,w2,w5],[w32,w0,w6,w4,w1,w19,w2,w5],[w32,w0,w76,w4,w1,w3,w2,w5],[w121,w32,w0,w4,w1,w3,w2],[w0,w6,w4,w15,w1,w19,w2,w5],[w61,w0,w6,w1,w3,w2,w5],[w29,w0,w6,w4,w1,w19,w2,w5],[w8,w0,w6,w4,w1,w19,w5],[w8,w0,w76,w4,w1,w3,w5],[w121,w8,w0,w4,w1,w3],[w0,w96,w22,w1,w3,w2,w5],[w0,w364,w4,w1,w3,w2,w5],[w8,w0,w4,w1,w101,w5],[w78,w0,w4,w147,w1,w2,w5],[w8,w0,w129,w4,w1,w3,w5],[w365,w0,w4,w147,w1,w2,w5],[w8,w0,w129,w1,w3,w5],[w366,w0,w4,w1,w3,w2,w5],[w7,w0,w220,w4,w1,w2,w5],[w8,w55,w0,w4,w1,w3,w5],[w0,w125,w4,w148,w1,w3,w2,w5],[w12,w0,w4,w1,w130,w100,w2,w5],[w8,w12,w0,w4,w1,w3,w100,w5],[w27,w0,w4,w1,w3,w2,w5,w367],[w27,w0,w125,w4,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_0 : LevelN true s28_T 7 s28_d_7_0 := levelStep_fast (nl := 189) (nx := s28_x_6) (decHints s28_P 1036 [4675499249322145595,4741655709126550196,2187670983484343796,8338198904978018076,3947056857293794091,14552331268941130251,13020563095811261628,13237118022561609398,9839696519292330935,1536097667795291551,8879750890386058059,16171571731543243643,16144009408326712306,4468240293026968914,5412534370827327077,8897770524844452715,13617967168010462011,4265385705772893214,3459627589127060343,2500258675586364484,17496742635908813421,11284944371746446585,15758889873603650917,12760204141321520207,12278601881904420277,18018815209572772744,11861819176943731888,6563240599653758964,796674773757923618,18379046007938191115,6257420069460810769,12352572038624990806,15905222675165355947,17295019777024311526,2052267016330546977,14144752831404569764,6562243895235794180,6967596608336625755,3945999269845923425,13162644493503803888,1855817504382954176,6560245795599592219,17026005432521580578,16078051676526064704,6225412483787116465,1751619072905778165,6132150131067165071,18401426897136227569,2160228113511573539,12440140546749530156,1126092463011736363,5353192390940106404,8336173951158487114,2029888867958433595,13744346877563882255,9847736325761551806,7944877816233542824,16725877324003558112,17117356598013472321,1953156732516897025,16154415193857090259,8142279118373063509,6468495860643026280,7364431815302801509,12989143186441537987,3333435327412641346,3110681308501909035,12694242973293130420,3160448722353900994,2441036496837290972,8002790251624070396,16338712177323150081,16190704268494980096,16894048091731177472,14030334293218222771,16982426250507888069,3459691010674351118,3039509641279888427,8002262486042737916,10055391774877944577,49737783109741634,12685233740708843260,12820107299131359408,13970925712884673986,3144271983583543989,13270844444269849131,2198295774727286210,14032592104659344427,8043240944409128621,13165920390028246982,4286154965132927060,795833117276386643,10604554184044347576,1084060397084308537,4283967678781812983,15115011863392274679,12808499787669291465,18324918200484089277,9607253280408367092,16076587378286377389,11656391018968850272,1530237612546181215,9481757029653593215,13905250311069448273,315871]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_1 : List (List Nat) := [[w12,w0,w84,w4,w1,w130,w2,w5],[w78,w12,w0,w84,w4,w1,w2,w5],[w8,w12,w0,w84,w4,w1,w3,w5],[w27,w0,w4,w1,w3,w2,w5,w68],[w32,w27,w0,w4,w1,w3,w2,w5],[w78,w0,w84,w4,w1,w2,w5],[w8,w27,w0,w4,w1,w3,w5],[w12,w0,w4,w1,w368,w3,w2,w5],[w32,w0,w4,w1,w3,w2,w152],[w0,w207,w1,w3,w2,w5],[w205,w33,w0,w4,w1,w3,w2,w5],[w206,w12,w0,w4,w1,w3,w5],[w11,w33,w0,w125,w4,w1,w2,w5],[w12,w33,w0,w6,w1,w2,w5],[w8,w12,w33,w0,w4,w1,w3,w5],[w12,w0,w6,w1,w3,w2,w5,w68],[w12,w0,w4,w1,w369,w3,w2,w5],[w12,w221,w0,w4,w1,w3,w2,w5],[w12,w98,w0,w4,w1,w3,w5],[w12,w32,w0,w6,w1,w3,w2,w5],[w11,w33,w32,w0,w4,w1,w2,w5],[w12,w0,w6,w1,w2,w5,w67],[w56,w33,w0,w6,w1,w2,w5],[w8,w12,w0,w6,w1,w3,w5],[w12,w149,w0,w1,w3,w2,w5],[w8,w11,w33,w0,w4,w1,w5],[w12,w0,w4,w1,w3,w370,w2,w5],[w151,w12,w0,w4,w1,w3,w5],[w12,w0,w371,w4,w1,w3,w2,w5],[w0,w126,w4,w1,w3,w2,w5],[w12,w40,w0,w4,w1,w3,w2,w5],[w40,w0,w4,w1,w3,w2,w5],[w12,w77,w4,w1,w3,w2,w5],[w12,w222,w0,w4,w1,w3,w2,w5],[w222,w0,w4,w1,w3,w2,w5],[w12,w0,w4,w1,w219,w3,w5],[w11,w372,w0,w4,w1,w2,w5],[w223,w0,w6,w4,w1,w3,w5],[w0,w6,w4,w116,w1,w3,w2,w5],[w0,w4,w116,w1,w3,w2,w5],[w62,w0,w6,w1,w17,w2,w5],[w208,w0,w4,w1,w3,w2,w5],[w46,w62,w0,w4,w1,w3,w2],[w0,w373,w4,w1,w3,w2,w5],[w62,w72,w4,w1,w3,w2,w5],[w29,w0,w6,w4,w1,w3,w2,w68],[w63,w0,w6,w4,w1,w3,w2,w5],[w63,w0,w4,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_1 : LevelN true s28_T 7 s28_d_7_1 := levelStep_fast (nl := 189) (nx := s28_x_6) (decHints s28_P 1051 [10155852721913019126,12808737419916287482,1427472916559240258,17703952529176905775,9322381893675482261,13912678907762183771,3111123728511939,8337200002876288779,6052309156349474619,2025541942288382991,242143435135118299,17424179731149954864,18136328864187489344,12758698535529086237,9379790417975756219,12820539156213927936,9079785429890105824,10026619260427591179,8338199056392245746,1039279563760479044,14051288285437506380,44825172507378753,15949030077813718027,14450550086627123883,19328916826432451,13454726789979646146,14576535463659372506,9395622370749976485,43543061706252624,364993927606964155,14199991133199339985,14137558667569361848,10168559123255636198,5022687049915510787,10462698121921054527,16126110404275092651,12306017468662573281,17754929159010608640,2237667794361454081,17874646201880543728,9853346005998153245,1117162439732529254,15213058377024275528,2288941599551229405,12296450175677822020,14028714809207168043,4548905207583589041,5768336147155632582,2689178800826161438,11837834177329076946,18026549621005397162,11862200192529115712,3131047630868885416,3801291815874327620,4956760047041028275,2157459534254982340,11485697483820126863,13022561934871423989,2689294852237817524,13107780674133916475,10026536686121848304,11478309110027525362,3919058888551360183,8133279251882015547,16182551392391479051,13093565397892157621,411433975582425264,5480136335228678028,2715482918559766053,8879715697424034635,5501980027577908091,5665321753174096909,4284958661971680067,4922046471324067388,2453199743330010188,1011996438707702539,8338198237412836964,13453566186730664932,3076214405900974666,4612893575376548930,7623473725362393600,13453770933062934821,7373719385931166900,14606036930315924405,14784212293919965408,3194547526809340365,3189675440013075184,3743268508365144768,6133904133138902828,12470022289128314146,4286154964350421835,5622233414534772051,7762287475640613167,1510957725334310598,8941142230318604800,2645502731701930827,9468312130747085397,7478168217731207518,2163926279701153014,7278011616009651176,3603116081587513804,5425684122084640291,459460305718189931,17307935056319953749,26491598934077218,712832]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_2 : List (List Nat) := [[w0,w6,w224,w4,w1,w3,w2,w5],[w0,w224,w4,w1,w3,w2,w5],[w11,w221,w0,w4,w1,w2,w5],[w98,w0,w6,w4,w1,w3,w5],[w0,w6,w4,w95,w1,w3,w2,w5],[w0,w4,w95,w1,w3,w2,w5],[w32,w0,w6,w4,w1,w3,w2,w71],[w32,w0,w4,w1,w3,w2,w71],[w32,w0,w6,w1,w17,w2,w5],[w210,w0,w4,w1,w3,w2,w5],[w374,w0,w4,w1,w3,w2,w5],[w32,w72,w4,w1,w3,w2,w5],[w0,w4,w15,w1,w3,w2,w5,w71],[w29,w0,w4,w15,w1,w3,w2,w5],[w0,w6,w15,w1,w17,w2,w5],[w0,w6,w4,w15,w1,w2,w5,w67],[w8,w0,w6,w4,w15,w1,w3,w5],[w0,w4,w212,w15,w1,w3,w2,w5],[w94,w0,w4,w15,w1,w3,w2,w5],[w8,w0,w4,w15,w1,w3,w5],[w23,w0,w4,w1,w3,w2,w5,w71],[w23,w29,w0,w4,w1,w3,w2,w5],[w23,w0,w6,w1,w17,w2,w5],[w23,w0,w6,w4,w1,w2,w5,w67],[w8,w23,w0,w6,w4,w1,w3,w5],[w127,w0,w6,w4,w1,w3,w2,w5],[w127,w0,w4,w1,w3,w2,w5],[w0,w375,w4,w1,w3,w2,w5],[w0,w118,w6,w4,w1,w3,w2,w5],[w0,w150,w6,w4,w1,w3,w5],[w29,w0,w6,w1,w17,w2,w5],[w18,w0,w6,w1,w2,w5],[w25,w0,w6,w1,w2,w5],[w46,w0,w6,w1,w2,w5],[w8,w0,w6,w1,w17,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_2 : LevelN true s28_T 7 s28_d_7_2 := levelStep_fast (nl := 189) (nx := s28_x_6) (decHints s28_P 1004 [2387003239202209746,18251793337760266929,4275716270301318763,831442103043849083,816571015767308379,13203180325642040932,6569444722928116851,3793968086752457716,4827916263726573252,915905281639336516,18352695520403750757,16118940926977638962,1039124201659000801,8897770731053206284,13884897946910134843,12739470653228370878,12736192944303685808,17436556706653020171,924662871782395728,16843115461087024464,914319783458784256,11258677197537984,13020844633785491707,13238247212774110902,41364793838425379,12778143708665103864,13237120908310001332,16108671432109990839,16551034707240716513,9533939431567128512,16719619870181144667,2353976105075325619,3468241596321878995,3946092229944136656,3406956699185128688,1351458093581060559,11470559248241368081,3430840583588531417,12249703092972133191,10950642804568096559,6964810307709564511,1016900019025546396,7348266897209734159,18005342725570077708,4466787218764514170,4283973070307966143,14544893286929538551,11821738983715303905,2161373493798579108,8427408789781343158,2197718079426588723,12757607169466809100,2319179945859796768,12831590911393055507,1272531395946918072,14814921501443277100,12972321664243408157,13912395482684737977,1275910481949872834,8205474901286392273,1799313256829014486,2237065387044441184,5319271447422774768,14127541463395483850,14740653424711889597,8205483208498065590,1039130070193602573,8879703623195118427,9852568665916062587,16144010188555163104,13526197219089274129,13237118027125012150,14951769472334046135,3945354057951019040,4742236900680430047,5132823417512528924,2021672319000550222,19320911186576435,1165583373640581124,5768787448990395899,16843116222050532181,17360808154405880832,76578854858109082,11291915723071326,18208175580270609749,11188146667761798258,10112865887956190363,2159912205095894987,12682915673232501096,14167087784247897756,16827732936808394760,17994887991358626625,16129675035775318045,16813449795261890177,16143467274332386369,10561468418800295409,2877812734495929374,16805496413645312745,699625705359514433,10376565249462553328,1104881959214268462,8727405985285507064,2162096177323655657,16161652922841428713,11187479148074900978,6853523178699468864,17790512781948885238,16089833006474322090,4638215233656079761]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_3 : List (List Nat) := [[w64,w0,w6,w1,w3,w2,w5],[w128,w0,w6,w1,w3,w2,w5],[w0,w69,w6,w1,w3,w2,w5],[w18,w0,w213,w4,w1,w3,w2,w5],[w8,w18,w0,w4,w1,w3,w5],[w0,w92,w4,w1,w3,w2,w5],[w0,w376,w72,w4,w1,w3,w2,w5],[w8,w0,w72,w4,w1,w3,w5],[w377,w0,w4,w1,w3,w2,w5],[w11,w0,w77,w4,w1,w2,w5],[w0,w378,w4,w1,w3,w2,w5],[w64,w214,w0,w4,w1,w3,w2,w5],[w8,w64,w0,w4,w1,w3,w5],[w217,w0,w77,w4,w1,w3,w2,w5],[w8,w0,w69,w4,w1,w3,w5],[w379,w0,w225,w4,w1,w3,w2,w5],[w380,w0,w381,w4,w1,w3,w2,w5],[w0,w4,w226,w1,w3,w2,w5],[w0,w96,w226,w1,w3,w2,w5],[w382,w0,w220,w4,w1,w2,w5],[w8,w0,w383,w4,w1,w3,w5],[w8,w0,w384,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_3 : LevelN true s28_T 7 s28_d_7_3 := levelStep_fast (nl := 189) (nx := s28_x_6) (decHints s28_P 673 [13339092390186770261,8498596290922243688,14636287404604617183,4942795050757718084,11664135958977021952,2161638856867374480,294231065027905818,11664074650488686977,13699379194578476530,9629222987717743072,9299952013826373222,13379353601680875016,4919966486078021449,16073042839074956443,3459656950809999009,5381701130984218436,6557391395720397828,13165346303201587200,4268008809369614011,5787788782157425787,13100804456754151461,12265672584394931205,13964161382035470139,9361464228991081969,13672278378624532936,16400503813172142,13525630559799904931,12948805730176446694,2165023823704078263,2157226286079553032,18204076725477670842,6582888342460187863,7735894756069946707,8897770408658029419,6344998129631580987,14492012428222161631,3694158627036444475,10213518270677703467,38356206561015978,11664059544294670408,16173472150861524478,3117335405063289045,13744629540682840275,12719084557548694157,13932936923995823883,17478406335097212411,6562049982373174056,15085746304549858651,13165910356984640946,6139452716658026068,17929130476259371219,15190941902819896827,7121065242807874360,16108686679522897926,17343556679019714944,17426414142253173616,8374891075222310698,15037720431030174535,1004497017188184529,18104313214138129832,16408649123390197544,12270480356158421760,15842423299954657024,698936098750903531,16408649123390293155,12271043306111843072,16995419202367120384,3459793050002177716,16452]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7 : List (List Nat) := ((s28_d_7_0 ++ s28_d_7_1) ++ (s28_d_7_2 ++ s28_d_7_3))
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := (LevelN_append (LevelN_append s28_l_7_0 s28_l_7_1) (LevelN_append s28_l_7_2 s28_l_7_3))
def s28_x_7 := toC16 s28_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_7 : 144 = s28_d_7.length := by decide +kernel
def s28_d_8_0 : List (List Nat) := [[w218,w0,w4,w1,w3,w2,w5],[w0,w4,w1,w3,w2,w5,w385],[w24,w0,w4,w1,w130,w3,w2,w5],[w24,w0,w4,w1,w3,w2,w5,w67],[w56,w132,w0,w4,w1,w3,w2,w5],[w78,w24,w0,w4,w1,w3,w2,w5],[w8,w24,w0,w4,w1,w3,w5],[w0,w4,w22,w1,w3,w19,w2,w5],[w12,w0,w4,w1,w3,w19,w2,w5],[w32,w0,w4,w22,w1,w3,w2,w5],[w0,w6,w4,w1,w19,w2,w5],[w0,w76,w4,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_0 : LevelN true s28_T 8 s28_d_8_0 := levelStep_fast (nl := 144) (nx := s28_x_7) (decHints s28_P 947 [7720491247090160226,1202831984108971698,1158291182159638843,6778114118847963921,13885653949814979298,9286189094888784051,575935998295805436,1346858868409704997,2666435548688744720,5415211637767572398,9502642677548103346,756876501713072,8875252394912624683,3580840317750870562,3675203938375758386,1094378039930480139,68117983981006848,1004319807261266257,1102186613867544792,1061723684899376070,7353025455894961920,2537249653830152203,9358205282626723872,441106614177431558,626716268250338576,3116491749594304395,8655346566532432564,9836388791301079425,2486242872036131368,3110756648497866763,5223394446700256906,9045629212601365623,13574520975840375272,18168131979330916348,10025324779864330940,17634985821880713867,1960138686377999377,18172155341383447323,14686168083810992256,13547125697248218063,13198708310615468988,13402082135417505218,1005473756721458140,3120251668187196201,3160167852584676315,13006922787782810716,3118114077930094642,13097227160072340932,13558934082808038066,4630197517187603499,15878614610830175040,2462272778181532715,13989783922182304347,2447057258744509145,12865421504985543957,12733476832152514741,11892694217062077877,12962023320286014251,10178894594554144952,16310666710227049216,7378497842572896433,6219764786031168347,9636061819170412129,2706908696624150520,2250794152020302638,2691834612146226122,3110652710191074110,17848432210216132,221716456848838674,12865427402569110357,4796860660822253096,2323334315797851116,2157754194744517152,841936402644869177,4129519397012729864,804662325317470386,1991143925500320877,12440643535684276447,16264299340255378092,13886419670640692722,2169367162295918778,12306871743479637350,17501467429981554394,11963221174006810893,1520750267687034796,17415720071508087101,12442497880237517069,13020388549474159290,3343189012829550257,1374637453514717973,11736730694023581968,1005113821042382865,10439252289798413225,180400043]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_1 : List (List Nat) := [[w121,w0,w4,w1,w3,w2,w5],[w0,w153,w4,w1,w3,w19,w2,w5],[w78,w0,w4,w22,w1,w3,w2,w5],[w8,w0,w4,w22,w1,w3,w5],[w0,w4,w1,w101,w2,w5],[w0,w129,w4,w1,w3,w2,w5],[w0,w129,w1,w3,w2,w5],[w0,w4,w1,w3,w2,w5,w386],[w7,w0,w153,w4,w1,w3,w2,w5],[w7,w387,w0,w4,w1,w3,w2,w5],[w8,w7,w0,w4,w1,w3,w5],[w55,w0,w4,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_1 : LevelN true s28_T 8 s28_d_8_1 := levelStep_fast (nl := 144) (nx := s28_x_7) (decHints s28_P 804 [5446511250259374112,339090033362037657,8906777837078339595,14487509691127856027,17501069213901423081,2202381833633719700,699256274630064564,9176970114745299012,10123960626789813755,9442753241826243208,3117891754421085699,1520085312815508396,16760308275036827269,2919177534086346561,1941382758812244827,10511123170605729286,11181290259542149933,270217060021452843,12689792450894556557,218266301209719217,4879338132569448496,16455108201255549767,17708686899410126035,17718319821778541600,4966148491335473437,4920905931123125227,4849337768313298506,7197348491492737070,10047005094166520350,12785525350766167526,2514906508628927010,2789620095107098222,12777528351108309611,1225314703491824403,1230240336381862449,16293582200058155290,18017228595409086646,2934343846171126740,2157648225699489314,3145173401310717466,16608750680858992863,16153051775648464417,10047005091779596307,13164667290329490610,3098479498585073336,7384543546536276912,4062352453032284038,5225188428820600851,17081921454674556023,12865529766724302976,12286069047524636256,2127201088029583389,10439209076023075295,9482679412153735185,2439929702059898696,2118495071861518984,12286069047524613899,9855556641356118045,12950798073005507032,12520765533356436338,3124550236524653532,5740474061295667882,16945896596504835325,11541329683063429931,12877412795447362227,13270882979253267362,2198295567243422594,14032592104659344427,12760019225197751981,797501394808149686,85914840844669873,12347698076069212433,13094974445212311775,855144870903985594,6893838927516379934,804470865322038781,932188055097182]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_2 : List (List Nat) := [[w12,w0,w4,w1,w3,w100,w2,w5],[w12,w0,w84,w4,w1,w3,w2,w5],[w27,w0,w4,w1,w3,w2,w5],[w12,w0,w4,w1,w3,w2,w5,w152],[w0,w4,w1,w3,w2,w5,w152],[w388,w0,w4,w1,w3,w2,w5],[w12,w0,w389,w4,w1,w3,w2,w5],[w12,w33,w0,w4,w1,w3,w2,w5],[w12,w0,w4,w1,w3,w2,w5,w68],[w12,w32,w0,w4,w1,w3,w2,w5],[w12,w0,w6,w1,w3,w2,w5],[w11,w33,w0,w4,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_2 : LevelN true s28_T 8 s28_d_8_2 := levelStep_fast (nl := 144) (nx := s28_x_7) (decHints s28_P 910 [1007347325185430225,13910277929694257466,1932350599607097882,1523665511220748511,10026486469672188958,14141040103472887986,1005358268537318211,1602174881352609610,11592014688073747742,9651642750344106262,1248150257986575857,6565112052620697823,10055168343856521563,1495200316871360786,17392651032003054622,5864075191742128097,2399036177766461921,1707281058256474449,1810184477662589243,8977353869765868561,14704107695358676747,16281066542118781175,1220669777021636790,14870741821746622735,13357647872286254583,797401777296838896,126365974248091919,11100797766769291745,279505758265930113,11592153350543577857,5931822356574133002,17940283227360068096,76890234129759232,2198297275634006800,94611120685774560,1157707683018604801,16149551266627854593,481967652228236472,16167934782669774955,17501404882714428340,7716555883218592224,12760411203848325905,1707281058259213808,13520052076122476859,6778038479426060779,1224996761427254971,1630829813605231635,5913525597219786943,13093282758101242194,13309483466233107749,5495994492621966376,17370775138645789995,7282515341141441309,2932373714218870293,818360344240054923,13582724928325728779,2932425391342989605,13836663527668179595,17928216750988614436,4596501731483639074,9633730165233279495,6565688637246807544,167566677227286835,3387273043080245730,4479025887451349251,3116495065336220555,5837040828783141556,6565730054056058963,17319490079904882568,13066450026806751302,4349103025299333397,6569429330060394331,154725346470695924,14461897459509436930,1303253752623748292,1271388803267696921,1007312157824654872,17567058628712569322,12362656620340853921,1807121762823616783,13347713501579530521,11149199698294320026,4362928732362481887,13970038715297876239,7390675403008963521,14871086502378717663,17501478349654470411,9274214256676113165,15959775180175114416,12442497861221932827,14612525045020919754,1005113848044772778,18022013704637127435,44114]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_3 : List (List Nat) := [[w12,w0,w4,w1,w130,w3,w2,w5],[w12,w0,w4,w1,w3,w2,w5,w67],[w56,w33,w0,w4,w1,w3,w2,w5],[w78,w12,w0,w4,w1,w3,w2,w5],[w8,w12,w0,w4,w1,w3,w5],[w390,w0,w4,w1,w3,w2,w5],[w223,w0,w4,w1,w3,w5],[w62,w0,w6,w4,w1,w3,w2,w5],[w62,w0,w4,w1,w3,w17,w2,w5],[w11,w62,w0,w4,w1,w3,w2,w5],[w0,w6,w4,w1,w3,w2,w5,w68],[w0,w391,w4,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_3 : LevelN true s28_T 8 s28_d_8_3 := levelStep_fast (nl := 144) (nx := s28_x_7) (decHints s28_P 939 [1016488548455419648,13943575635070890828,798815428015076148,1080880609452584971,1519316553834646528,343620140751440069,15272915985182182464,5497835216816847932,1004550866474508032,218266301209719595,17327307514538164528,15181879535061666845,72112517011939360,10027460292005351761,3116491199838668976,17996911331278586548,6593844948469132317,16769202138670203567,11723637338118234752,11066383182031294952,236285632173093087,9835082092372877104,3352981730825833944,14284408045083805206,14219337448031985939,3115435421908803859,21459047982836557,12913158107144895740,8071278181562606528,958158142262215431,270281949619960892,2034297910785756236,4916791580330999623,5570111334609011903,17643779892938392644,15801992886195317563,4585168233163594971,14072655935136538101,4921296142031144389,14357295309158400959,2036787137105674244,4955169328854736372,13836399181373423436,13308782579116483108,6994454482355168950,3996864935227339105,17501283912590374195,8699514386972671005,2932443583898706718,18312615988978378530,10047005078797655812,17579976702784700899,12345873670058224306,13603574272244886289,13453390131610675888,2362902849290614233,9993499324248142507,8070488650326736168,2197908829653435143,6129399920737651883,3429963468955122385,6135398166280167610,4900173400120815789,15195335496417595565,626716275777140746,7129198429178626176,9693636423296638979,12358484863307514402,3459617116371073202,14533955128841818368,827649028588239255,11856212869505828511,13837310389949810812,2716383187831357575,15784550105592557659,576671861416074744,3220318987138829810,3730935286511108098,16641036953726222593,364814681352732672,801087718142250176,13014065942915757574,1225281554856873993,12745111886258633665,6776705637940263887,1246114673159614945,8869752858370728289,1170396120519873457,13514101544743669854,28640]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_4 : List (List Nat) := [[w8,w0,w4,w1,w3,w5,w68],[w0,w392,w4,w1,w3,w2,w5],[w154,w0,w6,w4,w1,w3,w2,w5],[w154,w8,w0,w4,w1,w3,w5],[w120,w0,w4,w1,w3,w2,w5],[w98,w0,w4,w1,w3,w5],[w32,w0,w6,w4,w1,w3,w2,w5],[w32,w0,w4,w1,w3,w17,w2,w5],[w11,w32,w0,w4,w1,w3,w2,w5],[w0,w6,w4,w15,w1,w3,w2,w5],[w0,w4,w15,w1,w3,w2,w5],[w23,w0,w6,w4,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_4 : LevelN true s28_T 8 s28_d_8_4 := levelStep_fast (nl := 144) (nx := s28_x_7) (decHints s28_P 947 [3977214153092970471,2175766915886593911,2163666268243002220,16090855693313114595,12964523795002831040,3316903203977358141,12673782608734323514,6994454325857297584,12788841616816255329,207480202384643347,629063660883477217,12694239986281622315,1161980860232114474,13878282060962287633,12973475273679879372,16911204800639551929,10087254477376629632,3459617116370676494,8626499364344332288,12898382673653478199,13669338236477729853,16658876595026526909,3114012536416420663,9419326134826500784,16357605039656862515,2176664815703233292,1590074904268944203,2555647067665402646,16361888741459186515,14636126872442582721,16707543121614746087,3884211956424572465,5026997088235415326,16116795606749647860,1144840375452450225,14062477050551283712,1228450603690167344,13888200479291804876,15686253053840483936,6569268277980219829,13110194222376285618,770303556713312575,9583405821194888,3512902199568172912,54256397841659907,18027651271024708638,838507562880571728,10589461723419446118,12485105070905772016,12466063962180391664,10027460412297937376,3891162867615926272,9381990360302296966,13308713601998421851,5836717906639978536,3409780829796904725,17344804064580055803,14576071359626277895,8935321949873446791,1263292717467730048,5709770603307604657,3076258772495233206,798214453950627089,6244787834308073937,1258739265317526703,11298620870502513105,821462863998195279,4398890988810646613,9195518692800116303,6574478299240968473,12886400181799898941,13094978680050593968,11247067586291439034,1855936116966562241,13093288701119283612,813844674591912918,6574021051056743861,6572545414736354683,805349434537833968,12884995143388589629,11360314571631932112,7355879760982027025,12347965944722410667,771412527372351078,1232493030836084928,1301837210563881899,13768261671931940491,1859717363182448405,13824556822091382545,526740770857638896]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_5 : List (List Nat) := [[w0,w6,w4,w1,w3,w2,w5,w71],[w0,w4,w1,w3,w2,w5,w71],[w393,w0,w4,w1,w3,w2,w5],[w29,w0,w6,w4,w1,w3,w2,w5],[w0,w6,w1,w17,w2,w5],[w0,w6,w4,w1,w2,w5,w67],[w56,w0,w6,w1,w3,w2,w5],[w8,w0,w6,w4,w1,w3,w5],[w18,w0,w4,w1,w3,w2,w5],[w46,w0,w4,w1,w3,w2,w5],[w8,w0,w4,w1,w3,w17,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_5 : LevelN true s28_T 8 s28_d_8_5 := levelStep_fast (nl := 144) (nx := s28_x_7) (decHints s28_P 854 [17564283807055442673,17296834676924107789,1004515041760895435,3463336352157839676,387609738941104305,651275976264999269,6198730863078473913,11186947800321516811,4327391554601818548,6194384677626388155,72340911289270304,436867860117065905,10232384768183698965,12712259528939581515,795730518028779702,16077294338494714032,12698752027789755840,1301846376896929303,12760581669116791582,8869752858370708660,7786156072196182961,855145031567875771,16117043886441357342,1537282186849339233,6686034318206962790,13103698948098057824,7708648608027853001,12844184707927711217,3534881586678646512,12817529523586272019,13889401973701184240,895073798780027056,11310648699094876383,11190546971958562193,14784915494714930331,17366233772457336309,16091900011030373770,1007034306698041792,8860971954688488604,13457000994478153739,7417180040386707937,49552429497377206,13186291177169289995,13071246454677176801,5061487318093464289,7146684289296413414,7018347754633238038,13897840298435126497,14119602923420645787,1265952949344849600,687224652064232789,17072020876025175753,13781156147134072832,14102026896909188934,17602247968625566833,13962801311818335371,2241768372012292085,14132045258017423821,18032677648689564656,13835272193212218020,16999817510018394784,14142670465842335412,12573948885107597361,17349172690975720522,10257544123077887115,1006954286748898489,8906777859457764348,18226595688197946267,4495131171867934291,7198259637887023540,13897878179263962319,4670478671568838303,5908734320440881295,678801880391137630,11203719176892336971,16797597549573944443,16168749811652370017,16797983394648964689,11170063646604781826,4932632669141868516,2207296174546936987,11809597110623290820,13032096485416521343,4918847649591738446,832]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_6 : List (List Nat) := [[w0,w72,w4,w1,w3,w2,w5],[w0,w4,w1,w3,w2,w5,w394],[w56,w141,w0,w1,w3,w2,w5],[w8,w11,w0,w4,w1,w3,w5],[w0,w4,w395,w1,w3,w2,w5],[w396,w0,w4,w1,w3,w2,w5],[w151,w0,w4,w1,w3,w5],[w64,w0,w4,w1,w3,w2,w5],[w0,w397,w4,w1,w3,w2,w5],[w8,w0,w4,w1,w3,w5,w227],[w56,w0,w69,w4,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_6 : LevelN true s28_T 8 s28_d_8_6 := levelStep_fast (nl := 144) (nx := s28_x_7) (decHints s28_P 791 [11957533201304458854,14612560535371800347,1254241194038230186,13022825842354931035,12805623464781590964,8911563348511123044,12718309413576407980,9340936303608208181,1992265461347549937,5738660009292981790,1967243943938628299,16069406430846903838,1225261941063267953,12819021424644653328,12805053477463720673,12566927208447521206,4253562141833258597,8083380879275485104,12974977591670640641,1006896349320659993,16161652921052817757,16161652921053769361,13004772061661403969,4946159922154456995,12300732093203260490,16955688502569903562,4738809217346194874,3408842592025027012,4657254908981411973,2164722910311893568,15056497062316081434,77655338559278939,3595843931792015637,7740399366758419262,8606572815879701683,3833181436990961531,9736203095598294974,3941611972946239761,8896703495769493835,2167978773284616119,3595855506410226147,8083929576032624990,3683506766592205630,16416733648435786619,4662882628449023681,11046090620387864762,13022106506290097003,12973490598668449204,169794590201067955,10939489321180512512,11212630855414292254,6831730105335696452,11187479672679491998,5246939423907546267,2166812040645734879,7053122798186336528,7717844967483629598,12777528351105182491,1225349887863913235,76611856665287505,7053112203508867345,8301097506594611294,5167730469599671070,14131787554156045086,16466319373940764229,16950902329399582257,5206693244501179827,1332247263556352558,9358756763735669534,13538086428562489729,13345257456539918472,1393077346552527259,48238864]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_7 : List (List Nat) := [[w0,w69,w4,w1,w3,w2,w5],[w56,w398,w0,w4,w1,w3,w2,w5],[w0,w399,w4,w1,w3,w2,w5],[w56,w8,w0,w4,w1,w3,w5],[w0,w225,w4,w1,w3,w2,w5],[w0,w4,w1,w400,w2,w5],[w0,w96,w4,w1,w3,w2,w5],[w0,w96,w1,w3,w2,w5],[w0,w401,w4,w1,w3,w5],[w402,w8,w0,w4,w1,w3,w5],[w403,w8,w0,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_7 : LevelN true s28_T 8 s28_d_8_7 := levelStep_fast (nl := 144) (nx := s28_x_7) (decHints s28_P 708 [13527653260706448097,6595671316577499583,2163926907991622319,13695302642611269979,7740451889971180724,13152341302477540187,12717017989799149749,1157445287632971731,1157450405332979583,1067002073468882960,14898079072634408891,12613404837585881102,3321354293159121167,3105258409215036178,13345147788809273601,1393077346552527259,76843897146030033,5904504851915677998,2296006759866487007,1491220745491611829,3553710853127057771,7012451067740492721,76611842987872609,51756260930924817,8896708094499794955,6629315895783552951,4518214247548563939,3762757531618622899,3977214153092970471,2175775416875418688,16375988762397650480,6628285343679188471,16586224377924377596,6174953087747432051,5425484813909754591,5412037484976237339,3690550049587557862,3595876233225908786,16581720783373592094,8207280990086053429,10605574593262510878,17806653626772743710,1245841168297812257,2175774212673876763,13165905937463096934,5973556837137626801,6004199316480571255,7341815678013152051,6802513384168102686,12759029769724748643,12818122438967434033,2189280613778207457,7160274127661772315,12618685460762227683,16797953699499342506,11089330901475335793,12819280224661181230,14048938854107005155,16410481213010602987,16693708278601759648,16664079668034302897,16464731615545246449,4675776444826254961,16999895588234595899,4296684448582696631,8338166280431041038,16896431709793551614,1092832493169]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_8 : List (List Nat) := [[w404,w8,w0,w4,w1,w3,w5],[w405,w8,w0,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_8 : LevelN true s28_T 8 s28_d_8_8 := levelStep_fast (nl := 144) (nx := s28_x_7) (decHints s28_P 103 [16407319187480605623,16999895588228986304,4296684448582696631,13107495878002440718,16896431709793603187,4252522238288617073,6633304413369852855,3422092781197463099,16707188550759530172,16662138243476583345,16653932927786622533,803683909]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8 : List (List Nat) := (((s28_d_8_0 ++ s28_d_8_1) ++ (s28_d_8_2 ++ s28_d_8_3)) ++ ((s28_d_8_4 ++ s28_d_8_5) ++ (s28_d_8_6 ++ (s28_d_8_7 ++ s28_d_8_8))))
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := (LevelN_append (LevelN_append (LevelN_append s28_l_8_0 s28_l_8_1) (LevelN_append s28_l_8_2 s28_l_8_3)) (LevelN_append (LevelN_append s28_l_8_4 s28_l_8_5) (LevelN_append s28_l_8_6 (LevelN_append s28_l_8_7 s28_l_8_8))))
def s28_x_8 := toC16 s28_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_8 : 95 = s28_d_8.length := by decide +kernel
def s28_d_9_0 : List (List Nat) := [[w24,w0,w4,w1,w3,w2,w5],[w0,w4,w22,w1,w3,w2,w5],[w7,w0,w4,w1,w3,w2,w5],[w12,w0,w4,w1,w3,w2,w5],[w62,w0,w4,w1,w3,w2,w5],[w0,w4,w1,w3,w2,w5,w68],[w154,w0,w4,w1,w3,w2,w5],[w32,w0,w4,w1,w3,w2,w5],[w0,w6,w4,w1,w3,w2,w5],[w0,w4,w1,w3,w17,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_0 : LevelN true s28_T 9 s28_d_9_0 := levelStep_fast (nl := 95) (nx := s28_x_8) (decHints s28_P 870 [12856409909137384789,2460357800818264870,6985683720245815218,2667254840629211682,12548459117029954837,18018714035489689483,6121154198499700593,4103875633263801679,2891067496891211557,16510462325461559679,6155106450955138549,6220977963210730347,6149583357540884309,2932559299747992915,10027464547761697419,5210383753261325129,2767938331326078875,2275714627114324454,4495918900423576428,6874296096746092155,11395834280461690479,5730870083202032102,17490395906684624490,2172236038632275469,13310026653903063883,1944516089466818342,8884842433247770134,2112127696612153265,17461112516547771983,17447492688795345464,15128160636525400614,8205366508366695250,2932559298755368214,16108013243886776971,1801034367144089824,6044479282705912159,2788373905366315602,17465630204325443250,17807931287092191994,16299132890919412261,2195978789193773557,179635905692049891,3089714682721863154,3612768719990223490,8072719439599546926,16496773700665737991,17477107526245331536,17632346866139171656,17778158207446502216,17883797450773999117,13795485497665005597,13765172735178219386,12847910272440105850,5425468019704246820,12835901181417120290,2634361819513387815,8072709200219932414,3492269634800845575,3699415852386824960,12836089427163039987,5418511548226943156,16390883774996624203,16317657675376080817,2480395096440316145,3613983081958942303,1869890122232771107,12834750859348670527,12865432333778586408,4825957888787867448,17390473290915588671,13604214350365379800,17430579065347710816,12783013647530037233,14730032717825630100,8889363585705921484,2035400476707903409,3415229993341875231,17660255801535977061,14541162643279049146,13538066344369245340,12871112594144585168,6734836262225124848,5931775203333870053,831899115745070,2192379263103947167,17503639438317278389,16203764432081381794,11481174451059784540,13015205976831903059,9]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9_1 : List (List Nat) := [[w11,w0,w4,w1,w3,w2,w5],[w0,w153,w4,w1,w3,w2,w5],[w0,w4,w1,w3,w2,w5,w227],[w56,w0,w4,w1,w3,w2,w5],[w78,w0,w4,w1,w3,w2,w5],[w8,w0,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9_1 : LevelN true s28_T 9 s28_d_9_1 := levelStep_fast (nl := 95) (nx := s28_x_8) (decHints s28_P 520 [14728501853895390822,7301825275370366134,7380802614452452198,12894282187094255007,14612566651478678425,7375024288140701610,12819022799055184357,1986573088857856913,12018170022592384502,3619432023441072044,14525007464664020639,16697361973858631478,7752587541237153329,2179371917066319027,5810170680233393019,8463802265853581653,4123389851704963925,17950881797725459347,8205427026113986061,4552666789757351752,16811466261189832287,6103867685160750582,3780568157204559211,17813476308548539136,5972018653551865357,3396089668154250619,12818125591453742838,17540278885121318804,17897701026577468248,8896780932899502621,10318121771393289712,14954397120659847573,4545703857496291075,2185149021258994013,10634563571041253683,17812581159335424223,7957691645581270797,8027197995191525990,5433230572836489215,2159307226554545382,6898661751453345498,16365643329072476593,16581745746741682609,4028036788406903217,16101353222520987470,13741310257586205105,8457602534482054653,16282956952942612091,3390646189496000475,13194967119738404827,15847019040560056819,17571108398983411567,15847001519875256068,3390646185381589215,62267886018035]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_d_9 : List (List Nat) := (s28_d_9_0 ++ s28_d_9_1)
theorem s28_l_9 : LevelN true s28_T 9 s28_d_9 := (LevelN_append s28_l_9_0 s28_l_9_1)
def s28_x_9 := toC16 s28_d_9
theorem s28_n_9 : 16 = s28_d_9.length := rfl
def s28_d_10 : List (List Nat) := [[w0,w4,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_10 : LevelN true s28_T 10 s28_d_10 := levelStep_fast (nl := 16) (nx := s28_x_9) (decHints s28_P 43 [2182963772063284527,17724496415986502507,9363300220144655995,1655388564396908107,17652737266350497403,15347298991254253131,554293629297163855]) s28_cfg s28_l_9 s28_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 11 := lowSearch s28_B s28_l_10 (by decide +kernel)

def T_raw : Nat := 7250906040436129792
def wit : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [14]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s28_T) (V := 13) (p0 := 17) (p1 := 49) (p2 := 53) (p3 := 63) (by decide +kernel) (by decide +kernel) s28_B (by change LowN true s28_R s28_T 11; exact s28_L) h hlt

end PEqualNP.Outside.V_meta_128058__k13

theorem PEqualNP.Outside.V_meta_128058__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7250906040436129792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7250906040436129792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128058__k13.upper, PEqualNP.Outside.V_meta_128058__k13.lower⟩
