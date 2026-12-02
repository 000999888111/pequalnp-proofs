import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128711__k13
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
def w5 : Nat := 18446650250148948650
def w6 : Nat := 18446727516610621680
def w7 : Nat := 18442521884633399280
def w8 : Nat := 187647121205930
def w9 : Nat := 868082074056920076
def w10 : Nat := 18446687779573189836
def w11 : Nat := 225176545447116
def w12 : Nat := 14757382013288497344
def w13 : Nat := 18085043209519168250
def w14 : Nat := 18229723555195321596
def w15 : Nat := 18446475848706886668
def w16 : Nat := 275951648832250
def w17 : Nat := 1080880403494997760
def w18 : Nat := 9838263505978427528
def w19 : Nat := 4919131752989213764
def w20 : Nat := 1085097073538173450
def w21 : Nat := 1085099281151364108
def w22 : Nat := 723401728380766730
def w23 : Nat := 13245679143948
def w24 : Nat := 14757245141270676548
def w25 : Nat := 14757320200119158920
def w26 : Nat := 3689345503322124336
def w27 : Nat := 17361652519204354810
def w28 : Nat := 18446612720724707464
def w29 : Nat := 18446639212082995360
def w30 : Nat := 71776995251257548
def w31 : Nat := 18446740762289765628
def w32 : Nat := 14468034567615334600
def w33 : Nat := 3689292520605548544
def w34 : Nat := 18446738554676574970
def w35 : Nat := 18229710309516177648
def w36 : Nat := 11038065953290
def w37 : Nat := 14757390843741259976
def w38 : Nat := 14757170082422194176
def w39 : Nat := 18442518586098515184
def w40 : Nat := 17940362863843014904
def w41 : Nat := 18442516387075259120
def w42 : Nat := 18446537661876225092
def w43 : Nat := 18374873400926579200
def w44 : Nat := 2459565876494606882
def w45 : Nat := 18446467018254124036
def w46 : Nat := 18442428082547632800
def w47 : Nat := 12587190073825341102
def w48 : Nat := 18446742978492890880
def w49 : Nat := 17216961135462248174
def w50 : Nat := 13889313184910721216
def w51 : Nat := 1085086035472220160
def w52 : Nat := 264913582878960
def w53 : Nat := 18229714724742558964
def w54 : Nat := 12297818344407081120
def w55 : Nat := 5497853135693827148
def w56 : Nat := 5787213827046133840
def w57 : Nat := 17361553176610775200
def w58 : Nat := 18374910784321932288
def w59 : Nat := 71776170617536524
def w60 : Nat := 868260890725363374
def w61 : Nat := 10127624197330734220
def w62 : Nat := 18446550907555369040
def w63 : Nat := 71776849222369450
def w64 : Nat := 11719107999768421026
def w65 : Nat := 868073243604157444
def w66 : Nat := 18446736347063384312
def w67 : Nat := 17578393774649966592
def w68 : Nat := 6148909172203540560
def w69 : Nat := 6148895926524396612
def w70 : Nat := 18446674533894045888
def w71 : Nat := 18229719139968940280
def w72 : Nat := 71776119077928960
def w73 : Nat := 3617008641903833650
def w74 : Nat := 17578605705516269760
def w75 : Nat := 11574427654092267680
def w76 : Nat := 17365775344212091050
def w77 : Nat := 17651002172490708212
def w78 : Nat := 17578572591318409890
def w79 : Nat := 289360691352306692
def w80 : Nat := 16927600444109941482
def w81 : Nat := 868152717679021132
def w82 : Nat := 18432387754677305088
def w83 : Nat := 18374699678089350144
def w84 : Nat := 3688504376926679856
def w85 : Nat := 18442465603381939392
def w86 : Nat := 18446683364346808520
def w87 : Nat := 14754017507706719424
def w88 : Nat := 18432388630850633676
def w89 : Nat := 12295014589755599520
def w90 : Nat := 3689330050029789730
def w91 : Nat := 3472328296227680304
def w92 : Nat := 3689358749001268284
def w93 : Nat := 3675006566022528768
def w94 : Nat := 17578658688232845552
def w95 : Nat := 8608472841084956784
def w96 : Nat := 18446723101384240364
def w97 : Nat := 17365863648739717370
def w98 : Nat := 83889301245004
def w99 : Nat := 18432388579311026112
def w100 : Nat := 14757322407732349578
def w101 : Nat := 1085094865924982792
def w102 : Nat := 14757311369666396288
def w103 : Nat := 18084988019189401800
def w104 : Nat := 12297791853048793224
def w105 : Nat := 17365810674613076172
def w106 : Nat := 18446617135951088780
def w107 : Nat := 13889322015363483848
def w108 : Nat := 18446515585744318512
def w109 : Nat := 47851476196393130
def w110 : Nat := 57421771435671756
def w111 : Nat := 88304527626320
def w112 : Nat := 18446641419696186018
def w113 : Nat := 4222176191250444
def w114 : Nat := 17506321826814554866
def w115 : Nat := 262705969688302
def w116 : Nat := 14757174497648575492
def w117 : Nat := 14757432788391882478
def w118 : Nat := 18432388046735081284
def w119 : Nat := 17365863605790044400
def w120 : Nat := 13455272147882261178
def w121 : Nat := 17364456273855836410
def w122 : Nat := 71776703193481352
def w123 : Nat := 3689348595698578176
def w124 : Nat := 12659529142856822446
def w125 : Nat := 14757240726044295232
def w126 : Nat := 13524516048731159472
def w127 : Nat := 12659491613432581260
def w128 : Nat := 18446654665375329966
def w129 : Nat := 1080877104960113664
def w130 : Nat := 1012762419733073422
def w131 : Nat := 1085102528146640640
def w132 : Nat := 18394107449893519172
def w133 : Nat := 868077658830538760
def w134 : Nat := 578721382704613384
def w135 : Nat := 14757183328101338124
def w136 : Nat := 14757394382794312704
def w137 : Nat := 258290743306986
def w138 : Nat := 192062347587246
def w139 : Nat := 18446729724223812338
def w140 : Nat := 4919140583441976396
def w141 : Nat := 3689327842416599072
def w142 : Nat := 220761319065800
def w143 : Nat := 3688517571066216240
def w144 : Nat := 3688654460263906224
def w145 : Nat := 361699760383788036
def w146 : Nat := 154532923346060
def w147 : Nat := 14757386428514878660
def w148 : Nat := 868084281670110734
def w149 : Nat := 12659524727630441130
def w150 : Nat := 1084258154755919628
def w151 : Nat := 18446546492328987724
def w152 : Nat := 278159262022908
def w153 : Nat := 17361588498421825728
def w154 : Nat := 14699973487531969536
def w155 : Nat := 18446475814347148292
def w156 : Nat := 7378697629483820646
def w157 : Nat := 267121196069618
def w158 : Nat := 18446500132451983906
def w159 : Nat := 3472330503840870962
def w160 : Nat := 18446517793357509170
def w161 : Nat := 3472469583471882416
def w162 : Nat := 9838267921204808844
def w163 : Nat := 18378344610675883788
def w164 : Nat := 1085090450698601476
def w165 : Nat := 13527593556008217258
def w166 : Nat := 75058848482372
def w167 : Nat := 18374399485645093626
def w168 : Nat := 17216886076613765802
def w169 : Nat := 70932776479359228
def w170 : Nat := 3473172729747943474
def w171 : Nat := 18446648042535757992
def w172 : Nat := 18445880875477167852
def w173 : Nat := 18374963560880077824
def w174 : Nat := 15987163847729205456
def w175 : Nat := 5711777382218878788
def w176 : Nat := 55190329766450
def w177 : Nat := 17365863657329651964
def w178 : Nat := 71851762041963724
def w179 : Nat := 14757324615345540236
def w180 : Nat := 6148825282902295556
def w181 : Nat := 18085041001905977592
def w182 : Nat := 18084767257870336000
def w183 : Nat := 12297917687000660730
def w184 : Nat := 16348879061405328098
def w185 : Nat := 18446731931837002996
def w186 : Nat := 13527600178847789232
def w187 : Nat := 14757450449297407742
def w188 : Nat := 17361654726817545468
def w189 : Nat := 14771750482783227084
def w190 : Nat := 3674993371882992384
def w191 : Nat := 6148820867675914240
def w192 : Nat := 14753942466038106240
def w193 : Nat := 18432365489566837440
def w194 : Nat := 3473155068842418210
def w195 : Nat := 14754013109660207296
def w196 : Nat := 18445898536382693116
def w197 : Nat := 17361517854799724672
def w198 : Nat := 8608424273594762308
def w199 : Nat := 4971767573646361668
def w200 : Nat := 864774983597968452
def w201 : Nat := 3689416146944225392
def w202 : Nat := 18229723503655714032
def w203 : Nat := 18085025548613642986
def w204 : Nat := 14468089757945101050
def w205 : Nat := 11574438692158220970
def w206 : Nat := 6872295447291972684
def w207 : Nat := 216189274838535936
def w208 : Nat := 3617229403222899450
def w209 : Nat := 14974412466062085324
def w210 : Nat := 18085032171453214960
def w211 : Nat := 18229725762808512254
def w212 : Nat := 18229538115687306324
def w213 : Nat := 3689347710935314994
def w214 : Nat := 868223361301122188
def w215 : Nat := 17361464872083148880
def w216 : Nat := 868068828377776128
def w217 : Nat := 12249978636421081770
def w218 : Nat := 13889326430589865164
def w219 : Nat := 12297641735351828480
def w220 : Nat := 17072280789786094828
def w221 : Nat := 12153149036796881064
def w222 : Nat := 18422818335611355050
def w223 : Nat := 6147507294877799760
def w224 : Nat := 14757390809381521600
def w225 : Nat := 3472341541906824252
def w226 : Nat := 125833951867506
def w227 : Nat := 18442390561713326208
def w228 : Nat := 13527556026583976072
def w229 : Nat := 18446668967616428976
def w230 : Nat := 18446705440478715100
def w231 : Nat := 864704339975867396
def w232 : Nat := 18226345803934399728
def w233 : Nat := 18229630835441313960
def w234 : Nat := 3689338880482552362
def w235 : Nat := 18442253672515636224
def w236 : Nat := 17578407020329110540
def w237 : Nat := 18429010879589711808
def w238 : Nat := 18374967890207113200
def w239 : Nat := 123626338676848
def w240 : Nat := 3377751260921868
def w241 : Nat := 15453292334606
def w242 : Nat := 17216945682169913568
def w243 : Nat := 71776445495443532
def w244 : Nat := 14178673876263027908
def w245 : Nat := 18446473641093696010
def w246 : Nat := 3689310181511073808
def w247 : Nat := 14974399220382941376
def w248 : Nat := 18374950366740541440
def w249 : Nat := 16492674420480
def w250 : Nat := 4340410370284600380
def w251 : Nat := 18378344559136276224
def w252 : Nat := 2459715994191571626
def w253 : Nat := 17216956720235866858
def w254 : Nat := 17723341241522189556
def w255 : Nat := 18084954904991541930
def w256 : Nat := 18229670572478745804
def w257 : Nat := 868294004923223244
def w258 : Nat := 6076574518398440532
def w259 : Nat := 9838338564826909900
def w260 : Nat := 12321754755499010730
def w261 : Nat := 18158790778715962368
def w262 : Nat := 4224366624571914
def w263 : Nat := 18442417087431352480
def w264 : Nat := 8319063582242455616
def w265 : Nat := 18446683329987070144
def w266 : Nat := 71954970106110634
def w267 : Nat := 17365777543235347114
def w268 : Nat := 18442514188052003056
def w269 : Nat := 18446546457969249348
def w270 : Nat := 18446738511726902000
def w271 : Nat := 3689347702345380400
def w272 : Nat := 17365863640149782776
def w273 : Nat := 10344636989198796936
def w274 : Nat := 17216947889783104226
def w275 : Nat := 71777132690211052
def w276 : Nat := 71776720373350540
def w277 : Nat := 3689568472254380794
def w278 : Nat := 18446515594334253106
def w279 : Nat := 3689305766284692492
def w280 : Nat := 3452792929535052
def w281 : Nat := 14973571288127033280
def w282 : Nat := 18446740710750158064
def w283 : Nat := 18446686903399861248
def w284 : Nat := 18446656872988520624
def w285 : Nat := 1084258120396181252
def w286 : Nat := 18446471433480505352
def w287 : Nat := 6148920210269493850
def w288 : Nat := 273744035641592
def w289 : Nat := 18374348710541708492
def w290 : Nat := 18157327088220883144
def w291 : Nat := 3689367579454030916
def w292 : Nat := 18014674465325120250
def w293 : Nat := 1084258103216312064
def w294 : Nat := 3689517697150995660
def w295 : Nat := 14973359357260730112
def w296 : Nat := 18157382278550649594
def w297 : Nat := 13891565019084669128
def w298 : Nat := 865830239882972164
def w299 : Nat := 150117696964744
def w300 : Nat := 17361564214676728490
def w301 : Nat := 13889359544787725034
def w302 : Nat := 13889171897666519104
def w303 : Nat := 12297650565804591112
def w304 : Nat := 178816668443298
def w305 : Nat := 12297833797699415726
def w306 : Nat := 3689557434188427504
def w307 : Nat := 723399520767576072
def w308 : Nat := 11574429861705458338
def w309 : Nat := 9838265713591618186
def w310 : Nat := 13527611216913742522
def w311 : Nat := 70369817935872250
def w312 : Nat := 14699974363705298124
def w313 : Nat := 14719114078010526788
def w314 : Nat := 3472480621537835706
def w315 : Nat := 9838301035402668714
def w316 : Nat := 205308026731194
def w317 : Nat := 12731870419501494448
def w318 : Nat := 15914838024376868060
def w319 : Nat := 12176793295623334140
def w320 : Nat := 6124988953138320640
def w321 : Nat := 18377781652132396810
def w322 : Nat := 2814792717434890
def w323 : Nat := 18082228416801733360
def w324 : Nat := 216176080698999552
def w325 : Nat := 12249977906276641280
def w326 : Nat := 18442500650315082912
def w327 : Nat := 18442425883524376736
def w328 : Nat := 18445865430774767840
def w329 : Nat := 14758155837546397834
def w330 : Nat := 14771737417492709610
def w331 : Nat := 71814232617722538
def w332 : Nat := 4226574237762572
def w333 : Nat := 15444702400012
def w334 : Nat := 18446612686364969088
def w335 : Nat := 18374963921657330772
def w336 : Nat := 14758164633639422090
def w337 : Nat := 434041037028460038
def w338 : Nat := 18446588436979610226
def w339 : Nat := 3689411731717844076
def w340 : Nat := 18432388304433119104
def w341 : Nat := 12659526935243631788
def w342 : Nat := 14468597526158821578
def w343 : Nat := 1084257055244291596
def w344 : Nat := 868926507577183246
def w345 : Nat := 1085169924773465164
def w346 : Nat := 17361555384223965858
def w347 : Nat := 14757399674194022608
def w348 : Nat := 3688485616509526560
def w349 : Nat := 275908699159280
def w350 : Nat := 17577817561837401072
def w351 : Nat := 220397148788687370
def w352 : Nat := 3382149307433996
def w353 : Nat := 3688503277415051824
def w354 : Nat := 18374906386275420160
def w355 : Nat := 4340403747445028406
def w356 : Nat := 18446478056320077326
def w357 : Nat := 18378344576316145412
def w358 : Nat := 3689486790566326448
def w359 : Nat := 17578581421771172522
def w360 : Nat := 211930866303168
def w361 : Nat := 18446645834922567334
def w362 : Nat := 12297831590086225068
def w363 : Nat := 14757393051354450634
def w364 : Nat := 71777184229818616
def w365 : Nat := 8246779703540740722
def w366 : Nat := 9838387132317104376
def w367 : Nat := 18374967898797047794
def w368 : Nat := 1082006320581971716
def w369 : Nat := 17578661986767729648
def w370 : Nat := 12948869965690413216
def w371 : Nat := 18084855562397962320
def w372 : Nat := 14771469222554815742
def w373 : Nat := 71776978071388360
def w374 : Nat := 14701099404618943492
def w375 : Nat := 14757178912874956808
def w376 : Nat := 17723288258805613764
def w377 : Nat := 8318992938620354560
def w378 : Nat := 8319081243147980880
def w379 : Nat := 5836471947981967440
def w380 : Nat := 18086450584403049210
def w381 : Nat := 18230286513738808574
def w382 : Nat := 3472891254771167282
def w383 : Nat := 6148834113355058188
def w384 : Nat := 13892620275369672840
def w385 : Nat := 18230550327810059502
def w386 : Nat := 13892690918991773896
def w387 : Nat := 18230567988715584766
def w388 : Nat := 14974339614826793610
def w389 : Nat := 18229705894289796332
def w390 : Nat := 13889350714334962402
def w391 : Nat := 14757428373165501162
def w392 : Nat := 9838334149600528584
def w393 : Nat := 14757362144769781422
def w394 : Nat := 18376092776501935876
def w395 : Nat := 11719116830221183658
def w396 : Nat := 17216398176918761196
def w397 : Nat := 11719105792155230368
def w398 : Nat := 578723590317804042
def w399 : Nat := 5859552896077615184
def w400 : Nat := 2459574706947369514
def w401 : Nat := 13310591802206107832
def w402 : Nat := 18388477864458649392
def w403 : Nat := 14974187289516638208
def w404 : Nat := 3472540227093983472
def w405 : Nat := 18442520853841248000
def w406 : Nat := 1085101488764554766
def w407 : Nat := 17213020425657839328
def w408 : Nat := 13474975696904305408
def w409 : Nat := 12948693356635160576
def w410 : Nat := 18070969245931993800
def w411 : Nat := 17365019232399323388
def w412 : Nat := 14766965554206919918
def w413 : Nat := 913681716079365294
def w414 : Nat := 17216923606038006988
def w415 : Nat := 289369521805069324
def w416 : Nat := 4919281870686178508
def w417 : Nat := 14468025737162571968
def w418 : Nat := 12587011257156897804
def w419 : Nat := 17578660895846036210
def w420 : Nat := 18446667911054473914
def w421 : Nat := 15987159432502824140
def w422 : Nat := 6727546665606908940
def w423 : Nat := 4557374594662468620
def w424 : Nat := 936480493413534732
def w425 : Nat := 864704374335605772
def w426 : Nat := 152325310155402
def w427 : Nat := 144689176128915978
def w428 : Nat := 9839389423065401484
def w429 : Nat := 17215835218375274218
def w430 : Nat := 14467963923993233544
def w431 : Nat := 10127619782104352904
def w432 : Nat := 9857403804399208584
def w433 : Nat := 13892690884632035520
def w434 : Nat := 17361376567555522560
def w435 : Nat := 18446725308997431022
def w436 : Nat := 3038287259199220266
def w437 : Nat := 16204198715729174752
def w438 : Nat := 18347944849327586976
def w439 : Nat := 18350759642045021866
def w440 : Nat := 191968863329059498
def w441 : Nat := 12297266423929547432
def w442 : Nat := 144680345676153346
def w443 : Nat := 18445899635894321148
def w444 : Nat := 11577242446809702570
def w445 : Nat := 99342593579610
def w446 : Nat := 3688588214688317296
def w447 : Nat := 18445876425891048160
def w448 : Nat := 4314878765388892
def w449 : Nat := 18446736312703645936
def w450 : Nat := 3692793846665539696
def w451 : Nat := 18445878676453911788
def w452 : Nat := 3461589022559308
def w453 : Nat := 18432385280776142016
def w454 : Nat := 71779048245625514
def w455 : Nat := 17577760043635359648
def w456 : Nat := 14771666773870608554
def w457 : Nat := 1085218492263659640
def w458 : Nat := 4971767608006100044
def w459 : Nat := 18443631291866083568
def w460 : Nat := 3689553018962046188
def w461 : Nat := 3689376409906793548
def w462 : Nat := 11578649830283518124
def w463 : Nat := 3689513281924614344
def w464 : Nat := 217028245160397322
def w465 : Nat := 14757229687978341942
def w466 : Nat := 14410414145352242
def w467 : Nat := 3689464714434419868
def w468 : Nat := 4338721494654139446
def w469 : Nat := 14974337407213602952
def w470 : Nat := 57434965575208140
def w471 : Nat := 71780568664048652
def w472 : Nat := 18442461205335427264
def w473 : Nat := 18374836017531226112
def w474 : Nat := 10995116280320
def w475 : Nat := 4310429179269200
def w476 : Nat := 262697379753708
def w477 : Nat := 1085187585678990428
def w478 : Nat := 71869560386442492
def w479 : Nat := 17361566422289919148
def w480 : Nat := 18229721347582130938
def w481 : Nat := 3472398939849781360
def w482 : Nat := 18226327868150967456
def w483 : Nat := 17577746849495823264
def w484 : Nat := 868922092350801930
def w485 : Nat := 14771675569963632810
def w486 : Nat := 18446639255032668330
def w487 : Nat := 3746751529407685290
def w488 : Nat := 18446546165911473152
def w489 : Nat := 17581950325399462570
def w490 : Nat := 18374770046833544192
def w491 : Nat := 18226341405887887600
def w492 : Nat := 18446682505353349120
def w493 : Nat := 3675064084224570192
def w494 : Nat := 280358285278972
def w495 : Nat := 14973495181306530440
def w496 : Nat := 4340542827076039860
def w497 : Nat := 183231894824614
def w498 : Nat := 18378077377810664448
def w499 : Nat := 17510008549432888320
def w500 : Nat := 6149004099570738854
def w501 : Nat := 71954987285979822
def w502 : Nat := 18432120573351693312
def w503 : Nat := 11936129622089246374
def w504 : Nat := 11578652037896708782
def w505 : Nat := 6438276486395419226
def w506 : Nat := 3675003267487644672
def w507 : Nat := 14355481513623612
def w508 : Nat := 506377898446750724
def w509 : Nat := 18157380070937458936
def w510 : Nat := 18084917375567300744
def w511 : Nat := 4557370179436087304
def w512 : Nat := 4222159011381256
def w513 : Nat := 17795682518166861558
def w514 : Nat := 8608419858368380992
def w515 : Nat := 8608353629972661252
def w516 : Nat := 17868019379585152244
def w517 : Nat := 795738589799057416
def w518 : Nat := 18446712063318287074
def w519 : Nat := 249460290544354
def w520 : Nat := 17213583384201326306
def w521 : Nat := 16204198775858716910
def w522 : Nat := 17654098397235246324
def w523 : Nat := 18446742995672760068
def w524 : Nat := 71776136257798148
def w525 : Nat := 3978653211957855236
def w526 : Nat := 360010910523130884
def w527 : Nat := 14973571339666640844
def w528 : Nat := 17867825109624374340
def w529 : Nat := 5711690228742488064
def w530 : Nat := 18446549756504133444
def w531 : Nat := 87153476390724
def w532 : Nat := 12734772374285254656
def w533 : Nat := 5714873606963416900
def w534 : Nat := 292456916096844804
def w535 : Nat := 12734966644246032560
def w536 : Nat := 12948834643879362688
def w537 : Nat := 18396358957649952512
def w538 : Nat := 26740449211252812
def w539 : Nat := 3617158759600798394
def w540 : Nat := 3964354063235299076
def w541 : Nat := 14974408050835704008
def w542 : Nat := 14483515691338025160
def w543 : Nat := 3619260476077781562
def w544 : Nat := 72052070726761210
def w545 : Nat := 3617009500897293050
def w546 : Nat := 14468034782363699450
def w547 : Nat := 14482108316454144200
def w548 : Nat := 18374840415577738240
def w549 : Nat := 10159993819659996300
def w550 : Nat := 12610232891201326080
def w551 : Nat := 49258722231255180
def w552 : Nat := 18397446718247459920
def w553 : Nat := 8319119726054962000
def w554 : Nat := 10137475821517900940
def w555 : Nat := 13898883480149999842
def w556 : Nat := 18446516178449805498
def w557 : Nat := 16348841531981086912
def w558 : Nat := 18374897590182395904
def w559 : Nat := 69269232566016
def w560 : Nat := 18229635250667695276
def w561 : Nat := 3689418354557416050
def w562 : Nat := 1085174339999846480
def w563 : Nat := 13889251371741382792
def w564 : Nat := 868143887226258500
def w565 : Nat := 864774691540192256
def w566 : Nat := 17510192167874769664
def w567 : Nat := 14699969089485457408
def w568 : Nat := 3674997769929504512
def w569 : Nat := 18445899601534582772
def w570 : Nat := 14757439411231454452
def w571 : Nat := 17361597328874588360
def w572 : Nat := 1085240568395566220
def w573 : Nat := 18445898914339815252
def w574 : Nat := 2459786637813672682
def w575 : Nat := 16861735299544312554
def w576 : Nat := 9404222468949967490
def w577 : Nat := 12008468691120727718
def w578 : Nat := 17867754466002273284
def w579 : Nat := 18157115157354579976
def w580 : Nat := 17867966396868576452
def w581 : Nat := 11719121245447564974
def w582 : Nat := 12587176828146197154
def w583 : Nat := 2459720409417952942
def w584 : Nat := 12538213427866283694
def w585 : Nat := 18374699729628957708
def w586 : Nat := 12586627115281854124
def w587 : Nat := 13903668408726307008
def w588 : Nat := 13455271349018343936
def w589 : Nat := 3472339334293633594
def w590 : Nat := 18446468117765752068
def w591 : Nat := 14757181120488147466
def w592 : Nat := 18445317916933680874
def w593 : Nat := 2852313551741482
def w594 : Nat := 12297796268275174540
def w595 : Nat := 12297862496670894280
def w596 : Nat := 17940925822386501882
def w597 : Nat := 6148922417882684508
def w598 : Nat := 3689356541388077626
def w599 : Nat := 14469160467522439368
def w600 : Nat := 506373483220369408
def w601 : Nat := 8606510212828919664
def w602 : Nat := 17940239237504338056
def w603 : Nat := 15987084373654341768
def w604 : Nat := 15983518966682279376
def w605 : Nat := 2459795468266435314
def w606 : Nat := 5714861512335508548
def w607 : Nat := 13527611517561453312
def w608 : Nat := 5497769246392582144
def w609 : Nat := 17072196900484849824
def w610 : Nat := 18431262713763659720
def w611 : Nat := 3978648796731473920
def w612 : Nat := 18028747355170470450
def w613 : Nat := 18084822448200102450
def w614 : Nat := 289581452671372492
def w615 : Nat := 18085042135777344000
def w616 : Nat := 18446678949120427204
def w617 : Nat := 18414373957459050380
def w618 : Nat := 12649678472152395660
def w619 : Nat := 15914683491453522000
def w620 : Nat := 868645032600407054
def w621 : Nat := 18227471721021373684
def w622 : Nat := 13901135314323947754
def w623 : Nat := 18182435037542415444
def w624 : Nat := 3511172435728281786
def w625 : Nat := 1012760212119882764
def w626 : Nat := 16927554084232937664
def w627 : Nat := 17361623820232876256
def w628 : Nat := 940421143088401420
def w629 : Nat := 578725797930994700
def w630 : Nat := 12297906648934707440
def w631 : Nat := 12297783022596030592
def w632 : Nat := 46359877003818
def w633 : Nat := 13907046108447621312
def w634 : Nat := 18398611118241414996
def w635 : Nat := 18446555322781750356
def w636 : Nat := 18157106326901817344
def w637 : Nat := 12587185658598959786
def w638 : Nat := 12297820552020271778
def w639 : Nat := 18157293974023023274
def w640 : Nat := 578900199373056682
def w641 : Nat := 17564306556793713600
def w642 : Nat := 17578660955975578368
def w643 : Nat := 52355144544288954
def w644 : Nat := 18446614928337898122
def w645 : Nat := 18446743184651321136
def w646 : Nat := 12659248767391674286
def w647 : Nat := 361419384918639876
def w648 : Nat := 12153140206344118432
def w649 : Nat := 6076570103172059216
def w650 : Nat := 12297900026095135466
def w651 : Nat := 13474957005206628864
def w652 : Nat := 4921383587163161676
def w653 : Nat := 15986896717943201244
def w654 : Nat := 2461817710668554794
def w655 : Nat := 13527330841448594362
def w656 : Nat := 9838826464521914506
def w657 : Nat := 9856278179370010824
def w658 : Nat := 12153113714985830536
def w659 : Nat := 578862669948815496
def w660 : Nat := 2459707163738808994
def w661 : Nat := 12610265876550167040
def w662 : Nat := 9838263798036203724
def w663 : Nat := 13889313236450328780
def w664 : Nat := 868926498987248652
def w665 : Nat := 5788621201930014800
def w666 : Nat := 18374403900871474942
def w667 : Nat := 13527405908887011328
def w668 : Nat := 18420003542893920160
def w669 : Nat := 6872211557990727680
def w670 : Nat := 14902075604643794638
def w671 : Nat := 18397485201154441040
def w672 : Nat := 17723336826295808240
def w673 : Nat := 9982943851654580874
def w674 : Nat := 6144129543616877892
def w675 : Nat := 12316969972951591662
def w676 : Nat := 12297904441321516782
def w677 : Nat := 12320347724212513530
def w678 : Nat := 14770906264011328764
def w679 : Nat := 14703351238792891404
def w680 : Nat := 723578337436019370
def w681 : Nat := 14757448241684217084
def w682 : Nat := 6148914326164296960
def w683 : Nat := 67555025218437360
def w684 : Nat := 18446744069414584320

def s0_T : Nat := 434041037028460038
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8,16,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w13,w14],[w22,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w14],[w22,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12306]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1736164148113840152
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,2,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s1_d_2 : List (List Nat) := [[w18,w49,w0],[w4,w1,w114],[w4,w317,w1],[w4,w220,w0],[w436,w1,w0],[w221,w1,w0],[w73,w4,w0],[w22,w56,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 8 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w18,w4,w1,w0],[w4,w1,w49,w0],[w44,w4,w1,w0],[w75,w4,w1,w0],[w4,w1,w0,w13],[w22,w4,w1,w0],[w91,w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 8) (nx := s1_x_2) (decHints s1_P 10 [581519483136]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (decHints s1_P 12 [451118976617130256]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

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
def s2_d_1 : List (List Nat) := [[w4,w317],[w80,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w49,w0],[w19,w4,w0],[w4,w50,w0],[w91,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 16782920098433788136
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,128]
def s3_QM : List Nat := [1,2,4,16]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 110339874523447688
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,128,256]
def s4_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 8191 3 13 8192 67117057 549755813887 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [53216]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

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
def s5_d_1 : List (List Nat) := [[w1,w437],[w318,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w1,w49,w0],[w44,w1,w0],[w75,w1,w0],[w56,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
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

def s7_T : Nat := 170013480133067356
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,5,[0,3,2],false),(12297829382473034410,4,[1,3,2],false),(71777214294589695,3,[1,2,0],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[]),(1,[]),(2,[(1,0,2)]),(2,[]),(2,[(1,1,2)]),(1,[(1,0,2)]),(0,[(2,0,1)]),(1,[(2,1,2)]),(1,[(1,1,2)]),(1,[(2,0,2)]),(3,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(2,[(2,1,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,64,512]
def s7_QM : List Nat := [1,2,32,128,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 15 15 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,2,4,11,16,0,17,3,15,18,19,5,23,26,9,13],[20,21,24,25,27,28,31,10,22,29,30,8,32,12,6,7],[33,34,35,14]]
def s7_d_1 : List (List Nat) := [[w319,w89],[w14,w438]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w319,w4,w7],[w320,w89,w14],[w89,w261,w14],[w169,w89,w14],[w14,w439,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [17544]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w4,w14,w3,w321],[w322,w4,w14,w3],[w109,w22,w14,w3],[w22,w221,w14,w3],[w4,w323,w14,w3],[w9,w4,w121,w3],[w4,w14,w222,w7],[w320,w4,w14,w7],[w89,w4,w14,w3],[w89,w14,w3,w7],[w89,w14,w3],[w223,w14,w3,w7],[w4,w261,w14,w7],[w169,w4,w14,w7],[w440,w0,w14,w3],[w441,w0,w14,w3],[w169,w324,w4,w0],[w89,w1,w14,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 15 [678452981313863765]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 18 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w4,w1,w0,w3,w321],[w322,w4,w1,w0,w3],[w109,w22,w1,w0,w3],[w22,w4,w14,w3],[w22,w4,w1,w3,w7],[w4,w1,w0,w323,w3],[w325,w4,w0,w14,w3],[w4,w1,w0,w121,w3],[w109,w4,w0,w14,w3],[w221,w4,w0,w14,w3],[w442,w4,w0,w14,w3],[w4,w14,w3,w7],[w4,w0,w261,w14,w3],[w4,w0,w14,w3,w443],[w169,w4,w0,w14,w3],[w324,w4,w0,w14,w3],[w89,w4,w1,w0,w3],[w89,w1,w0,w3,w7],[w89,w1,w0,w3],[w223,w1,w0,w3,w7],[w444,w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 73 [2771847377710351448,14488189976925873419,3118944715974030531,13380228264246750107,12734838048535088255,6164110403106972080,693]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 21 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w22,w4,w1,w0,w3],[w325,w4,w1,w0,w3],[w109,w4,w1,w0,w3],[w4,w0,w14,w3],[w4,w1,w0,w3,w7],[w17,w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 21) (nx := s7_x_4) (decHints s7_P 139 [2320623890536902944,3175654151154349598,12840363223709757459,349874818945004230,338247307036504610,8194136213242448158,16981837244277981457,4781728494030397691,12770818772071818946,13942056136036515843,13511042621518128]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 6 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 6) (nx := s7_x_5) (decHints s7_P 19 [16253792743388742113,5966340]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 549447538443290528
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [32,128,256,512,1024]
def s8_QM : List Nat := [1,2,4,8,16,64,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [53216]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 157065433632866862
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(71777214294589695,3,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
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
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,512]
def s9_QM : List Nat := [1,16,64,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,2,1,4,8,5,7,10,9,6]]
def s9_d_2 : List (List Nat) := [[w169,w44,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 1 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w44,w0,w14,w3],[w110,w44,w0,w3],[w169,w4,w1,w0],[w64,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 1) (nx := s9_x_2) (decHints s9_P 2 [17]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 4 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w44,w1,w0,w3],[w4,w1,w0,w14,w3],[w110,w4,w1,w0,w3],[w4,w1,w0,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 4) (nx := s9_x_3) (decHints s9_P 13 [642141387182336]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 17 [2550500375864021472,810]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 18368774315436605162
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s10_QM : List Nat := [1,4,16,256]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [992]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 6755502521843736
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,4],[0,1,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16]
def s11_QM : List Nat := [1,2,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 16383 2 14 16384 16385 268435455 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [53216]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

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
def s12_d_3 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 7318461065330714
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16]
def s13_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 8191 3 13 8192 67117057 549755813887 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2016]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 917310525358666
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (23925738098196565,5,[1,2,4],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (225176545447116,4,[2,3,0],false) := mkSlice (w := 2) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (280375465148160,5,[1,2,0],false) := mkSlice (w := 8) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (723401728380766730,4,[1,3,4],true) := mkSlice (w := 1) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (1095216660735,4,[1,0,2],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (71777214294589695,7,[1,0,4,2],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (281470681808895,6,[1,3,2,0],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (12297829382473034410,5,[2,1,3,4],true) := mkSlice (w := 1) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (18374966859414961920,6,[1,2,0,4],false) := mkSlice (w := 8) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,4,3,2],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (14757395258967641292,5,[2,3,0,4],false) := mkSlice (w := 2) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(57421771435671756,4,[0,2,4],false),(23925738098196565,5,[1,2,4],false),(225176545447116,4,[2,3,0],false),(280375465148160,5,[1,2,0],false),(723401728380766730,4,[1,3,4],true),(6148914691236517205,6,[1,2,3,4],false),(1095216660735,4,[1,0,2],false),(71777214294589695,7,[1,0,4,2],false),(217020518514230019,3,[0,4,3],false),(281470681808895,6,[1,3,2,0],false),(1085102592571150095,6,[0,4,1,3],false),(12297829382473034410,5,[2,1,3,4],true),(18374966859414961920,6,[1,2,0,4],false),(4222189076152335,3,[0,4,1],false),(3689348814741910323,4,[0,4,3,2],false),(14757395258967641292,5,[2,3,0,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2),(1,1,2)]),(1,[(1,1,2),(0,3,0)]),(2,[]),(2,[(1,0,1)]),(2,[(3,0,1)]),(1,[]),(3,[(0,0,1),(1,0,1)]),(3,[(1,1,2),(0,3,0)]),(4,[]),(0,[]),(3,[]),(3,[(0,0,2),(3,3,1)]),(5,[(1,1,3),(2,4,0)]),(6,[]),(7,[(1,2,3),(0,4,0)]),(8,[]),(9,[]),(3,[(0,1,2),(1,3,0)]),(3,[(1,1,2),(2,3,0)]),(1,[(2,0,1),(1,3,2)]),(10,[(2,0,1),(2,1,2)]),(1,[(1,0,2),(2,3,1)]),(1,[(2,0,2),(3,0,2)]),(3,[(0,0,1)]),(2,[(3,1,2)]),(3,[(2,0,1),(3,3,2)]),(3,[(3,0,1),(3,3,2)]),(3,[(3,0,2)]),(3,[(0,0,2)]),(3,[(3,1,2)]),(3,[(0,1,2)]),(0,[(1,0,2)]),(6,[(2,0,1)]),(3,[(1,0,1)]),(2,[(0,1,2),(1,3,0)]),(1,[(3,0,1),(1,3,2)]),(7,[]),(0,[(1,1,2)]),(5,[]),(3,[(0,0,2),(1,3,1)]),(11,[]),(1,[(0,0,1)]),(5,[(2,0,1),(1,4,3)]),(12,[]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(2,1,2)]),(10,[]),(13,[]),(5,[(2,1,3)]),(5,[(1,1,3)]),(14,[]),(12,[(2,0,1),(1,4,2)]),(1,[(0,0,2),(1,3,1)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(5,[(1,1,3),(0,4,0)]),(5,[(3,1,3),(2,1,3)]),(5,[(0,1,3),(3,4,0)]),(3,[(0,1,2),(3,3,0)]),(15,[]),(6,[(1,0,1)]),(3,[(1,0,2)]),(3,[(1,0,2),(0,3,1)]),(3,[(2,0,2)]),(1,[(1,0,2)]),(3,[(2,0,1),(1,3,2)]),(10,[(2,0,1),(1,1,2)]),(3,[(2,0,1)]),(9,[(0,2,3),(3,4,0)]),(10,[(1,1,2),(2,4,3)]),(10,[(1,1,3),(2,4,2)]),(9,[(0,2,3)]),(5,[(3,0,3)]),(5,[(0,0,3)]),(5,[(1,0,3),(2,4,1)]),(5,[(2,0,3),(3,0,3)]),(9,[(1,2,3),(0,4,0)]),(3,[(1,1,2)]),(12,[(1,1,2),(2,4,0)]),(10,[(2,0,1)]),(1,[(2,1,2),(3,1,2)]),(3,[(2,1,2)]),(3,[(3,1,2),(2,1,2)]),(10,[(2,0,1),(2,1,3)]),(3,[(3,0,1)]),(5,[(3,0,1),(1,4,3)]),(5,[(2,0,1)]),(1,[(1,0,1)]),(5,[(2,0,1),(3,4,3)]),(9,[(3,2,3)]),(1,[(2,0,2)]),(10,[(1,1,2)]),(10,[(2,1,2)]),(1,[(3,0,2)]),(12,[(2,0,1)]),(12,[(1,0,1)]),(7,[(1,1,2),(3,4,0)]),(2,[(3,0,1),(3,3,2)]),(2,[(0,1,2)]),(7,[(1,1,2),(1,2,3)]),(7,[(1,1,2),(0,4,3)]),(7,[(1,1,2),(0,4,0)]),(7,[(2,0,3),(1,1,2)]),(7,[(1,1,2),(1,4,3)]),(3,[(1,0,2),(2,3,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(5,[(1,0,1),(0,0,1)]),(0,[(2,0,2)]),(7,[(2,0,3),(1,4,2)]),(0,[(2,1,2)]),(1,[(1,0,2),(0,3,1)]),(7,[(2,0,2),(1,2,3)]),(10,[(2,1,2),(3,4,0)]),(3,[(3,0,1),(1,3,2)]),(5,[(0,0,1)]),(5,[(3,1,3)]),(12,[(0,0,1)]),(5,[(1,0,3)]),(5,[(2,0,3)]),(5,[(0,1,3)]),(7,[(1,1,2)]),(12,[(0,0,2)]),(12,[(3,0,2)]),(10,[(1,1,3)]),(10,[(1,2,3)]),(10,[(2,1,3)]),(12,[(0,1,2)]),(5,[(0,0,3),(3,4,1)]),(5,[(1,0,3),(0,4,1)]),(5,[(3,0,1)]),(7,[(1,2,3)]),(10,[(2,0,1),(1,1,3)]),(10,[(2,1,3),(3,4,0)]),(12,[(3,1,2)]),(7,[(1,2,3),(3,4,0)]),(7,[(2,0,2),(2,0,3)]),(7,[(1,1,2),(3,4,3)]),(7,[(1,1,2),(2,4,3)]),(7,[(0,0,3),(1,4,2)]),(7,[(3,2,3),(3,4,0)]),(7,[(2,0,3)]),(7,[(2,0,2)]),(7,[(2,0,2),(1,4,3)]),(7,[(0,0,3)]),(7,[(0,0,3),(1,1,2)]),(7,[(3,2,3)]),(7,[(1,2,3),(2,4,0)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,6,9,14,16,17],[0,2,4,5,7,8,10,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,64,512,16384,65536,131072]
def s14_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 149 149 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[8,2,10,40,5,38,47,16,60,43,15,9,51,36,13,78],[3,68,92,80,44,64,50,48,87,28,82,65,119,23,106,33],[93,95,19,90,73,88,42,31,77,72,4,41,1,116,62,7],[142,49,29,69,85,46,70,120,39,30,67,125,74,122,54,110],[37,27,14,75,91,118,0,117,132,24,126,127,45,96,1098,143],[53,83,149,159,100,131,145,153,150,152,6,12,160,115,151,56],[123,21,185,193,215,577,135,167,173,194,94,161,174,204,214,362],[525,166,168,181,25,203,59,102,484,103,107,114,136,818,154,155],[156,20,158,165,169,178,179,187,190,195,281,289,89,333,343,344],[377,436,470,493,498,546,1099,164,170,172,182,183,186,188,26,191],[201,205,206,216,235,238,255,300,304,307,335,336,372,382,393,397],[398,430,431,437,485,496,510,518,662,1143,157,162,163,171,176,184],[192,197,200,202,207,211,217,219,223,253,261,264,269,270,287,291],[303,306,311,334,349,99,374,380,391,432,482,505,508,509,515,557],[18,175,177,180,189,196,198,208,212,222,66,71,232,234,240,248],[256,258,259,265,268,271,86,279,280,282,284,285,288,290,297,310],[319,320,321,325,326,331,337,340,351,363,364]]
def s14_d_2 : List (List Nat) := [[w12,w326,w5],[w262,w12,w5],[w12,w327,w5],[w192,w328,w5],[w224,w263,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [60175]) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 5 = s14_d_2.length := rfl
def s14_d_3_0 : List (List Nat) := [[w20,w12,w3,w28],[w16,w95,w1,w7],[w16,w26,w18,w7],[w12,w7,w5,w66],[w445,w30,w1,w0],[w16,w30,w55,w0],[w264,w4,w39,w2],[w20,w24,w3,w15],[w4,w1,w329,w6],[w170,w4,w0,w155],[w225,w99,w5,w6],[w14,w193,w5,w6],[w330,w14,w5,w6],[w14,w41,w5,w265],[w11,w266,w9,w0],[w12,w39,w5,w6],[w12,w57,w58,w5],[w20,w12,w58,w5],[w0,w193,w5,w10],[w12,w0,w39,w5],[w12,w39,w5],[w331,w12,w0,w5],[w1,w326,w5,w6],[w262,w1,w5,w6],[w21,w1,w267,w6],[w332,w1,w5,w6],[w331,w81,w0,w2],[w37,w39,w2,w5],[w111,w262,w1,w2],[w23,w1,w0,w267],[w11,w25,w268,w5],[w446,w1,w5,w6],[w143,w25,w5,w6],[w90,w0,w76,w269],[w1,w329,w5,w6],[w92,w7,w5,w6],[w92,w12,w7,w5],[w12,w46,w5,w31],[w12,w7,w171,w5],[w1,w447,w5,w6],[w1,w327,w5,w6],[w448,w1,w5,w6],[w1,w46,w5,w449],[w450,w1,w46,w5],[w192,w172,w5,w6],[w1,w46,w328,w5],[w333,w1,w46,w5],[w46,w451,w5,w6],[w452,w46,w5,w6],[w1,w263,w5,w270],[w224,w46,w5,w6],[w271,w46,w5,w6],[w0,w172,w334,w5],[w194,w0,w269,w5],[w12,w0,w453,w5],[w12,w57,w173,w5],[w20,w12,w173,w5],[w20,w12,w3,w171],[w0,w193,w5,w31],[w12,w41,w5,w31],[w12,w0,w335,w5],[w454,w12,w0,w5],[w1,w455,w5,w6],[w20,w1,w456,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_0 : LevelN true s14_T 3 s14_d_3_0 := levelStep_fast (nl := 5) (nx := s14_x_2) (decHints s14_P 37 [18430332613357072669,2148770213271510834,3436513899728015356,12753666250200035571,1564069567515458319,15131847482902970143]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_1 : List (List Nat) := [[w100,w1,w41,w6],[w195,w196,w5,w6],[w333,w1,w41,w5],[w1,w336,w41,w6],[w266,w81,w0,w2],[w37,w268,w2,w5],[w0,w196,w5,w265],[w224,w41,w5,w6],[w271,w41,w5,w6],[w170,w0,w155,w5],[w144,w27,w14,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_1 : LevelN true s14_T 3 s14_d_3_1 := levelStep_fast (nl := 5) (nx := s14_x_2) (decHints s14_P 3 [1920333]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3 : List (List Nat) := (s14_d_3_0 ++ s14_d_3_1)
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := (LevelN_append s14_l_3_0 s14_l_3_1)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 75 = s14_d_3.length := by decide +kernel
def s14_d_4_0 : List (List Nat) := [[w12,w40,w3,w5,w6],[w26,w40,w3,w5,w6],[w4,w1,w40,w85,w2],[w26,w4,w40,w7,w2],[w4,w37,w7,w2,w66],[w26,w4,w7,w2,w66],[w1,w13,w7,w28,w6],[w16,w1,w0,w7,w28],[w16,w122,w1,w0,w28],[w226,w122,w1,w0,w2],[w12,w0,w3,w28,w5],[w101,w1,w3,w5,w6],[w20,w1,w3,w28,w6],[w137,w1,w0,w3,w28],[w138,w1,w0,w3,w28],[w1,w7,w28,w6,w34],[w4,w12,w7,w28,w6],[w26,w4,w7,w28,w6],[w4,w1,w227,w28,w6],[w4,w1,w227,w2,w66],[w12,w0,w3,w28,w34],[w122,w4,w12,w0,w28],[w457,w4,w1,w3,w2],[w4,w1,w197,w272,w2],[w101,w4,w1,w272,w2],[w337,w156,w1,w7,w2],[w16,w1,w0,w3,w338],[w16,w198,w1,w0,w3],[w16,w30,w18,w1,w0],[w16,w228,w1,w0,w3],[w95,w1,w13,w7,w2],[w26,w18,w13,w7,w2],[w16,w18,w1,w7,w6],[w16,w95,w1,w0,w3],[w16,w26,w18,w0,w3],[w16,w273,w1,w0,w3],[w1,w7,w5,w6,w66],[w95,w1,w7,w5,w6],[w18,w12,w7,w5,w6],[w26,w18,w7,w5,w6],[w20,w95,w1,w3,w2],[w20,w18,w12,w3,w2],[w12,w0,w3,w5,w66],[w4,w12,w7,w2,w66],[w95,w1,w7,w2,w34],[w26,w18,w7,w2,w34],[w115,w59,w9,w4,w0],[w157,w4,w1,w7,w6],[w4,w12,w7,w158,w6],[w1,w7,w5,w6,w139],[w1,w174,w7,w5,w6],[w44,w12,w7,w5,w6],[w4,w274,w0,w99,w2],[w60,w1,w77,w3,w2],[w8,w1,w77,w3,w15],[w30,w4,w1,w0,w45],[w9,w0,w3,w42,w112],[w16,w30,w19,w1,w0],[w16,w123,w19,w0,w3],[w16,w199,w1,w0,w3],[w8,w126,w1,w0,w229],[w9,w458,w4,w0,w2],[w4,w126,w1,w229,w6],[w36,w126,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 75) (nx := s14_x_3) (decHints s14_P 37 [6589313938099319248,1006307139402129181,2248137474452561840,18311357062574977789,15129578936274394993,44476608285]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w175,w4,w1,w459,w2],[w102,w0,w3,w5,w10],[w21,w1,w3,w29,w5],[w102,w0,w3,w5,w96],[w4,w35,w3,w29,w96],[w4,w0,w82,w29,w96],[w460,w4,w0,w3,w29],[w461,w4,w0,w3,w29],[w30,w21,w4,w1,w29],[w113,w21,w4,w1,w29],[w339,w4,w0,w3,w2],[w4,w0,w340,w29,w96],[w339,w4,w0,w3,w29],[w275,w21,w4,w1,w29],[w113,w4,w341,w1,w2],[w21,w462,w4,w1,w2],[w116,w0,w3,w5,w10],[w176,w116,w0,w3,w5],[w16,w1,w53,w3,w5],[w16,w24,w0,w3,w10],[w8,w32,w14,w7,w2],[w4,w14,w7,w2,w86],[w16,w4,w14,w7,w10],[w4,w103,w14,w7,w2],[w4,w342,w14,w7,w2],[w16,w4,w1,w7,w31],[w4,w1,w268,w2,w86],[w26,w4,w32,w7,w2],[w16,w30,w104,w1,w0],[w16,w30,w69,w1,w0],[w69,w1,w13,w39,w2],[w16,w4,w1,w0,w105],[w16,w30,w56,w1,w0],[w16,w4,w53,w3,w10],[w16,w463,w4,w0,w3],[w16,w4,w1,w39,w10],[w111,w16,w30,w1,w0],[w16,w4,w1,w0,w177],[w16,w30,w75,w1,w0],[w4,w1,w103,w39,w2],[w145,w4,w1,w39,w2],[w16,w464,w4,w1,w3],[w16,w54,w1,w7,w6],[w16,w26,w4,w1,w7],[w4,w465,w0,w3,w2],[w16,w466,w4,w0,w3],[w22,w9,w4,w85,w2],[w113,w22,w124,w1,w2],[w20,w1,w3,w2,w106],[w8,w276,w1,w0,w106],[w4,w1,w39,w2,w106],[w146,w20,w1,w3,w2],[w20,w61,w3,w2,w10],[w11,w20,w61,w3,w2],[w264,w4,w0,w58,w2],[w61,w4,w39,w2,w10],[w125,w0,w3,w5,w10],[w11,w20,w1,w3,w62],[w20,w125,w1,w3,w2],[w125,w0,w3,w5,w230],[w277,w1,w0,w3,w62],[w467,w4,w0,w3,w2],[w20,w127,w1,w3,w2],[w4,w127,w1,w39,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 75) (nx := s14_x_3) (decHints s14_P 23 [2382649467272556839,559378473228031407,15119274782844502831,1]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w1,w0,w3,w155,w128],[w468,w4,w0,w3,w2],[w0,w53,w3,w5,w10],[w1,w53,w3,w5,w6],[w65,w0,w3,w5,w10],[w24,w0,w3,w15,w5],[w9,w20,w24,w3,w2],[w21,w24,w0,w3,w5],[w25,w1,w27,w3,w6],[w60,w20,w1,w3,w2],[w8,w20,w1,w3,w15],[w8,w0,w78,w3,w10],[w8,w11,w0,w78,w3],[w8,w11,w9,w20,w3],[w65,w159,w0,w3,w5],[w1,w469,w0,w27,w3],[w140,w14,w3,w5,w6],[w147,w14,w3,w5,w6],[w36,w12,w14,w3,w5],[w178,w4,w25,w0,w2],[w4,w25,w0,w105,w2],[w36,w25,w1,w7,w6],[w26,w4,w25,w7,w6],[w36,w26,w25,w0,w3],[w140,w1,w7,w5,w6],[w147,w1,w7,w5,w6],[w36,w12,w1,w7,w5],[w36,w23,w1,w7,w5],[w143,w4,w1,w5,w6],[w4,w12,w7,w5,w31],[w4,w100,w1,w7,w6],[w343,w4,w1,w46,w2],[w344,w4,w1,w76,w2],[w200,w194,w4,w0,w2],[w147,w0,w3,w5,w31],[w4,w1,w0,w97,w155],[w231,w170,w4,w0,w2],[w4,w1,w0,w97,w278],[w1,w232,w3,w5,w70],[w93,w1,w0,w5,w70],[w470,w0,w3,w5,w70],[w12,w14,w7,w5,w6],[w17,w12,w14,w5,w6],[w225,w12,w3,w5,w6],[w12,w14,w99,w5,w6],[w93,w12,w14,w5,w6],[w12,w233,w3,w5,w6],[w12,w14,w43,w5,w6],[w63,w12,w14,w5,w6],[w12,w14,w3,w29,w5],[w98,w14,w3,w5,w6],[w195,w14,w41,w2,w5],[w12,w0,w3,w15,w5],[w23,w1,w0,w83,w5],[w11,w9,w0,w83,w5],[w266,w1,w0,w2,w15],[w471,w1,w0,w2,w5],[w9,w0,w105,w2,w5],[w178,w9,w0,w2,w5],[w9,w12,w7,w5,w6],[w9,w26,w7,w5,w6],[w71,w3,w5,w10,w6],[w25,w0,w105,w2,w5],[w178,w25,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 75) (nx := s14_x_3) (decHints s14_P 52 [8453051232365277730,6607046762267612591,17739443762816319232,14246942856835260685,17379118418463405503,10329950350903668739,7363361]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_3 : List (List Nat) := [[w1,w0,w105,w5,w6],[w17,w12,w0,w5,w10],[w17,w21,w1,w5,w6],[w21,w12,w3,w5,w6],[w12,w0,w58,w5,w6],[w93,w12,w0,w5,w10],[w234,w0,w3,w5,w10],[w279,w12,w0,w3,w5],[w12,w57,w3,w5,w10],[w20,w12,w3,w5,w10],[w21,w12,w0,w3,w5],[w12,w0,w43,w5,w10],[w12,w0,w58,w5],[w345,w1,w3,w5,w6],[w1,w57,w58,w5,w6],[w20,w1,w58,w5,w6],[w129,w21,w1,w5,w6],[w1,w346,w3,w5,w6],[w21,w1,w43,w5,w6],[w1,w41,w5,w10,w6],[w178,w1,w0,w5,w6],[w81,w0,w58,w2,w5],[w37,w0,w58,w2,w5],[w20,w179,w3,w2,w10],[w111,w20,w1,w58,w2],[w21,w1,w0,w267,w2],[w23,w129,w1,w0,w5],[w332,w1,w0,w2,w5],[w1,w0,w472,w2,w5],[w11,w71,w3,w5,w6],[w11,w25,w0,w473,w5],[w11,w20,w25,w3,w6],[w11,w1,w41,w5,w6],[w11,w20,w179,w3,w2],[w12,w71,w3,w5,w6],[w26,w71,w3,w5,w6],[w102,w1,w7,w5,w6],[w201,w1,w7,w5,w6],[w25,w12,w7,w5,w6],[w26,w25,w7,w5,w6],[w20,w201,w1,w3,w2],[w20,w25,w12,w3,w2],[w20,w102,w1,w3,w6],[w20,w201,w1,w3,w6],[w20,w25,w12,w3,w6],[w20,w26,w25,w3,w6],[w1,w347,w7,w5,w6],[w90,w12,w7,w5,w6],[w200,w90,w0,w76,w2],[w143,w1,w0,w5,w6],[w12,w0,w7,w5,w31],[w100,w1,w0,w7,w6],[w23,w12,w7,w5,w6],[w143,w12,w1,w5,w6],[w143,w1,w5,w6],[w234,w1,w7,w5,w6],[w12,w7,w5,w6,w31],[w12,w7,w5,w31],[w12,w1,w46,w5,w6],[w12,w1,w7,w29,w5],[w1,w46,w5,w6,w31],[w1,w7,w171,w5,w6],[w1,w7,w112,w5,w6],[w23,w26,w7,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_3 : LevelN true s14_T 4 s14_d_4_3 := levelStep_fast (nl := 75) (nx := s14_x_3) (decHints s14_P 121 [2102159726276358908,15501218360562143803,2099278588931747617,17892551857456404287,17478334850231377251,17357223902159716325,11886045804763721648,4958814642440887599,5718316923878439759,18167646174633139974,6568288933902285915,1151940673389264834,13200046503939575595,13352992515102283509,8048199094206002613,14194589127435836161,313419311535]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_4 : List (List Nat) := [[w23,w1,w46,w5,w6],[w23,w1,w7,w29,w5],[w100,w1,w7,w5,w6],[w100,w1,w7,w6],[w26,w1,w46,w5,w6],[w192,w1,w46,w5,w6],[w1,w46,w172,w5,w6],[w280,w1,w46,w5,w6],[w348,w1,w46,w5,w6],[w1,w263,w46,w5,w6],[w1,w46,w5,w6,w270],[w474,w1,w46,w5,w6],[w475,w1,w46,w5,w6],[w98,w1,w7,w5,w6],[w1,w0,w46,w334,w5],[w192,w0,w172,w2,w5],[w343,w1,w46,w2,w5],[w476,w1,w0,w46,w5],[w344,w1,w76,w2,w5],[w1,w0,w76,w269,w5],[w200,w194,w0,w2,w5],[w1,w281,w0,w5,w6],[w17,w12,w0,w5,w31],[w17,w100,w1,w0,w6],[w1,w0,w193,w2,w5],[w349,w1,w41,w5,w6],[w12,w0,w99,w5,w31],[w93,w12,w0,w5,w31],[w12,w232,w3,w5,w6],[w12,w0,w3,w5,w282],[w12,w350,w3,w5,w6],[w92,w0,w3,w5,w6],[w12,w0,w173,w5,w6],[w92,w12,w0,w3,w5],[w12,w57,w3,w5,w31],[w20,w12,w3,w5,w31],[w12,w0,w43,w5,w31],[w63,w12,w0,w5,w31],[w12,w0,w173,w5],[w12,w0,w3,w171,w5],[w93,w1,w57,w5,w6],[w20,w93,w1,w5,w6],[w20,w12,w1,w3,w29],[w1,w0,w193,w5,w6],[w12,w1,w41,w5,w6],[w1,w330,w0,w5,w6],[w477,w1,w3,w5,w6],[w1,w57,w173,w5,w6],[w20,w1,w173,w5,w6],[w20,w1,w3,w171,w6],[w1,w41,w5,w6,w31],[w478,w1,w0,w5,w6],[w1,w0,w335,w5,w6],[w20,w1,w3,w112,w6],[w63,w1,w0,w112,w6],[w1,w479,w3,w5,w6],[w23,w20,w1,w3,w29],[w23,w1,w41,w5,w6],[w20,w100,w1,w3,w6],[w100,w1,w0,w43,w6],[w63,w100,w1,w0,w6],[w100,w1,w480,w3,w6],[w481,w100,w1,w3,w6],[w26,w232,w3,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_4 : LevelN true s14_T 4 s14_d_4_4 := levelStep_fast (nl := 75) (nx := s14_x_3) (decHints s14_P 114 [10324209741608711023,18356196967453786869,17852514917011591082,18213805212426809208,10332100114238680918,1004338861351171576,17704166586528258913,17433946348410854338,1670573624966836689,17829582695708229407,1283772124038475672,2131594430432257009,17496729869708574493,15776950247174401988,14626300961893183791,8063119822995726399,17383635024237000438,7998555636928093453,60419173322227]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_5 : List (List Nat) := [[w26,w0,w3,w5,w282],[w26,w1,w41,w5,w6],[w1,w482,w3,w5,w6],[w1,w483,w3,w5,w6],[w351,w1,w3,w5,w6],[w484,w1,w3,w5,w6],[w20,w1,w485,w3,w6],[w20,w1,w3,w486,w6],[w98,w20,w1,w3,w6],[w195,w1,w41,w5,w6],[w1,w41,w196,w5,w6],[w352,w1,w41,w5,w6],[w353,w1,w41,w5,w6],[w81,w0,w3,w5,w283],[w81,w487,w0,w3,w2],[w81,w0,w3,w488,w5],[w81,w0,w489,w3,w2],[w81,w0,w490,w2,w5],[w37,w232,w3,w2,w5],[w37,w0,w3,w5,w283],[w37,w491,w3,w2,w5],[w37,w0,w3,w5,w492],[w37,w0,w354,w2,w5],[w111,w351,w1,w3,w2],[w111,w20,w1,w3,w283],[w20,w493,w1,w3,w2],[w1,w0,w41,w5,w265],[w195,w0,w196,w2,w5],[w494,w1,w0,w41,w5],[w1,w336,w0,w41,w2],[w224,w0,w41,w2,w5],[w271,w0,w41,w2,w5],[w1,w0,w97,w155,w5],[w231,w170,w0,w2,w5],[w1,w0,w97,w278,w5],[w1,w495,w0,w97,w2],[w24,w0,w3,w15,w128],[w59,w4,w24,w0,w15],[w355,w4,w0,w3,w2],[w60,w1,w0,w3,w45],[w59,w4,w1,w0,w45],[w8,w59,w1,w0,w128],[w8,w117,w0,w7,w15],[w8,w59,w117,w0,w15],[w8,w148,w1,w7,w356],[w24,w1,w27,w3,w284],[w24,w27,w14,w7,w2],[w24,w0,w27,w3,w15],[w24,w0,w27,w3,w160],[w11,w24,w27,w3,w6],[w144,w1,w0,w27,w2],[w8,w496,w1,w3,w2],[w60,w1,w53,w3,w2],[w8,w1,w53,w3,w45],[w8,w285,w1,w53,w2],[w8,w24,w53,w3,w15],[w8,w1,w53,w3,w15],[w8,w52,w53,w3,w10],[w8,w11,w53,w3,w6],[w8,w1,w0,w118,w45],[w8,w1,w0,w357,w45],[w8,w1,w0,w118,w284],[w8,w285,w161,w1,w2],[w8,w161,w24,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_5 : LevelN true s14_T 4 s14_d_4_5 := levelStep_fast (nl := 75) (nx := s14_x_3) (decHints s14_P 36 [2368676929598197232,9723433170874872818,4307957543454243727,16106835098891189391,16933165012916427984,15635810926445707724,34]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_6 : List (List Nat) := [[w8,w24,w0,w118,w15],[w8,w144,w0,w14,w2],[w60,w24,w0,w3,w15],[w8,w24,w0,w7,w15],[w8,w59,w24,w0,w15],[w8,w9,w144,w0,w2],[w8,w52,w21,w24,w3],[w8,w11,w358,w0,w3],[w8,w144,w1,w0,w229],[w8,w107,w14,w7,w2],[w8,w355,w0,w3,w2],[w8,w65,w0,w3,w160],[w60,w1,w0,w359,w3],[w8,w0,w74,w3,w15],[w8,w9,w1,w39,w15],[w8,w360,w59,w9,w0],[w8,w59,w1,w0,w45],[w8,w1,w0,w235,w15],[w8,w1,w0,w39,w15],[w8,w1,w39,w15],[w8,w1,w0,w177,w15],[w8,w9,w0,w105,w2],[w8,w52,w1,w0,w105],[w8,w52,w129,w21,w1],[w137,w30,w4,w1,w0],[w137,w123,w4,w0,w3],[w4,w80,w202,w3,w2],[w225,w4,w99,w2,w6],[w138,w1,w0,w3,w286],[w497,w1,w0,w3,w2],[w1,w0,w3,w2,w361],[w1,w0,w3,w45,w112],[w1,w0,w3,w45,w361],[w4,w1,w35,w83,w15],[w4,w1,w0,w498,w15],[w4,w1,w0,w236,w83],[w4,w1,w0,w499,w236],[w23,w4,w1,w39,w15],[w11,w9,w4,w39,w15],[w500,w1,w0,w3,w2],[w4,w1,w39,w2,w128],[w501,w4,w1,w0,w2],[w180,w4,w1,w39,w2],[w4,w1,w0,w502,w15],[w4,w12,w7,w15,w6],[w26,w4,w7,w15,w6],[w4,w1,w235,w15,w6],[w4,w1,w39,w15,w6],[w4,w1,w39,w15,w282],[w9,w4,w74,w39,w2],[w4,w0,w74,w39,w2],[w4,w74,w39,w2],[w9,w69,w4,w39,w2],[w4,w1,w181,w85,w2],[w4,w1,w203,w39,w2],[w4,w124,w1,w39,w2],[w503,w1,w0,w3,w2],[w504,w4,w1,w0,w2],[w113,w4,w1,w0,w45],[w505,w1,w0,w3,w2],[w92,w4,w0,w7,w2],[w287,w1,w7,w2,w6],[w4,w362,w1,w7,w2],[w4,w37,w7,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_6 : LevelN true s14_T 4 s14_d_4_6 := levelStep_fast (nl := 75) (nx := s14_x_3) (decHints s14_P 26 [8939182504900283791,16553014677177377294,2091277381140989888]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_7 : List (List Nat) := [[w4,w363,w1,w7,w2],[w26,w4,w37,w7,w2],[w36,w162,w1,w7,w2],[w92,w4,w7,w2,w6],[w92,w4,w12,w7,w2],[w17,w92,w4,w0,w2],[w92,w4,w0,w99,w2],[w93,w92,w4,w0,w2],[w506,w92,w4,w0,w2],[w507,w92,w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_7 : LevelN true s14_T 4 s14_d_4_7 := levelStep_fast (nl := 75) (nx := s14_x_3) (decHints s14_P 8 [8283543895686520093,91]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := (((s14_d_4_0 ++ s14_d_4_1) ++ (s14_d_4_2 ++ s14_d_4_3)) ++ ((s14_d_4_4 ++ s14_d_4_5) ++ (s14_d_4_6 ++ s14_d_4_7)))
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append (LevelN_append (LevelN_append s14_l_4_0 s14_l_4_1) (LevelN_append s14_l_4_2 s14_l_4_3)) (LevelN_append (LevelN_append s14_l_4_4 s14_l_4_5) (LevelN_append s14_l_4_6 s14_l_4_7)))
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 458 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w9,w1,w40,w3,w2,w5],[w1,w40,w7,w2,w5],[w1,w40,w3,w2,w5,w6],[w1,w40,w3,w5,w6],[w1,w0,w3,w2,w5,w66],[w288,w1,w0,w3,w2,w5],[w4,w1,w40,w237,w2],[w4,w1,w40,w3,w2,w70],[w4,w1,w40,w3,w2,w15],[w9,w4,w40,w3,w2,w10],[w4,w1,w0,w3,w2,w86],[w4,w1,w40,w7,w2,w10],[w21,w4,w1,w40,w3,w2],[w508,w4,w1,w0,w3,w2],[w30,w4,w1,w0,w40,w2],[w4,w1,w94,w40,w3,w2],[w4,w1,w0,w509,w3,w2],[w4,w1,w40,w7,w2,w6],[w4,w1,w0,w7,w2,w66],[w84,w4,w1,w40,w7,w2],[w4,w1,w40,w7,w2,w66],[w4,w1,w7,w2,w66],[w288,w4,w1,w7,w2],[w26,w4,w0,w40,w3,w2],[w4,w12,w40,w3,w2,w6],[w26,w4,w40,w3,w2,w6],[w4,w1,w40,w238,w2],[w364,w4,w1,w0,w40,w2],[w4,w37,w0,w3,w2,w66],[w26,w4,w0,w3,w2,w66],[w101,w4,w1,w3,w2,w66],[w364,w4,w1,w0,w2,w66],[w1,w0,w13,w7,w2,w28],[w1,w0,w13,w3,w28,w6],[w51,w1,w0,w13,w3,w28],[w1,w0,w182,w13,w3,w28],[w1,w0,w3,w2,w28,w34],[w16,w1,w0,w13,w3,w28],[w16,w1,w0,w3,w2,w28],[w16,w1,w0,w3,w28],[w1,w0,w510,w13,w3,w2],[w226,w1,w0,w13,w3,w2],[w226,w1,w0,w3,w2,w28],[w122,w1,w0,w13,w2,w28],[w1,w0,w3,w28,w5,w6],[w101,w1,w0,w3,w2,w5],[w20,w1,w0,w3,w2,w28],[w1,w80,w0,w3,w2,w28],[w4,w1,w0,w3,w28,w70],[w511,w4,w1,w0,w3,w2],[w47,w1,w0,w3,w2,w28],[w4,w1,w35,w3,w28],[w4,w1,w0,w82,w28],[w11,w122,w4,w1,w0,w28],[w4,w1,w0,w7,w28,w6],[w4,w1,w7,w28,w6],[w4,w1,w7,w2,w28,w66],[w239,w4,w1,w7,w2,w28],[w101,w4,w1,w0,w7,w2],[w4,w1,w0,w227,w2,w28],[w4,w1,w0,w227,w2],[w4,w12,w0,w3,w2,w28],[w101,w4,w1,w3,w2,w6],[w1,w0,w3,w28,w6,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 269 [17295357762445628485,3841578659801276273,12960722014332331229,15939889636612176530,5395868739000193722,2254862984554918043,12876723454135090641,11215005111444222649,2235790795278560733,5556810756607770637,5560781345380840691,6148626994462417999,9200200194192757101,13267451667960626111,17808452438298923774,1951466627719451922,1230662332933811061,2281665921499114011,1232598345312181941,3005114394390538779,11182071305131046564,14655830630590039538,8358075861034646575,16125994820970128605,16965919585064397568,16942202722164130548,3155664115516296171,1099714071576177611,4595344616805313319,1280]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w4,w12,w0,w3,w28,w6],[w4,w12,w0,w3,w28],[w26,w4,w0,w3,w28,w6],[w4,w1,w197,w3,w28,w6],[w101,w4,w1,w3,w28,w6],[w122,w4,w1,w0,w28,w6],[w183,w1,w0,w3,w2,w28],[w52,w101,w4,w1,w3,w2],[w81,w4,w0,w3,w2,w28],[w4,w1,w197,w3,w2,w66],[w122,w4,w1,w197,w0,w2],[w4,w37,w0,w3,w2,w28],[w122,w4,w1,w0,w2,w66],[w239,w101,w4,w1,w3,w2],[w239,w122,w4,w1,w0,w2],[w122,w101,w4,w1,w0,w2],[w101,w149,w1,w0,w3,w2],[w512,w101,w4,w1,w0,w2],[w4,w1,w0,w272,w2,w28],[w156,w1,w0,w513,w3,w2],[w337,w156,w1,w0,w3,w2],[w156,w1,w0,w7,w2],[w130,w18,w1,w7,w2],[w1,w0,w13,w3,w2,w338],[w16,w365,w1,w0,w3,w2],[w198,w1,w0,w13,w3,w2],[w16,w18,w1,w0,w3,w10],[w30,w18,w1,w0,w13,w2],[w228,w1,w0,w13,w3,w2],[w18,w204,w1,w0,w3,w2],[w16,w33,w18,w1,w0,w3],[w18,w1,w13,w7,w2,w6],[w16,w18,w1,w0,w7,w2],[w95,w1,w0,w13,w3,w2],[w26,w18,w0,w13,w3,w2],[w16,w18,w1,w0,w3,w6],[w273,w1,w0,w13,w3,w2],[w16,w51,w18,w1,w0,w3],[w18,w0,w13,w289,w3,w2],[w226,w16,w1,w0,w3,w2],[w18,w1,w0,w78,w3,w2],[w9,w20,w18,w1,w3,w2],[w18,w1,w7,w5,w6],[w95,w1,w0,w3,w2,w5],[w18,w12,w0,w3,w2,w5],[w20,w18,w1,w3,w2,w6],[w1,w0,w3,w5,w6,w66],[w95,w1,w0,w3,w5,w6],[w18,w12,w0,w3,w5,w6],[w26,w18,w0,w3,w5,w6],[w137,w18,w1,w0,w3,w2],[w514,w4,w1,w0,w3,w2],[w18,w4,w0,w74,w3,w2],[w138,w18,w1,w0,w3,w2],[w515,w4,w1,w0,w3,w2],[w9,w198,w4,w0,w3,w2],[w4,w1,w0,w516,w3,w2],[w18,w4,w1,w0,w85,w2],[w517,w4,w1,w0,w3,w2],[w95,w4,w1,w0,w7,w2],[w26,w18,w4,w0,w7,w2],[w4,w1,w7,w2,w6,w66],[w95,w4,w1,w7,w2,w6],[w95,w4,w1,w7,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 209 [18059911385894287695,6853821241322746241,3453112020088582589,3521576129191489201,10366639815153356281,12966552780900006210,17644186161881760500,17625843254899564328,4270207336639737869,17481809447726805682,12771928439067062245,12683738126895826357,17550308912483708837,5711965447389687674,17691253481031043835,18401427081532497844,3993272915859095302,17992051945550585347,685841608317810,15346050062886112757,3387955780202202096,8210087370846573303,5804901313305441391,7247056833753600399,8284564899487266034,17737913269818291599,7369185877122625302,45797277919]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w18,w1,w7,w2,w6,w34],[w18,w4,w12,w7,w2,w6],[w26,w18,w4,w7,w2,w6],[w366,w4,w1,w7,w2],[w4,w12,w0,w3,w2,w66],[w95,w1,w0,w3,w2,w34],[w18,w12,w0,w3,w2,w34],[w26,w18,w0,w3,w2,w34],[w8,w9,w184,w0,w3,w2],[w8,w9,w49,w0,w3,w15],[w8,w130,w1,w7,w2],[w4,w184,w0,w3,w163,w2],[w240,w4,w184,w0,w3,w2],[w9,w4,w0,w3,w2,w518],[w519,w9,w4,w0,w3,w2],[w9,w4,w520,w0,w3,w2],[w115,w9,w4,w0,w3,w15],[w59,w9,w4,w49,w0,w2],[w9,w4,w274,w0,w3,w2],[w115,w9,w4,w0,w3,w48],[w241,w4,w1,w7,w2],[w130,w4,w87,w1,w7,w2],[w130,w131,w4,w1,w3,w2],[w115,w4,w1,w7,w6],[w115,w131,w4,w1,w0,w3],[w4,w1,w242,w7,w2,w6],[w4,w1,w242,w7,w2],[w241,w4,w1,w7,w2,w6],[w4,w49,w0,w202,w3,w2],[w4,w1,w521,w0,w3,w2],[w4,w1,w114,w7,w2,w6],[w4,w1,w0,w7,w2,w139],[w157,w4,w1,w0,w7,w2],[w4,w12,w0,w114,w3,w2],[w157,w4,w1,w0,w3,w6],[w157,w4,w1,w0,w3,w139],[w4,w12,w0,w3,w2,w139],[w4,w1,w0,w114,w367,w2],[w157,w4,w1,w0,w367,w2],[w4,w1,w0,w7,w158,w6],[w4,w1,w7,w158,w6],[w4,w12,w0,w3,w158,w6],[w156,w1,w0,w132,w2],[w44,w1,w7,w5,w6],[w1,w0,w3,w5,w6,w139],[w1,w174,w0,w3,w5,w6],[w44,w12,w0,w3,w5,w6],[w4,w1,w174,w0,w7,w2],[w44,w4,w12,w0,w7,w2],[w4,w1,w7,w2,w6,w139],[w4,w1,w174,w7,w2,w6],[w44,w4,w12,w7,w2,w6],[w4,w12,w274,w0,w3,w2],[w44,w4,w12,w0,w99,w2],[w8,w9,w1,w77,w3,w2],[w8,w1,w77,w3,w2,w6],[w8,w1,w0,w3,w2,w185],[w4,w1,w77,w3,w2,w15],[w9,w4,w77,w3,w2,w10],[w150,w4,w1,w77,w3,w2],[w21,w4,w1,w77,w3,w2],[w30,w4,w1,w0,w77,w2],[w4,w1,w94,w77,w3,w2],[w164,w4,w1,w3,w2,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 199 [17330965988241505375,5720679962339807108,47766855635379955,6273330594558966480,17307215717549668399,12254594133786898388,1621589459885638656,12879504244193879281,4436239538352140290,9441152771990626304,6967262528934387773,17513921386475331590,17490484773301562096,12852036824602979242,14684931516268714789,2165685929695471172,13524198672028344987,1609199867661817,6568375913726024623,10331956894623533999,9868916577661416886,4119450326537380853,185266146091]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w4,w1,w119,w77,w3,w2],[w4,w1,w0,w522,w3,w2],[w8,w1,w0,w3,w2,w45],[w8,w1,w0,w3,w45],[w4,w1,w0,w3,w45,w10],[w33,w4,w1,w0,w3,w45],[w4,w1,w0,w3,w45,w48],[w72,w4,w1,w0,w3,w45],[w4,w1,w0,w3,w88,w45],[w4,w1,w0,w3,w45,w523],[w524,w4,w1,w0,w3,w45],[w4,w1,w0,w290,w3,w2],[w30,w79,w4,w1,w0,w2],[w525,w4,w1,w0,w3,w2],[w526,w4,w1,w0,w3,w2],[w368,w4,w1,w527,w0,w2],[w16,w1,w0,w3,w2,w42],[w16,w1,w0,w3,w42],[w22,w164,w1,w3,w2,w42],[w24,w1,w0,w3,w42,w5],[w1,w0,w27,w3,w2,w42],[w8,w9,w0,w3,w2,w42],[w8,w164,w1,w0,w3,w2],[w4,w1,w0,w3,w15,w42],[w9,w64,w0,w3,w2,w42],[w9,w4,w0,w3,w15,w42],[w9,w4,w0,w67,w3,w42],[w291,w4,w1,w0,w3,w42],[w164,w4,w1,w3,w2,w6],[w164,w205,w1,w0,w3,w2],[w16,w19,w1,w0,w3,w10],[w30,w19,w1,w0,w13,w2],[w19,w204,w1,w0,w3,w2],[w16,w33,w19,w1,w0,w3],[w16,w19,w1,w0,w3,w48],[w16,w72,w19,w1,w0,w3],[w123,w19,w0,w13,w3,w2],[w199,w1,w0,w13,w3,w2],[w19,w1,w0,w292,w3,w2],[w22,w21,w19,w1,w3,w2],[w30,w22,w19,w1,w0,w2],[w19,w1,w27,w3,w2,w6],[w60,w19,w1,w0,w3,w2],[w8,w19,w1,w0,w3,w15],[w9,w60,w19,w0,w3,w2],[w8,w9,w19,w0,w3,w15],[w8,w9,w19,w0,w67,w3],[w8,w126,w1,w0,w2],[w8,w186,w1,w0,w3,w2],[w4,w186,w14,w3,w2,w6],[w36,w19,w14,w3,w2,w6],[w30,w9,w19,w4,w0,w2],[w9,w19,w0,w3,w2,w112],[w59,w9,w19,w4,w0,w2],[w9,w4,w0,w528,w3,w2],[w9,w199,w4,w0,w3,w2],[w4,w126,w1,w0,w2,w10],[w19,w4,w1,w0,w85,w2],[w4,w126,w1,w0,w2,w229],[w4,w126,w1,w2,w6],[w4,w1,w7,w2,w6,w185],[w4,w186,w1,w7,w2,w6],[w36,w19,w1,w7,w2,w6],[w529,w175,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 146 [14061354865640287129,10427964797340103355,3593936492104589887,3472278817677684832,12121022206778129,17550395185969472752,11753461651847557016,7781556049723061505,1005501049506349436,16167922871287458589,13631566977585692849,18066784801061514187,13443204137230532776,3851589874748074,1561197124]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_4 : List (List Nat) := [[w175,w4,w1,w0,w2,w530],[w531,w175,w4,w1,w0,w2],[w175,w4,w532,w1,w0,w2],[w36,w186,w1,w0,w3,w2],[w19,w4,w0,w369,w3,w2],[w533,w4,w1,w0,w3,w2],[w534,w4,w1,w0,w3,w2],[w4,w535,w1,w0,w3,w2],[w243,w55,w4,w1,w0,w2],[w1,w0,w3,w2,w151,w5],[w243,w4,w1,w0,w2,w151],[w98,w1,w0,w3,w2,w5],[w55,w0,w3,w2,w5,w10],[w11,w55,w0,w3,w2,w5],[w55,w4,w35,w3,w2],[w55,w4,w0,w82,w2],[w30,w55,w4,w1,w0,w2],[w4,w536,w0,w3,w2,w10],[w30,w55,w4,w0,w2,w10],[w30,w55,w4,w0,w2],[w55,w4,w0,w537,w2],[w55,w0,w3,w2,w151,w5],[w243,w55,w4,w0,w2,w151],[w243,w55,w4,w0,w2],[w98,w55,w0,w3,w2,w5],[w1,w0,w3,w29,w5,w10],[w11,w1,w0,w3,w29,w5],[w102,w1,w0,w3,w2,w5],[w102,w1,w0,w3,w29,w5],[w1,w0,w3,w29,w5,w96],[w98,w1,w0,w3,w29,w5],[w141,w1,w0,w3,w29,w5],[w4,w1,w35,w3,w29],[w4,w1,w0,w82,w29],[w4,w38,w0,w3,w29,w96],[w4,w102,w0,w3,w2,w10],[w21,w4,w1,w3,w2,w29],[w4,w102,w0,w3,w29,w10],[w141,w4,w0,w3,w29,w10],[w21,w4,w1,w3,w29,w10],[w21,w4,w1,w3,w29],[w30,w4,w1,w0,w29,w10],[w30,w4,w1,w0,w29],[w11,w141,w4,w0,w3,w29],[w33,w4,w0,w3,w29,w96],[w98,w33,w4,w0,w3,w29],[w4,w102,w0,w3,w2,w96],[w98,w141,w4,w0,w3,w2],[w4,w1,w0,w340,w29],[w4,w102,w0,w3,w29,w96],[w141,w4,w0,w3,w29,w96],[w21,w4,w1,w3,w29,w96],[w275,w4,w1,w0,w29,w96],[w275,w4,w1,w0,w29],[w98,w141,w4,w0,w3,w29],[w141,w165,w1,w0,w3,w29],[w206,w1,w0,w3,w2,w5],[w21,w75,w1,w3,w2,w5],[w30,w206,w4,w1,w0,w2],[w538,w206,w4,w1,w0,w2],[w30,w21,w75,w4,w1,w2],[w21,w4,w341,w1,w3,w2],[w113,w21,w75,w4,w1,w2],[w4,w370,w0,w3,w2,w96]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_4 : LevelN true s14_T 5 s14_d_5_4 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 194 [13070208131461808308,8125252689524339506,12166714781466997748,5019878580035893466,11653293607175851709,15326862846154832090,10588876472669225195,15054464782867717844,15317569745124826190,16913537918053257470,17413918723255893698,15164534502720593848,16135812747887612664,17739640509270285520,15928664347194765290,10307874286126087436,1760841543680319324,14127226400392941791,18062264708598066602,5899960763312476038,16203878079240561398,1004530113072520146,17405658592710811422,9273487962082032018,17645348797653307615,406663675405]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_5 : List (List Nat) := [[w1,w0,w3,w2,w5,w86],[w142,w1,w0,w3,w2,w5],[w25,w0,w13,w3,w2,w10],[w16,w1,w0,w3,w5,w10],[w1,w0,w103,w3,w2,w5],[w11,w16,w1,w0,w3,w5],[w16,w25,w1,w0,w3,w2],[w116,w1,w0,w3,w2,w5],[w142,w16,w1,w0,w3,w5],[w16,w1,w187,w0,w3,w5],[w176,w16,w1,w0,w3,w5],[w16,w116,w1,w0,w3,w5],[w539,w1,w0,w13,w3,w2],[w73,w24,w0,w13,w3,w2],[w24,w0,w13,w3,w2,w10],[w24,w1,w0,w3,w2,w34],[w16,w24,w1,w0,w3,w2],[w16,w1,w0,w371,w3,w2],[w8,w32,w0,w14,w3,w2],[w8,w1,w13,w14,w7,w2],[w60,w1,w0,w13,w3,w2],[w8,w1,w0,w13,w3,w15],[w8,w9,w32,w0,w3,w2],[w8,w1,w0,w3,w2,w86],[w8,w142,w1,w0,w3,w2],[w8,w32,w1,w0,w7,w2],[w8,w1,w0,w13,w3,w160],[w8,w16,w1,w0,w3,w10],[w8,w1,w0,w103,w3,w2],[w8,w11,w1,w0,w3,w34],[w8,w37,w1,w0,w3,w2],[w8,w37,w0,w3,w2],[w8,w116,w1,w0,w3,w2],[w4,w0,w14,w3,w2,w86],[w4,w32,w14,w3,w7,w2],[w4,w32,w14,w7,w2],[w4,w32,w14,w3,w2,w6],[w4,w13,w14,w7,w2,w10],[w16,w4,w0,w14,w3,w10],[w4,w0,w103,w14,w3,w2],[w11,w4,w13,w14,w7,w2],[w11,w4,w13,w14,w3,w6],[w89,w1,w13,w14,w7,w2],[w4,w87,w13,w14,w7,w2],[w84,w4,w13,w14,w7,w2],[w16,w4,w1,w14,w7,w2],[w4,w1,w13,w7,w2,w31],[w152,w4,w1,w13,w7,w2],[w16,w4,w1,w14,w3,w6],[w16,w4,w1,w0,w3,w31],[w16,w4,w1,w0,w3,w15],[w9,w4,w0,w3,w2,w86],[w16,w9,w4,w0,w3,w10],[w9,w4,w0,w103,w3,w2],[w4,w1,w0,w182,w3,w86],[w16,w4,w1,w0,w3,w86],[w4,w1,w0,w103,w3,w2],[w4,w32,w13,w35,w3,w2],[w4,w32,w0,w13,w82,w2],[w16,w33,w4,w32,w0,w3],[w4,w32,w372,w0,w3,w2],[w4,w32,w0,w289,w3,w2],[w4,w32,w187,w0,w3,w2],[w373,w4,w32,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_5 : LevelN true s14_T 5 s14_d_5_5 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 127 [5453073963747001308,6777344817634284397,16203790990557031755,13784175769666063862,12241029206388191553,15862871706596663519,2383727129035410932,459546104089215027,732944006036185311,10879234409281552826,49763527074570463,10876204785577353439,13434009721323846255,219291764585607956]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_6 : List (List Nat) := [[w4,w37,w0,w3,w2,w86],[w4,w1,w0,w7,w2,w86],[w17,w4,w1,w0,w2,w86],[w4,w1,w0,w354,w2,w86],[w373,w4,w1,w0,w2,w86],[w540,w4,w32,w0,w3,w2],[w150,w4,w32,w0,w3,w2],[w4,w32,w35,w3,w2],[w4,w32,w0,w82,w2],[w30,w4,w32,w1,w0,w2],[w4,w32,w0,w290,w3,w2],[w4,w32,w0,w94,w3,w2],[w17,w33,w4,w32,w0,w2],[w4,w32,w1,w7,w2,w6],[w26,w4,w32,w0,w3,w2],[w4,w1,w541,w0,w3,w2],[w123,w4,w32,w0,w3,w2],[w4,w542,w1,w0,w3,w2],[w16,w4,w1,w0,w3,w160],[w73,w4,w13,w35,w3,w2],[w73,w4,w0,w13,w82,w2],[w16,w73,w33,w4,w0,w3],[w73,w4,w374,w0,w3,w2],[w73,w4,w116,w0,w3,w2],[w17,w4,w1,w13,w35,w2],[w207,w4,w1,w13,w35,w2],[w208,w4,w1,w0,w3,w10],[w17,w208,w4,w1,w0,w2],[w208,w4,w1,w0,w3,w6],[w293,w4,w1,w0,w13,w2],[w294,w4,w1,w0,w13,w3],[w4,w1,w295,w0,w13,w2],[w16,w104,w1,w0,w3,w10],[w30,w104,w1,w0,w13,w2],[w16,w69,w1,w0,w3,w10],[w69,w1,w0,w13,w58,w2],[w30,w69,w1,w0,w13,w2],[w16,w4,w1,w0,w7,w10],[w4,w1,w0,w103,w7,w2],[w4,w1,w0,w13,w85,w2],[w4,w1,w0,w105,w13,w2],[w16,w17,w4,w1,w0,w10],[w17,w4,w1,w0,w103,w2],[w16,w21,w4,w1,w0,w3],[w16,w4,w1,w0,w3,w10],[w4,w37,w0,w3,w2,w10],[w16,w30,w4,w1,w0,w13],[w4,w116,w0,w3,w2,w10],[w16,w4,w187,w0,w3,w10],[w16,w4,w116,w0,w3,w10],[w16,w4,w1,w0,w58,w10],[w16,w30,w4,w1,w0,w10],[w16,w30,w4,w1,w0],[w4,w1,w0,w103,w58,w2],[w30,w4,w1,w0,w103,w2],[w145,w4,w1,w0,w58,w2],[w30,w145,w4,w1,w0,w2],[w4,w1,w13,w39,w2,w10],[w4,w1,w0,w177,w13,w2],[w4,w1,w188,w13,w7,w2],[w11,w4,w1,w13,w7,w6],[w16,w4,w1,w0,w94,w3],[w17,w4,w204,w1,w0,w2],[w16,w17,w33,w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_6 : LevelN true s14_T 5 s14_d_5_6 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 134 [14031258874443418909,15225873880882027778,11651073690559376836,3728885632820131034,3687068442113487807,4976388806425123611,842114080528683258,9435286543812128991,17973587871424311519,1005345384116997030,2110838795083313231,15863332512459518541,13798043056273289439,3390632111317972148,12631382054453436235,16095598968974571255,16087460395156778224,17503518063244080112,4721947750157]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_7 : List (List Nat) := [[w16,w277,w4,w1,w0,w3],[w142,w16,w33,w4,w0,w3],[w176,w16,w33,w4,w0,w3],[w543,w4,w1,w0,w7,w2],[w4,w342,w1,w0,w7,w2],[w54,w1,w13,w7,w2,w6],[w26,w4,w1,w13,w7,w2],[w16,w4,w1,w7,w6],[w16,w54,w1,w0,w3,w6],[w16,w26,w4,w1,w0,w3],[w16,w4,w1,w27,w3,w6],[w16,w4,w1,w209,w0,w3],[w142,w4,w187,w0,w3,w2],[w176,w4,w116,w0,w3,w2],[w16,w4,w1,w53,w3,w2],[w16,w123,w4,w1,w0,w3],[w16,w131,w4,w1,w0,w3],[w16,w544,w4,w1,w0,w3],[w16,w4,w1,w189,w0,w3],[w16,w4,w1,w0,w119,w3],[w4,w1,w13,w202,w3,w2],[w545,w4,w1,w0,w3,w2],[w4,w546,w1,w0,w3,w2],[w4,w547,w1,w0,w3,w2],[w30,w4,w244,w1,w0,w2],[w4,w375,w0,w3,w2,w10],[w21,w4,w1,w3,w2,w245],[w22,w25,w0,w3,w2,w10],[w22,w21,w1,w3,w2,w5],[w11,w22,w4,w14,w3,w6],[w22,w4,w12,w14,w3,w2],[w22,w4,w1,w7,w2,w15],[w22,w51,w4,w1,w3,w15],[w23,w22,w4,w1,w7,w2],[w22,w9,w4,w7,w2,w10],[w11,w22,w9,w4,w7,w2],[w11,w22,w9,w51,w4,w3],[w22,w9,w4,w87,w7,w2],[w22,w9,w84,w4,w7,w2],[w22,w293,w4,w1,w0,w2],[w22,w294,w4,w1,w0,w3],[w22,w21,w4,w38,w1,w3],[w30,w4,w1,w0,w376,w2],[w22,w21,w69,w1,w3,w2],[w30,w22,w69,w1,w0,w2],[w11,w22,w21,w4,w1,w3],[w22,w21,w4,w1,w7,w2],[w22,w4,w1,w0,w85,w2],[w30,w22,w4,w1,w153,w2],[w30,w22,w21,w4,w1,w2],[w22,w21,w124,w1,w3,w2],[w113,w22,w21,w4,w1,w2],[w22,w4,w1,w0,w177,w2],[w11,w22,w4,w1,w7,w6],[w22,w4,w12,w1,w7,w2],[w8,w61,w1,w0,w3,w106],[w276,w61,w4,w1,w0,w2],[w1,w0,w3,w2,w106,w5],[w8,w1,w0,w3,w2,w106],[w8,w1,w0,w3,w106],[w4,w1,w0,w3,w106,w48],[w72,w4,w1,w0,w3,w106],[w4,w1,w0,w548,w2,w106],[w276,w4,w1,w0,w2,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_7 : LevelN true s14_T 5 s14_d_5_7 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 121 [14407260725184426827,10078508361819485757,13779880916997682934,4568404617936791733,414233243532937992,17631768857891781487,12641056532845236253,10319700438849286581,13020774097376725817,9291779319140785060,16175789532598747616,4620122004156056481,10349372128171777803,4309905036601442895,13559036784956395475,134874441415883819,6]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_8 : List (List Nat) := [[w146,w1,w0,w3,w2,w5],[w146,w8,w1,w0,w3,w2],[w8,w377,w61,w1,w0,w3],[w61,w0,w3,w2,w5,w10],[w11,w61,w0,w3,w2,w5],[w20,w61,w1,w3,w2],[w8,w61,w0,w3,w2,w10],[w8,w11,w61,w0,w3,w2],[w30,w61,w4,w1,w0,w2],[w264,w4,w0,w3,w2,w10],[w61,w4,w0,w58,w2,w10],[w30,w61,w4,w0,w2,w10],[w549,w4,w1,w0,w3,w2],[w61,w4,w189,w0,w3,w2],[w1,w0,w3,w62,w5,w10],[w11,w1,w0,w3,w62,w5],[w125,w1,w0,w3,w2,w5],[w20,w1,w3,w2,w62],[w125,w1,w0,w3,w62,w5],[w1,w0,w3,w62,w5,w230],[w146,w1,w0,w3,w62,w5],[w246,w1,w0,w3,w62,w5],[w8,w11,w1,w0,w3,w62],[w8,w125,w1,w0,w3,w2],[w38,w1,w0,w3,w62,w34],[w11,w1,w0,w3,w62,w34],[w125,w1,w0,w3,w2,w34],[w146,w1,w0,w3,w2,w34],[w4,w125,w0,w3,w2,w10],[w11,w246,w4,w0,w3,w62],[w4,w125,w0,w3,w2,w230],[w146,w246,w4,w0,w3,w2],[w127,w1,w0,w3,w2,w5],[w20,w56,w1,w3,w2,w10],[w11,w20,w56,w1,w3,w2],[w8,w127,w1,w0,w3,w2],[w4,w127,w1,w0,w58,w2],[w30,w4,w127,w1,w0,w2],[w4,w550,w127,w1,w0,w2],[w551,w4,w127,w1,w0,w2],[w4,w1,w0,w552,w2,w10],[w56,w4,w1,w39,w2,w10],[w378,w1,w0,w296,w3,w2],[w553,w4,w1,w0,w3,w2],[w379,w1,w0,w380,w3,w2],[w554,w4,w1,w0,w3,w2],[w9,w4,w555,w0,w3,w2],[w4,w1,w0,w3,w155],[w4,w297,w0,w381,w3,w2],[w4,w1,w0,w121,w3,w155],[w298,w382,w4,w0,w3,w2],[w4,w1,w0,w121,w3,w278],[w4,w1,w0,w3,w108,w556],[w8,w9,w1,w0,w3,w15],[w8,w1,w0,w3,w15],[w9,w4,w557,w0,w3,w2],[w4,w1,w0,w210,w3,w15],[w383,w4,w1,w0,w3,w15],[w1,w0,w53,w3,w2,w5],[w65,w1,w0,w3,w2,w5],[w9,w24,w0,w3,w2,w5],[w24,w0,w3,w5,w10],[w24,w25,w0,w3,w2,w5],[w24,w1,w0,w3,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_8 : LevelN true s14_T 5 s14_d_5_8 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 192 [134959277655441567,17924056035181673994,12690575310462623773,3022829841677261247,2251248679622489127,12752842887784245750,13380214142411864511,17370910446673197887,8187273620134993761,2098991818260550098,10084423642004984287,717024453920366067,17954651202951709151,2500643345034461469,17734986293354142713,16107481468533430628,17777900849888740625,15425356105984729373,1385914001434341561,14697434397016573617,13789827940479151551,3080268407653916430,13767726925054676002,17669122258541129935,11755597799643]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_9 : List (List Nat) := [[w20,w24,w1,w0,w3,w2],[w107,w1,w0,w3,w2,w5],[w1,w0,w27,w3,w5,w10],[w11,w1,w0,w27,w3,w5],[w25,w1,w0,w27,w3,w2],[w1,w27,w3,w5,w6],[w60,w1,w0,w3,w2,w5],[w8,w1,w0,w3,w15,w5],[w23,w8,w1,w0,w3,w5],[w8,w133,w1,w0,w3,w2],[w8,w1,w0,w78,w3,w2],[w8,w9,w0,w3,w5,w10],[w8,w11,w9,w0,w3,w5],[w8,w9,w20,w1,w3,w2],[w8,w25,w0,w3,w5,w10],[w8,w21,w1,w0,w3,w5],[w8,w11,w25,w0,w3,w5],[w8,w11,w20,w1,w0,w3],[w8,w1,w0,w71,w3,w2],[w8,w25,w1,w0,w3,w6],[w8,w12,w1,w0,w3,w5],[w107,w1,w0,w27,w3,w5],[w1,w0,w27,w211,w3,w5],[w65,w1,w0,w27,w3,w5],[w159,w1,w0,w27,w3,w5],[w8,w9,w1,w0,w78,w3],[w8,w1,w0,w78,w3],[w8,w63,w25,w1,w0],[w54,w1,w14,w3,w5,w6],[w36,w1,w14,w3,w5,w6],[w4,w12,w14,w3,w5,w6],[w134,w1,w0,w78,w3,w2],[w9,w20,w64,w1,w3,w2],[w63,w9,w64,w1,w0,w2],[w20,w4,w1,w3,w2,w15],[w23,w20,w4,w1,w3,w2],[w133,w4,w0,w3,w2,w10],[w4,w0,w78,w3,w2,w10],[w11,w4,w0,w78,w3,w2],[w9,w20,w4,w3,w2,w10],[w11,w9,w20,w4,w3,w2],[w4,w25,w0,w43,w2,w10],[w4,w0,w71,w3,w2,w10],[w291,w4,w25,w0,w3,w2],[w17,w4,w25,w0,w2,w10],[w4,w1,w0,w76,w2,w10],[w4,w1,w0,w105,w2,w5],[w4,w12,w0,w3,w5,w10],[w21,w4,w1,w3,w5,w6],[w20,w21,w4,w1,w3,w2],[w178,w4,w1,w0,w2,w5],[w11,w4,w25,w0,w43,w2],[w11,w4,w1,w0,w76,w2],[w11,w20,w4,w1,w3,w6],[w4,w1,w71,w7,w2],[w4,w1,w71,w3,w2,w6],[w4,w25,w1,w7,w6],[w36,w25,w1,w0,w3,w6],[w26,w4,w25,w0,w3,w6],[w54,w1,w7,w5,w6],[w36,w1,w7,w5,w6],[w4,w12,w1,w7,w5,w6],[w4,w1,w7,w5,w6,w31],[w23,w4,w1,w7,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_9 : LevelN true s14_T 5 s14_d_5_9 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 321 [6103512143702859248,10025576609824436560,8288236641640208135,11528439615408968159,8599433493450572355,2085435962461986032,18307659611646222192,13763971120530436381,66169983396511999,7273327656910901025,309531057117552305,11475767718275489611,4469664306381058820,16999755986051993378,16074791686930182912,632511514560894497,3719744832805150192,16081492253824110387,4878525137341503521,15163976235390912783,17349153532058476977,2380450646316515869,12878850028362125312,720622257971440050,13428798103786495472,17748405546003849134,12834692066917343174,15143843175193074587,2440840340805913022,2440669564796806078,12988381865813843722,8717929881718685705,12006498342849684895,12725811036394467483,190694854078473]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_10 : List (List Nat) := [[w26,w4,w1,w7,w5,w6],[w4,w1,w0,w46,w172,w2],[w280,w4,w1,w0,w46,w2],[w4,w384,w1,w0,w76,w2],[w4,w1,w0,w76,w385,w2],[w200,w4,w1,w0,w76,w2],[w194,w4,w1,w0,w76,w2],[w20,w54,w1,w3,w2,w6],[w20,w4,w12,w1,w3,w2],[w140,w1,w0,w3,w5,w6],[w147,w1,w0,w3,w5,w6],[w36,w12,w1,w0,w3,w5],[w36,w1,w0,w3,w5,w31],[w36,w23,w1,w0,w3,w5],[w36,w26,w1,w0,w3,w5],[w4,w12,w0,w3,w5,w31],[w4,w100,w1,w0,w3,w6],[w4,w386,w1,w0,w97,w2],[w4,w1,w0,w97,w387,w2],[w231,w4,w1,w0,w97,w2],[w170,w4,w1,w0,w97,w2],[w154,w1,w0,w3,w5,w70],[w12,w1,w0,w3,w5,w70],[w23,w1,w0,w3,w5,w70],[w1,w0,w558,w3,w5,w70],[w559,w1,w0,w3,w5,w70],[w1,w14,w7,w5,w6],[w17,w1,w14,w5,w6],[w12,w0,w14,w3,w5,w6],[w23,w1,w0,w3,w5,w6],[w12,w14,w3,w5,w6],[w1,w233,w3,w5,w6],[w1,w14,w43,w5,w6],[w63,w1,w14,w5,w6],[w1,w14,w3,w29,w5,w6],[w1,w14,w41,w2,w5],[w23,w1,w0,w3,w15,w5],[w11,w9,w0,w3,w15,w5],[w17,w1,w0,w2,w15,w5],[w1,w0,w3,w15,w5,w6],[w1,w57,w3,w2,w15,w5],[w20,w1,w3,w2,w15,w5],[w1,w0,w83,w2,w15,w5],[w1,w0,w43,w2,w15,w5],[w9,w12,w0,w3,w2,w5],[w23,w9,w0,w3,w5,w10],[w23,w12,w0,w3,w2,w5],[w23,w17,w1,w0,w2,w5],[w23,w1,w57,w3,w2,w5],[w23,w20,w1,w3,w2,w5],[w23,w1,w0,w43,w2,w5],[w9,w1,w71,w3,w2,w5],[w133,w1,w0,w78,w3,w2],[w133,w1,w71,w3,w2,w5],[w133,w0,w3,w2,w5,w10],[w11,w133,w0,w3,w2,w5],[w9,w20,w1,w78,w3,w2],[w63,w9,w1,w0,w78,w2],[w0,w78,w3,w2,w5,w10],[w11,w0,w78,w3,w2,w5],[w25,w1,w0,w78,w3,w2],[w63,w1,w0,w78,w2],[w9,w0,w74,w3,w2,w5],[w9,w17,w0,w2,w5,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_10 : LevelN true s14_T 5 s14_d_5_10 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 286 [17704336122816692379,1098952104951394845,4666860825615582211,14984306865713510671,16091957335669289732,7070071126786571553,16089066521038288799,9027481978476820257,15465110908705918981,17446833934992107425,2159951642209977117,2453109258349048483,2157753924624498705,16068943852436455891,12834700051708493361,4468181127957325493,16365500512852755919,16104011817867613647,2157562999690232385,6775421408697175876,1134555340242951665,17600594012802846494,2649453914021170864,2450205556521960642,66567499737734641,9585528626758111,16071869335599041604,14000230103315863873,18236521511027744247,4746728165170951071,667059787843717066,6148312428518379543,17424308144250564727,4900079093297471379,17439134065550946784,137]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_11 : List (List Nat) := [[w9,w0,w3,w5,w10,w6],[w9,w57,w3,w2,w5,w10],[w9,w20,w3,w2,w5,w10],[w9,w0,w43,w2,w5,w10],[w11,w9,w17,w0,w2,w5],[w11,w9,w0,w3,w5,w6],[w11,w9,w57,w3,w2,w5],[w11,w9,w20,w3,w2,w5],[w11,w9,w0,w43,w2,w5],[w9,w20,w25,w1,w3,w2],[w9,w1,w7,w5,w6],[w9,w12,w0,w3,w5,w6],[w9,w26,w0,w3,w5,w6],[w9,w1,w560,w3,w2,w5],[w1,w388,w3,w6],[w1,w247,w3,w5,w6],[w0,w71,w3,w2,w5,w10],[w299,w25,w0,w3,w5,w10],[w291,w25,w0,w3,w2,w5],[w17,w25,w0,w2,w5,w10],[w25,w0,w3,w5,w10,w6],[w25,w0,w3,w2,w10,w34],[w20,w25,w0,w3,w2,w10],[w25,w0,w43,w2,w5,w10],[w1,w0,w76,w2,w5,w10],[w1,w0,w105,w2,w5],[w17,w1,w0,w5,w10,w6],[w17,w21,w1,w0,w2,w5],[w12,w0,w3,w5,w10,w6],[w12,w0,w3,w5,w10],[w1,w57,w3,w5,w10,w6],[w20,w1,w3,w5,w10,w6],[w21,w1,w0,w3,w5,w6],[w21,w1,w3,w5,w6],[w1,w0,w43,w5,w10,w6],[w81,w0,w3,w2,w5,w10],[w345,w1,w0,w3,w2,w5],[w21,w1,w57,w3,w2,w5],[w37,w0,w3,w2,w5,w10],[w179,w0,w3,w2,w5,w10],[w111,w20,w1,w3,w2,w10],[w20,w21,w1,w3,w2,w5],[w129,w21,w1,w0,w2,w5],[w23,w21,w1,w0,w3,w5],[w1,w346,w0,w3,w2,w5],[w21,w1,w0,w43,w2,w5],[w1,w0,w41,w2,w5,w10],[w178,w1,w0,w2,w5],[w11,w0,w71,w3,w2,w5],[w11,w25,w0,w3,w28,w5],[w11,w17,w25,w0,w2,w5],[w11,w25,w0,w3,w5,w6],[w11,w25,w0,w3,w2,w34],[w11,w20,w25,w0,w3,w2],[w11,w25,w0,w43,w2,w5],[w11,w1,w0,w76,w2,w5],[w11,w17,w1,w0,w5,w6],[w11,w12,w0,w3,w5,w6],[w11,w1,w57,w3,w5,w6],[w11,w20,w1,w3,w5,w6],[w11,w1,w0,w43,w5,w6],[w11,w81,w0,w3,w2,w5],[w11,w37,w0,w3,w2,w5],[w11,w179,w0,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_11 : LevelN true s14_T 5 s14_d_5_11 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 310 [7714792566633294705,12836301138448011009,30235636509318662,1188688007448555647,12751907564571114736,2382412395255493487,3562473001223806466,12916083066869718515,1005653174024012046,3827488623545027606,14101970779245585100,7286260995102554912,6857899445227619167,2462368896428350964,16119823371824602610,16112179973391653969,3182925762526125649,11092673878899957233,2382073670234676722,17858006036680405295,3888504026953351171,17379147330630049655,13214088060275746333,17321371593012646646,10817069848960402973,10192280365082886000,14951908084313907679,2303859477349102814,12842031062583746038,2161553957571665397,8367958716126656342,17439941018307158495,921093735206123037,8205501377031533023,2160827114805052480,1329089505536981910,16944545039755997663,2742116046557155711,14011006287363426575,12245708641524650002,13399712297987514112]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_12 : List (List Nat) := [[w111,w11,w20,w1,w3,w2],[w11,w1,w0,w41,w2,w5],[w25,w1,w71,w7,w2,w5],[w25,w1,w71,w3,w5,w6],[w20,w25,w1,w71,w3,w2],[w1,w71,w7,w2,w5],[w1,w71,w3,w2,w5,w6],[w1,w71,w3,w5,w6],[w25,w1,w7,w5,w6],[w201,w1,w0,w3,w2,w5],[w25,w12,w0,w3,w2,w5],[w20,w25,w1,w3,w2,w6],[w102,w1,w0,w3,w5,w6],[w201,w1,w0,w3,w5,w6],[w25,w12,w0,w3,w5,w6],[w26,w25,w0,w3,w5,w6],[w20,w25,w1,w3,w6],[w561,w25,w1,w0,w3,w2],[w90,w1,w7,w5,w6],[w90,w1,w0,w76,w2],[w1,w347,w0,w3,w5,w6],[w90,w12,w0,w3,w5,w6],[w12,w1,w0,w7,w5,w6],[w1,w0,w7,w5,w6,w31],[w23,w1,w0,w7,w5,w6],[w26,w1,w0,w7,w5,w6],[w12,w1,w7,w5,w6],[w1,w7,w5,w6,w31],[w23,w1,w7,w5,w6],[w26,w1,w7,w5,w6],[w1,w46,w5,w6],[w1,w7,w29,w5,w6],[w192,w1,w0,w46,w2,w5],[w1,w0,w46,w172,w2,w5],[w280,w1,w0,w46,w2,w5],[w348,w1,w0,w46,w2,w5],[w384,w1,w0,w76,w2,w5],[w1,w0,w76,w385,w2,w5],[w200,w1,w0,w76,w2,w5],[w194,w1,w0,w76,w2,w5],[w17,w12,w1,w0,w2,w5],[w17,w12,w1,w0,w5,w6],[w17,w1,w0,w5,w6,w31],[w23,w17,w1,w0,w5,w6],[w17,w26,w1,w0,w5,w6],[w93,w12,w1,w0,w2,w5],[w234,w1,w0,w3,w2,w5],[w12,w1,w0,w3,w5,w6],[w12,w1,w57,w3,w2,w5],[w20,w12,w1,w3,w2,w5],[w12,w1,w0,w43,w2,w5],[w20,w1,w3,w2,w29,w6],[w1,w41,w2,w5,w6],[w23,w12,w0,w3,w5,w6],[w12,w1,w35,w3,w5,w6],[w12,w1,w0,w99,w5,w6],[w93,w12,w1,w0,w5,w6],[w234,w1,w0,w3,w5,w6],[w154,w12,w0,w3,w5,w6],[w190,w12,w0,w3,w5,w6],[w12,w0,w3,w5,w6,w31],[w12,w0,w3,w5,w31],[w12,w1,w57,w3,w5,w6],[w20,w12,w1,w3,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_12 : LevelN true s14_T 5 s14_d_5_12 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 512 [153367758738754035,5313214349975775,999188063721476099,8585864141198003664,155499391734379488,17319695327191500656,16999864965625491285,3553308551000064,8205470620017369567,283770690450187517,4260531137681387999,12042046446143141215,8031921378761408991,16068869987509591812,55998685007968369,16138400718683897872,14216544017838209,13524128286104298075,1607168427564537,13835590485293695455,8071119996523650556,9358199733994076960,16365507658588889604,12867336904665329791,13615991916356182533,9358236083391214463,2157230130179470026,18118508156703955912,12934153362451679261,17334881692702744053,16077388153081518937,2572278821667783057,6587369532168204891,17296556720112452479,17705254869651896605,2157477889021266205,13094728430291611497,9880325363410337797,17430545325430221915,12186170879584979229,977808649000554975,10511147671937474334,16134460065831263733,2162187275434065809,10511220291755423071,4899967878040198640,16070357356398174363,10511201547848721313,10511219139937967610,16135211220513972011,8799454006737685905,11664112240610446400,18176311806066695673,5899436535462205981,16095003200400793078,3889880682913446817,18215404560025611260,5929641880879756210,84461438658892255,16078554241692797343,16085503296914083233,4309043498723440737,16681937442175263,1230522851288773696,14375345930313773612,16857608785466436642,17482067884537788608,2157737430136855325,6865727045321367867,12817220313717770228,16136948869714779926,15922672055969774497,16073869002557562353,18361195244867886001,1783474359733705501,17363379868093349164,70683173127657501]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_13 : List (List Nat) := [[w12,w1,w0,w43,w5,w6],[w63,w12,w1,w0,w5,w6],[w12,w1,w0,w248,w3,w5],[w249,w12,w1,w0,w3,w5],[w12,w1,w0,w3,w29,w5],[w1,w57,w3,w5,w6,w31],[w20,w1,w3,w5,w6,w31],[w1,w0,w43,w5,w6,w31],[w63,w1,w0,w5,w6,w31],[w1,w0,w3,w29,w5,w31],[w1,w0,w3,w171,w5,w6],[w1,w0,w3,w112,w5,w6],[w23,w26,w0,w3,w5,w6],[w23,w1,w57,w3,w5,w6],[w23,w20,w1,w3,w5,w6],[w23,w1,w0,w43,w5,w6],[w23,w63,w1,w0,w5,w6],[w23,w1,w0,w248,w3,w5],[w23,w249,w1,w0,w3,w5],[w23,w1,w0,w3,w29,w5],[w100,w1,w0,w3,w5,w6],[w100,w1,w0,w3,w6],[w26,w154,w0,w3,w5,w6],[w26,w1,w57,w3,w5,w6],[w20,w26,w1,w3,w5,w6],[w26,w1,w0,w43,w5,w6],[w63,w26,w1,w0,w5,w6],[w26,w1,w0,w3,w29,w5],[w389,w3,w5,w6],[w154,w1,w57,w3,w5,w6],[w190,w1,w57,w3,w5,w6],[w562,w1,w3,w5,w6],[w1,w57,w248,w3,w5,w6],[w249,w1,w57,w3,w5,w6],[w20,w154,w1,w3,w5,w6],[w20,w190,w1,w3,w5,w6],[w20,w1,w248,w3,w5,w6],[w249,w20,w1,w3,w5,w6],[w20,w1,w3,w29,w6],[w1,w41,w5,w6],[w98,w1,w0,w3,w5,w6],[w563,w1,w300,w0,w3,w5],[w564,w1,w300,w0,w3,w5],[w81,w154,w0,w3,w2,w5],[w81,w190,w0,w3,w2,w5],[w565,w81,w0,w3,w2,w5],[w81,w0,w566,w3,w2,w5],[w81,w0,w3,w2,w151,w5],[w98,w81,w0,w3,w2,w5],[w154,w37,w0,w3,w2,w5],[w190,w37,w0,w3,w2,w5],[w567,w37,w0,w3,w2,w5],[w568,w37,w0,w3,w2,w5],[w37,w0,w3,w2,w5,w86],[w142,w37,w0,w3,w2,w5],[w20,w179,w1,w3,w2],[w111,w20,w154,w1,w3,w2],[w111,w20,w190,w1,w3,w2],[w195,w1,w0,w41,w2,w5],[w1,w0,w41,w196,w2,w5],[w352,w1,w0,w41,w2,w5],[w353,w1,w0,w41,w2,w5],[w1,w0,w41,w2,w5,w270],[w349,w1,w0,w41,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_13 : LevelN true s14_T 5 s14_d_5_13 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 324 [16088016701354008322,3180317450870585777,2094774895018299138,355199619843627473,12816973088732019136,16085764906220117791,10024432309803865281,2157343097478300127,16085580365166665627,12330285965878020289,2160797496547815275,6134948061196251177,13970073813724139999,13969964962079438171,16099150537547606812,16070196702441242049,10511237845401123777,17839285134954339830,1089059605044001821,2157527488600546801,2158191281144295304,17641126642492314058,1187209846082854173,144820937036787869,146885268856689119,2166529392190280159,1215884985896931808,15122839063660310769,2454779593658147079,12754108531803938935,192843276377775874,15122808421135143391,18289645814180732972,17086076503191452445,135634715523666399,13970021037178478366,10518472627002045950,2157225338206174011,3364713517316956020,17333785361466355771,17931503067400715805,567980424660217373,2157398073159508447,6774781502641986734,17346176704485232435,4531148311983279645,9188502072476163844,15123056738760990202,63577937548276671,17428682197091049220,17583094977860148723,103]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_14 : List (List Nat) := [[w386,w1,w0,w97,w2,w5],[w1,w0,w97,w387,w2,w5],[w231,w1,w0,w97,w2,w5],[w170,w1,w0,w97,w2,w5],[w9,w4,w390,w0,w3,w2],[w9,w4,w117,w0,w7,w2],[w148,w4,w1,w0,w7,w2],[w148,w4,w1,w7,w2],[w4,w0,w53,w3,w2,w10],[w4,w1,w53,w3,w2,w6],[w65,w4,w0,w3,w2,w10],[w4,w24,w0,w3,w2,w15],[w4,w24,w0,w3,w15],[w21,w4,w24,w0,w3,w2],[w144,w4,w1,w0,w2],[w4,w1,w27,w14,w7,w2],[w4,w1,w0,w27,w3,w15],[w4,w107,w0,w211,w3,w2],[w65,w159,w4,w0,w3,w2],[w4,w1,w0,w27,w3,w160],[w11,w4,w1,w27,w3,w6],[w68,w1,w27,w3,w2,w6],[w79,w60,w1,w0,w3,w2],[w60,w4,w0,w3,w2,w10],[w11,w60,w4,w0,w3,w2],[w60,w4,w1,w0,w7,w2],[w8,w47,w1,w0,w3,w15],[w8,w47,w1,w0,w67,w3],[w8,w138,w1,w0,w3,w2],[w8,w9,w1,w0,w3,w45],[w8,w79,w1,w0,w3,w15],[w8,w79,w1,w0,w67,w3],[w4,w1,w0,w3,w45,w15],[w8,w1,w0,w3,w15,w128],[w8,w180,w1,w0,w3,w15],[w8,w4,w1,w0,w7,w15],[w8,w59,w4,w1,w0,w15],[w8,w52,w21,w4,w1,w3],[w8,w37,w0,w3,w2,w6],[w8,w162,w1,w0,w3,w2],[w4,w1,w391,w0,w3,w2],[w8,w392,w1,w0,w3,w2],[w4,w393,w1,w0,w3,w2],[w8,w9,w390,w0,w3,w2],[w8,w9,w117,w0,w3,w15],[w8,w117,w0,w3,w15],[w8,w9,w117,w0,w7,w2],[w8,w148,w1,w0,w3,w356],[w8,w148,w1,w0,w7,w2],[w8,w148,w1,w7,w2],[w24,w1,w27,w53,w3,w2],[w161,w24,w1,w27,w3,w2],[w24,w1,w0,w27,w118,w2],[w24,w0,w27,w14,w3,w2],[w9,w24,w0,w27,w3,w2],[w107,w24,w0,w27,w3,w2],[w159,w24,w0,w27,w3,w2],[w24,w0,w27,w3,w2,w10],[w11,w24,w0,w27,w3,w2],[w24,w1,w0,w27,w7,w2],[w24,w1,w27,w3,w2,w6],[w52,w24,w1,w27,w3,w2],[w301,w24,w1,w0,w3,w2],[w8,w302,w1,w53,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_14 : LevelN true s14_T 5 s14_d_5_14 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 185 [9659640821541981291,17428651827933934047,792680999852908024,12731879972291697419,18285303527639796725,791122467410067444,5400343154716974012,12369746794437414683,2157246899116812971,5804712657018815,13885753236554052865,11814942666111463859,3547477294196948075,8944099428955815100,560628320236456831,14181883051771621855,14984002745534600027,8146996191019530183,5022575393614398175,6980398393848770036,16212746590999340473,3311271901673110256,17799033922089238352,577269237156872506]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_15 : List (List Nat) := [[w8,w302,w1,w0,w118,w2],[w8,w65,w1,w53,w3,w2],[w8,w1,w0,w53,w118,w2],[w8,w9,w24,w53,w3,w2],[w8,w50,w1,w53,w3,w2],[w8,w9,w1,w53,w3,w2],[w8,w0,w53,w3,w2,w10],[w8,w11,w0,w53,w3,w2],[w8,w1,w0,w53,w7,w2],[w8,w1,w53,w3,w2,w6],[w8,w52,w1,w53,w3,w2],[w8,w1,w0,w53,w569,w2],[w60,w24,w1,w0,w3,w2],[w8,w24,w1,w0,w3,w45],[w8,w65,w161,w1,w3,w2],[w8,w65,w1,w0,w118,w2],[w65,w60,w1,w0,w3,w2],[w8,w65,w107,w0,w3,w2],[w8,w65,w1,w0,w357,w2],[w8,w65,w1,w0,w3,w45],[w8,w65,w1,w0,w67,w3],[w8,w65,w0,w3,w2,w10],[w8,w11,w65,w0,w3,w2],[w8,w65,w1,w0,w7,w2],[w8,w24,w1,w0,w3,w284],[w8,w161,w1,w0,w118,w2],[w8,w9,w161,w24,w3,w2],[w8,w24,w0,w14,w118,w2],[w8,w9,w24,w0,w118,w2],[w8,w285,w24,w1,w0,w2],[w8,w11,w24,w0,w3,w42],[w166,w8,w24,w0,w3,w10],[w8,w24,w0,w14,w7,w2],[w8,w24,w1,w0,w3,w15],[w9,w60,w24,w0,w3,w2],[w8,w9,w24,w0,w3,w15],[w8,w24,w0,w3,w2,w15],[w8,w24,w0,w3,w15],[w23,w8,w24,w0,w3,w2],[w8,w9,w24,w0,w67,w3],[w8,w9,w24,w0,w7,w2],[w8,w52,w24,w0,w3,w10],[w8,w21,w24,w0,w3,w2],[w8,w11,w24,w0,w3,w6],[w8,w144,w24,w1,w0,w2],[w8,w144,w1,w0,w2],[w8,w358,w1,w0,w3,w2],[w8,w1,w570,w0,w3,w2],[w8,w135,w24,w0,w3,w2],[w1,w0,w27,w212,w3,w2],[w8,w107,w0,w14,w3,w2],[w8,w1,w27,w14,w7,w2],[w60,w1,w0,w27,w3,w2],[w8,w1,w0,w27,w3,w15],[w8,w9,w107,w0,w3,w2],[w8,w107,w0,w211,w3,w2],[w8,w107,w1,w0,w7,w2],[w8,w1,w0,w27,w3,w45],[w8,w65,w159,w0,w3,w2],[w8,w1,w0,w27,w3,w160],[w8,w52,w1,w27,w3,w10],[w8,w1,w571,w0,w3,w2],[w8,w11,w1,w27,w3,w6],[w1,w27,w3,w2,w62,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_15 : LevelN true s14_T 5 s14_d_5_15 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 212 [3311770864315457340,16122937192703254432,3315458342784030978,207125949558227679,5405128187278391087,17338909141561781749,16118110399814697261,17943149408697577680,18285982695652700154,16076427975451758074,12843641048008620546,17439106709241132275,1094952992754311213,17515307238235783758,17601495468964004141,13049086543738679341,1590578825341963770,8155440016927839217,1247144272932049631,207090863241954015,3312332735799963132,10213135992563203201,18019710804977532092,1359993826594241563,18091768652985499899,3079356994990301127,17603092374927901407,11614209574980800813,14214135776984279979,16225889168647184219,1360047849721426004,17378815501065707343,1175490012144145839,2053367973824963295,0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_16 : List (List Nat) := [[w8,w16,w1,w27,w3,w6],[w8,w37,w0,w27,w3,w2],[w8,w213,w0,w27,w3,w2],[w8,w214,w1,w0,w3,w106],[w8,w214,w1,w0,w67,w3],[w8,w214,w0,w3,w2,w10],[w8,w11,w214,w0,w3,w2],[w8,w572,w1,w0,w3,w2],[w8,w11,w1,w215,w3,w6],[w8,w1,w0,w212,w7,w2],[w8,w1,w0,w212,w573,w2],[w8,w60,w1,w0,w3,w15],[w8,w60,w1,w0,w67,w3],[w8,w60,w1,w0,w3,w128],[w8,w60,w0,w3,w2,w10],[w8,w11,w60,w0,w3,w2],[w8,w60,w1,w0,w7,w2],[w8,w65,w1,w0,w3,w15],[w23,w8,w1,w0,w3,w15],[w8,w9,w0,w3,w15,w10],[w8,w11,w9,w0,w3,w15],[w8,w9,w1,w0,w7,w15],[w8,w9,w17,w1,w0,w15],[w8,w9,w1,w0,w83,w15],[w8,w59,w9,w1,w0,w15],[w8,w17,w1,w0,w2,w15],[w8,w1,w0,w3,w15,w6],[w8,w1,w0,w83,w2,w15],[w8,w1,w0,w3,w45,w15],[w8,w135,w1,w0,w3,w15],[w8,w1,w0,w7,w15],[w8,w17,w1,w0,w15],[w8,w21,w1,w0,w3,w15],[w8,w1,w0,w83,w15],[w8,w59,w1,w0,w15],[w8,w9,w12,w0,w3,w2],[w23,w8,w12,w0,w3,w2],[w23,w8,w17,w1,w0,w2],[w8,w9,w1,w0,w359,w3],[w8,w9,w17,w1,w0,w67],[w8,w9,w0,w74,w3,w2],[w8,w9,w17,w0,w2,w10],[w8,w11,w9,w17,w0,w2],[w8,w11,w9,w0,w3,w6],[w8,w1,w0,w105,w2],[w8,w17,w21,w1,w0,w2],[w8,w52,w21,w1,w3],[w8,w129,w21,w1,w0,w2],[w8,w11,w17,w1,w0,w6],[w8,w11,w12,w0,w3,w6],[w8,w17,w12,w1,w0,w2],[w8,w1,w391,w0,w3,w2],[w8,w93,w12,w1,w0,w2],[w8,w393,w1,w0,w3,w2],[w383,w4,w1,w0,w3,w6],[w574,w4,w1,w0,w3,w2],[w4,w1,w80,w35,w3,w2],[w4,w1,w80,w0,w82,w2],[w137,w4,w1,w0,w3,w10],[w30,w4,w1,w80,w0,w2],[w137,w33,w4,w1,w0,w3],[w137,w4,w1,w0,w3,w48],[w137,w72,w4,w1,w0,w3],[w4,w136,w80,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_16 : LevelN true s14_T 5 s14_d_5_16 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 212 [13999456447533364192,1943042514363752411,14372986367060604721,1251856021844002227,18169129169087493909,17463607153003579058,13561001855863243309,18383120494420483964,14246486543719469791,8965367432763258551,2484979203795845244,4502498706184979051,17854277590995238140,207002217276539437,16091974976748465648,14318550391211866402,1251739210072019490,8226426011229584387,11686277824045823760,17562669514026581051,3310428289803539981,3180349993322746289,2360499696892519019,12840402121633823996,12620404683768687411,1090679517743098676]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_17 : List (List Nat) := [[w123,w4,w80,w0,w3,w2],[w4,w1,w575,w0,w3,w2],[w250,w576,w4,w1,w3,w2],[w4,w50,w202,w3,w2],[w4,w0,w14,w85,w2],[w11,w4,w14,w7,w6],[w11,w17,w4,w14,w6],[w11,w54,w4,w14,w3,w6],[w11,w4,w14,w3,w6,w34],[w36,w11,w4,w14,w3,w6],[w11,w68,w4,w14,w3,w6],[w4,w12,w14,w7,w2,w6],[w4,w12,w14,w7,w2],[w152,w4,w1,w7,w6],[w17,w4,w12,w14,w2,w6],[w140,w4,w14,w3,w2,w6],[w54,w4,w12,w14,w3,w2],[w4,w37,w14,w3,w2,w6],[w4,w147,w14,w3,w2,w6],[w36,w68,w1,w14,w3,w2],[w36,w4,w12,w14,w3,w2],[w225,w4,w12,w3,w2,w6],[w4,w12,w14,w99,w2,w6],[w93,w4,w12,w14,w2,w6],[w47,w1,w0,w3,w2,w286],[w577,w1,w0,w3,w2],[w138,w134,w1,w0,w3,w2],[w4,w1,w0,w578,w3,w2],[w59,w134,w4,w1,w0,w2],[w4,w1,w0,w579,w3,w2],[w9,w4,w0,w580,w3,w2],[w134,w4,w0,w74,w3,w2],[w581,w4,w1,w0,w3,w2],[w4,w47,w1,w35,w3,w2],[w4,w47,w1,w0,w251,w2],[w138,w4,w1,w0,w3,w15],[w59,w4,w47,w1,w0,w2],[w4,w582,w1,w0,w3,w2],[w138,w4,w1,w0,w67,w3],[w583,w4,w1,w0,w3,w2],[w4,w47,w1,w0,w82,w2],[w30,w4,w47,w1,w0,w2],[w4,w584,w1,w0,w3,w2],[w64,w1,w0,w394,w2],[w64,w1,w0,w3,w2,w45],[w4,w1,w0,w67,w3,w45],[w9,w4,w0,w3,w45,w10],[w64,w1,w0,w3,w45],[w4,w1,w0,w3,w163,w45],[w79,w1,w0,w3,w2,w112],[w59,w79,w4,w1,w0,w2],[w9,w4,w0,w290,w3,w2],[w64,w4,w1,w0,w251,w2],[w4,w1,w0,w3,w15,w112],[w59,w64,w4,w1,w0,w2],[w4,w1,w0,w67,w3,w112],[w11,w64,w4,w0,w67,w3],[w9,w4,w0,w3,w112,w10],[w250,w64,w4,w1,w3,w2],[w64,w4,w0,w74,w3,w2],[w395,w1,w0,w3,w15],[w4,w1,w35,w3,w15],[w4,w1,w0,w251,w15],[w4,w1,w0,w236,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_17 : LevelN true s14_T 5 s14_d_5_17 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 194 [17433925789025182431,11655068561946296095,12735253616981566906,17429606532804248108,11574565667665349200,17321021189519372705,6602283351842743069,13094891066816702990,6583038227586875557,11574281081846392271,17807759592795528987,11543534522602807148,2534947366082068959,158434347818692831,15257158916558237168,3995450809112420221,4840789073545068629,16068851975352147900,17596372520570438962,12978004888696861485,12784449037262150610,18059911055515974305,484192895103628077]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_18 : List (List Nat) := [[w4,w1,w0,w236,w3],[w216,w4,w1,w0,w83,w15],[w4,w12,w0,w3,w2,w15],[w23,w4,w1,w0,w83,w15],[w23,w59,w4,w1,w0,w15],[w4,w0,w74,w3,w2,w15],[w11,w9,w4,w0,w83,w15],[w11,w59,w9,w4,w0,w15],[w9,w4,w1,w7,w15,w6],[w9,w4,w1,w0,w235,w2],[w9,w205,w1,w0,w3,w15],[w9,w217,w1,w0,w3,w15],[w9,w4,w1,w39,w2,w15],[w303,w1,w0,w3,w2,w128],[w59,w303,w4,w1,w0,w2],[w4,w1,w0,w83,w2,w128],[w59,w4,w1,w0,w2,w128],[w304,w180,w1,w0,w3,w2],[w304,w59,w4,w1,w0,w2],[w180,w4,w1,w0,w83,w2],[w59,w180,w4,w1,w0,w2],[w252,w1,w0,w3,w15],[w4,w1,w0,w82,w15],[w279,w4,w1,w0,w3,w15],[w4,w38,w1,w0,w83,w15],[w11,w4,w1,w0,w83,w15],[w11,w59,w4,w1,w0,w15],[w4,w1,w7,w15,w6],[w4,w1,w0,w235,w2,w15],[w4,w12,w0,w3,w15,w6],[w26,w4,w0,w3,w15,w6],[w21,w4,w1,w3,w15,w6],[w4,w1,w0,w83,w15,w6],[w59,w4,w1,w0,w15,w6],[w205,w1,w0,w3,w15],[w51,w4,w1,w0,w83,w15],[w131,w4,w1,w0,w3,w15],[w217,w1,w0,w3,w15],[w4,w1,w0,w119,w3,w15],[w4,w1,w0,w585,w3,w15],[w4,w1,w0,w39,w2,w15],[w4,w1,w39,w2,w15],[w4,w1,w0,w177,w2,w15],[w23,w4,w0,w74,w3,w2],[w9,w4,w1,w0,w85,w2],[w9,w4,w0,w74,w58,w2],[w30,w9,w4,w0,w74,w2],[w104,w4,w0,w74,w3,w2],[w21,w4,w0,w74,w3,w2],[w4,w0,w74,w58,w2],[w9,w69,w4,w0,w58,w2],[w30,w9,w69,w4,w0,w2],[w9,w4,w0,w85,w2,w10],[w9,w4,w0,w85,w2],[w9,w4,w0,w105,w2],[w9,w4,w0,w39,w2,w10],[w9,w4,w39,w2,w10],[w11,w9,w4,w7,w6],[w4,w586,w1,w0,w7,w2],[w9,w4,w396,w0,w7,w2],[w9,w4,w12,w7,w2,w6],[w9,w26,w4,w7,w2,w6],[w9,w4,w587,w0,w3,w2],[w4,w120,w136,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_18 : LevelN true s14_T 5 s14_d_5_18 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 223 [7146640616589549482,4746613151241810655,13429622157125316857,821268334245187056,17519811392368391959,17855702559382811437,13510603387532202797,14690234971055140341,12254605828127141367,301172319797209980,301167448461962091,25778872077200219,4261581699959651452,7074581510781879007,3313012787298623323,13949533383112485668,13094152934236008459,1039061012853144598,809340906430210783,9380423768527452475,14631733339380069087,3311750685429940959,16192458404778925987,8371612336466963952,3310744619448459019,8934211345789430932,795953419780844395,13598411128134563999,13277419891460013232,6560561119481607605,7641320738886410763,11742679403595870754,13616073009640013659,11]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_19 : List (List Nat) := [[w588,w120,w1,w0,w3,w2],[w120,w136,w0,w3,w2],[w4,w136,w0,w3,w108],[w54,w4,w1,w247,w3,w2],[w36,w4,w1,w247,w3,w2],[w589,w4,w1,w3,w2,w6],[w150,w4,w1,w0,w3,w590],[w17,w4,w1,w35,w167,w2],[w207,w4,w1,w0,w167,w2],[w140,w4,w35,w3,w2],[w4,w37,w35,w167,w3,w2],[w4,w37,w35,w3,w2],[w73,w4,w35,w167,w3,w2],[w207,w4,w1,w35,w167,w2],[w4,w1,w253,w35,w3,w2],[w4,w305,w1,w35,w3,w2],[w4,w1,w295,w0,w6],[w306,w54,w4,w1,w0,w3],[w277,w4,w1,w0,w3,w6],[w4,w591,w1,w0,w3,w6],[w36,w306,w4,w1,w0,w3],[w4,w1,w181,w7,w2,w10],[w4,w1,w153,w181,w3,w2],[w21,w4,w1,w181,w3,w2],[w30,w4,w1,w0,w181,w2],[w104,w4,w1,w0,w85,w2],[w104,w1,w0,w203,w3,w2],[w104,w124,w1,w0,w3,w2],[w21,w4,w1,w254,w3,w2],[w4,w1,w0,w254,w58,w2],[w30,w4,w1,w0,w254,w2],[w69,w4,w1,w0,w85,w2],[w69,w4,w1,w0,w39,w2],[w11,w113,w21,w4,w1,w0],[w21,w4,w1,w0,w85,w2],[w4,w1,w0,w85,w592,w2],[w593,w4,w1,w0,w85,w2],[w4,w1,w0,w105,w2,w6],[w17,w4,w12,w0,w2,w10],[w17,w21,w4,w1,w2,w6],[w594,w4,w1,w0,w3,w2],[w21,w4,w12,w3,w2,w6],[w93,w4,w12,w0,w2,w10],[w279,w4,w12,w0,w3,w2],[w21,w4,w12,w0,w3,w2],[w129,w21,w4,w1,w2,w6],[w4,w595,w1,w0,w3,w2],[w52,w129,w21,w4,w1,w2],[w4,w1,w0,w203,w58,w2],[w30,w4,w1,w0,w203,w2],[w4,w1,w153,w39,w2],[w4,w124,w1,w0,w58,w2],[w30,w4,w124,w1,w0,w2],[w21,w4,w1,w0,w39,w2],[w21,w4,w1,w39,w2],[w307,w124,w1,w0,w3,w2],[w113,w307,w4,w1,w0,w2],[w129,w4,w124,w1,w0,w2],[w113,w4,w124,w1,w0,w2],[w21,w4,w1,w0,w3,w45],[w145,w308,w1,w0,w3,w2],[w145,w129,w4,w1,w0,w2],[w113,w145,w4,w1,w0,w2],[w113,w308,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_19 : LevelN true s14_T 5 s14_d_5_19 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 173 [11606069859279022609,14052926356010437402,15754076219319667463,1993435535701092568,8206133615748927738,4818754671767500525,4818620557056400858,4543567492629105850,13342807458406023903,6133328811951780064,2478420116889085199,5899558222736613163,14947724591813948346,2512768578057349933,4818652531888676748,12735248325464669371,1093122046551963068,4818731446518951414,2187389507887425788,16442076941351062283,3509432068003873503,13606550948554964156,16442064945157148540,701]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_20 : List (List Nat) := [[w21,w4,w1,w0,w3,w112],[w11,w26,w4,w0,w7,w6],[w11,w54,w4,w1,w7,w6],[w11,w4,w1,w7,w6,w34],[w36,w11,w4,w1,w7,w6],[w11,w68,w4,w1,w7,w6],[w11,w4,w12,w7,w6],[w11,w26,w4,w7,w6],[w11,w17,w26,w4,w0,w6],[w11,w26,w54,w4,w0,w3],[w36,w11,w26,w4,w0,w3],[w397,w1,w0,w296,w3,w2],[w398,w399,w1,w0,w3,w2],[w84,w4,w1,w596,w7,w2],[w143,w4,w1,w0,w2,w6],[w4,w12,w0,w7,w2,w31],[w23,w26,w4,w0,w7,w2],[w309,w1,w0,w7,w2,w6],[w140,w4,w1,w7,w2,w6],[w54,w1,w7,w2,w6,w34],[w54,w4,w12,w1,w7,w2],[w23,w54,w4,w1,w7,w2],[w4,w1,w7,w2,w34,w31],[w26,w4,w1,w7,w2,w34],[w4,w37,w1,w7,w2,w6],[w4,w37,w7,w2,w6],[w213,w4,w7,w2,w6],[w4,w147,w1,w7,w2,w6],[w36,w68,w1,w7,w2,w6],[w36,w68,w1,w7,w2],[w36,w4,w12,w1,w7,w2],[w36,w23,w4,w1,w7,w2],[w162,w4,w1,w7,w2,w6],[w68,w4,w1,w7,w2,w31],[w26,w68,w4,w1,w7,w2],[w23,w4,w12,w7,w2,w6],[w143,w4,w12,w1,w2,w6],[w143,w4,w1,w2,w6],[w4,w12,w7,w2,w6,w31],[w4,w12,w7,w2,w31],[w23,w4,w1,w7,w15,w6],[w23,w26,w4,w7,w2,w6],[w310,w1,w7,w2,w6],[w309,w1,w7,w2,w6],[w4,w1,w281,w0,w2,w6],[w17,w4,w12,w0,w2,w31],[w4,w1,w281,w0,w2],[w23,w17,w26,w4,w0,w2],[w140,w1,w0,w3,w2,w34],[w26,w140,w4,w0,w3,w2],[w287,w1,w0,w3,w2,w6],[w287,w1,w0,w3,w2],[w597,w4,w1,w0,w3,w2],[w4,w362,w1,w0,w3,w2],[w598,w4,w1,w0,w3,w2],[w4,w37,w0,w3,w2,w31],[w4,w363,w1,w0,w3,w2],[w26,w4,w37,w0,w3,w2],[w4,w37,w71,w3,w2,w6],[w4,w147,w0,w3,w2,w31],[w36,w162,w1,w0,w3,w2],[w26,w162,w4,w0,w3,w2],[w4,w12,w0,w99,w2,w31],[w93,w4,w12,w0,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_20 : LevelN true s14_T 5 s14_d_5_20 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 292 [13428502680274370804,27203773132115445,16553721650129062434,17304442348740393424,13598090231997793581,16130198766044176160,2328080987821502802,13182690177179590138,5971676088267417008,3310316818940932276,414062219932610389,7290752008559696802,3313558240843059200,64651284200705381,3108710040754944,5971667711945482719,12990442768408621058,405074401840783113,5971502293103081408,13416047430809759223,5835163906245539829,9358247011317630223,9596595207808402123,6582951993174632207,6599231359529212701,3434658114118727439,10511159835164335978,802468552925466116,3340297199704277003,13448275174700106607,2159211431393385381,11941873148788662202,3310245038102521274,17954500642939723813,3760317474064752386,455671721382728415,3313458830326231482,8139617866152932213,3468821376995163]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_21 : List (List Nat) := [[w92,w4,w0,w3,w2,w6],[w92,w4,w12,w0,w3,w2],[w92,w4,w0,w3,w2],[w4,w1,w253,w0,w99,w2],[w93,w4,w1,w253,w0,w2],[w400,w4,w1,w0,w99,w2],[w23,w26,w4,w0,w3,w15],[w23,w92,w4,w0,w3,w2],[w4,w599,w0,w119,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_21 : LevelN true s14_T 5 s14_d_5_21 := levelStep_fast (nl := 458) (nx := s14_x_4) (decHints s14_P 18 [7718596982413850207,10749525318473952753,5971511306933326559,84778823265777]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := ((((s14_d_5_0 ++ s14_d_5_1) ++ (s14_d_5_2 ++ (s14_d_5_3 ++ s14_d_5_4))) ++ ((s14_d_5_5 ++ (s14_d_5_6 ++ s14_d_5_7)) ++ (s14_d_5_8 ++ (s14_d_5_9 ++ s14_d_5_10)))) ++ (((s14_d_5_11 ++ s14_d_5_12) ++ (s14_d_5_13 ++ (s14_d_5_14 ++ s14_d_5_15))) ++ ((s14_d_5_16 ++ (s14_d_5_17 ++ s14_d_5_18)) ++ (s14_d_5_19 ++ (s14_d_5_20 ++ s14_d_5_21)))))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_0 s14_l_5_1) (LevelN_append s14_l_5_2 (LevelN_append s14_l_5_3 s14_l_5_4))) (LevelN_append (LevelN_append s14_l_5_5 (LevelN_append s14_l_5_6 s14_l_5_7)) (LevelN_append s14_l_5_8 (LevelN_append s14_l_5_9 s14_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_11 s14_l_5_12) (LevelN_append s14_l_5_13 (LevelN_append s14_l_5_14 s14_l_5_15))) (LevelN_append (LevelN_append s14_l_5_16 (LevelN_append s14_l_5_17 s14_l_5_18)) (LevelN_append s14_l_5_19 (LevelN_append s14_l_5_20 s14_l_5_21)))))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1353 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w4,w1,w0,w3,w2,w42],[w1,w0,w40,w3,w2,w5],[w4,w50,w1,w40,w3,w2],[w9,w4,w1,w40,w3,w2],[w4,w32,w1,w0,w3,w2],[w4,w1,w0,w40,w3,w2,w10],[w33,w4,w1,w0,w40,w3,w2],[w4,w1,w0,w40,w7,w2],[w4,w1,w40,w7,w2],[w4,w1,w0,w40,w3,w2,w6],[w4,w1,w40,w3,w2,w6],[w52,w4,w1,w40,w3,w2],[w51,w4,w1,w0,w40,w3,w2],[w4,w1,w0,w40,w3,w2,w66],[w4,w1,w0,w3,w2,w66],[w288,w4,w1,w0,w3,w2],[w600,w4,w1,w0,w40,w3,w2],[w1,w0,w13,w3,w2,w28],[w1,w0,w3,w2,w28,w5],[w4,w50,w1,w0,w3,w2,w28],[w9,w4,w1,w0,w3,w2,w28],[w4,w38,w1,w0,w3,w28],[w11,w4,w1,w0,w3,w28],[w4,w25,w1,w0,w3,w2,w28],[w4,w25,w1,w0,w3,w2],[w166,w4,w1,w0,w3,w2,w28],[w4,w1,w0,w7,w2,w28],[w4,w1,w0,w3,w2,w28,w6],[w4,w1,w0,w3,w28,w6],[w52,w4,w1,w0,w3,w2,w28],[w51,w4,w1,w0,w3,w28],[w4,w1,w197,w0,w3,w2,w28],[w4,w1,w0,w3,w2,w28,w66],[w239,w4,w1,w0,w3,w2,w28],[w101,w4,w1,w0,w3,w2,w28],[w101,w4,w1,w0,w3,w2],[w122,w4,w1,w0,w2,w28],[w156,w1,w0,w3,w2],[w130,w18,w1,w0,w3,w2],[w18,w1,w49,w0,w7,w2],[w365,w1,w0,w13,w3,w2],[w73,w18,w1,w0,w13,w3,w2],[w18,w1,w0,w13,w3,w2,w10],[w33,w18,w1,w0,w13,w3,w2],[w18,w1,w0,w13,w7,w2],[w18,w1,w0,w13,w3,w2,w6],[w51,w18,w1,w0,w13,w3,w2],[w18,w1,w0,w182,w13,w3,w2],[w18,w1,w0,w3,w2,w34],[w16,w18,w1,w0,w13,w3,w2],[w16,w18,w1,w0,w3,w2],[w9,w18,w1,w0,w3,w2,w5],[w18,w25,w1,w0,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1086 [3825019890418516755,12709265765110714624,5778178928253938578,1017588048337171461,3676965878235259934,15033045255058247744,1949326386707580144,4335654058071273909,2007323334559104795,15218619050741788774,2266077602296193842,61954297872544184,7496927945616754511,5719789182844354703,7234158311093682296,4540161001945473088,3081291364142144774,15969775979301305828,4912105417594270714,15936263078368223924,12033789058105712686,13538369338041916341,4547460184421066064,11212684715262190113,481793943641543936,536533528628738816,6848424517148826549,2249816821581452542,4050899056226163644,11212790965849793784,10572529545682156559,1974295544535357615,3817849805542745430,13042963457569892973,17677537425967930299,3407244012161463427,8284845571501397751,1249002277805948239,2234210878579897203,16960079349862510348,16934332479096351554,1953347725133179124,121975150812917936,7785325293127189371,11736849137131656469,11245793314950158223,16947311387027271963,6301973016373973269,1953174315598483755,1103813986964382071,6823814563984904497,3680288830343173943,33028417040113670,1426921747517661201,4937058291085800219,147110550591169771,7980011577353172034,10333350385567595567,10507143993572114105,3421530855072250315,12174938343973379927,8916950315542729275,1250793273550796847,3394363875018087168,8028157483550483449,16982245135953399656,13496925008006833643,14775737443643911093,2214558329782489659,510903200164811169,17662749537008221872,1535373227773171469,13659359871089703951,8003143787682447867,12978826542368942838,7907119517510727342,16203893382965524208,18316070373707957523,1004618474543861688,414603257769227598,10570706025243275383,16354352979351363807,16116396384558165007,2183885045768305872,3336802584778116907,12334999357681320683,2165665790411214322,136590465736892639,9502909951606911423,4918704042332513310,3531725193483653136,2655367968395427,307471022921105473,6224075034169274142,384278029660118814,12030015576653902916,2237712592749453535,6936652694470725107,46307017555732036,17356591828445553675,17356775042379112293,11461086233624514039,17697733598146655541,3386763465911754568,3674946333405068215,1656727489897379539,6163296826116462291,15479557760970916323,6849398824176061942,3867938622346149805,17225688521925784403,33079]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w18,w1,w0,w7,w2,w5],[w18,w1,w0,w3,w2,w5,w6],[w18,w1,w0,w3,w5,w6],[w51,w18,w1,w0,w3,w5],[w20,w18,w1,w0,w3,w2],[w63,w18,w1,w0,w2,w5],[w18,w1,w80,w0,w3,w2],[w18,w4,w1,w0,w237,w2],[w18,w4,w1,w0,w3,w2,w70],[w18,w4,w50,w14,w3,w2],[w33,w18,w4,w50,w0,w3,w2],[w18,w47,w1,w0,w3,w2],[w18,w4,w1,w0,w3,w2,w15],[w9,w18,w4,w0,w3,w2,w10],[w4,w401,w1,w0,w3,w2],[w18,w120,w1,w0,w3,w2],[w18,w4,w1,w0,w402,w2],[w18,w4,w1,w0,w3,w108],[w18,w4,w1,w403,w0,w3],[w18,w1,w168,w0,w3,w2],[w18,w4,w1,w35,w3,w2],[w404,w18,w4,w1,w3,w2],[w18,w4,w1,w0,w82,w2],[w198,w4,w1,w0,w3,w2],[w18,w4,w1,w0,w7,w2,w10],[w21,w18,w4,w1,w0,w3,w2],[w30,w18,w4,w1,w0,w2],[w11,w33,w18,w4,w0,w3],[w4,w228,w1,w0,w3,w2],[w18,w165,w1,w0,w3,w2],[w18,w4,w1,w0,w94,w3,w2],[w601,w4,w1,w0,w7,w2],[w84,w18,w4,w1,w0,w7,w2],[w18,w4,w1,w0,w7,w2,w6],[w18,w4,w1,w7,w2,w6],[w52,w18,w4,w1,w7,w2],[w4,w1,w0,w602,w3,w2],[w18,w1,w0,w255,w3,w2],[w18,w4,w0,w256,w3,w2],[w257,w18,w4,w0,w3,w2],[w18,w4,w1,w0,w405,w2],[w4,w1,w0,w3,w2,w6,w66],[w95,w4,w1,w0,w3,w2,w6],[w95,w4,w1,w0,w3,w2],[w18,w1,w0,w3,w2,w6,w34],[w18,w4,w12,w0,w3,w2,w6],[w18,w4,w12,w0,w3,w2],[w26,w18,w4,w0,w3,w2,w6],[w26,w18,w4,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1126 [12980500321568572420,16934731623547857742,9437015045721426799,1161354481164572603,17346458412140928689,18136017355244953825,16138913233403624315,5764939624668136961,12836302237371298165,3841574023349002259,17348145379887812355,4765076715569475341,4777954184030077952,3581263578978455347,8078880618118295398,19404298781723392,9498349360716646,7563326032251576331,9345341963908947793,612490720518340616,3584241601122142209,5888387102277369907,8932872311684413493,6033891243488661937,6467016201640563444,7516822275055179398,1257271285765203206,4035507295344429191,9453584611983492659,9799974675558774099,2382979904781158016,7496382404238379144,2164129283681859072,1693502995637698689,614753589983708785,12817298634609590288,382864616397713955,2574400518270685470,1258493832012198834,480215077951807921,1673969323296771590,12761806111225479281,17373607228396411809,1919009189174645078,6149721940351324593,13371950393146172791,17875099899469837138,772280676734699675,6003456063157774836,10428508213455311604,10307755245860494859,13766528253179973825,9807574551328002243,8679856684312201354,8435695234233960325,3110592520737060439,13742883063987805881,1660458318759670656,1765504731514942321,6006773100770516736,13142640127888386984,12883649700052020034,18212192175820325964,4569373199991294802,2158564475353917878,2160109381712142081,3364803205211467793,13380808839440362395,2159961719296826873,16933705414125674289,18062166868907441007,6918741508665336093,16937670825835610016,12080526222032906,6198729898321686538,388829107525455969,3987219186461966592,1257544587364663395,470719748487263031,31832008951562336,3486736093927192707,12836303475664040710,314464620974451,31832217109618694,18397059273893944833,6495240211497087140,13541184993498658657,3844863788970086879,7373159579719783304,18062730565587504629,700789205891744029,18157125976108809647,3388197817809968625,16138915068654718461,12903201188740266769,13190777345431247665,1959542696300056049,1275696340721640219,17955592168121441051,216101726677118884,6858563539749014719,17866024986071466750,760509042946]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := [[w366,w4,w1,w0,w3,w2],[w18,w183,w1,w0,w3,w2],[w18,w4,w1,w0,w238,w2],[w273,w4,w1,w0,w3,w2],[w18,w149,w1,w0,w3,w2],[w115,w1,w0,w3,w5],[w8,w9,w49,w0,w3,w2],[w8,w130,w1,w0,w3,w2],[w8,w1,w49,w0,w7,w2],[w9,w4,w1,w184,w0,w3,w2],[w4,w1,w184,w0,w3,w2],[w9,w4,w184,w0,w3,w2],[w9,w4,w49,w0,w3,w163,w2],[w240,w9,w4,w49,w0,w3,w2],[w9,w4,w49,w0,w3,w2,w15],[w23,w9,w4,w49,w0,w3,w2],[w115,w9,w4,w0,w3,w2],[w9,w4,w49,w0,w3,w2,w48],[w241,w4,w1,w0,w3,w2],[w130,w4,w1,w3,w7,w2],[w130,w4,w1,w7,w2],[w130,w4,w1,w0,w3,w2,w48],[w406,w4,w1,w3,w2],[w115,w4,w1,w0,w7,w2],[w115,w17,w4,w1,w0,w2],[w115,w4,w1,w0,w3,w6],[w115,w4,w1,w0,w3,w48],[w4,w1,w407,w0,w3,w2],[w4,w87,w1,w49,w0,w7,w2],[w4,w1,w407,w0,w7,w2],[w4,w1,w49,w7,w2,w6],[w4,w1,w242,w0,w3,w2,w6],[w4,w1,w242,w0,w3,w2],[w241,w4,w1,w0,w3,w2,w6],[w4,w136,w49,w0,w3,w2],[w131,w4,w1,w49,w0,w3,w2],[w19,w1,w0,w114,w3,w2],[w1,w0,w114,w3,w2,w5],[w9,w4,w1,w0,w114,w3,w2],[w4,w1,w0,w114,w7,w2],[w4,w1,w0,w114,w3,w2,w6],[w4,w1,w0,w114,w3,w2,w139],[w4,w1,w0,w3,w2,w139],[w157,w4,w1,w0,w114,w3,w2],[w157,w4,w1,w0,w3,w2],[w4,w1,w0,w7,w2,w158],[w4,w1,w0,w3,w158,w6],[w19,w156,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1051 [11037026732755605093,18073065151500367147,4235906355470393563,747598233398490456,12588347769235703471,8606753059850199042,1294152655248520017,1609300991226227499,2299965140572769777,4261033197534646545,16213052336124424471,4469034508798213633,61781781170237921,528993674595568,1382845955343142913,8074954630666334293,334409865490579457,260927340754781188,5781852417219895869,6201568173504759304,6233276038144086120,9358604370005535589,932357346165903150,17343871240128089958,16221386485474738717,7070071648602628575,6917551701060166111,16145404754885811846,3521765490466889202,78057986370706941,72372058661296427,3098758034975231472,194414764257968171,12952408800991207647,834870108320465376,16153004500152488283,261101066764958961,6560502268812730847,1006942504115460875,17336059142623419286,4050952811475874333,307319962646098334,14917523292905808896,15123187607684107107,8015563667888865283,17487671634647306252,6919257744461546640,17428945998342828032,8070468127398297744,86414356310786407,15060050825831809025,3687088046491112403,2440681836914617131,809945037970387128,14976519774527293,3125692411449544912,12958873759263143467,11582256445794222204,10706131501618700767,3101620485472956420,4398612532984546859,11170005560873704624,14988577703405663184,25330694356125427,1200476917661039,3833970787193140849,8601876393448505600,3521541570219840182,2120917252613102079,17346863968090266453,10428660107131687709,1005764015290126521,16069112206346926291,3316148909849389857,6144089132995477524,4635612697923227968,289128063359140320,5063242543087499349,16641332812632339462,2158404955847365296,6313904220031353427,1694230806153459537,1410504029510120734,13342777679558865683,17627966315352158610,6153755909938053917,12878845338577662646,12489359129221209586,3334269403174606751,4900481590989439579,6583087405962375647,14654983348259331574,1537723185611709625,14059659181948794737,1252398417849737115,4625251678626927681,136536336537866051,17251205392]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := [[w44,w19,w1,w0,w132,w2],[w9,w44,w19,w0,w3,w2],[w44,w19,w1,w0,w7,w2],[w1,w603,w0,w3,w2,w5],[w44,w1,w0,w7,w2,w5],[w44,w1,w0,w3,w5,w6],[w63,w44,w1,w0,w2,w5],[w44,w4,w1,w0,w237,w2],[w9,w44,w4,w1,w0,w7,w2],[w4,w1,w604,w0,w7,w2],[w44,w4,w87,w1,w0,w7,w2],[w44,w4,w1,w0,w7,w2,w6],[w44,w4,w1,w7,w2,w6],[w52,w44,w4,w1,w7,w2],[w4,w1,w0,w3,w2,w6,w139],[w4,w1,w174,w0,w3,w2,w6],[w4,w1,w174,w0,w3,w2],[w44,w4,w12,w0,w3,w2,w6],[w44,w4,w12,w0,w3,w2],[w605,w4,w1,w0,w3,w2],[w44,w4,w1,w0,w238,w2],[w8,w1,w0,w77,w3,w2],[w9,w4,w1,w77,w3,w2],[w4,w1,w0,w77,w3,w88,w2],[w4,w1,w0,w77,w3,w2,w10],[w33,w4,w1,w0,w77,w3,w2],[w4,w1,w77,w3,w2,w6],[w4,w1,w0,w3,w2,w185],[w4,w1,w0,w77,w3,w2,w48],[w72,w4,w1,w0,w77,w3,w2],[w4,w1,w0,w3,w2,w45],[w4,w1,w0,w3,w45],[w8,w79,w1,w0,w3,w2],[w79,w4,w1,w0,w3,w88,w2],[w79,w4,w1,w0,w3,w2,w10],[w79,w33,w4,w1,w0,w3,w2],[w79,w4,w1,w0,w3,w2,w48],[w72,w79,w4,w1,w0,w3,w2],[w4,w1,w0,w132,w2,w42],[w8,w19,w1,w0,w132,w2],[w19,w4,w1,w0,w132,w2,w10],[w4,w1,w0,w14,w132,w2],[w9,w4,w1,w0,w132,w2],[w368,w4,w1,w0,w2],[w4,w408,w1,w0,w2,w42],[w8,w19,w1,w0,w3,w2,w42],[w1,w0,w13,w3,w2,w42],[w22,w1,w0,w3,w2,w42],[w1,w0,w3,w2,w42,w5],[w1,w0,w3,w42,w5],[w8,w1,w0,w3,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelN true s14_T 6 s14_d_6_3 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1024 [3766382527020126004,6341072948327150656,2164006011389655173,5022639771097497601,6576558033648418884,4490621120985642800,289361040049897536,4656794881847522340,1432219577257777924,2602501678611643170,7852501022053171457,18613582233080544,3757234590289507396,6917541415132085775,12829448211144947200,10664724029871300096,795739694595785876,4813047220421178038,17729331822544511220,3593664433453702118,11169130275147996996,6600911525288542443,11311267831397298655,6558841988110737307,13277138759927314127,17295518017179940277,3220685817960312928,16104016511896804187,2158765675021080881,1239956045245540132,3141589869693841713,16365511173528835685,4746656851210875359,17371737897739295512,2135865047983001968,6153662451449714895,1288052657574482614,11082056886961974785,4925563646390940363,5862225477578608812,2459036607604327216,122497720066733120,17293852848399017520,9151316364529918124,13614539381629266832,2674569502429544626,2337824917138832067,11989480251864383499,8318271666216087994,12264767444516472631,10572529759477073285,2160253632015153408,16369336245901299797,6007611915912558066,13425757273727037875,16103752991450274673,10572529725840280401,11464790275808825315,16076607250671059385,17856299592878787153,2459880408488336348,536830364118905923,17343970878054699216,7052421538455721245,11897930441571048945,11040492151753005879,3142865173276916027,3676029056009916895,1945612949195602611,5281238803357639707,235370531098149689,13741010381883851779,3761632324302945968,11578959151143847104,11579398492006645936,12685233067933249602,7710164878843365777,4468053201378082992,135839826489777658,219609727116763742,14650181566907187,1945568420718906380,3680342357846307867,3482876885429587115,2158739207658824160,898314708136806,16165013354522345500,16213015240935628897,12755177121315772241,1288893585619688122,9664146092429926485,12736711488990024129,17371847441690308810,5842363966958638621,14916589369422427991,53625422]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := [[w4,w0,w14,w3,w2,w42],[w9,w4,w1,w0,w3,w2,w42],[w9,w4,w0,w3,w2,w42],[w4,w38,w1,w0,w3,w42],[w11,w4,w1,w0,w3,w42],[w4,w24,w1,w0,w3,w2,w42],[w4,w1,w0,w7,w2,w42],[w17,w4,w1,w0,w2,w42],[w4,w1,w0,w3,w2,w42,w6],[w4,w1,w0,w3,w2,w42,w185],[w164,w4,w1,w0,w3,w2,w42],[w164,w4,w1,w0,w3,w2],[w166,w8,w1,w0,w3,w2],[w19,w1,w0,w13,w3,w88,w2],[w19,w1,w0,w13,w3,w2,w10],[w33,w19,w1,w0,w13,w3,w2],[w16,w19,w1,w0,w3,w2],[w19,w1,w0,w13,w3,w2,w48],[w72,w19,w1,w0,w13,w3,w2],[w22,w19,w1,w0,w3,w2,w10],[w22,w33,w19,w1,w0,w3,w2],[w19,w1,w0,w27,w3,w2],[w8,w19,w0,w14,w3,w2],[w8,w9,w19,w1,w0,w3,w2],[w8,w9,w19,w0,w3,w2],[w8,w19,w1,w0,w7,w2],[w8,w19,w1,w0,w3,w2,w6],[w9,w19,w4,w14,w3,w2],[w4,w401,w0,w14,w3,w2],[w19,w4,w14,w3,w2,w6],[w19,w4,w0,w14,w3,w2,w48],[w19,w4,w1,w0,w3,w2,w15],[w9,w19,w4,w0,w3,w88,w2],[w9,w19,w4,w0,w3,w2,w10],[w9,w33,w19,w4,w0,w3,w2],[w9,w19,w64,w0,w3,w2],[w9,w19,w4,w0,w3,w163,w2],[w9,w19,w4,w0,w3,w2,w15],[w9,w19,w4,w0,w67,w3,w2],[w9,w19,w4,w0,w3,w2,w48],[w72,w9,w19,w4,w0,w3,w2],[w150,w19,w4,w1,w0,w3,w2],[w19,w4,w1,w35,w3,w2],[w19,w4,w1,w0,w82,w2],[w19,w4,w38,w0,w3,w10],[w19,w4,w228,w1,w0,w3,w2],[w19,w4,w1,w0,w7,w2,w10],[w21,w19,w4,w1,w0,w3,w2],[w30,w19,w4,w1,w0,w2],[w19,w198,w4,w1,w0,w3,w2],[w19,w4,w1,w0,w94,w3,w2],[w4,w126,w1,w0,w3,w2],[w4,w126,w1,w0,w7,w2],[w4,w126,w1,w0,w2],[w84,w19,w4,w1,w0,w7,w2],[w19,w4,w1,w7,w2,w6],[w175,w4,w1,w0,w2],[w4,w1,w0,w3,w2,w6,w185],[w4,w186,w1,w0,w3,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelN true s14_T 6 s14_d_6_4 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1056 [74327536061911040,2031125499534639360,1225266917759721423,2157256527701351195,4552582628785643494,1369206634546399236,1153220701065384723,1382920265074335505,1272848721997135889,1377716068949889457,1977943124153491935,12970438030782738513,12730271255435935818,13387983068317745162,12736937038069825692,4612812755316768962,432385304117117964,8205394355007462918,17301759252157718529,531951835241906380,2158121766811012815,3102081960220775719,14928876425590483865,1369119704068696590,1388289707619844883,1923564879486320657,3971605457695950920,9615712121477657731,3689952781725285279,16093083248825152365,837448657434523233,18017643297001037598,16083382441417498453,764583374092286833,383304104838909087,9223537092246735694,9223393134404437336,17298327268510215688,584891073974105885,1737810273039527153,16069130811742224859,19126967779324545,2585140971159203904,147125960653320226,4746603802458240064,9358253935111645372,612797419832650517,29388163541635080,36048040184776840,72058693684869121,17294104048483557150,7744935685123072473,2159975320700908559,811855969816498952,2158289101587967772,1945649438273805448,15428753846490477504,1962509512002238464,2159049299645804923,16094924014913171496,9358439409812179841,56327912522980163,11461388321339749595,13410331767781099531,8337202713827425185,12804034637719516945,11651123445238468881,1257695383233215003,12804034637618786743,1948681025889112337,13439034931104358680,12994345895528532608,13078352225971937722,14964124913886001978,16193159520467728315,9279819528781015952,1350259781156331453,2121722193515121697,6138611593564512129,12852201997285413343,12343807285207794992,194411671881931157,11531409308129452134,13455824035666246315,7248907220246633148,11530001931859012395,13455824038568704683,13403981185755777724,16125985846389157050,13422972358776110977,13353999728050565130,16116978036542996492,2157259408753688721,1600889619869721,5384821516164595883,10511129989571559428,8727402759291739636,307373852909110340,1809869669354486334,9880317041116803551,185174697970988662]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := [[w4,w186,w1,w0,w3,w2],[w36,w19,w1,w0,w3,w2,w6],[w606,w4,w1,w0,w3,w2],[w19,w4,w607,w1,w0,w3,w2],[w19,w4,w136,w0,w3,w2],[w123,w19,w4,w0,w3,w2],[w131,w19,w4,w1,w0,w3,w2],[w19,w199,w4,w1,w0,w3,w2],[w199,w4,w1,w0,w3,w2],[w19,w4,w1,w0,w119,w3,w2],[w220,w0,w3,w2,w5],[w55,w4,w1,w0,w3,w2,w151],[w4,w1,w0,w3,w2,w151],[w98,w4,w1,w0,w3,w2],[w55,w4,w409,w1,w0,w3,w2],[w55,w1,w0,w3,w2,w5],[w55,w4,w38,w0,w3,w2],[w55,w4,w1,w0,w3,w2,w10],[w55,w4,w0,w3,w2,w10],[w11,w55,w4,w0,w3,w2],[w33,w55,w4,w1,w0,w3,w2],[w33,w55,w4,w0,w3,w2],[w608,w55,w4,w0,w3,w2],[w55,w4,w0,w3,w2,w151],[w98,w55,w4,w0,w3,w2],[w55,w4,w409,w0,w3,w2],[w55,w0,w3,w2,w5],[w1,w0,w3,w2,w29,w5],[w1,w0,w3,w29,w5],[w4,w38,w1,w0,w3,w29],[w4,w1,w0,w3,w2,w29,w10],[w4,w1,w0,w3,w29,w10],[w11,w4,w1,w0,w3,w2,w29],[w11,w4,w1,w0,w3,w29],[w33,w4,w1,w0,w3,w29],[w4,w102,w1,w0,w3,w2,w29],[w4,w102,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w29,w96],[w98,w4,w1,w0,w3,w2,w29],[w141,w4,w1,w0,w3,w2,w29],[w4,w102,w1,w0,w3,w29],[w4,w1,w0,w3,w29,w96]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelN true s14_T 6 s14_d_6_5 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1066 [16086298806462001205,11037029069790446977,2164718522937509675,11495752440615207551,8598868343106641405,244886225791877221,299067479429219,5814345603260059649,13452737597476133209,1993611095804549969,10511213567500001563,13373908636225472649,3511313606984986896,12950461485149753823,5851043727799923098,13339088502842038613,12912069380595692214,1273124568145195282,16073642473939279345,2158179825746048337,16437580822790519241,9080457533761527313,1953279871460640484,2052472777878557125,14391168304721859039,8438717459557626048,876942464609127797,1953330312265251115,11037022059373482805,12452630951683169067,2026242501751934747,5886685870044807607,16134460087233347637,17929362477811789985,301187925832309277,1953244701684728862,13042899860762186165,16114361125719154769,16082620026375484321,2209510072142378145,11664122656172130743,2159976416986409093,5787619897124879210,14126744980234418096,1984431535220001856,13431141814670546702,2414423854548055137,14783661689179675506,10164091584472269290,14251172199364351260,10164091435942605925,6655366481374383387,13138437174765886235,1965365703244636065,1964725142804099855,1120738915688192924,10167733831469833889,11664072876895276315,13149217575673024970,18132018818489519175,1992367868068219421,17418265412201156422,15970291677237484432,10167875733190090412,10204132034881817861,5706046384395110044,10168637440527178523,4746949975193854431,14219278977465598980,2157762976965158910,16429258378909581578,1953983775407138054,2163521378508255711,4891032370695913540,14600769294265372782,7397874848517198078,14574961671118458788,7491591369940656009,16098269828981114652,2052264121493965233,13891273543537247871,14677757970505134512,17849589943080828617,4666868641698925341,5892391793729855244,8643845318323709212,7684548717603235789,6386606012527232682,9991534474564205221,4157767418650104,17610699372581639580,13388860593564609778,14250165334930365937,1146712627324253445,2159647912977329857,6276739265504082603,7039602374464939803,13373750441590355739,1977561088529707697,12816996744339960287,16076757719484142018,1994765447659422657,15033543103692535836,5786032545187618732,2157677658148328860,11553072109794222011,11605524580329871952,3529210681905621610,2160211200718520799,2029748981335321196,2160052219028374789,13241110242636200556,13970020254499956663,17349005136858127864,11728513375261]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_6 : List (List Nat) := [[w98,w4,w1,w0,w3,w29],[w141,w4,w1,w0,w3,w29],[w75,w1,w0,w3,w2,w5,w10],[w11,w75,w1,w0,w3,w2,w5],[w4,w1,w609,w0,w3,w2],[w75,w4,w1,w35,w3,w2],[w75,w4,w1,w0,w82,w2],[w206,w4,w1,w0,w3,w2,w10],[w206,w4,w1,w0,w3,w2],[w21,w75,w4,w1,w3,w2,w10],[w21,w75,w4,w1,w3,w2],[w30,w75,w4,w1,w0,w2,w10],[w30,w75,w4,w1,w0,w2],[w4,w370,w1,w0,w3,w2],[w32,w1,w0,w3,w2,w5],[w1,w0,w13,w3,w2,w5,w10],[w11,w1,w0,w13,w3,w2,w5],[w25,w1,w0,w13,w3,w2],[w16,w1,w0,w3,w2,w5],[w16,w1,w0,w3,w5],[w24,w1,w0,w13,w3,w2],[w1,w0,w371,w13,w3,w2],[w8,w1,w0,w13,w14,w3,w2],[w8,w9,w1,w0,w13,w3,w2],[w8,w32,w1,w0,w13,w3,w2],[w8,w32,w1,w0,w3,w2],[w8,w73,w1,w0,w13,w3,w2],[w8,w1,w0,w13,w3,w2,w10],[w8,w11,w1,w0,w13,w3,w2],[w8,w1,w0,w13,w7,w2],[w8,w1,w0,w13,w3,w2,w6],[w8,w1,w0,w3,w2,w34],[w8,w16,w1,w0,w13,w3,w2],[w8,w16,w1,w0,w3,w2],[w9,w4,w1,w13,w14,w3,w2],[w4,w32,w0,w14,w3,w2],[w4,w0,w13,w14,w3,w2,w10],[w11,w4,w0,w13,w14,w3,w2],[w4,w1,w13,w14,w3,w7,w2],[w4,w1,w13,w14,w7,w2],[w4,w1,w13,w14,w3,w2,w6],[w16,w4,w1,w0,w14,w3,w2],[w4,w1,w0,w13,w3,w2,w31],[w152,w4,w1,w0,w13,w3,w2],[w9,w64,w1,w0,w13,w3,w2],[w4,w1,w0,w13,w3,w2,w15],[w23,w4,w1,w0,w13,w3,w2],[w9,w4,w32,w0,w3,w2],[w9,w73,w4,w0,w3,w2],[w9,w4,w0,w13,w3,w2,w10],[w11,w9,w4,w0,w13,w3,w2],[w16,w9,w4,w1,w0,w3,w2],[w73,w4,w32,w1,w0,w3,w2],[w4,w1,w0,w13,w3,w2,w86],[w142,w4,w1,w0,w13,w3,w2],[w4,w32,w0,w13,w3,w88,w2],[w110,w4,w32,w0,w13,w3,w2],[w4,w32,w38,w0,w13,w3,w2],[w33,w4,w32,w0,w13,w3,w2],[w311,w4,w32,w1,w0,w3,w2],[w4,w32,w1,w0,w182,w3,w2],[w16,w4,w32,w1,w0,w3,w2],[w4,w32,w1,w0,w3,w610,w2],[w4,w32,w1,w0,w3,w2,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_6 : LevelN true s14_T 6 s14_d_6_6 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1068 [5373063094352891909,1128940310399459786,2158665319434886825,2052548469784051916,12272080230136792518,12088188795109743708,2423463359107809759,17067549626291617595,729004104305352176,8464373916626968341,13749149544186619258,8821055004276906577,8264873435057580663,1270499717192242522,2496043830451575713,8838454923109284770,1984995212312947255,12270653058769948858,18359614046696217147,17053622225819298589,15355992747929152014,5892172153354055880,3110593610699476341,2041568979659333113,12812109678938640826,13238571406477805495,2158965335940528231,17739454061366606365,8901513888101252381,8897946410590265118,17888873496805556703,16107137461982820893,12736383280911998913,866958303458561168,11664140644553099294,14965989245933564104,14902623148582248640,17049603967392073552,8526893578719196572,8815050557612436327,382862440115515082,16390674222377550372,2162640200047841281,2159425303316976099,3840236858782906253,4011895803526461279,1374495110714308195,15122860912692154847,5140151790545761787,16090010397894194210,4310471834490239185,17540732328881632480,16140089619845733661,15327080835712024801,5425620520545760570,12278318791628284845,12264227650924384678,6171024263478898970,6053653369996525386,2160138400272967253,16275786082474127742,16090145537402296921,16345020257563646945,2159267268822834736,13699378191019827150,17356558365531835661,13826577719564246557,2160179104582852404,3712648574639739679,12971603210154669233,67023963470819404,2931880620633220187,18138057664755361030,16111052294764822739,16146270207170524145,16096829490849920050,3461437895598356193,8455331407614992179,12819695052401099300,3460560807036028084,16068950904902115075,2159460486455797489,17355934311679721615,468849071599234845,9159752922768256794,334504551539542788,16071814479457808863,206884305289349361,793841084599836145,206948928636247808,207090506579767300,3949838887083395861,5777539991143914992,3875331239868415103,4624617596465230901,16074819186754019411,6001964679819032322,13128753095937905461,2157337317044079873,7740759260378814,7379166728582345600,10389224897733203560,1950429290143810271,21233965970194865,16083290195146375903,13004202471955757826,9454237923789706836,4540436788240316467,17490090897285433395,4571948900626927917,12831564007754133941,3543760631099481537,16090165397297523995,12804592575890698258,18346386022144881]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_7 : List (List Nat) := [[w4,w1,w0,w3,w2,w86],[w142,w4,w1,w0,w3,w2],[w611,w4,w32,w1,w0,w3,w2],[w4,w32,w1,w0,w3,w88,w2],[w4,w32,w0,w3,w88,w2],[w110,w4,w32,w0,w3,w2],[w4,w32,w38,w0,w3,w2],[w4,w32,w1,w0,w3,w2,w10],[w33,w4,w32,w1,w0,w3,w2],[w33,w4,w32,w0,w3,w2],[w4,w32,w1,w0,w3,w7,w2],[w4,w32,w1,w0,w7,w2],[w17,w4,w32,w1,w0,w2],[w4,w32,w1,w0,w3,w2,w6],[w51,w4,w32,w1,w0,w3,w2],[w4,w32,w1,w0,w3,w2,w48],[w72,w4,w32,w1,w0,w3,w2],[w4,w1,w0,w13,w3,w2,w160],[w176,w4,w1,w0,w13,w3,w2],[w73,w4,w0,w13,w3,w88,w2],[w110,w73,w4,w0,w13,w3,w2],[w73,w4,w38,w0,w13,w3,w2],[w73,w33,w4,w0,w13,w3,w2],[w311,w73,w4,w1,w0,w3,w2],[w16,w73,w4,w1,w0,w3,w2],[w73,w4,w1,w0,w7,w2],[w150,w4,w1,w0,w13,w3,w2],[w4,w1,w0,w410,w13,w3,w2],[w4,w1,w0,w410,w3,w2],[w4,w1,w0,w411,w13,w3,w2],[w4,w1,w0,w612,w13,w3,w2],[w11,w4,w1,w0,w13,w3,w2],[w4,w1,w0,w13,w35,w3,w2],[w4,w1,w13,w35,w3,w2],[w208,w4,w1,w0,w13,w3,w2],[w208,w4,w1,w0,w3,w2],[w4,w1,w0,w13,w82,w2],[w4,w38,w1,w0,w13,w3,w10],[w17,w4,w38,w1,w0,w13,w2],[w4,w38,w1,w0,w13,w3,w6],[w104,w1,w0,w13,w3,w2,w10],[w69,w1,w0,w13,w3,w2,w10],[w11,w4,w1,w0,w13,w3,w10],[w4,w1,w0,w13,w7,w2,w10],[w17,w4,w1,w0,w13,w2,w10],[w21,w4,w1,w0,w13,w3,w2],[w4,w1,w0,w182,w13,w3,w10],[w4,w1,w0,w3,w2,w10,w34],[w16,w4,w1,w0,w13,w3,w10],[w16,w4,w1,w0,w3,w2,w10],[w16,w4,w1,w0,w3,w10],[w4,w1,w0,w103,w13,w3,w2],[w4,w1,w0,w103,w3,w2,w10],[w4,w1,w0,w103,w3,w2],[w145,w4,w1,w0,w3,w2,w10],[w4,w1,w0,w13,w58,w2,w10],[w30,w4,w1,w0,w13,w2,w10],[w30,w4,w1,w0,w13,w2],[w4,w1,w0,w188,w13,w3,w2],[w4,w1,w0,w613,w13,w3,w2],[w4,w1,w0,w13,w3,w2,w10],[w11,w33,w4,w1,w0,w13,w3],[w11,w4,w1,w0,w13,w7,w2],[w11,w17,w4,w1,w0,w13,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_7 : LevelN true s14_T 6 s14_d_6_7 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 874 [16083820803605778911,15860355507973650161,15885167103166372891,1111182330295620319,16110142413559689916,1953249855641721106,17879038919751460182,15861144955635916661,12805946199050629610,3678610880703795889,1359853008176483661,12767129696360256458,3113074605117217563,13956885806483976883,13029672048701527261,14826724201897974433,1016648150258228029,1359890335479705082,2157707038879179197,16081578095182470182,14826751418456305761,14185705657305476605,13960527440863408573,12878485911539414237,13031813680108451216,1072383575057645777,16078054742403861088,5548592099674465810,12741440522540830122,14988089940562808226,191142258815557632,13482218980037025696,11957939777235365653,15860300698330550995,13029962190922820208,10818455076600950257,18311060873539230491,6228956671580771155,4674467256422675775,3711579565061774911,2512748230555017951,3788567622055597210,3312422931930235103,3311073104816952258,7225462930100585634,16144033254000531723,818516098007696817,3311926476785692848,13138787255654332593,15327268381412503764,3866141592540254896,3581304421488046266,6102179085217540627,13022820580364433235,1953457091120066996,5428901010867367409,8409547868812835013,1007246549197184843,1959940321808042776,11037026465789339211,16114302639834085163,13024166989815062912,18060755237710540276,17416744372760803888,17343837966092464173,5418103875455521325,5425557416981967583,3311046088469641127,3665683970541225027,5411658990383795104,6368984826314436083,3665792855164007135,7183152473799201209,17296931106974805490,17439295851410998061,6138418452011934509,3477587156712244531,9386310020921244207,9455342202370345883,16106899964272311607,12103654755208901698,2016952877680210797,3682567237387240159,3971611787693478367,8299557098126048765,16077370802378109407,301174376306178610,16106048696410915551,1980959485471381826,2886239200852848115,16113067985648910559,15507927625881022961,12911245522723783892,13267449168613290719,14136224458353008497,16442070711977984735,3312549545752407538,2968680721456319428,4818720433756455647,13766255811505696253,13689743354731698163,9322978504928611147,12917132195042888716,3820510381979479540,3836964590174557779,1990902416902763576,12635693892569526344,4433273901362674]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_8 : List (List Nat) := [[w11,w4,w1,w0,w13,w3,w6],[w11,w51,w4,w1,w0,w13,w3],[w11,w4,w1,w0,w3,w2,w34],[w11,w16,w4,w1,w0,w3,w2],[w4,w1,w0,w94,w13,w3,w2],[w4,w204,w1,w0,w13,w3,w2],[w4,w204,w1,w0,w3,w2],[w17,w33,w4,w1,w0,w13,w2],[w16,w33,w4,w1,w0,w13,w3],[w16,w33,w4,w1,w0,w3],[w4,w87,w1,w0,w13,w3,w2],[w84,w4,w1,w0,w13,w3,w2],[w89,w1,w0,w13,w7,w2],[w4,w87,w1,w0,w13,w7,w2],[w84,w4,w1,w0,w13,w7,w2],[w4,w1,w13,w7,w2,w6],[w16,w4,w1,w0,w7,w2],[w16,w17,w4,w1,w0,w2],[w54,w1,w0,w13,w3,w2,w6],[w4,w12,w1,w0,w13,w3,w2],[w26,w4,w1,w0,w13,w3,w2],[w16,w4,w1,w0,w3,w2,w6],[w16,w4,w1,w0,w3,w6],[w4,w1,w209,w0,w13,w3,w2],[w4,w218,w1,w0,w13,w3,w2],[w16,w51,w4,w1,w0,w3],[w4,w1,w372,w0,w13,w3,w2],[w4,w374,w1,w0,w13,w3,w2],[w4,w1,w0,w13,w289,w3,w2],[w614,w4,w1,w0,w13,w3,w2],[w16,w4,w1,w0,w3,w2],[w4,w37,w1,w0,w3,w2],[w4,w37,w0,w3,w2],[w213,w4,w0,w3,w2],[w4,w1,w187,w0,w13,w3,w2],[w4,w116,w1,w0,w13,w3,w2],[w16,w4,w1,w0,w13,w3,w48],[w16,w72,w4,w1,w0,w13,w3],[w142,w16,w4,w1,w0,w3,w2],[w16,w4,w1,w187,w0,w3,w2],[w176,w16,w4,w1,w0,w3,w2],[w16,w4,w116,w1,w0,w3,w2],[w4,w116,w1,w0,w3,w2],[w16,w4,w1,w0,w27,w3,w2],[w16,w4,w1,w0,w3,w48],[w16,w72,w4,w1,w0,w3],[w4,w136,w1,w0,w13,w3,w2],[w123,w4,w1,w0,w13,w3,w2],[w131,w4,w1,w0,w13,w3,w2],[w4,w1,w0,w615,w13,w3,w2],[w4,w1,w189,w0,w13,w3,w2],[w4,w312,w1,w0,w13,w3,w2],[w4,w1,w0,w119,w13,w3,w2],[w4,w1,w0,w292,w13,w3,w2],[w4,w1,w0,w292,w3,w2],[w4,w1,w0,w3,w2,w616],[w4,w244,w1,w0,w3,w2,w10],[w33,w4,w244,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w245,w10],[w11,w4,w1,w0,w3,w2,w245],[w4,w375,w1,w0,w3,w2],[w22,w1,w0,w3,w2,w5,w10],[w11,w22,w1,w0,w3,w2,w5],[w22,w25,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_8 : LevelN true s14_T 6 s14_d_6_8 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1000 [1873870040780380768,829147626286986171,1983733327278059954,13259210776053993951,357563736312345428,3390630318274071383,3797854239212270047,3707229483054752648,3310711150864102583,8382007187993714485,11686260571944317747,5971602633083146975,12912747137903489462,17358194932801795252,17633368686152597261,7646878249199682861,11858178123982459723,18383117857023353956,331366738963510448,16081028687885749067,812407473656690770,12755003160140837556,12817327441038073744,12685055773998183428,13055358828117095605,5971574094825663759,4921109660318311468,11578959451885177702,16776122472416864,626528436680519903,5405650180404019935,3119669633564406960,12734567889077218082,12467295070990911136,3314142309296365582,3313051594530684997,13411564748193222869,1006041540942961476,16076534414760402815,3952102545269947986,3312021907027832907,1336092975849717,9152724974555714271,55501099375078908,7256569153917609136,12682474217598758391,3488373122332778600,5405644122417498931,1359864221796458315,3761397851317548161,16083971710992441115,3682595635833307666,1969821627551169073,3687209131595668360,340636634315948909,17428717481195424542,2266077602290623283,12813221227571212728,18294467056657247729,2097354830334086941,15888151661027450651,1865526547853352269,9444856787779681795,13020811879373026123,9286219855981294404,5453090650032665397,7124560452949849816,16075127041386475953,16135585971283132770,18074272222356911426,18239000572390896173,3310629919758176991,244002581556679462,1960583361331440971,13110506062315999669,12877587600471974321,3688930965827852689,16869106808888866587,4562954578292965457,3147254364134831280,15524435325369398059,16090144632206790138,5428576929971483746,4975902241780326219,17632493364027534253,15052358589371610669,13462474107736497658,7593877846506126036,3508784297314038587,2512821655279973253,13138008722862109317,4351285611225866020,12922906367710940035,10643792854766654257,12508326712037486071,6103899279223124447,13266279914590303830,3141590238360917633,3833972581924025131,6945078895462521600,1989477367611626160,8196747156499344884,17739099001617091589,5802049216209306123,1970051410959644621,6917559126789652487,3310153789695693494,17924414829009837030,6005501824141887277,1152939099692422400,6153617361989468976,2064276184832]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_9 : List (List Nat) := [[w22,w9,w4,w1,w14,w3,w2],[w22,w4,w0,w14,w3,w2,w10],[w11,w22,w4,w0,w14,w3,w2],[w22,w4,w1,w14,w3,w2,w6],[w22,w4,w1,w0,w3,w2,w31],[w152,w22,w4,w1,w0,w3,w2],[w22,w4,w1,w0,w3,w2,w15],[w23,w22,w4,w1,w0,w3,w2],[w22,w9,w4,w0,w3,w2,w10],[w11,w22,w9,w4,w0,w3,w2],[w22,w9,w4,w1,w7,w2],[w22,w9,w51,w4,w1,w3,w2],[w22,w4,w1,w0,w35,w3,w2],[w22,w4,w1,w35,w3,w2],[w22,w4,w1,w0,w82,w2],[w22,w4,w38,w1,w0,w3,w10],[w22,w4,w38,w1,w0,w3,w6],[w4,w1,w0,w376,w3,w2,w10],[w22,w69,w1,w0,w3,w2,w10],[w11,w22,w4,w1,w0,w3,w10],[w22,w4,w1,w0,w7,w2,w10],[w22,w4,w1,w153,w3,w2,w10],[w22,w21,w4,w1,w0,w3,w2],[w22,w21,w4,w1,w3,w2,w10],[w22,w21,w4,w1,w3,w2],[w30,w22,w4,w1,w0,w2,w10],[w30,w22,w4,w1,w0,w2],[w22,w4,w1,w0,w188,w3,w2],[w11,w22,w33,w4,w1,w0,w3],[w11,w22,w4,w1,w0,w7,w2],[w11,w22,w4,w1,w0,w3,w6],[w11,w22,w51,w4,w1,w0,w3],[w22,w4,w1,w0,w94,w3,w2],[w22,w4,w87,w1,w0,w7,w2],[w22,w84,w4,w1,w0,w7,w2],[w22,w4,w1,w7,w2,w6],[w22,w4,w12,w1,w0,w3,w2],[w22,w26,w4,w1,w0,w3,w2],[w22,w4,w1,w209,w0,w3,w2],[w22,w4,w218,w1,w0,w3,w2],[w61,w4,w1,w0,w3,w617,w2],[w61,w4,w1,w0,w3,w2,w106],[w4,w1,w0,w3,w2,w106],[w146,w4,w1,w0,w3,w2],[w377,w61,w4,w1,w0,w3,w2],[w61,w1,w0,w3,w2,w5],[w8,w61,w1,w0,w3,w2],[w61,w4,w1,w0,w3,w88,w2],[w61,w4,w1,w0,w3,w2,w10],[w61,w4,w0,w3,w2,w10],[w11,w61,w4,w0,w3,w2],[w33,w61,w4,w1,w0,w3,w2],[w61,w4,w1,w0,w3,w2,w48],[w72,w61,w4,w1,w0,w3,w2],[w1,w0,w3,w2,w62,w5],[w1,w0,w3,w62,w5],[w8,w1,w0,w3,w2,w62],[w1,w0,w3,w2,w62,w34],[w4,w38,w1,w0,w3,w62],[w4,w1,w0,w3,w2,w62,w10],[w11,w4,w1,w0,w3,w2,w62],[w11,w4,w1,w0,w3,w62],[w4,w125,w1,w0,w3,w2,w62],[w4,w125,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_9 : LevelN true s14_T 6 s14_d_6_9 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 914 [459502436371923080,8277455596926510592,1095840588436549106,413226521610366792,6281945829461965829,3311611595690297359,17320851275808508007,6920625292966856493,13970232014985539590,11993894254447707747,16115900316490383840,17296200673019165554,13362988236917305472,3409778880027251540,10109234377953880651,12073179129611270003,12272862940487103402,10643328696842914587,17514405112461423545,10120397272310663728,508470113652832795,17318750090584414166,9430345767266813997,17759714165576974402,16107320830528010285,9430263901314810496,17849941459805098837,16105143333704120365,2895241177423081602,17739107769068520323,7131466723675207695,1670268798818091743,883412375085905935,16075649382194798472,16072098821192938882,7124562729447389570,2157437580405420237,3833984391958105303,4612996755861926746,16106893145810007556,9430299223091317378,6292471454280056842,3311388191503857619,4902461781223092135,12725878109002054838,2452684986665548553,2164455276265713666,18051235984922226843,7225981443189487661,12896279862254260310,17892901937191792116,12920924432341743618,12920915664225730807,2001900573701122961,13581585269679965819,10583450525725786847,16696927812790211408,12867592384589359201,10583338973335727602,1520839343354878868,16116829573124533073,7475328300233520530,5766071091007975863,8472080037333910052,4148623987035865571,12914796368722337283,16418869762435429693,18195351134414377297,10583415077600229421,10072632600114954359,3311203137615375243,13732283802034800857,12915077845191882679,12727981758213416887,8870796262252114353,10583365054633550360,8924788323852561913,13372233037366081819,3314001831803412371,18426241677840292650,6498130988657228333,3707998777380515313,5744833604041760560,386097784725320258,17844070534635821854,16404975142853118509,13815271121354186241,4303388675494789049,17422788667228814126,4775881931121799639,3314265458113114930,3311075926656344058,11768956457875268458,12009688270829691811,16102526495333459562,7708926168528810914,16089723153781496680,7397781970269928354,11736356637150439558,12261944955948219051,18420531141749224311,18052302797235014189,12921307934362385197,14568570449499407089,12877510384335330075,13436039973410937233,47880549589701041]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_10 : List (List Nat) := [[w4,w1,w0,w3,w2,w62,w230],[w146,w4,w1,w0,w3,w2,w62],[w246,w4,w1,w0,w3,w2,w62],[w56,w1,w0,w3,w2,w5,w10],[w11,w56,w1,w0,w3,w2,w5],[w20,w56,w1,w3,w2],[w8,w56,w1,w0,w3,w2,w10],[w8,w11,w56,w1,w0,w3,w2],[w4,w618,w1,w0,w3,w2],[w4,w1,w619,w0,w3,w2],[w56,w4,w1,w35,w3,w2],[w56,w4,w1,w0,w82,w2],[w4,w127,w1,w0,w3,w2,w10],[w4,w127,w1,w0,w3,w2],[w56,w4,w1,w0,w58,w2,w10],[w30,w56,w4,w1,w0,w2,w10],[w30,w56,w4,w1,w0,w2],[w378,w4,w1,w0,w3,w2],[w123,w56,w4,w1,w0,w3,w2],[w379,w4,w1,w0,w3,w2],[w56,w4,w1,w189,w0,w3,w2],[w9,w4,w412,w0,w3,w2],[w620,w4,w1,w0,w3,w2],[w4,w1,w0,w621,w3,w2],[w298,w4,w1,w0,w3,w2],[w4,w313,w0,w14,w3,w2],[w9,w4,w313,w0,w3,w2],[w4,w1,w0,w121,w14,w3,w2],[w9,w4,w1,w0,w121,w3,w2],[w4,w297,w1,w0,w121,w3,w2],[w4,w297,w1,w0,w3,w2],[w4,w1,w0,w121,w381,w3,w2],[w298,w4,w1,w0,w121,w3,w2],[w382,w4,w1,w0,w121,w3,w2],[w4,w622,w1,w0,w3,w2],[w4,w1,w0,w623,w3,w2],[w9,w413,w4,w1,w0,w3,w2],[w413,w4,w1,w0,w3,w2],[w109,w9,w47,w1,w0,w3,w2],[w109,w47,w1,w0,w3,w2],[w624,w4,w1,w0,w3,w2],[w109,w120,w1,w0,w3,w2],[w109,w4,w1,w0,w3,w108],[w8,w9,w1,w0,w3,w2],[w9,w4,w414,w0,w3,w2],[w625,w4,w1,w0,w3,w2],[w415,w4,w1,w0,w3,w2],[w9,w416,w4,w0,w3,w2],[w9,w4,w1,w0,w210,w3,w2],[w4,w417,w1,w0,w210,w3,w2],[w4,w417,w1,w0,w3,w2],[w415,w4,w1,w0,w210,w3,w2],[w4,w1,w626,w0,w3,w2],[w9,w4,w418,w1,w0,w3,w2],[w4,w418,w1,w0,w3,w2],[w9,w219,w4,w1,w0,w3,w15],[w219,w4,w1,w0,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_10 : LevelN true s14_T 6 s14_d_6_10 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1156 [18130229529180414687,805574386299417018,13433027449037372799,3312445002258984433,4192274776283017547,12889297027589149559,3310486106018151238,12889151819039879833,4220681190465613879,7057456395886714718,16099011828072445471,17374713575660189618,3548787795955675489,17383189860516934367,6897186060866079021,13131646652076061523,12189884354609373874,18428653430873223865,11770819760789077232,13122189415457378810,12220977964928968111,1275849835746372395,4268183341523182001,2207027401070194615,11113663538592947019,1128849877006269081,7064872084061485987,12921771447113331423,3311749773920368567,13525118202235287179,8890872697049813682,18416027600267421211,17992689239913650989,733515276883847981,845845064069384381,13640204785327775673,18157142335129051016,16095794406628249794,8599210507489198002,13098094334102311605,16097489939091664831,3311565848664506562,10744330987004179228,7353863188845898585,13382938534263922475,3039358672369811967,17681044971436504710,6994233336470715437,9679754245174641030,14447854443287909048,1994052526435647670,5524257698560173339,14385842100071146170,3110609873942553082,3106245219049934363,8582483528887218615,9830298787939867499,5479650094073269333,11065549120224670138,7285446861724000779,2430141815371556181,12805452395093340290,2447889757324293809,10744327915897468293,13097276173227688372,12804528439861879025,12876276845048649057,984614980464356466,1955115053655915023,7795155466611345675,10499309567340310962,13391386282233179636,6132544795721818800,3110590482437461531,14988219317855896263,7326314474463011056,3101750569904835429,17345513665168382362,6220986982071698721,13216775671932695944,3521622363941031350,12624434296870777796,1008717473843953087,194834419226262595,13138519124100560486,13230904396234135810,12682330820805860864,6919230556432546256,3112879158634672435,1083960182741934835,27028244361052350,13771445473399025137,15805893821577867275,8368322602650508725,536240354414478047,14712685319093817361,12792018515212249224,10572347826580443318,5816038833372885689,13198811543188387123,7301859614356082961,1252149206565654869,14042031795283759494,1950413232606288765,6147801735221306668,8264863676874042209,14042084730605737830,1157432072125619069,13371950721415517461,1392551823181047410,8266799899389351265,16100679914578056977,17373694253700594370,3741415903929162797,461650029329]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_11 : List (List Nat) := [[w24,w1,w0,w3,w2,w5],[w1,w0,w27,w3,w2,w5],[w8,w9,w1,w0,w3,w2,w5],[w8,w1,w0,w3,w5,w10],[w8,w11,w1,w0,w3,w5],[w8,w25,w1,w0,w3,w2,w5],[w8,w25,w1,w0,w3,w2],[w8,w1,w0,w3,w5,w6],[w8,w20,w1,w0,w3,w2],[w1,w0,w27,w3,w5],[w8,w1,w0,w14,w3,w5],[w8,w9,w1,w0,w3,w5],[w8,w25,w1,w0,w3,w5],[w8,w90,w1,w0,w3,w5],[w8,w1,w0,w7,w5],[w8,w63,w1,w0,w5],[w4,w1,w14,w3,w5,w6],[w4,w1,w0,w233,w3,w2],[w63,w4,w1,w0,w14,w2],[w134,w9,w1,w0,w3,w2,w5],[w9,w64,w1,w0,w3,w2,w5],[w4,w1,w0,w3,w2,w15,w5],[w23,w4,w1,w0,w3,w2,w5],[w133,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w78,w3,w2],[w4,w1,w0,w78,w3,w2],[w9,w4,w0,w3,w2,w5,w10],[w11,w9,w4,w0,w3,w2,w5],[w9,w20,w4,w1,w3,w2],[w63,w9,w4,w1,w0,w2],[w4,w25,w0,w3,w2,w5,w10],[w4,w25,w0,w3,w2,w10],[w17,w4,w1,w0,w2,w5,w10],[w4,w1,w0,w3,w5,w10,w6],[w20,w4,w1,w0,w3,w2,w10],[w21,w4,w1,w0,w3,w2,w5],[w4,w1,w0,w43,w2,w5,w10],[w11,w4,w25,w0,w3,w2,w5],[w11,w4,w25,w0,w3,w2],[w11,w17,w4,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_11 : LevelN true s14_T 6 s14_d_6_11 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1062 [12970598786277437525,1383596973791003210,4908129684011823479,1242199585650302737,3313874259484297905,17396611467414094941,15195001304103587117,12683268294374716600,3490322992388189684,16461504874945119024,949685289313719554,15195089265074449905,16140107162320035709,16347938005000777954,17497292769634726850,1392480311205199149,1432952900411383571,3310164409175517041,5859783733120470094,14776612834120110931,16073380545812812511,1536065114307038674,2441336024440365791,16325820103492237583,1681377385415923537,12902587937030660831,16073612127303571294,17862084271302310354,6147711957802741037,16347839042842329201,12703860637457050392,6301065843477503755,10245108691788386352,2171259684766232048,3871778749184176864,3313540401008693301,17090583548437524573,5797296013459009552,16347939302345306197,16117870646168125446,2183650845209263074,4890984238139396576,774903791039311902,89510142133686608,13104155502550721088,297870962824577261,1144722510334341936,4768648324808193,3459631076117328689,17500775616313557299,16155310166996637520,531132887343681,16293463174420513587,4747359285145771521,4918531147411898494,2175289407787971040,796856762874527745,3399637310439948364,1306394833478225920,5764625142601183232,6945396150122927879,3098496199018223107,3977966318463897,13849751929245737465,1082206139403268100,513132338998281422,6858403752386556639,8878061395786527455,3872087706318664415,12525319062140695891,13220041188640879327,6157187680239812689,11470087772440559623,16068896268270632987,527731397560274658,17293985230066212695,433295610504805677,9693645452166225718,16102432943914529248,12682386001019927026,9225351617544400375,16114410392321388976,590878010879376882,17866587864422019891,17356591525416439597,16127159311848648206,4059426078891506,1080939154871890692,1082746275125178894,9742198786066133006,9015627094024975071,18387620108786758367,12754262277694812895,4463262810650983934,17439068107480888352,13839767280831631421,3005312583256497937,2357809424694886587,17564309794851228687,6327873449648770861,10884623313707091251,17645911580639936991,14317143343161364541,17591270094844150592,3311048645082902589,3968570584182159454,1990901792841429803,4899988595782301474,840219917670200320]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_12 : List (List Nat) := [[w11,w4,w1,w0,w3,w5,w6],[w11,w20,w4,w1,w0,w3,w2],[w11,w4,w1,w0,w43,w2,w5],[w4,w25,w1,w0,w43,w2],[w63,w4,w25,w1,w0,w2],[w25,w1,w168,w0,w3,w2],[w25,w1,w0,w3,w2,w5],[w4,w1,w0,w71,w3,w2],[w4,w25,w1,w0,w7,w2],[w17,w4,w25,w1,w0,w2],[w4,w25,w1,w0,w3,w2,w6],[w4,w25,w1,w0,w3,w6],[w51,w4,w25,w1,w0,w3],[w63,w90,w4,w1,w0,w2],[w4,w1,w0,w419,w3,w2],[w90,w4,w1,w0,w7,w2],[w4,w1,w7,w5,w6],[w4,w1,w0,w46,w2],[w4,w1,w0,w76,w2],[w54,w1,w0,w3,w2,w5,w6],[w36,w1,w0,w3,w2,w5,w6],[w4,w12,w1,w0,w3,w2,w5],[w20,w4,w1,w3,w2,w6],[w54,w1,w0,w3,w5,w6],[w36,w1,w0,w3,w5,w6],[w4,w12,w1,w0,w3,w5,w6],[w4,w1,w0,w3,w5,w6,w31],[w23,w4,w1,w0,w3,w5,w6],[w26,w4,w1,w0,w3,w5,w6],[w4,w1,w0,w97,w2],[w9,w1,w0,w3,w2,w5],[w1,w0,w3,w2,w5,w70],[w1,w0,w3,w5,w70],[w1,w0,w14,w7,w2,w5],[w17,w1,w0,w14,w2,w5],[w1,w0,w14,w3,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_12 : LevelN true s14_T 6 s14_d_6_12 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 981 [2423443478681813179,1154507099392836575,829145631991806991,17500827820693315442,1099780197258903037,1099496518274006521,1098512185447887651,2612698159580578611,4467274920810974976,16999761800267423872,16209355425586553856,229950624533524531,3675196690486542878,3968079955630350385,3683382851728834867,1153791585325040096,16154749426835993393,121605860924543825,1948650361562817283,865780747435113936,4756442959294732587,17340548425057959978,4912505366341791805,18352426913675059202,1126659734523400253,720622403373296547,163297269544849182,10245109091333586416,12807031639907438835,1659328733730856027,11961807166951657479,17311267420863506016,4472092025658670768,16169662093957623920,2540031177934541969,17457115302412029730,6985089684401677280,9800117920629032463,3098626181234569320,4661825966754442137,2612874592009586176,795836343164985355,17294023711106576475,21848647663724,15005413545644987359,4463933504710636000,434282912927702849,16126015918533641728,12682667389058151955,16430335277066792962,2162541476452688898,18019992348942406623,10393729613485027645,512922039335059515,5427050022993580912,17533446081152318768,1946724499259985949,4465901445348039779,2450522246801199057,2163626864067108870,16108302966040948876,12684655393591130627,2466573402312143131,11168961358039399227,13498696472496968671,13462067477707218705,212477323729154595,1314470703118812127,4465794235348689887,6463962064510836753,18414950255020737979,7681769255420769309,2395339011744068319,4773235134731271674,13236813023734338527,2584990327240702731,17325553375609175538,1379191196519191101,3017513254340461535,17808322964592123966,2997460189036118589,3490596759028170846,4529850752700419,8103911357331545616,321212015362753,1883594457849279797,2584814552017142060,2584852910927765532,360376123894133453,252564478122782,2165989388000215131,12961401189882274319,2162363615025089544,13892479018390782156,16154355521997192703,1239579848576207025,12749707191830446096,16146006857964598239,128968880497]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_13 : List (List Nat) := [[w1,w14,w3,w5,w6],[w1,w0,w233,w3,w2,w5],[w1,w0,w14,w43,w2,w5],[w63,w1,w0,w14,w2,w5],[w9,w1,w0,w3,w2,w15,w5],[w1,w0,w3,w2,w15,w5],[w23,w9,w1,w0,w3,w2,w5],[w23,w1,w0,w3,w2,w5],[w133,w9,w1,w0,w3,w2,w5],[w133,w1,w0,w3,w2,w5],[w9,w1,w0,w78,w3,w2,w5],[w1,w0,w78,w3,w2,w5],[w9,w0,w3,w2,w5,w10],[w11,w9,w0,w3,w2,w5],[w9,w25,w1,w0,w3,w2,w5],[w9,w1,w0,w7,w2,w5],[w9,w17,w1,w0,w2,w5],[w9,w1,w0,w3,w2,w5,w6],[w9,w1,w0,w3,w5,w6],[w9,w51,w1,w0,w3,w5],[w9,w1,w57,w3,w2,w5],[w9,w20,w1,w3,w2,w5],[w9,w1,w0,w43,w2,w5],[w63,w9,w1,w0,w2,w5],[w1,w0,w3,w108,w5],[w1,w0,w3,w2,w420],[w1,w388,w0,w3,w2],[w91,w1,w3,w5,w6],[w25,w0,w3,w2,w5,w10],[w17,w1,w0,w2,w5,w10],[w1,w0,w3,w5,w10,w6],[w1,w57,w0,w3,w2,w5,w10],[w1,w0,w3,w2,w5,w10,w34],[w111,w1,w0,w3,w2,w5,w10],[w20,w1,w0,w3,w2,w5,w10],[w21,w1,w0,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_13 : LevelN true s14_T 6 s14_d_6_13 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 948 [3692372328591527936,1154104437671797729,374889145154213649,12751039711942669504,829989665890124,3530823276139905793,2602522255499059248,14699750283273393986,918735053875101696,4466056802977701836,12248878721649606739,343611316633613058,1013028461662587936,17636343462184635392,229724008482890557,11762830013533065292,135578777210994433,2032213817805944583,7774125539477886743,16079735517439319873,15194891378348175427,1458593791093779964,4463704806157180689,5878110057404633396,2662827906536707379,16098985773731429873,4463135206619395907,11834879318383591556,41726429053067840,16095315603924205040,17378838199181250258,67041614540821565,377738610741469232,2616031744968709087,4539638611505928002,3310424099898253065,17808426959494058494,12769180485043598397,6043572674926820854,9601095422495243766,504421910863483243,8223871991305799431,6043764995372233695,16076254039599085232,15365708747036818259,16082357774539682155,1032413966189396307,2789612873773745584,7710164652365558496,2596522963947615920,4466220488888942658,16171269568124027460,672126257893215425,8237016914389404478,16115354965498622231,2466582881844793667,2162017151365537851,4464949690159358943,1154911010232131829,72357889623335856,15221586362621354000,6043549293996229599,3688457680658447862,3676700774663843841,6043634991170338291,16086310672413310455,16428638038227157730,3675628055260552996,6043799906072710144,2322738886047251960,1080871263568048747,4463967731396817422,7710409884079878372,13692597967326011499,16164791382293114887,4170401656078206225,1159078981487681822,4463487265646764126,2449959297305665590,7196470962529230880,12750781389803101716,17682221882094063517,1686103243461145661,16106629281445461489,51296591388023139,3310446905434960363,4261033322858352958,12987048394420515762,2617681879561534659,16078638496603098146,873825729538699107,1536817162243558594,1674760130281070370,18402797822862848991,4463085941545711421,2842861493727129943,9151604917061361426,4463351244311761350,8538608490599669639,16069815299540382992,16090233289504062067,5442052531536394851,15122866751103955515,3311186719854891829,8349669208790078266,1964660144405483005,6043554783432569403,4464320535303420103,17860010446413492439,4969508819399279588,1190040018333345458,7718626069442716407,7439367516489544671,17396252239029591825,85959230826557]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_14 : List (List Nat) := [[w1,w0,w43,w2,w5,w10],[w11,w25,w0,w3,w2,w5],[w11,w17,w1,w0,w2,w5],[w11,w1,w0,w3,w5,w6],[w11,w1,w57,w0,w3,w2,w5],[w11,w1,w0,w3,w2,w5,w34],[w111,w11,w1,w0,w3,w2,w5],[w11,w20,w1,w0,w3,w2,w5],[w11,w1,w0,w43,w2,w5],[w25,w1,w0,w71,w3,w2,w5],[w1,w0,w71,w3,w2,w5],[w133,w25,w1,w0,w3,w2,w5],[w25,w1,w0,w3,w2,w28,w5],[w299,w25,w1,w0,w3,w2,w5],[w25,w1,w0,w7,w2,w5],[w17,w25,w1,w0,w2,w5],[w25,w1,w0,w3,w2,w5,w6],[w25,w1,w0,w3,w5,w6],[w51,w25,w1,w0,w3,w5],[w25,w1,w0,w3,w2,w34],[w20,w25,w1,w0,w3,w2],[w25,w1,w0,w43,w2,w5],[w63,w25,w1,w0,w2,w5],[w1,w627,w3,w2,w5],[w406,w1,w3,w2,w5],[w1,w0,w419,w3,w2,w5],[w90,w1,w0,w7,w2,w5],[w17,w90,w1,w0,w2,w5],[w90,w1,w0,w3,w5,w6],[w90,w1,w0,w43,w2,w5],[w63,w90,w1,w0,w2,w5],[w1,w0,w7,w5,w6],[w1,w7,w5,w6],[w1,w0,w46,w2,w5],[w1,w0,w76,w2,w5],[w17,w1,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_14 : LevelN true s14_T 6 s14_d_6_14 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 946 [14709358587744083916,12935427895295622642,2899738494101831155,14716430648730591803,8305566534112412639,9502334840234603347,8171849655513267701,17404228893251988241,9502572237889181757,2610745580336389819,18801667153591298,9502378863936910260,4463679394916728780,8615652364459703416,842703095230042384,16073646142162800656,9502340693438372435,9502551499337765150,2459409459505085951,16068854594177652607,12877266821608052035,8499343596644169715,4256908661336437043,10583231778042910194,17627897336591277845,1109079509510215997,16126671438886461244,4463229819533786195,4466056812082421593,4842544720649076852,3225205411317414559,4281021067423137266,652778007699755999,17839847752933326320,4463068577529825597,17682221753888157828,18289298672678099005,10655438919052601661,8309073105232600588,16068852141443253040,16075406499452485971,17803028307251500675,1798659579657517,16941990478432670687,16933540862295730978,4467202403857334302,14120126184699453657,3591297686366990,918734840419345375,9437024273907781406,1050428724872869819,2275408013000532959,1096875956842131947,906313177965199361,17412005780724529950,17383332722547604347,10655493648543595069,16081792443122400781,4273354204010085891,14423398868400930,4463070985565484847,3665951069969833894,1152939097796501299,10655238752624837424,4463068059624472585,2959746625564901,16155256675894338527,4539695229454000705,3726796845865747452,2535794780904754371,3692582321865892367,16933602833677885920,17576145273052410859,11386194276122627885,16419564679684035043,1505079762644852241,16145707042758066435,3676926811260051473,12853539580277690368,136715539245806149,2163878325674970910,27286497468891227,2612718940658273472,3399668855344201932,1158465383984877071,72058734953568207,11808263332344094464,2468500580927090183,11461322403095921700,17506442768484089034,17295528328050118435,1091103602732381024,2179196178813354046,17455371614455541760,16077289789949558256,4466906586987494307,423903386677674730,16069082330532283422,4463265005281605539,6783463234691391259,16081792504244253663,4465235327719437747,4463632536165278347,16081798888159306299,4466361228700023219,4307761202091473867,16149910465093169888,4268038224248632249,17743604256407175170,4466671102871831519,153685483852057668,263170]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_15 : List (List Nat) := [[w17,w1,w0,w5,w6],[w17,w51,w1,w0,w5],[w12,w1,w0,w3,w2,w5,w6],[w12,w1,w0,w3,w2,w5],[w23,w1,w0,w3,w2,w5,w6],[w1,w57,w3,w2,w5,w6],[w20,w1,w3,w2,w5,w6],[w1,w0,w43,w2,w5,w6],[w1,w0,w3,w2,w29,w5,w6],[w12,w1,w0,w3,w5,w6],[w1,w0,w3,w5,w6,w31],[w23,w1,w0,w3,w5,w6],[w26,w1,w0,w3,w5,w6],[w1,w57,w3,w5,w6],[w20,w1,w3,w5,w6],[w1,w0,w43,w5,w6],[w63,w1,w0,w5,w6],[w1,w0,w3,w29,w5,w6],[w135,w1,w0,w3,w2,w5],[w1,w0,w3,w5,w6],[w1,w300,w0,w3,w5],[w51,w1,w0,w43,w5],[w0,w389,w3,w2,w5],[w81,w1,w0,w3,w2,w5],[w81,w0,w3,w2,w5],[w37,w1,w0,w3,w2,w5],[w37,w0,w3,w2,w5],[w213,w0,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_15 : LevelN true s14_T 6 s14_d_6_15 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 856 [4468101421815373627,16141813590580476706,882142250055450100,4612814264426677215,16302470046687108640,8072485867771404803,4463604058442424081,8606661686770871348,8377473619980370945,17527622107453400031,1237382980822973501,3179422448221634033,6646733934828565471,1353265576332936159,4890658729459573471,8349651719181921043,4464689972128529907,33495552295575636,626016629869694896,8080022884833755904,16108345845631877127,46126213747307635,9042537988994024415,3714411893684437132,10655366351319375664,14732468436928290593,2459002782560940976,4878561833083085312,8137139435218272827,14114087927428989919,6605574841050362,13674018231499874107,17023026056365314547,4463968688847843601,4463300189687247110,4463581660878987066,17495257356072902445,4412963258389822013,15267023782428333023,11330485826405350902,4463581660718310367,12961162684101943597,4466114939437577408,17758783038883303869,1419976170830548285,4467240835685099807,16073996886017826578,12836298050787736259,4463596156985805747,7771592216100671916,16419856226687497183,4464443677837508082,16419981571016351582,536332980518534648,11402534813892325921,16073651376556270559,1487277612842553699,16113292593573650206,18222653829663019699,18320079113866567229,14141853928496541,15200738487280328449,4412949155328949982,928831337869792223,16163205709597516288,1069310104632770035,517353343691915614,17572902248982116096,17641689485377003272,16203456627035061565,566032844399263219,1464408795247583,4463595252157587259,16419928794557833053,2873524427341889550,18174874478394174,17294352554679132676,15267041374678049597,2467427117225098749,11808164667355045378,4465833460748246801,18361192439632617453,16077296431897004861,15276249184457198579,1613343810645326,509315923445809175,420018005278771,1496284821190737921,2316951710295265871,16077555858946412638,5312969602768883,5621304287551423749,2178385438975910402,16075282291619933152,135422474402529779,17816842864458465614,3315547010985093405,1174871328833930463,16180634382350147469,4590278547958794425,5617119993430822395,4590286018797669712,2602521141697186011,136083665219090242,8092393300415536926,16419061279860449244,2162641643912764929,15893288798928766175,136195063531832543,5637878727070442398,1361034943265042911,13878249996040672]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_16 : List (List Nat) := [[w179,w1,w0,w3,w2,w5],[w111,w20,w1,w3,w2],[w1,w0,w41,w2,w5],[w1,w0,w97,w2,w5],[w9,w4,w117,w0,w3,w2],[w148,w4,w1,w0,w3,w2],[w4,w1,w117,w0,w7,w2],[w4,w1,w0,w53,w3,w2],[w65,w4,w1,w0,w3,w2],[w4,w24,w1,w0,w118,w2],[w4,w24,w0,w14,w3,w2],[w9,w4,w24,w0,w3,w2],[w4,w24,w0,w3,w2,w10],[w11,w4,w24,w0,w3,w2],[w4,w24,w1,w0,w7,w2],[w4,w24,w1,w0,w3,w2,w6],[w4,w1,w0,w27,w14,w3,w2],[w9,w4,w1,w0,w27,w3,w2],[w4,w107,w1,w0,w27,w3,w2],[w4,w107,w1,w0,w3,w2],[w4,w1,w0,w27,w211,w3,w2],[w65,w4,w1,w0,w27,w3,w2],[w159,w4,w1,w0,w27,w3,w2],[w4,w1,w0,w27,w3,w2,w10],[w11,w4,w1,w0,w27,w3,w2],[w4,w1,w0,w27,w7,w2],[w4,w1,w0,w27,w3,w2,w6],[w4,w1,w27,w3,w2,w6],[w52,w4,w1,w27,w3,w2],[w4,w301,w1,w0,w3,w2],[w8,w1,w80,w0,w3,w2],[w8,w4,w1,w0,w3,w2,w70],[w4,w1,w0,w212,w3,w2],[w8,w258,w1,w0,w3,w2],[w8,w4,w1,w0,w14,w7,w2],[w9,w60,w4,w1,w0,w3,w2],[w60,w4,w1,w0,w3,w2],[w8,w9,w47,w1,w0,w3,w2],[w8,w47,w1,w0,w3,w2],[w8,w79,w9,w1,w0,w3,w2],[w8,w9,w4,w1,w0,w3,w15],[w8,w4,w1,w0,w3,w2,w15],[w8,w4,w1,w0,w3,w15],[w23,w8,w4,w1,w0,w3,w2],[w8,w9,w4,w1,w0,w67,w3],[w8,w9,w4,w0,w3,w2,w10],[w8,w11,w9,w4,w0,w3,w2],[w8,w9,w4,w1,w0,w7,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_16 : LevelN true s14_T 6 s14_d_6_16 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1097 [18339466322490023987,18191128511479503149,5616836673010878781,5616801288173597632,5619894656670491584,7061086623231254480,208888900871877599,16136483158064578032,17560120845371568148,4908364726580230205,16199234527617286148,266861226759156663,5858604635799027714,2888178938783601887,2585103707718934558,10470294433227268126,9683047098627672200,7302115333121330672,1263382871575964552,13929053908826527880,810156125953526539,809980864119456829,1503932944149593355,9211281986899451,16083820651769746498,5617772494065422274,13466130099664435921,13073957600254073250,1957835354292728625,12912694736039557529,2013476260399996785,13016601059594552490,12838430624152503370,9989470731844067770,11648104213247600657,13047284438127456266,17416617223125356977,12790699791094841933,1953275473909754369,4475998701332050358,1519139335049387036,13988932445450081503,1878223908796217104,5842594870274958559,12258257508131744599,1276518852790958609,5351581360115002023,13445948203105273003,13455253891175304700,15273064093597779114,3466372288828493301,9944037083606786396,1983079289302820063,396791826214964725,5887934105359933229,6204582793552197206,11969303328960621413,17316809904540552475,5772448716596166189,14856809698258368684,16088179159941308187,8236512926667704356,3454628116809199095,8156048634719273898,8729347491428356831,4629810798737507332,837874057652159488,6919265814353064420,432516310736800699,17631746177101444691,11695273992213212461,3311836951713106705,361695372230678261,491013009310314719,7306295819515270864,7040623409578771152,2163473170111313493,6004093483783887643,543588937243119616,6530522183215953152,11894399575616984339,3146214738730066357,1527565283553916715,1676520083776800083,812409685461893235,18094357410152612,9358313016491236176,6153389495421328817,13201021074108942422,12956216082791079421,5619406978934451709,16091609630968700882,1962918526705336100,6004946693936381979,1391035262244635907,16275830636699123827,16073968153434762491,18140514809304445748,2159225071567106637,3819701131488124897,1315987126922113333,16073995720671871409,5616887821080708388,16121769690771735379,14395394176698796769,8308564877257269051,10614412334211587857,3310622623501996853,16069773594465278941,17309618091878380596,16347908932211032653,17798350784549559808,1504102092442443309,181074120396752554,247984]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_17 : List (List Nat) := [[w314,w4,w1,w0,w3,w2],[w8,w120,w1,w0,w3,w2],[w8,w4,w1,w0,w3,w108],[w8,w69,w1,w0,w3,w2],[w8,w52,w4,w1,w0,w3,w10],[w8,w21,w4,w1,w0,w3,w2],[w8,w11,w4,w1,w0,w3,w6],[w8,w1,w0,w3,w2,w6,w34],[w8,w68,w1,w0,w3,w2,w6],[w8,w68,w1,w0,w3,w2],[w8,w4,w12,w1,w0,w3,w2],[w8,w183,w1,w0,w3,w2],[w8,w4,w135,w1,w0,w3,w2],[w8,w9,w117,w0,w3,w2],[w8,w148,w1,w0,w3,w2],[w8,w1,w117,w0,w7,w2],[w24,w1,w0,w27,w3,w2],[w8,w302,w24,w1,w0,w3,w2],[w8,w24,w1,w0,w53,w3,w2],[w8,w1,w0,w53,w3,w2],[w8,w65,w24,w1,w0,w3,w2],[w8,w65,w1,w0,w3,w2],[w8,w161,w24,w1,w0,w3,w2],[w8,w24,w1,w0,w118,w2],[w8,w24,w1,w0,w3,w2,w42],[w166,w8,w24,w1,w0,w3,w2],[w8,w50,w24,w1,w0,w3,w2],[w8,w24,w0,w14,w3,w2],[w8,w9,w24,w1,w0,w3,w2],[w8,w9,w24,w0,w3,w2],[w8,w24,w0,w3,w2,w10],[w8,w11,w24,w0,w3,w2],[w8,w24,w1,w0,w7,w2],[w8,w24,w1,w0,w3,w2,w6],[w8,w52,w24,w1,w0,w3,w2],[w8,w1,w0,w27,w14,w3,w2],[w8,w9,w1,w0,w27,w3,w2],[w8,w107,w1,w0,w27,w3,w2],[w8,w107,w1,w0,w3,w2],[w8,w1,w0,w27,w211,w3,w2],[w8,w65,w1,w0,w27,w3,w2],[w8,w159,w1,w0,w27,w3,w2],[w8,w1,w0,w27,w3,w2,w10],[w8,w11,w1,w0,w27,w3,w2],[w8,w1,w0,w27,w7,w2],[w8,w1,w0,w27,w3,w2,w6],[w8,w1,w27,w3,w2,w6],[w8,w52,w1,w27,w3,w2],[w8,w1,w0,w27,w3,w2,w34],[w8,w16,w1,w0,w27,w3,w2],[w8,w214,w1,w0,w3,w2],[w8,w1,w215,w0,w3,w2,w10],[w8,w11,w1,w215,w0,w3,w2],[w8,w1,w215,w3,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_17 : LevelN true s14_T 6 s14_d_6_17 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1137 [6221869469768484177,1612344768192916325,4681654508642320,27452688196427792,1392510285745746102,8292027912803276037,15039208424544932320,72451425415772633,221524176560439086,240789967000318254,11741412350975157251,5954688834372173066,3855353625524011088,16347926975282422867,12188112374164835828,3809816586892173056,5617548951919807259,3675002990495805602,4766030468964283155,1971790345583016885,11398031501797052699,3809820325814129703,7869268648254714174,5886516283672842245,15788975274416145235,1463094014260825585,4962702906859212273,1219825815250490307,4921861831230817617,4347185241584505088,6576452909012501727,15223538223499003316,4962785763118133731,14998062235335806453,8380618730496672803,4962712463142831327,16120057755869503305,4962760993016978500,16086951187163926014,16111624639591870804,312119786299306836,16091770821673309407,12426924441685849172,1561812607656547551,16110869002869255189,6115806165341395540,18072194198161718716,2334236038704129357,7268651631963843618,5616312326566915329,15797578893518757733,7268542814780482783,8524738690953376470,3888969189125505570,11983506284258210911,16091709765981005023,2118063236729980996,16137521598993681904,5617200462878953316,5617489428121076884,2613466906268852085,4716639932229266347,9664145526520605364,1518686002410998449,17381941464273719543,13669920562789435213,1228686691932261053,2233814832771679007,16077199873727061786,1607205711335048564,16075164421162119445,13107714705772296788,12813550025199448349,16106928303772816733,5619213464008259956,16073176506285551815,4384058456596005236,15194883191858323217,13431105958515396946,11273764270238343722,8421483315513576113,16073651725287047503,16075411227557027652,7268745262147062644,1401991095057001147,1923327646847970167,12988474643237782964,12737954346509993034,5618998669335472826,8421545820491002408,1535158727798287037,10080549059157086943,16083022541252228018,13507666444432642948,5210087685484812282,17630282258057207280,16667243260298720589,5616103419366470059,5619847014113997176,9574474348957660568,14145226238415729850,7371825812684333791,16099574755540095701,16101532227456579172,9574503609073532129,997633069936595163,2055013337895699679,12451940569425370075,7371817264185558193,3313880626871895263,17405015415319113182,17689345481481648205,8184412328204277277,5426502282232330879,1756277608393531141,17551899164043768083,4629775460029384597,9574524750352352331,13020439080524969405,13044882696189386312,13210055482619311288,16090160302524812795,5409185226632682194,8472642508468491487,17784803270440998261,10058523654542599501,8224894072441125646,5618434069402974384,13002749807839993705,10031087432506343428,5899956902151544245,3312561213378020625,8760873293689577464,13311396811962707975,1141446084634022344,1427072977368047409,17560374670366150015,39331563753159213,13660789839142565125,1066244187379933736,0]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_18 : List (List Nat) := [[w8,w301,w1,w0,w3,w2],[w8,w1,w0,w3,w2,w70],[w8,w1,w0,w212,w3,w2],[w8,w1,w0,w14,w7,w2],[w8,w17,w1,w0,w14,w2],[w8,w9,w60,w1,w0,w3,w2],[w8,w60,w1,w0,w3,w2],[w8,w65,w9,w1,w0,w3,w2],[w8,w9,w1,w0,w3,w2,w15],[w8,w9,w1,w0,w3,w15],[w8,w1,w0,w3,w2,w15],[w8,w1,w0,w3,w15],[w23,w8,w9,w1,w0,w3,w2],[w23,w8,w1,w0,w3,w2],[w8,w9,w1,w0,w67,w3],[w8,w9,w0,w3,w2,w10],[w8,w11,w9,w0,w3,w2],[w8,w9,w1,w0,w7,w2],[w8,w9,w17,w1,w0,w2],[w8,w9,w1,w0,w3,w2,w6],[w8,w314,w1,w0,w3,w2],[w314,w1,w0,w3,w2],[w8,w1,w0,w3,w108],[w8,w17,w1,w0,w2,w10],[w8,w52,w1,w0,w3,w10],[w8,w21,w1,w0,w3,w2],[w8,w11,w17,w1,w0,w2],[w8,w11,w1,w0,w3,w6],[w8,w17,w1,w0,w2,w6],[w8,w1,w0,w3,w2,w62,w6],[w8,w12,w1,w0,w3,w2,w6],[w8,w12,w1,w0,w3,w2],[w23,w8,w1,w0,w3,w2,w6],[w8,w135,w1,w0,w3,w2],[w9,w4,w421,w0,w3,w2],[w628,w4,w1,w0,w3,w2],[w629,w4,w1,w0,w3,w2],[w9,w259,w4,w0,w3,w2],[w17,w259,w4,w1,w0,w2],[w259,w4,w1,w0,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_18 : LevelN true s14_T 6 s14_d_6_18 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1102 [6137612459019545856,13225725487915290843,12761148783392248040,504412747704245784,12423265269852553799,13090927347384822801,17964282845403368957,5617597533246898722,5617215003129339735,5476383437676544233,10041809508688924251,14171891405390234148,2604359379658517578,18229445459343813804,15794070852690836619,16071743938778981599,15804905694294970788,15797743040098034911,5842581991724343259,3809820066568421924,5617014439944015345,15804905651691642698,17565932270298615285,1829832996286440269,5618421814733196785,13881465951808651674,9749714046435347963,13240884162017316336,16140076419787507382,18132863922246506660,17975237331155667533,526379506589617453,18301025737186866871,13033207776247116145,13581253324420825664,8421563412661947889,7763358844399254474,16121820366799404139,1928348858824651188,2292661299071096769,5618177535303969660,5618176440810672459,16102537864360520555,1703731865084434612,1232214844327022069,2000406477149258276,17776008845864957151,17392649207992527693,1996466581931136589,14041971587432912463,17776518502886286267,16115654025430420301,5617996517717577954,5617873140655288714,5354199612642021867,8102381579050640607,1847847428416405776,12757657605080312695,16124661227729056790,12817311110806762308,17778703757289343157,627601384965618509,4883181188669972075,10086937549474893372,5426273110132936178,1025733071715611871,13033145466290453643,1693253262884163070,482319801973530481,17580398217712901648,6126321903418472991,10022603822967562816,3455369821246710030,1161386644884890354,10018460438717565713,17333100456821461131,1166447013208628667,13308240324025454622,1012234662783453960,4772445867918245954,13962531019174425659,1139941753246928383,18277858822138491132,1157374066599349745,16077799129341173713,2172830835534797762,2171082800839332349,17874777360200168709,16073636727325122432,13033263537808753860,17776237080121368341,17599027145585273933,4878440874814407824,4264839214123696162,14049909223383048763,5616271472036094511,17969319967053897480,16090816115398654509,16293485536685985988,2349642202937576945,2604245732518740032,14394875896520674300,17302302153044086271,5766784537722898765,16073636495607776223,14186148377516775108,11398031501953261400,14123701233652551153,1657733998033445410,16081247141687414257,5616638682613094340,17428748884554199451,8583323357523795733,13559759221376369188,12758287755622024977,1155304294623228694,9828954811502958694,9303883162007083307,13371943826469638152,7448953856685576530,6923721988800328551,16407373972533940248,2469661867170087456,7453459591448371204,1883067663182308865,7799266]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_19 : List (List Nat) := [[w9,w422,w4,w1,w0,w3,w2],[w422,w4,w1,w0,w3,w2],[w4,w630,w1,w0,w3,w6],[w191,w4,w12,w1,w0,w3,w6],[w23,w191,w4,w1,w0,w3,w6],[w4,w1,w80,w0,w3,w88,w2],[w110,w4,w1,w80,w0,w3,w2],[w4,w38,w1,w80,w0,w3,w2],[w4,w1,w80,w0,w3,w2,w10],[w11,w4,w1,w80,w0,w3,w2],[w33,w4,w1,w80,w0,w3,w2],[w137,w4,w1,w0,w3,w2],[w4,w1,w80,w0,w3,w2,w48],[w72,w4,w1,w80,w0,w3,w2],[w9,w4,w1,w0,w3,w2,w15],[w4,w1,w0,w3,w2,w15],[w23,w4,w1,w0,w3,w2],[w9,w4,w0,w3,w2,w10],[w11,w9,w4,w0,w3,w2],[w631,w4,w1,w0,w3,w2,w70],[w632,w4,w1,w0,w3,w2,w70],[w4,w38,w1,w0,w3,w70],[w11,w4,w1,w0,w3,w70],[w4,w12,w1,w0,w3,w2,w70],[w4,w12,w1,w0,w3,w2],[w23,w4,w1,w0,w3,w2,w70],[w250,w4,w1,w3,w2],[w252,w50,w1,w0,w3,w2],[w4,w50,w1,w35,w3,w2],[w4,w50,w1,w0,w82,w2],[w423,w4,w1,w0,w3,w2],[w30,w4,w50,w1,w0,w2],[w315,w50,w1,w0,w3,w2],[w4,w1,w0,w74,w3,w2],[w4,w50,w136,w0,w3,w2],[w123,w4,w50,w0,w3,w2],[w217,w50,w1,w0,w3,w2],[w4,w633,w1,w0,w3,w2],[w4,w1,w0,w14,w634,w2],[w4,w1,w0,w3,w2,w635],[w258,w4,w1,w0,w3,w2,w48],[w9,w4,w1,w14,w7,w2],[w9,w4,w47,w1,w14,w3,w2],[w9,w64,w4,w1,w14,w3,w2],[w4,w0,w14,w7,w2,w10],[w11,w4,w0,w14,w7,w2],[w11,w17,w4,w0,w14,w2],[w11,w4,w0,w14,w3,w6],[w11,w4,w14,w3,w6],[w4,w87,w0,w14,w3,w2],[w89,w4,w1,w0,w14,w7,w2],[w4,w87,w0,w14,w7,w2],[w84,w4,w0,w14,w7,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_19 : LevelN true s14_T 6 s14_d_6_19 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1134 [7531821184723544087,77370782470871339,1225391856444007982,12055078412817465826,2000969514819985530,15648615680567587407,8318943575853839762,17027537192219362527,3665865085691960077,3682591755860905269,15339117131634912561,7040623431962155185,8078880705759852117,18430100767151088387,15339028668640927053,15339108412987100659,15339141114665472946,17805844506738135734,13551731549981617197,7449482877298552305,17487877053575391159,3826680258195172160,1275285684186323795,9302286697084004910,8531638590829017008,8150233440615208448,5778206295833881105,1231278295534862592,1590052657399533916,12759173906618087009,1955652368256692657,1950541744224203462,8581065592194938165,3110610314017814039,12254595513412843111,17296667126544693169,16725825722855619917,6809461397270495409,1232579040369778187,1662237562986699585,5908094748700840369,1962180830332787483,12783205255948120610,17027531550026177377,12731987381678355215,1673996676224889776,12254595511644916593,3101687694845432629,9301641196098468139,11101250901343173406,868435999729847051,9836443401921040829,9801222584022161597,9732688090939665480,6005703969006421240,13212550265058132243,10570148193476091520,3178218959298523833,10498085008770145068,13318515883605410233,9277146917482664161,11101241213288043743,15361022664077544345,11101163149507555330,9286160134080564633,14415445521447128854,17489334847398812175,1348371665177778592,76595969764950513,11529227141971641088,11069931447145597707,3545230319531635211,2164076726191215413,3655009277852714245,12731872628009089945,839470211579642021,468429036365523467,6582991272383985285,6968893104410295040,2765880921091612854,837863842877737931,795953692961827328,13405821542103491247,2355578467076886005,11664528001097272075,15339256623109307426,1253707147230522027,3313382303556047201,12298571871185644071,8684947865993082127,2167939058658971665,18218431931417412879,1296278024641043789,17637520493964759570,11581681869615287376,13424117374089055243,13405908819172366736,14632179657159521376,7659581316377018441,13450646847419474102,12835463004982395056,7608380818110547388,14632245701191011115,12745394434081955787,915833988597202101]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_20 : List (List Nat) := [[w4,w1,w14,w7,w2,w6],[w4,w1,w0,w7,w2,w31],[w152,w4,w1,w0,w7,w2],[w17,w4,w1,w14,w2,w6],[w152,w17,w4,w1,w0,w2],[w4,w12,w0,w14,w3,w2,w6],[w4,w12,w0,w14,w3,w2],[w152,w4,w1,w0,w3,w6],[w23,w4,w1,w0,w3,w2,w6],[w54,w4,w1,w14,w3,w2,w6],[w4,w1,w14,w3,w2,w6,w34],[w36,w4,w1,w14,w3,w2,w6],[w68,w4,w1,w14,w3,w2,w6],[w4,w12,w14,w3,w2,w6],[w21,w4,w1,w0,w3,w2],[w131,w4,w1,w0,w14,w3,w2],[w9,w4,w1,w0,w3,w2,w286],[w134,w47,w1,w0,w3,w2],[w134,w4,w1,w0,w3,w2,w15],[w134,w4,w1,w0,w67,w3,w2],[w134,w9,w4,w0,w3,w2,w10],[w4,w47,w1,w0,w3,w163,w2],[w240,w4,w47,w1,w0,w3,w2],[w216,w4,w47,w1,w0,w3,w2],[w4,w47,w1,w0,w3,w2,w15],[w23,w4,w47,w1,w0,w3,w2],[w4,w47,w1,w0,w67,w3,w2],[w138,w9,w4,w1,w0,w3,w2],[w9,w4,w47,w0,w3,w2,w10],[w11,w9,w4,w47,w0,w3,w2],[w138,w4,w1,w0,w3,w2],[w4,w47,w1,w0,w3,w88,w2],[w110,w4,w47,w1,w0,w3,w2],[w4,w47,w38,w1,w0,w3,w2],[w4,w47,w1,w0,w3,w2,w10],[w11,w4,w47,w1,w0,w3,w2],[w33,w4,w47,w1,w0,w3,w2],[w4,w47,w1,w0,w3,w2,w48],[w72,w4,w47,w1,w0,w3,w2],[w9,w4,w1,w0,w394,w2],[w9,w4,w1,w0,w3,w2,w45],[w9,w4,w1,w0,w3,w45],[w9,w4,w1,w0,w636,w3],[w79,w64,w1,w0,w3,w2],[w79,w4,w1,w0,w3,w163,w2],[w79,w4,w1,w0,w3,w2,w15],[w79,w4,w1,w0,w67,w3,w2],[w79,w9,w4,w0,w3,w2,w10],[w216,w64,w4,w1,w0,w3,w2],[w64,w4,w1,w0,w3,w2,w15],[w23,w64,w4,w1,w0,w3,w2],[w64,w4,w1,w0,w67,w3,w2],[w9,w4,w1,w0,w3,w2,w112],[w9,w91,w64,w4,w1,w3,w2],[w9,w64,w4,w0,w3,w2,w10],[w11,w9,w64,w4,w0,w3,w2],[w9,w64,w4,w1,w0,w7,w2],[w9,w4,w87,w0,w3,w2],[w9,w637,w1,w0,w3,w2],[w9,w395,w1,w0,w3,w2],[w9,w4,w218,w0,w3,w2],[w9,w4,w1,w35,w3,w2],[w9,w4,w1,w0,w251,w2],[w216,w4,w1,w0,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_20 : LevelN true s14_T 6 s14_d_6_20 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 996 [17455377867183528704,13428508909776142427,16491916088534978037,6566991192315091873,13428364793892173242,12947679651333692198,13093618539246761399,13342919608625051575,7395585842904873616,3310340012076853930,6602805620950547008,17448369171793634527,18158519260110196560,14578427310056158175,5835044771852013055,12836022422703057450,16192316849854349378,3737893180163292322,11809809375402944097,1232358118646618906,2279133014180651286,4813737774960127,9948780779769239159,12759166335170431512,5642431350325792647,16492126095109447430,1649689505112788677,3311488294709354315,17357240138464096592,15339135321286827993,5616094290806459902,4552558748775014286,5617647756931972593,5619336606954872734,17437690633726353870,3101722746322892193,17849473288847669547,13439041144200106368,16018727426091030675,584075657126982069,1945817057532275723,5616019376935384000,5616465888749296638,17644856284732767247,17820491943236344690,15799487263477284685,12917198029220188339,9173259547603586557,10326174768132579132,16082840205685191985,9057671463596407540,1981994894758989303,13784947765052171487,3841910091148197888,10571356051256489267,12623646518309761721,3521533644967457599,10600125099479350708,16099512007494677604,8880451737402410740,12906172275241472987,12960079198962783793,17644984170586936253,1959963078774951423,14524583903257189872,121714837718526758,17415707690159683248,8435719315329340237,13266250307385642480,18117684339355649,1980487968123629595,17293858156961936607,1959169123308020557,4283230013668667392,4785143592008482,4323457501699636656,6769198170250413535,5548675947859927104,17778134510406156473,5616820924255100736,16130891514158887731,18281080681972572404,423069448328463181,2256496162721095443,11555664561513192949,18088108945913697105,5788745875681795917,6768934382079073783,6771731446657578448,423071954577209280,98515167554706318,16069319559128942047,10825528387586755845,2430141815371557163,12805434802789855234,14362700186498737,1989513444569104,13050265481897836801,1575997873389310225,11736691859892171025,8150233437093148522,16076630316513890560,6995903433319495412,6769221898638439095,1253719306552152353,423087123578600097,1276554548689834425,1950369901123409375,1231136071989502689,3557270521322011153,1951490062153543953,28824690602]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_21 : List (List Nat) := [[w23,w4,w1,w0,w3,w2,w15],[w23,w4,w1,w0,w3,w15],[w9,w4,w0,w3,w2,w15,w10],[w11,w9,w4,w0,w3,w2,w15],[w11,w9,w4,w0,w3,w15],[w9,w4,w1,w0,w7,w2,w15],[w9,w17,w4,w1,w0,w2,w15],[w9,w4,w1,w0,w3,w15,w6],[w9,w51,w4,w1,w0,w3,w15],[w9,w21,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w3,w15,w48],[w72,w9,w4,w1,w0,w3,w15],[w9,w4,w1,w0,w83,w2,w15],[w59,w9,w4,w1,w0,w2,w15],[w59,w9,w4,w1,w0,w2],[w303,w4,w1,w0,w3,w2,w15],[w4,w1,w0,w3,w2,w15,w128],[w304,w4,w1,w0,w3,w2,w15],[w180,w4,w1,w0,w3,w2,w15],[w4,w38,w1,w0,w3,w15],[w11,w4,w1,w0,w3,w15],[w4,w135,w1,w0,w3,w2,w15],[w4,w1,w0,w7,w2,w15],[w17,w4,w1,w0,w2,w15],[w4,w1,w0,w3,w2,w15,w6],[w4,w1,w0,w3,w15,w6],[w51,w4,w1,w0,w3,w15],[w21,w4,w1,w0,w3,w2,w15],[w4,w1,w0,w3,w15,w48],[w72,w4,w1,w0,w3,w15],[w4,w1,w0,w83,w2,w15],[w59,w4,w1,w0,w2,w15],[w9,w4,w12,w0,w3,w2],[w23,w4,w1,w0,w67,w3],[w23,w9,w4,w0,w3,w2,w10],[w23,w4,w305,w1,w0,w3,w2],[w23,w638,w4,w1,w0,w3,w2],[w23,w4,w12,w0,w3,w2],[w23,w4,w1,w0,w7,w2],[w23,w17,w4,w1,w0,w2],[w9,w1,w0,w639,w3,w2],[w640,w9,w1,w0,w3,w2],[w11,w9,w4,w0,w67,w3],[w9,w4,w1,w0,w94,w3,w2],[w9,w17,w4,w1,w0,w67,w2],[w9,w4,w1,w0,w67,w3,w6],[w9,w250,w4,w1,w3,w2],[w9,w4,w1,w0,w641,w3,w2],[w9,w1,w168,w0,w3,w2],[w9,w252,w1,w0,w3,w2],[w9,w4,w1,w0,w82,w2],[w9,w4,w1,w0,w74,w3,w2],[w11,w9,w4,w0,w3,w10],[w9,w4,w1,w0,w7,w2,w10],[w30,w9,w4,w1,w0,w2],[w9,w4,w0,w74,w3,w2,w10],[w9,w4,w0,w74,w3,w2],[w4,w0,w74,w3,w2,w10],[w9,w104,w4,w0,w3,w2,w10],[w9,w69,w4,w0,w3,w2,w10],[w9,w4,w0,w7,w2,w10],[w9,w17,w4,w0,w2,w10],[w9,w4,w0,w3,w2,w10,w6],[w9,w21,w4,w0,w3,w2,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_21 : LevelN true s14_T 6 s14_d_6_21 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1048 [8812974047015409119,12759174639284302159,9321882373437067702,11880391766976304607,17803035546918236344,7752962124382446397,9989284924850536929,3073069122883509754,851565117767853279,3075783583238020598,1663529944193395467,17805850640219485723,12015804503037833565,1950254015493240497,826045558483330527,13264753886771503327,18208258996082200051,1576096433380790877,13649215705107980073,17644940659803330249,12708585328108064241,17468173389393432509,13535206642267677213,18141373508347483573,7155642726946775645,16087524110656218591,12779233183078085925,17707091631808771767,1528091855881003613,2729008054865710581,11699773197029367288,12759015906828423601,1279688534092045814,1276415514767829623,1346988721862417198,9989396406786398993,3120430654972648952,13655159678352601361,3809881918278596534,8888702705767151288,16099096994523784874,7473260736210776117,10642346627344067451,7728445308691462603,2500640371545214843,17855422182594097707,1004373380740147789,13149238940825975798,18036349382414699360,9384118512623490527,16076555521196032097,16099096753515639349,1456315663969136693,1636695857092058609,8313077293834678966,8277470571931349265,9465992917126897669,6579185226863611755,1638121351674082783,6770797068112567070,4679546444595538835,6772218744163478315,16075230650371608995,4681124444423388213,1099149556441157419,17344733792660486084,9393932963646040909,4680383462215999711,13655160233519818207,6770053540333272240,6770376847805124579,4680382453654436739,6771186087625321323,17777593065509121011,3629329230945030989,13341315153450575327,2504683031474124213,17777592683652855263,7039884211378688349,1977465004132080401,13153692835286810651,1581250167950128657,1307475314639704347,16070072660403923486,13565670788177179203,8138480695473614619,13033193287376559899,16879496532030329273,7434873968776549041,11037098615547521899,13408614338395112491,48039097339731878,8149047068955193345,13104157211109744656,4765953067408481053,8591860034702373143,1232598509642953185,11708070027332331681,1692128654593487808,423057007678528352,9300467722320131695,72954797239241515,4504085348426299,1275956698214830097,1884157286306423825,13448558943632299889,797615486494789105,2728919377886395147,795759519443939611,1258504885486919953,9847133401883248769,13926783029244267356,895102569972042646,9853044848888575199,10074860787484201256,1960295032948752670,12732212714122048735,4463067530828799472,1613913497516957493,16105068837262876145,6771174708956243269,16107128765439641700,13970741138149996357,30235982124528325,14630894151314115339,12280132715767481823,8866192781744999202,16088333393269308939,16102463287536389812,6079288259494982995,10906379]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_22 : List (List Nat) := [[w9,w4,w0,w58,w2,w10],[w30,w9,w4,w0,w2,w10],[w11,w9,w33,w4,w0,w3],[w11,w9,w4,w0,w7,w2],[w11,w9,w17,w4,w0,w2],[w11,w9,w4,w0,w3,w2,w6],[w11,w9,w4,w0,w3,w6],[w11,w9,w51,w4,w0,w3],[w9,w423,w4,w1,w0,w3,w2],[w9,w165,w1,w0,w3,w2],[w9,w315,w1,w0,w3,w2],[w9,w84,w4,w0,w3,w2],[w9,w4,w1,w0,w350,w7,w2],[w9,w89,w4,w1,w0,w7,w2],[w9,w4,w87,w0,w7,w2],[w9,w84,w4,w1,w0,w7,w2],[w9,w84,w4,w0,w7,w2],[w9,w4,w1,w7,w2,w6],[w9,w4,w12,w0,w3,w2,w6],[w9,w26,w4,w0,w3,w2,w6],[w9,w26,w4,w0,w3,w2],[w9,w149,w1,w0,w3,w2],[w9,w205,w1,w0,w3,w2],[w9,w4,w209,w0,w3,w2],[w9,w4,w1,w0,w642,w3,w2],[w9,w131,w4,w1,w0,w3,w2],[w9,w424,w4,w1,w0,w3,w2],[w424,w4,w1,w0,w3,w2],[w425,w4,w1,w0,w3,w2],[w9,w260,w1,w0,w3,w2],[w9,w217,w1,w0,w3,w2],[w9,w4,w189,w0,w3,w2],[w9,w4,w312,w0,w3,w2],[w9,w4,w1,w0,w119,w3,w2],[w316,w4,w1,w0,w3,w2],[w4,w120,w1,w0,w3,w2,w48],[w643,w120,w1,w0,w3,w2],[w316,w120,w1,w0,w3,w2],[w316,w1,w0,w3,w2],[w120,w1,w0,w3,w2,w48],[w1,w0,w3,w2,w644],[w4,w1,w0,w3,w108,w48],[w1,w0,w3,w108,w420],[w426,w4,w1,w0,w3,w108],[w426,w1,w0,w3,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_22 : LevelN true s14_T 6 s14_d_6_22 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1044 [7232209411705528968,17346816690756646929,9331661610114864221,6769517754663504674,9334792447269607476,14127213379161522551,6918204548882932200,12259408035537725098,13433013617271431074,1004978240816963062,12835453236594870936,17965949245566099632,4463602769771297613,533226953042616229,8223873524748915040,8150018090804684712,8694024352780351078,12292344262398386705,9224269356119844999,4469946973950184328,5718935686918301697,988664462915700864,10308470626564179185,1767214262287666056,795748161771978936,16080959039226684089,822475783042019141,11068346402896005948,7401308040170832426,13433054246376023722,12253744181916268236,2493464638616702731,14684949389482789632,12733565892671795935,7615597676008879792,7769094129659814838,13092159996109534687,13786608534965855926,7757092378715634694,16071951881600910815,17394696944872763989,16106567980454847325,17417110271958126933,17307201093022717501,7530027446256240642,229696071054812806,16172733279608963328,6754754028015456276,17433818949075865856,76576249523303261,2488385891260764177,827275745906722935,3881886930408542399,9710903298384574505,17764561539176814278,12759457204462496576,1243264818315280626,12878485898636514101,766140987152077234,509316434423185459,15842344079699542350,16101663072500321781,15787211376157462565,16085850914262408976,610122064758080341,823059806008994827,13229617524018602161,1918962325437548305,9347136767825514889,9823782585029170796,1374498083889894757,1378932536611373827,11669849119667721011,12901551061885096883,17451188203739461760,12731678547969618210,439243014895874048,3545189576390675296,3616176512072429617,628445791213596209,15424250583078232287,10017660373602206515,6770283534402236555,1011903575072371541,17873521075612938799,1011903597852887808,16221475338348859569,7946566651259133441,17343534838779565392,830727075174157056,1107902416278225080,3110686667815563952,18304283916966606347,1765693634021286148,72070365610467334,7926629734312521217,2368818570827858401,12759012262126009331,628446261397545224,188673]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_23 : List (List Nat) := [[w4,w1,w0,w3,w108,w645],[w4,w1,w247,w3,w2,w6],[w91,w54,w4,w1,w3,w2,w6],[w36,w91,w4,w1,w3,w2,w6],[w91,w4,w136,w0,w3,w2],[w150,w4,w646,w1,w0,w3,w2],[w647,w150,w4,w1,w0,w3,w2],[w17,w1,w168,w0,w2],[w1,w168,w0,w3,w6],[w11,w4,w1,w0,w3,w6],[w4,w1,w0,w35,w167,w3,w2],[w427,w4,w1,w0,w35,w3,w2],[w17,w4,w1,w0,w35,w2],[w17,w4,w1,w35,w2],[w207,w4,w1,w0,w35,w2],[w648,w4,w1,w35,w3,w2],[w4,w1,w35,w167,w3,w2],[w427,w4,w1,w35,w3,w2],[w649,w4,w1,w35,w3,w2],[w4,w12,w1,w35,w3,w2],[w23,w4,w1,w35,w3,w2],[w207,w4,w1,w35,w2],[w293,w4,w1,w0,w2],[w294,w4,w1,w0,w3],[w21,w4,w38,w1,w0,w3],[w4,w1,w295,w0,w2],[w17,w4,w38,w1,w0,w6],[w54,w4,w38,w1,w0,w3,w6],[w4,w38,w1,w0,w3,w6,w34],[w36,w4,w38,w1,w0,w3,w6],[w68,w4,w38,w1,w0,w3,w6],[w306,w4,w1,w0,w3,w6],[w4,w1,w0,w181,w3,w2,w10],[w104,w4,w1,w0,w7,w2,w10],[w104,w4,w1,w153,w0,w3,w2],[w21,w104,w4,w1,w0,w3,w2],[w30,w104,w4,w1,w0,w2],[w4,w1,w0,w254,w3,w2,w10],[w69,w4,w1,w0,w7,w2,w10],[w21,w69,w4,w1,w0,w3,w2],[w69,w4,w1,w0,w58,w2],[w30,w69,w4,w1,w0,w2],[w11,w4,w1,w0,w7,w10],[w11,w21,w4,w1,w0,w3],[w21,w4,w1,w0,w7,w2,w10],[w21,w4,w1,w0,w7,w2],[w4,w1,w0,w85,w2,w10],[w4,w1,w0,w85,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_23 : LevelN true s14_T 6 s14_d_6_23 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 954 [792898175756910353,9275176108458745102,16190457565646204943,5061466541500992272,16246618411593228033,7518161361653621281,6187818881702551296,13138652976945082377,12734377694344224992,1918833267412688656,12705565016130107915,13381033501349247888,16407933115012832752,2162258189551279617,1432182202910909474,2171262898081243136,8070981009838842336,2423237206574764391,11793422717156427938,6770235999134202049,9030271245050137557,12189874995063366180,3360283732468692143,10531073659037951654,12272578432073896418,2443834099286955487,16089762770683144654,2358209649798958421,16076620391928875678,4268183341523185237,12272862565746338983,11898410293881007818,6773226781312502698,5425449305329742086,2466607405894803340,1950370532544526139,10127596870989821215,15125561801877465767,13448224651909681655,12083077790289765027,16076630903022572026,1274818977642705765,8337202713827425041,13448048770263619345,1229963318455066097,12763586109070058043,16311540502485905681,17466612652422008740,6790159547320117841,3313153782868486553,16293640695824178979,2170930862611701271,3086986592139583976,9833347052176795678,9360500905097653003,11578959201203958033,16330913454984142395,2358210139719250867,7340689448517902514,207823494308373029,12275728887301939714,7340586611008211723,10109202884247686870,7340586242014048827,7383194259614103513,1267303658003855207,11988004034423415466,9601577400999306719,556869515982271542,7301449814428742667,9286245847805945311,530849950713428098,13366956082570718021,901327443952798608,17906893948262901215,1683766302898676525,303814795811837568,14079690848505028363,3312311170776107777,2836701190912772104,1243752309372764895,1228087471756933252,6771304429601971704,9847998045197241175,15289143997583163944,3312734936550675133,12876321867769057560,8584065446724100768,8493520103008768385,11581158760693030822,6769157312775093003,16192167323154148215,12084894588030071472,795847867409233846,7340623831109405610,5034755309570142398,12835453216053993001,804211904534851772,3665872200263578271,17903461960063135228,5616196216121169757,16288293200702332829,9089021270946528441]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_24 : List (List Nat) := [[w4,w1,w0,w105,w2],[w17,w4,w1,w0,w2,w10,w6],[w17,w21,w4,w1,w0,w2],[w68,w4,w1,w0,w3,w2,w10],[w4,w12,w0,w3,w2,w10,w6],[w4,w12,w0,w3,w2,w10],[w21,w4,w1,w0,w3,w2,w6],[w21,w4,w1,w3,w2,w6],[w4,w183,w1,w0,w3,w2,w10],[w4,w135,w0,w3,w2,w10],[w52,w21,w4,w1,w3,w2],[w4,w1,w0,w203,w3,w2,w10],[w4,w1,w153,w0,w58,w2],[w30,w4,w1,w153,w0,w2],[w4,w124,w1,w0,w3,w2,w10],[w113,w21,w4,w1,w0,w2,w10],[w21,w4,w1,w0,w58,w2],[w30,w21,w4,w1,w0,w2],[w307,w21,w4,w1,w0,w3,w2],[w21,w4,w124,w1,w0,w3,w2],[w145,w21,w4,w1,w0,w3,w2],[w21,w308,w4,w1,w0,w3,w2],[w129,w21,w4,w1,w0,w2],[w113,w21,w4,w1,w0,w2],[w23,w21,w4,w1,w0,w3,w2],[w4,w1,w0,w39,w2,w10],[w4,w1,w0,w177,w2],[w11,w4,w650,w1,w0,w3,w2],[w11,w4,w135,w0,w3,w2],[w4,w1,w0,w188,w7,w2],[w17,w4,w1,w0,w188,w2],[w11,w4,w305,w1,w0,w3,w2],[w11,w4,w12,w0,w3,w2],[w11,w4,w1,w0,w94,w3],[w11,w4,w1,w0,w7,w6],[w11,w4,w1,w7,w6],[w11,w17,w4,w1,w0,w2,w6],[w11,w17,w4,w1,w0,w6],[w11,w17,w51,w4,w1,w0],[w11,w68,w4,w1,w0,w3,w2],[w11,w4,w12,w0,w3,w2,w6],[w11,w54,w4,w1,w0,w3,w6],[w11,w4,w1,w0,w3,w6,w34],[w36,w11,w4,w1,w0,w3,w6],[w11,w68,w4,w1,w0,w3,w6],[w11,w4,w12,w0,w3,w6],[w11,w26,w4,w0,w3,w6],[w11,w4,w183,w1,w0,w3,w2],[w651,w165,w1,w0,w2],[w17,w165,w1,w0,w2],[w397,w4,w1,w0,w94,w3,w2],[w4,w1,w0,w94,w296,w3,w2],[w398,w4,w1,w0,w94,w3,w2],[w399,w4,w1,w0,w94,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_24 : LevelN true s14_T 6 s14_d_6_24 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1014 [13533542498622512651,14871975792798314976,5034775942008688112,6769958121958334651,6769950506975215015,13507948196342783911,12877656890950410080,8867037458318725808,795837675583310603,17326437807580161974,4016214568849845325,1674775809664343912,12801217952211978279,3391535141380701681,8493544954914107668,13212983792657889151,12817650195602365937,6770445016845679395,17831916719429826584,1456315667173222493,4463436932696148070,8493526667859267943,6771776902298409102,9804337577330967352,16241804874734858785,17830048323470423987,5616294821119543389,8664756217547977123,6367512987388855519,14684907451250542047,9424770142225592543,3220839578058919096,849809316606839586,1012062042145129951,16072233454288999113,1249799456343246469,9839195890283718696,9834507494105358610,6771309234273890827,3181431903664933784,17907964987026902539,12875994229486437421,17739433819159816994,12132126202941411682,7750994784927735563,7714115491229044921,924414373233888267,17424953766411010600,7340639870614857773,6772716608630054396,16138752612431254472,1683771675810183042,10799378322758342111,16087304130350636530,6769111143399785621,17501192021367386457,16087052188418811997,17560626436440456837,4464808182626209600,2908746881758978039,17357069435834500575,16084990896174520413,12829360749380289685,7748493684112303798,13165840163098266475,17417303562056490854,6623438247045302333,17357072481747252315,12733013965636879453,6769117728561422515,6769115324073315192,2274964372090702776,9430524623072714932,16311487261866769369,374673094320757137,1742354369843738224,5971520950260953633,7089416072780317856,13126753951644175018,13342939508657485472,7089416766971184274,1959547471435332778,12760697941062169955,2459441998124358417,2168326723363518235,12817938926329798282,13124169544209932288,12286628015478826656,3090698575472287518,11683083545974868898,13428443735246544987,8745412007168424549,3068604570922423775,6770522517936142910,16079716224992404169,2358235822157593987,13144501127403892959,12259407414162776240,10799362576193672415,13142101858329014829,1633296081975387059,16134213773322265371,16071677103173695172,11531350159830940884,4465483815998803441,2657019327104999328,6773297153580068873,8833212523184391833,1270616121761472023,1766503602229998282,18344814540324542225,14510028274490407261,1383084065146920861,6787454869371400738,12961463227159684130,162765266983199200,11952401417995936286,9233187586097278288,5414784666411813772,1899942176325230419,251]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_25 : List (List Nat) := [[w17,w4,w1,w0,w94,w2],[w428,w4,w1,w0,w3,w2],[w4,w87,w1,w429,w0,w3,w2],[w4,w1,w396,w0,w7,w2],[w652,w4,w1,w0,w7,w2],[w84,w89,w4,w1,w0,w2],[w4,w1,w653,w0,w7,w2],[w428,w4,w1,w0,w7,w2],[w4,w87,w1,w429,w0,w7,w2],[w654,w4,w87,w1,w0,w7,w2],[w84,w4,w87,w1,w0,w2],[w84,w4,w655,w1,w0,w7,w2],[w84,w656,w4,w1,w0,w7,w2],[w54,w4,w1,w0,w7,w2,w6],[w36,w4,w1,w0,w7,w2,w6],[w4,w12,w1,w0,w7,w2,w6],[w4,w12,w1,w0,w7,w2],[w4,w1,w0,w7,w2,w6,w31],[w23,w4,w1,w0,w7,w2,w6],[w26,w4,w1,w0,w7,w2,w6],[w26,w4,w1,w0,w7,w2],[w54,w4,w1,w7,w2,w6],[w4,w1,w7,w2,w6,w34],[w36,w4,w1,w7,w2,w6],[w68,w4,w1,w7,w2,w6],[w4,w12,w1,w7,w2,w6],[w4,w1,w7,w2,w6,w31],[w23,w4,w1,w7,w2,w6],[w26,w4,w1,w7,w2,w6],[w657,w4,w1,w0,w3,w2],[w17,w4,w12,w1,w0,w2,w6],[w17,w4,w12,w1,w0,w2],[w17,w4,w1,w0,w2,w6,w31],[w23,w17,w4,w1,w0,w2,w6],[w17,w26,w4,w1,w0,w2,w6],[w17,w149,w1,w0,w2],[w17,w4,w218,w1,w0,w2],[w4,w430,w1,w0,w3,w2],[w430,w1,w0,w255,w3,w2],[w658,w4,w0,w256,w3,w2],[w659,w257,w4,w0,w3,w2],[w140,w4,w1,w0,w3,w2,w6],[w54,w1,w0,w3,w2,w6,w34],[w54,w1,w0,w3,w2,w34],[w54,w4,w12,w1,w0,w3,w2],[w54,w4,w1,w0,w3,w2,w31],[w23,w54,w4,w1,w0,w3,w2],[w26,w54,w4,w1,w0,w3,w2],[w4,w12,w1,w0,w3,w2,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_25 : LevelN true s14_T 6 s14_d_6_25 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 1093 [289392255730627106,802216193624312610,5766071357765215202,230653069856839979,374273765589126835,17344563094923854909,7353037934264255837,801808986287180555,7226382478797455933,3074586400509684235,5380617581015812676,14672728460731591348,13599350397257501440,14637485812217482156,6557251267662570187,5044143392208761312,4637312346053354649,10693234412656526489,13402971073900622409,4413704567392349884,11080840798103929050,2518631640761735467,801124011022683033,3052860778476194624,3310187929116842699,10059634514851830693,16079577365279080512,6187680140944090021,14961028651458879393,3056434254646009768,7064753263516215842,3183106648950417958,11952494303603600554,13094957884909269172,746012020267937975,11808335307536246239,17345215800501204414,4903012622348868189,10427534228428557067,1287783986219396281,818348211032682673,795829943763033102,11952442751453977691,2451759863841302967,16069013900095311872,6771045353761912997,17295035188067557274,16068926062757695773,6771326826022045861,6769150337143398330,1030192221155688682,9042577152872347,12747914403323441227,941008484132846005,9009408944847690542,13105194106553963487,6771608301838491121,3315854217963757371,2452687324121526363,2166143462435612166,10799626595136026079,12749611061874482682,16096179462429323273,14962047767684184129,6769954636840170178,11195370477296839563,12855144854198804268,6769695482949322165,16126086226399681465,3548267654639106229,13429159824591150939,17358474518698833375,13025225670976846685,12842908306365280432,12890673616911039269,3209762486413276598,16099202489690038843,16099033027337105461,13105380761219281331,13105293889409776292,13105199735929693886,2370495142786980623,14245490036657826258,4464673702564056050,8889539028846336811,17358487690649951133,6655206493859343197,3141589929305527909,6768911147039047351,820326844631007772,1093146305311794399,1128762634410516391,15798048986558145223,7091518128821617887,2573168058830023206,8493519707427550175,882132340891962028,11701030988028861946,17347186126069285855,16162893374538402909,12877447328050594341,2170805673156391603,7162168897589111462,6152815599003317781,3683389608814023350,8149047068958220294,6919367493459055411,9799957132943166336,6919218977029754888,4504085348426299,4463093870092214288,1991968583072473057,14258168247398876639,15361211066315595255,842982591469321141,1391700715516773855,17718532363820272155,15312513361312979549,408242047719071230,6770536167981994067,11190120923215936489,8141685550151878111,44]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_26 : List (List Nat) := [[w4,w1,w0,w3,w2,w34,w31],[w23,w4,w1,w0,w3,w2,w34],[w26,w4,w1,w0,w3,w2,w34],[w4,w37,w1,w0,w3,w2,w6],[w4,w37,w0,w3,w2,w6],[w213,w4,w0,w3,w2,w6],[w4,w147,w1,w0,w3,w2,w6],[w36,w68,w1,w0,w3,w2,w6],[w36,w68,w1,w0,w3,w2],[w36,w4,w12,w1,w0,w3,w2],[w36,w4,w1,w0,w3,w2,w31],[w36,w23,w4,w1,w0,w3,w2],[w36,w26,w4,w1,w0,w3,w2],[w162,w4,w1,w0,w3,w2,w6],[w68,w4,w12,w1,w0,w3,w2],[w68,w4,w1,w0,w3,w2,w31],[w23,w68,w4,w1,w0,w3,w2],[w26,w68,w4,w1,w0,w3,w2],[w162,w4,w1,w0,w3,w2],[w23,w4,w12,w0,w3,w2,w6],[w4,w12,w1,w35,w3,w2,w6],[w4,w12,w1,w0,w99,w2,w6],[w93,w4,w12,w1,w0,w2,w6],[w4,w12,w0,w3,w2,w6,w31],[w4,w12,w0,w3,w2,w31],[w4,w12,w1,w253,w0,w3,w2],[w400,w4,w12,w1,w0,w3,w2],[w4,w12,w1,w0,w99,w2],[w93,w4,w12,w1,w0,w2],[w4,w12,w1,w0,w3,w2,w6],[w23,w4,w1,w0,w3,w15,w6],[w23,w26,w4,w0,w3,w2,w6],[w23,w26,w4,w0,w3,w2],[w310,w1,w0,w3,w2,w6],[w309,w1,w0,w3,w2,w6],[w310,w1,w0,w3,w2],[w392,w4,w1,w0,w3,w2],[w660,w4,w135,w1,w0,w3,w2],[w431,w4,w1,w0,w3,w2],[w431,w149,w1,w0,w3,w2],[w661,w149,w1,w0,w2],[w662,w4,w1,w0,w3,w2],[w4,w1,w0,w202,w3,w2],[w4,w1,w0,w369,w3,w2],[w4,w663,w1,w0,w3,w2],[w432,w4,w1,w0,w3,w2],[w432,w260,w1,w0,w3,w2],[w664,w4,w1,w0,w3,w2],[w4,w1,w0,w119,w380,w3,w2],[w665,w4,w1,w0,w119,w3,w2],[w4,w433,w1,w0,w119,w3,w2],[w4,w433,w1,w0,w3,w2],[w425,w4,w1,w0,w119,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_26 : LevelN true s14_T 6 s14_d_6_26 := levelStep_fast (nl := 1353) (nx := s14_x_5) (decHints s14_P 978 [845091203247371195,12913293187330317132,1511224714871255899,16139772715904775019,3312908509563031237,9636324925023056101,13602523559452140767,16068858476535504369,12254230673475242804,17640859628641693467,5556839466907265629,1736156417036930333,6770510042291507200,17344962001936507130,2801606201146540122,16116101440195331899,17853921537693954261,7057622061793976909,6769438811033039035,11169083541281264925,15879118474182833631,15618522949528604955,6771227314562064199,9291015245772698893,16121848843297904596,214982970063057443,10799405673061745928,6769767521944319519,1394811807152937757,16112749150444040531,14258391590218103493,3269041633675819833,13042516008824714719,3473178129782192530,17375835078605419743,7765295972186434621,4463843149333820338,13712886620224860876,4463843675368939002,16491913158199294940,17878514204061065132,1145987965858569565,1356673190362815399,15411103923570819825,11952409778500492788,14258381012963684852,16244749323308916210,15411096227057185201,1968384409868262904,6769390371613253403,11825873942190874509,1991068369878199340,16265342835748907820,1986565494013084352,1953236046318315279,1953326721994579741,16071951906032524043,16076473676097240192,8336839437370638197,6999541543076995462,6769432911618105115,2179163568155259229,9033642291922646495,15411048592043077679,16162396472357113371,9300214774535225366,85022716773724289,16983076595887698097,1742360573184643072,13380412057093561848,1852276050516832537,16717898588977246287,6211403303369801222,3826795198379797349,13957135525882421043,8607311275208416781,6281282516603450193,4785156262015861,1257544587344360241,76562513028911927,16365557541397799456,11048985879338172965,815918522277323573,11615310106051425547,1962227162369581791,12003951843480522234,11068206511785501626,17886955713154460475,9836071666805217565,13170919537960881142,12921767488306909872,12950542400234283491,4259028272572752562,446790508083209146,3545306348924775264,16155310164663079683,3473140865725405505,11053297279158976819,1669596778467473542,16722265687564103537,6769925136701241025,3312278436499210717,10959808458433205638,6006290036022776123,7032812139367698867,7382159215606438699,13266092747213877527,46937169909374867]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := ((((s14_d_6_0 ++ (s14_d_6_1 ++ s14_d_6_2)) ++ (s14_d_6_3 ++ (s14_d_6_4 ++ s14_d_6_5))) ++ ((s14_d_6_6 ++ (s14_d_6_7 ++ s14_d_6_8)) ++ ((s14_d_6_9 ++ s14_d_6_10) ++ (s14_d_6_11 ++ s14_d_6_12)))) ++ (((s14_d_6_13 ++ (s14_d_6_14 ++ s14_d_6_15)) ++ ((s14_d_6_16 ++ s14_d_6_17) ++ (s14_d_6_18 ++ s14_d_6_19))) ++ ((s14_d_6_20 ++ (s14_d_6_21 ++ s14_d_6_22)) ++ ((s14_d_6_23 ++ s14_d_6_24) ++ (s14_d_6_25 ++ s14_d_6_26)))))
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_0 (LevelN_append s14_l_6_1 s14_l_6_2)) (LevelN_append s14_l_6_3 (LevelN_append s14_l_6_4 s14_l_6_5))) (LevelN_append (LevelN_append s14_l_6_6 (LevelN_append s14_l_6_7 s14_l_6_8)) (LevelN_append (LevelN_append s14_l_6_9 s14_l_6_10) (LevelN_append s14_l_6_11 s14_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_13 (LevelN_append s14_l_6_14 s14_l_6_15)) (LevelN_append (LevelN_append s14_l_6_16 s14_l_6_17) (LevelN_append s14_l_6_18 s14_l_6_19))) (LevelN_append (LevelN_append s14_l_6_20 (LevelN_append s14_l_6_21 s14_l_6_22)) (LevelN_append (LevelN_append s14_l_6_23 s14_l_6_24) (LevelN_append s14_l_6_25 s14_l_6_26)))))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1363 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := [[w19,w4,w1,w0,w3,w2],[w4,w1,w0,w40,w3,w2],[w4,w1,w0,w3,w2,w28],[w18,w1,w49,w0,w3,w2],[w18,w1,w0,w13,w3,w2],[w18,w1,w0,w3,w2,w5],[w18,w4,w50,w1,w0,w3,w2],[w18,w4,w1,w0,w14,w3,w2],[w9,w18,w4,w1,w0,w3,w2],[w91,w18,w4,w1,w0,w3,w2],[w18,w4,w38,w1,w0,w3,w2],[w18,w4,w1,w0,w3,w2,w10],[w11,w18,w4,w1,w0,w3,w2],[w33,w18,w4,w1,w0,w3,w2],[w18,w4,w1,w0,w7,w2],[w18,w4,w1,w434,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 1011 [3118236074161333557,17542412438372391220,16515514800750670705,9303953045165790518,16509705715460359297,18060330630646984847,2181434396700025057,6121594026035131642,17330404759804639220,11724159094053945106,5153521361281288439,3422267596208166174,17398516852907273820,1337307224923324820,4931777215509757535,11887162400568526511,6852499784267183345,3117252784663064431,5993826504419751060,4749114326794727301,9359672237867853854,73258428042254467,11165925608101584449,9484767755126436837,6411515059579180275,1022040332737725781,13472112817534291535,17678094538150232287,6144411022884427217,8714748220491023093,5193639204736802368,1163048277353203956,7946442127954871919,2234266337836095887,3670463795544936540,4544327436691269120,9238296579791983031,5976356427364376072,202907192578396383,12617708525815656577,12718282609026170893,9814937916543996384,12767294340562236805,9331811062998153857,13066458953334281499,9799926364513558321,9804814947263927028,7357505073617526784,79821181403491339,3389100399712182408,13327142537094930873,15050761141402228099,16075753416118519946,1288229606289607888,828812419572205598,3391691510784262273,11653656748680761693,8150775430300508683,9805270277093790551,80694949395409435,4688494461866560911,9807338609983993988,2453189783110928412,9808292397739742987,9621998951482192328,16077430109611685941,5207252844834501344,8453680147792923464,6130264500130230641,12819568568850649105,13189673367037942545,12257540445081603857,16203696927086326033,4059679365129153189,9349341457736523999,17998808019123047232,8148994291597614148,10209398243477538952,208304588289077534,5071586409019556964,12629300485221337412,9436136500229194822,3431929851362735844,4966242100814462885,16000709818905620228,372728891698155,461061533685818725,72181938628213600,1152979804460281909,36575112584753280,1172062005120806660,4096]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := [[w18,w4,w1,w0,w3,w2,w6],[w52,w18,w4,w1,w0,w3,w2],[w51,w18,w4,w1,w0,w3,w2],[w19,w1,w49,w0,w3,w2],[w1,w49,w0,w3,w2,w5],[w8,w1,w49,w0,w3,w2],[w4,w49,w0,w14,w3,w2],[w9,w4,w1,w49,w0,w3,w2],[w9,w4,w49,w0,w3,w2],[w4,w1,w0,w666,w3,w2],[w130,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w435],[w115,w4,w1,w0,w3,w2],[w4,w1,w49,w0,w3,w7,w2],[w4,w1,w49,w0,w7,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 952 [13526596068106960913,17550452378470430315,16121580126058822522,17356797491463910384,846165461608369652,8002319640969869887,16076630285721753231,18010140658090375152,16991533831799418637,5977493813639254171,434244480837965312,9247301597702325589,4615784254482153912,5331145336142596,34521328914676582,16000725083008867841,17225701291474752224,6130444672932583191,1154070697391233153,12836304302716706817,1227073785587044211,1225373759097005296,16369245788238323691,6148314073848296257,135985968322183656,288234985158357827,1458609192133768238,3473172850023719233,1289000586644173891,20053131223578047,4842517575968809024,6148396804075808051,2166763588719415568,8169038477485226160,1172140689835888915,9837411762289370128,7055001550600407173,612874956158031448,5899915519892479496,9869911537646830899,36178338674421940,1732619987539493128,1736150303789049880,432872251772436488,1202636404395391112,135053020221012159,36170086008512513,836526828344246751,4049272837167265841,10633890664136324584,135309410761650867,3702056030294777397,1973282199841539,3674999127609377183,246554500347921200,583242589427761288,16071964849415036672,9359357313599713297,7161706386004279326,2164842866210464563,4123382680684016307,9733707142817714481,13114938485612418437,1239390057058079408,3547942651467666307,2157532098474655507,612920661152676016,221203095090224957,1287766371119209969,4980488882685546677,810842220071764037,12998126297000476856,12694287569632428722,2523028482663980540,4629767685792867280,2806940199032181821,18085043209691204,850041099232771060,7349887077527128893,10417067763568472800,4908960006298148864,531957485465604]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := [[w17,w4,w1,w49,w0,w2],[w4,w1,w49,w0,w3,w2,w6],[w4,w1,w49,w0,w3,w2,w48],[w4,w1,w49,w0,w3,w2],[w4,w1,w0,w114,w3,w2],[w4,w1,w0,w3,w2,w158],[w44,w19,w1,w0,w3,w2],[w44,w1,w0,w3,w2,w5],[w44,w4,w50,w1,w0,w3,w2],[w9,w44,w4,w1,w0,w3,w2],[w44,w4,w1,w0,w7,w2],[w44,w4,w1,w0,w3,w2,w6],[w52,w44,w4,w1,w0,w3,w2],[w4,w1,w0,w77,w3,w2],[w79,w4,w1,w0,w3,w2],[w19,w4,w1,w0,w3,w132,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 941 [16429663790104230116,12961428173215515655,16068845696023134688,3819419725960708881,7500763939819553077,16073355247738926592,3475391190880252945,17650680270004681712,4899983756109026016,811849996579848372,828890192524917183,792947928977080504,17368988993800870187,835756052710904093,2157291309926232985,6139502797593527521,2181996116450704979,10676704514443457000,308269195537331348,6025620940071502916,430234868346979070,1289305340830572680,17313036325491136536,8154692129284952137,17735702351344574943,10255028755759198749,2182020488898899537,4938321478648600705,2167303518762312159,3120503154913959702,18023932573872469140,16507633521264907542,3766331030110220339,9503875522539623185,1157500202305668126,384245183232168420,8454687331437593941,16221473349830827861,17367081216188158771,3593712249677615318,9252803278910543185,9462996858687720326,7633795193958893576,830923511727932416,5226433085515497601,17728562560922553099,9806614626282530821,13722206277769916288,5063245339075554880,16088058749864462660,5557968873644640289,17358826453596479358,13092171309730452253,549242274383443376,1136892779901235679,2405284996915598774,5861277769938334642,17388773240227438065,17366161754918200093,14059660660794786262,17993234566383219167,5310888621272439673,496273304954732699,288257315582596358,76635962016035039,1662236946377737728,590498633598702048,3819949904592306478,7849777461977101571,6940152922622598659,11763929626297245178,16180577904515891679,194411286791979697,8367119415330328327,233095564089221036,3653179306111349427,2178125798305559351,16076476295965172599,11464798996434893889,4830097197628161544,12890596483199599428,4984995797757307682,4991468032149701445,1924351246150418436,109483]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := [[w19,w4,w1,w0,w132,w2],[w4,w1,w0,w132,w2],[w19,w4,w408,w1,w0,w2],[w19,w4,w1,w0,w3,w2,w42],[w4,w1,w0,w3,w2,w42],[w166,w4,w1,w0,w3,w2],[w19,w4,w667,w1,w0,w3,w2],[w19,w1,w0,w13,w3,w2],[w22,w19,w1,w0,w3,w2],[w19,w1,w0,w3,w2,w5],[w8,w19,w1,w0,w3,w2],[w19,w4,w1,w0,w14,w3,w2],[w19,w4,w0,w14,w3,w2],[w9,w19,w4,w1,w0,w3,w2],[w9,w19,w4,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelN true s14_T 7 s14_d_7_3 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 883 [4900816908347261747,3765628570407416500,3760579582460032067,12961415054791750708,12329506807582313137,10611399103162791904,5899659368617616414,7286246855202171141,4920538028090233314,3690122870122545971,4840880515446621107,12803929126734807150,3675785140483857920,1433048414617849771,3773791294836651795,1953155092202206005,14067755033749915013,16071466764276404529,2158122736237165137,5851189604678492085,16073403530103341363,12757572264801402449,1324585029902135578,12323842117227209183,17295337554593472991,14949168955518903837,12328993067559155209,12333965863046660523,3905518311373233721,3687088220452500267,4570643646778324767,11385910314323402804,3546337398899784369,8589406496278917168,3539324722329498417,12340391124768207664,7157717205575021377,4842291414889095907,16374528815245685555,16118329897596699523,3759947137020157281,7052430197109416771,16538718687900852047,5044882827540423987,6774439812497949700,4787853763364757988,3698952709152719876,3756884117736862467,2160410465337024756,4469669675431748549,19003834925099796,3752812681647939648,16081888441799095107,14918370944718099313,2674562328955637558,4555847620910900260,13399741469304096532,4933444851722165824,9261685898350812932,14767496728424767494,17592255033051904,6847732099127261237,9259824698694011013,137386263006413056,17717344681098346502,7928684486598911261,8205380423254016383,829086196256407563,6132589202091588767,9799926364469483062,9303265978865531572,28710984227363592,14917558795156709228,17294041337565282573,9158923432388220701,16076715002810319282,361982340527685761,17415514249689685790,12934864912850298909,16168732323192774129,14474773706700103157,1831645650361843]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := [[w19,w4,w1,w0,w3,w88,w2],[w110,w19,w4,w1,w0,w3,w2],[w19,w4,w38,w1,w0,w3,w2],[w19,w4,w1,w0,w3,w2,w10],[w11,w19,w4,w1,w0,w3,w2],[w33,w19,w4,w1,w0,w3,w2],[w19,w4,w1,w0,w3,w7,w2],[w19,w4,w1,w0,w7,w2],[w17,w19,w4,w1,w0,w2],[w19,w4,w1,w0,w3,w2,w6],[w51,w19,w4,w1,w0,w3,w2],[w19,w4,w1,w0,w3,w2,w48],[w72,w19,w4,w1,w0,w3,w2],[w4,w1,w220,w0,w3,w2],[w4,w220,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelN true s14_T 7 s14_d_7_4 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 962 [4746552243523634248,3110660891980067068,5678832732274238532,9530786658623243588,9572955712845349956,6425320249129795905,4995691831857201845,800245541464902404,11032459685786240072,4937108177241713481,811919084521960612,1391989913550080539,12734521277618542419,16073830009279291937,12921200148439175521,9358375580152267137,4904763019038294296,1910053011450868104,4746648329616730792,2459899839886599667,16108111288895737355,1665768704010471136,17806661410444817681,2157761505241694392,13007667068399520712,6130902344693809024,12754499058185361207,11651123528863519745,2236911473327651355,1979069416661392244,9804812593571473432,2165667929100757665,656954385099862917,6668081181898093576,2498102910386455007,16107275555374686386,584896279182441825,451556281502787595,3119183203780441184,16125993420262146859,3332738508772811153,9346282816775669061,12971504590179813403,4917930907889937226,17296366366032584800,7052357755840964893,15140526078075994116,16086862284260917252,11858505218206336881,2157228914494964191,17313010429629300825,16431915589891811613,16069413215150400514,4624704529265329505,52367144138326062,28711052946881358,7052486439459291682,14950013355471339526,689577997970190393,3473691972754866432,824685403073748469,10511308106615601824,8073463929638039045,5994414780060729715,12339882255166026544,153685749702778945,1153044650302389051,12682418030215434976,18406057874016912448,13198690728050109184,17983886697606380218,2158421264249375005,2160777041095079158,1985403400574681432,17341959926517201592,1817558777650805021,3682001770314244575,2157251165270848533,140812303535767850,11147165675019583967,4903090759587247257,7502417816889356767,5839196554711575316,9806737826841486910,9764565492326680038,16122413757848060296,9331773171274437537,1984486]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := [[w55,w4,w1,w0,w3,w2],[w55,w4,w0,w3,w2],[w4,w1,w0,w668,w2],[w4,w1,w0,w3,w2,w29],[w4,w1,w0,w3,w29],[w669,w4,w1,w0,w3],[w75,w1,w0,w3,w2,w5],[w75,w4,w38,w1,w0,w3,w2],[w75,w4,w1,w0,w3,w2,w10],[w11,w75,w4,w1,w0,w3,w2],[w33,w75,w4,w1,w0,w3,w2],[w1,w0,w13,w3,w2,w5],[w8,w1,w0,w13,w3,w2],[w4,w1,w0,w13,w14,w3,w2],[w9,w4,w1,w0,w13,w3,w2],[w4,w32,w1,w0,w13,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_5 : LevelN true s14_T 7 s14_d_7_5 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 857 [3119104767773534437,17417005114318518043,16530433259266337309,13106704604874808822,13411150838527303153,7385861736238276379,9159831148725134462,6137031841130998263,5180922239291190870,2443517693394674974,2202794766832985630,9104166722673664997,18357204375298209375,16108001441899047709,18136523381973842353,17936462916381297437,7497400424780004125,10676707892496958718,2190250836236789477,2158000335457481188,8453789207058571068,7630538618190067029,11664061236204659742,6141535470554652243,2184825544919752275,3316152847322052191,14321973876748108260,238132520472818446,8435517346393505795,1979232691423148709,840653733858279818,2161387469419455018,1095963547599874667,2160222224327158433,2157365919534721676,14117356195933366940,2160216950906061281,12808837794042158266,10024440688921047216,9621971741407910940,12811546731395019205,3834001839740797383,11307604947229244283,17849589858502933484,4666868641967361053,1993682990823235340,6131265924574060885,580388665900553013,13439174615068953162,13412328869861137905,12330285897167094256,14802239037704599466,6156960465439756202,6469311398112369900,7047787456195980373,12271957694365457500,9212708946388197020,836581193506212294,11285100503786702603,14599804249410673783,15122860913425444014,2158548356895419953,3806068577552949037,3905993342324135198,8301332796543284787,8518338102918246883,3768181055043285814,7126239553016640323,15122809640046419797,15123014010022993401,2180266815455703356,6146284421748219723,16275732268681393221,16139198422252276481,7052815019030082529,16069691551920842246,7934762716801427921,16275866245493426184,2160005845964775528,4050325322659227310,17298363483593651589,9652538136839900701,16275783861013504479,3712463312512247135,5423658537874486064,7358330158930852479,7392648536744027744,17578076046200533019,51334436727246621,6222374273339625580,13627315104312960566,5424647263142368819,337963001270547531,16118134542134361648,3517314619038956529,3459572929507834751]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_6 : List (List Nat) := [[w4,w32,w1,w0,w3,w2],[w73,w4,w1,w0,w13,w3,w2],[w73,w4,w1,w0,w3,w2],[w4,w1,w0,w13,w3,w88,w2],[w110,w4,w1,w0,w13,w3,w2],[w4,w38,w1,w0,w13,w3,w2],[w4,w1,w0,w13,w3,w2,w10],[w11,w4,w1,w0,w13,w3,w2],[w33,w4,w1,w0,w13,w3,w2],[w4,w1,w0,w13,w3,w7,w2],[w4,w1,w0,w13,w7,w2],[w17,w4,w1,w0,w13,w2],[w4,w1,w0,w13,w3,w2,w6],[w51,w4,w1,w0,w13,w3,w2],[w311,w4,w1,w0,w13,w3,w2],[w4,w1,w0,w182,w13,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_6 : LevelN true s14_T 7 s14_d_7_6 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 1095 [3256977068924482843,17522717607746089011,6926040149032508701,1165854723635747674,2318781079224160697,8431546919132705711,17415584624429621152,972828035692814279,16076619414140804891,206976401363827458,5311805146467598,16072539126352646879,7148722579122115346,13021245674188830293,5427169552270052164,995822382095416655,16096197068715924976,218726808058459922,1359859737983660208,3690005430203013179,9910596183541700712,4049730541196965931,1238824918048583811,9273729940492249137,796031983309416472,4966612898954612747,4991471924412739828,16118134561686467403,9661029944156718850,4950657433296194372,13342805931044332726,1359889042999785876,13020527418657184063,6072292981203055652,13351930769173247556,12731995962920375088,5450662063743322948,1983838795864076724,13021107962711715320,13020517409537438788,11769230964177548324,17358204103384764666,12980182482647561893,8319050898533147828,13021140372160700235,5425505266276904436,16105356671839219483,1220726978527565842,13412528459191988495,5113638689287839924,2157478972256014287,6006432870792552237,17428787750055849459,17632920914286882292,13961410309534745133,7520852098307730929,1382025308515873503,3665704894132838263,3665757670776974836,9822682786178477559,5425204635613998579,11960490646754423988,7256624132988970159,788611654529921759,3310483393008108255,3665731034798572003,4403951622140254895,13110505791733879263,4818652524799597441,17456760996761490608,8120589036690551853,3696144006967018207,3312101954682180787,8319050898533141364,13021195347794517835,11301253255441107780,206966893617912924,16107299490982996731,14172901554143332626,802216483398924745,3311477521912657739,4980495642999670724,4569431645914940741,15289144914214957061,4908471068611529547,11027503677677390662,6438340055434179252,4950694198146937524,4748483134183714379,18018862102430438,7398884181827001844,18163825636035190534,17631965135126594861,7234547249851654701,10705103620743179766,12827187281412620980,13012072804210590180,4630877324384964162,805597888351692356,17456761336887845599,17293857884008260653,7377008400739091757,6148221976509804544,84995264396591955,3311063679313506560,7445258458736648037,13135643737988221792,9596590295731020724,6608241034398356191,3688543085337986931,3311476491120497995,5436815826595761077,7353902542200550485,77369354844399200,5433135984204008208,16089954604814580582,13642211735923686482,4840037426579975668,4847056498044706379,307453830200769407,5422979580573619012,6103894156269271727,16137855368755359286,3310484371906277474,3797062459061586707,2572457310148453087,1324599913160242]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_7 : List (List Nat) := [[w4,w1,w0,w3,w2,w34],[w16,w4,w1,w0,w13,w3,w2],[w16,w4,w1,w0,w3,w2],[w4,w1,w0,w13,w3,w2,w48],[w72,w4,w1,w0,w13,w3,w2],[w4,w1,w670,w0,w3,w2],[w4,w244,w1,w0,w3,w2],[w4,w1,w0,w13,w3,w2],[w4,w1,w0,w3,w2,w245],[w22,w1,w0,w3,w2,w5],[w22,w4,w1,w0,w14,w3,w2],[w22,w9,w4,w1,w0,w3,w2],[w22,w4,w38,w1,w0,w3,w2],[w22,w4,w1,w0,w3,w2,w10],[w11,w22,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_7 : LevelN true s14_T 7 s14_d_7_7 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 966 [16427435869211945203,16090124841404538369,2751122452253635122,5056965700090211827,12919590705070880736,16084950434054351666,6224930520902349154,3311573851433726127,4950780297666188902,3690895483200057139,3311042939940233695,16154609972824694705,7124481531590687441,3906130778815606263,4624626595428488843,7124566392296858335,7880845109486824956,13463875663026640389,17540737425199674162,15234986153690064413,7887480604150951222,8006833759573982527,4840794257762859728,4818653019949576927,5971681860703439628,17631756565827739396,13024237358559249709,17601463852179336692,3311364347036496896,8277410166046919457,7226944962111517873,5416591387731555915,17739103575757245303,10716758670911679991,6072176432963074873,13074758182856045643,10829880768233680372,8277417737332242763,512831895413140984,17603238343687140420,4921098144622260525,12878488132456760395,8277417679798974324,6376631215847683184,16725885239129165950,5280825380675532898,4918006075686942763,280631032365859296,10707594172954771462,47056831807957828,13507103540002414704,4746869050071002609,4491871565884089630,5201160724338333011,6146188631965911838,8298807317360836197,3337699981802730291,16532835523267407440,16129411136878812674,2268785856269938,433196921306481736,10676707892451290688,6148351397680375184,384827214804571476,9430265138277114926,306248290140096705,5795640565329429572,6509423333401585237,1201335956521112451,6509502487870442176,4048162560908723027,16097416338605995622,12442397283779502978,6397507166985386180,1974318493071312155,73957599017468032,16097648317977088219,9430410367412233090,7351596472387251705,13271534584188595632,7380699259633173215,17656573820522103519,12758446540754191632,3850876252239044788,17370289906207641740,17926241368258693648,5073525709656291373,4939476931092098956,17857028444909444236,17906560370815983408,12835469163218384685,9246388602537172848,2157717117023049816,5890852208954448919,9430262273105278236,14020513832803773940,14380802355162306552,16097979289102901088,885963241022159250,15649441987919888580,7599915936874445,1222943918246962513,10445090546113916406,13295112779074586895,3312128291806510289,3313186759099534823,1137209438396992792,10158201001300758777,3310606282187121375,42]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_8 : List (List Nat) := [[w22,w33,w4,w1,w0,w3,w2],[w22,w4,w1,w0,w7,w2],[w22,w4,w1,w0,w3,w2,w6],[w22,w51,w4,w1,w0,w3,w2],[w4,w1,w318,w0,w3,w2],[w61,w4,w1,w0,w3,w2],[w4,w1,w0,w671,w2],[w4,w1,w0,w3,w2,w62],[w56,w1,w0,w3,w2,w5],[w8,w56,w1,w0,w3,w2],[w56,w4,w1,w0,w3,w88,w2],[w110,w56,w4,w1,w0,w3,w2],[w56,w4,w38,w1,w0,w3,w2],[w56,w4,w1,w0,w3,w2,w10],[w11,w56,w4,w1,w0,w3,w2],[w33,w56,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_8 : LevelN true s14_T 7 s14_d_7_8 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 1043 [11274486361069716853,2356712792773330958,14052229570242572466,7549056480705037657,16112772227460281076,14468316029575086705,7381170530566090232,10676704608145114180,3333301717021406356,4630829495629407840,5345199741102843460,3312350946468756271,16097631329778327417,12896017055012513442,505005372811033446,13498136181823552256,13474777096102049541,7386711530826742608,17844069977128407775,13153376215649712173,13009888609865182713,13904019448020769609,4278420797311579957,3483376810756960290,10131460858209636144,4692489078171149023,1080870945826803558,7107488958227805708,3855987499908631654,3544529767076410755,16597595719710683409,9833657656081037394,16380068898439329816,3106167517172096433,8192808348473336543,11736129777839153887,7151068809455611390,805568031327771454,3310625002351681499,3311186822351821611,16603414984522668875,5238494767442949063,7071814981357822787,3127234708847585566,12963114220557079014,16112522614550018875,3871745183678446258,3871738838095965683,16139665196172648035,3314564525561085362,16081278885813025548,16134759144272921538,11197732521115026882,13383003932427262971,16083252790295961522,3756884117742244018,3312875672618344692,16174482585784804267,16099293344219003713,5621618252552583106,18108891140839375843,10033554545200808756,16107989489119606501,4486228117892190642,543681268548602739,17997193330563255179,10017206836127312941,17910551075306227888,13013607485762972461,7595777135173657266,17365795209459253007,4970642776897032002,1109276389463573668,7574767943130484591,4924229593097543862,12662709986894963781,5303448931285893556,5743297075080211243,7258390021805917348,13220996671457962599,838270554365606017,6303541612232025915,13815373475580892067,5074058982674033327,11946436462451228602,8897972867555388155,14173636422555646088,795865145786020289,9779139325272468983,949696308883187816,3312048841076538140,13473639217975604636,7473296404096285615,16139581324614562939,11630013505715696338,5995810760681300401,18049201006170515114,6570173214742944677,12052178760047922090,12283473477964378847,13450777502212291277,6700061510103408303,18110774858441085663,6655308422426112819,9639028984435702598,2475866662414003704,14539692156986111426,14968553043773475269,1477]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_9 : List (List Nat) := [[w56,w4,w1,w0,w3,w2,w48],[w72,w56,w4,w1,w0,w3,w2],[w4,w1,w0,w14,w3,w222,w2],[w9,w4,w1,w0,w3,w222,w2],[w4,w1,w412,w0,w3,w2],[w4,w313,w1,w0,w3,w2],[w4,w1,w0,w121,w3,w2],[w109,w4,w50,w1,w0,w3,w2],[w109,w4,w1,w0,w14,w3,w2],[w109,w9,w4,w1,w0,w3,w2],[w109,w91,w4,w1,w0,w3,w2],[w8,w1,w0,w3,w2],[w4,w1,w414,w0,w3,w2],[w416,w4,w1,w0,w3,w2],[w4,w1,w0,w210,w3,w2],[w219,w4,w50,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_9 : LevelN true s14_T 7 s14_d_7_9 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 885 [8876015082275815439,8264866837818190660,7606596691565744123,12988398108788395881,3313237161893250383,4900186878570925917,144034276344287156,6224009388891755231,18121691028804351227,2253013356727246698,4939091928121614144,18118740739605143339,12992799042830626847,3833970954049159679,12682148648191918256,6944551382595371136,10971906874062603456,50186156591585545,23991563571997697,11026010023583199243,681057867516304,584060623982354443,73694081267971768,11408380183486287932,4510510255283125842,10847433035008607202,3357202792848746795,5959763326440906276,15195046303711232254,5661791549649711546,3310341126428762804,2620691178137263053,16509796638274021694,384257208438051512,1021737660672037599,4480510081526522591,2607188695840445151,10572514741783450910,10707077384717382718,16347796233367063326,27505939990990933,807610094222839814,11065391565009768928,17293834801910035120,16193272667074928544,16099474623358077057,9621953045146029778,14177613575156185797,5479473419763646490,5480329891195915180,12877133566460234589,2648312479369370000,9092194549158256395,3310628160136602335,10173060276493683645,18243509095366768328,16347874698472719980,792727934491352889,2500260689330580235,13164215227803396971,14318831999220648717,16071692675908490710,9802929797201943522,5882257264372352523,3102066920841008,18000925861462249515,11669354447913410093,795395510590507776,4750785172372972957,16527775518511195934,10368094614315167855,1093803549269062628,5037042301998904424,1231198921543664676,13012188136960291551,16077311176687836786,4918568778064990962,17370417121913099751,6858407131516780333,16465475994920345473,8206724159176515185,7455475301896860734,16069219884345845607,27452702427469810,239623169091104950,8376732828817227792,48240385]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_10 : List (List Nat) := [[w9,w219,w4,w1,w0,w3,w2],[w8,w1,w0,w3,w2,w5],[w8,w1,w0,w3,w5],[w4,w1,w0,w14,w3,w2,w5],[w9,w4,w1,w0,w3,w2,w5],[w4,w1,w0,w3,w2,w5,w10],[w11,w4,w1,w0,w3,w2,w5],[w4,w25,w1,w0,w3,w2,w5],[w4,w25,w1,w0,w3,w2],[w90,w4,w1,w0,w3,w2,w5],[w90,w4,w1,w0,w3,w2],[w4,w1,w0,w7,w2,w5],[w17,w4,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_10 : LevelN true s14_T 7 s14_d_7_10 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 970 [1990360075833570641,1154385321016634865,17500736307418374721,9304123331275354395,16096695058061845215,1360099279816233970,1537201278361341953,16081779593306830165,16073423302623036757,9219677091285700338,278959560250622943,8377861068747125042,17549128552526634871,8392303990603822073,5782045662065346420,505493187644651237,5261294201986740708,3332719817678405108,5860555374441726943,21406129943827203,1152942259503493377,17365881297012525073,1675941619624362045,9453112298599022961,4463104545411566464,3473125643277763040,4765935406602599923,17301547823146286583,293823810899030333,17645120934252975071,16136166498976051427,16096214644219053827,6945078953098983187,26177963441455200,16077306254979887212,3310289621163570625,9219677066951254636,17379730802135602551,1431888596077535549,16079953039438462458,2534954534141033491,3392300139964260219,2599753602828590887,6017742937340191268,5851041443486045016,1450792541484025717,2167728075456402711,17402717363701727711,279078966690741293,8581365484743653232,1261432461218430449,3313088173301710322,7079080439993727572,3987215489644241951,3680341769099628887,17515412317581542147,4746844825366499389,1431863769559299106,230492906967940602,16086491968420393743,2584911505867733027,3679743474786193785,1095081553774632752,17370280674746166065,13484867613366624317,13396848913121623537,5887864937190199185,1232598370656256113,16933853723333049841,17353000428350743519,233607803021812285,1689825356072009393,1681377726375670613,3472331599107969779,10393728708658656204,3687889418641736499,3737765654649581744,3699855766194586385,10965005638623528579,4073371196530538648,1372244056872596355,17343504682764669203,16190723237849609021,18020580041723713,2612688401266114624,16293463674247311940,4842459413218582277,6926013082147758660,2680731410985148416,3111497983756673577,7151135958908551860,307375364743889988,13924551833600402916,12889533296998032351,4613374894059552800,68]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_11 : List (List Nat) := [[w4,w1,w0,w3,w2,w5,w6],[w4,w1,w0,w3,w5,w6],[w51,w4,w1,w0,w3,w5],[w20,w4,w1,w0,w3,w2],[w4,w1,w0,w43,w2,w5],[w63,w4,w1,w0,w2,w5],[w63,w4,w1,w0,w2],[w50,w1,w0,w3,w2,w5],[w1,w0,w14,w3,w2,w5],[w9,w1,w0,w3,w2,w5],[w91,w1,w0,w3,w2,w5],[w1,w0,w3,w2,w5,w10],[w11,w1,w0,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_11 : LevelN true s14_T 7 s14_d_7_11 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 838 [8104071270724864575,3851490229587477471,17798560208738186544,1018903630626935101,16290104651073969936,17295518043806398209,3246816545669096253,3473793768445191214,7998395407923370933,537898810033016333,6643899410003738101,12837985730068083168,18245171835604033289,2307037075416802109,1688859057577760,12869882567762341894,16669922309587750953,463589554813564243,2441082346229596416,12985094939471902,8575786205761789958,578715935998017651,11024970402882401072,3994418013129802416,10100993641149366320,16155542019600560176,2269107303267515889,631950767179036865,17857088082532360030,3766192655927905297,16437578181799851076,16083025237454872353,163326147481712419,5270306690003304960,3333475184811368990,3680318255166714923,16079049430300635908,4463944786498169603,2459002862583341954,4890802079981036291,4765991704483614353,16287571379622899746,2450030628226068485,4890628201936846880,216180967789051379,3175759975473545219,16146181748378436321,639843204162652340,4464404315311640862,4890645743070396500,4692189034431373079,4463475018294173985,11834893314026385556,6934964100625550336,2788409103105462272,15293657278061825599,6043674518780527583,17461545578303667696,12818352916221932861,1536817176262938902,6043666877497365471,10754015940292001543,4463266508365779935,1636691044021043397,6043666876544712255,8087900756200336895,4612251304912093440,2161837630835589647,845953388109943,14845519141879833567,1504235354846543345,3347267525000764944,2843774762631501681,8603632271173607214,10826082187103059447,7196488395031995359,3327144034810931067,16102372133226811156,3553676294310297586,2314643358834759543,16226805158258159140,8581458723708681715,4463878799647563543,8349523623188330470,3980604225143389680,8583338019898466791,991]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_12 : List (List Nat) := [[w25,w1,w0,w3,w2,w5],[w1,w0,w3,w2,w5,w435],[w166,w1,w0,w3,w2,w5],[w90,w1,w0,w3,w2,w5],[w1,w0,w7,w2,w5],[w17,w1,w0,w2,w5],[w1,w0,w3,w2,w5,w6],[w1,w0,w3,w5,w6],[w52,w1,w0,w3,w2,w5],[w51,w1,w0,w3,w5],[w1,w57,w0,w3,w2,w5],[w1,w0,w3,w2,w5,w34],[w111,w1,w0,w3,w2,w5],[w20,w1,w0,w3,w2,w5],[w1,w0,w43,w2,w5],[w63,w1,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_12 : LevelN true s14_T 7 s14_d_7_12 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 855 [17758783321446286131,13025518435778393917,9745216837258505006,4810456103255087,1291156775086931441,3544849943246552561,14118968716514300211,15509830266327364575,285765215490137872,16123997086479844319,278985948651532675,16230418919811202545,3471775997810848053,1478270500734206943,2540913239194395422,16081850414667076387,2536705486526560803,13050854691519541810,1589194387789468127,16401550272585669297,16376201926292451586,1445656672304304129,17372377250750796306,3691228760008335933,16126271529165058097,3675236948251838339,6985990685539966480,4463225826436613087,12051058529047666516,16078451068132122368,2440984174574644099,5333351841881382702,4774858088636170767,16072929114485686799,17682221892754077251,9502314525793379901,16077860831597158183,6043567934974853523,17827004308057366793,16073360761895253565,17623675031898682003,16715178143254705213,16068849603117704961,10655278615878334099,4465163055078321703,17511789244131079984,4465112180668597053,10516859364442365828,9502314663232741154,13348100383614516728,4463832756871009247,4463077392501383880,10518007298397307097,10516085308623131615,16071235020956799474,3043852806262905907,8102555448456259447,80505154843157471,8096946426525901312,16285612685561131127,17575080108596070257,17429505962729818685,113679804829591357,72059665726173726,11808165148391547871,15375534371882614280,17826337956211588830,289130889880536893,17295795158461317664,16113324694480387941,3688502936603587987,3462922183358934016,5442052536524275715,16106629238611828555,16081861086285181299,16082686573709048227,16479519735031925667,3617571591270190641,8499239304994725682,3473342105054811107,17524085881331393332,17428986885125937965,18427182524833441805,16149415349477938749,3598303138814111289,72059053773392718,2449993523194245936,5622468509011738688,17858984193905480671,3980612952524634125,4465565540324077708,17510896117772181353,3675091766539508285,18033502525092392960,16079012793629599037,3681760806162005091,4677619272825537503,2375998411961737743,2171926067219375071,1111878538878657604,2171004666949918466,16078598603692737503,278979099008049315,11]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_13 : List (List Nat) := [[w4,w1,w117,w0,w3,w2],[w4,w24,w1,w0,w3,w2],[w4,w1,w0,w27,w3,w2],[w4,w1,w0,w3,w2,w5],[w8,w4,w50,w1,w0,w3,w2],[w8,w4,w1,w0,w14,w3,w2],[w8,w9,w4,w1,w0,w3,w2],[w8,w91,w4,w1,w0,w3,w2],[w8,w4,w1,w0,w3,w2,w10],[w8,w11,w4,w1,w0,w3,w2],[w8,w4,w1,w0,w7,w2],[w8,w4,w1,w0,w3,w2,w6],[w8,w52,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_13 : LevelN true s14_T 7 s14_d_7_13 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 989 [9504028863230215397,9304018897629077278,4806581168524265576,4933720022597716297,16509705719755486175,16536406340132070673,4465989405773868534,17594234042459298619,8154659123835263805,1276510027979645407,4486002209816228831,4907151039770386193,1926201372073178079,10038052367996178916,4466993446327465957,15798060917356356944,882142250055450096,3187973164627672568,5493815143052287560,307472095728981323,10105497555295454175,3485833705346479179,2181513628140593887,3843036497113855317,528458158857078101,9431613986273616926,3702934643549684292,5278979811113894755,3266886632264078379,9807544785284382192,837944473213208091,3820649240916722944,202711658840381616,4900516745122102785,9358812084373831159,14645132503739903112,17414390996284823212,72070430286662717,14542650460251160849,16074280903673731258,433435249270771139,14114032403517280273,1970062552486451918,15803364051406159285,15788231933536878005,8880519837383343608,13170426051896753654,4463943807601061888,386670542114250541,4464426087310573840,15267058966896828253,16069142666218944376,13671470378230871409,17234695316862913976,11330476193356383199,17682606295426454495,100773564138778785,13411610887513839745,1372986416959913984,8376732828817229136,16145430434175770384,5875861575213554,4463380078307799056,2172900799592471691,17373858578197206812,16076985482671677809,9219677066945767874,15266942501782770007,2843767468803219231,2179161746466273036,1230913262256923668,2078437691324708229,16333663886302098399,1458938762323131601,4765942912226719573,16126824145921106289,8071540684456078018,17471558014565867287,4464162835859234704,4464303817272607787,4910212858264175708,5148141333415674946,2613366809044311876,2614906790523184196,5035600337976442352,13492205160016372292,13526495370191698870,5981719633556547179,9736203070771803579,512892194175180731,4464012490601151991,17646193186837602110,16419893610089111101,538657215067971350,17324598245078484855,11608722270360770093,2172529461015021270,10029655174689411184,16305133896012465488,2171544331506172929,16316791996905096967,30726883073]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_14 : List (List Nat) := [[w8,w1,w117,w0,w3,w2],[w8,w24,w1,w0,w3,w2],[w8,w1,w0,w27,w3,w2],[w8,w1,w215,w0,w3,w2],[w1,w0,w3,w2,w5],[w8,w50,w1,w0,w3,w2],[w8,w1,w0,w14,w3,w2],[w8,w9,w1,w0,w3,w2],[w8,w91,w1,w0,w3,w2],[w8,w1,w0,w3,w2,w10],[w8,w11,w1,w0,w3,w2],[w8,w1,w0,w7,w2],[w8,w17,w1,w0,w2],[w8,w1,w0,w3,w2,w6],[w8,w52,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_14 : LevelN true s14_T 7 s14_d_7_14 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 840 [16236973634526450661,1780295410223300081,16244868964619116305,4747150574961509490,16419893693274739998,16419936624116199004,4467539906289072317,4939093359440682767,4465059426142731764,17803924905196625743,17938927478339891005,1942141129478741821,4921576633055048671,5900875444544028145,10040084044255059758,17921234552247677925,1174868512693288765,4633624781402539231,5412835615306806239,4995982307353822431,10398240567795404276,16450435912832779487,351274156767017141,6391704214376797181,10022964036899277653,2179895648781731039,6195547146880868347,17921797520544711749,4939116701627235117,16468409299171773188,2194416577317564673,2374560441867838431,16646201937290846071,10038617380690726721,17371184964536767711,3246300396652621629,1219963095337664525,5237917273346847745,1664273788121429764,207495508573350065,13911772118389918603,4465521288588169426,5616359345132121343,12759085038471916609,5515536128398130712,16240347470779192543,16245294682419044676,15817009089904336305,16077201905768549877,15825435755055880675,14822416991946540255,2611514954958712307,2788409058041859723,18092331486944891964,16132261089590100301,1781375344907853588,2656861094332369694,2656960550220914449,5930661551394769075,2656865400224682379,207452645976497942,17580398857281375115,2454814237907816448,9389425855337599264,423772869910532368,10236700682169125771,16076830657691186143,1519963972145393412,1235357518178227473,5616800374378623970,16252109666156406674,2460113432304831986,4545558181085388324,8092402127074176532,17441682338668493,1292900265808826855,2656875389695222338,17501584574599389714,8227651166573937229,17640386386806568055,278979370003234893,10030165035120036650,4760232547101984226,5617700535537648190,3180913056296373058,4463379159365864946,13519891813290195935,3476206196175986571,11474677026204040695,10068691965775403967,17430934010198286097,1239861002719711821,6782736688300117489,2605024019178464479,15274157185269113890,1077450001816946029,8206274332583059339,3696884308252340336,8698496570391537527,2656973276458823952,16684560604855433082,489251]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_15 : List (List Nat) := [[w4,w1,w421,w0,w3,w2],[w259,w4,w1,w0,w3,w2],[w4,w1,w0,w672,w3,w2],[w9,w191,w4,w1,w0,w3,w2],[w17,w191,w4,w1,w0,w2],[w191,w4,w1,w0,w3,w6],[w4,w1,w80,w0,w3,w2],[w9,w4,w1,w0,w3,w2],[w4,w1,w0,w237,w2],[w4,w1,w0,w3,w2,w70],[w4,w50,w1,w14,w3,w2],[w4,w50,w1,w0,w3,w88,w2],[w110,w4,w50,w1,w0,w3,w2],[w4,w50,w38,w1,w0,w3,w2],[w4,w50,w1,w0,w3,w2,w10],[w11,w4,w50,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_15 : LevelN true s14_T 7 s14_d_7_15 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 922 [3473216715179131704,4849798354335556144,3809913921098694184,8463022992369854085,2176670076972705070,447227527493547857,3347708009308629798,16653786967908102933,16662791350918385923,10614411992437304867,3819949904592307431,16145408955301180675,5652548048376426627,12867507799334520290,17829784414607275378,5616019192251720525,2467990210321281123,17870323169844728180,6919344656094872397,4524353178502848,11403875411332030481,2453091951713594946,16456753382003265010,8224140139233035307,8733850967979843335,6776849672716056438,2305860602742243810,16293518634745388830,7053704586924095237,4332238181420622702,18389568426434966325,2616012236674368589,6221272378810516703,3707354443028804454,5616226120108363251,3472365160278986084,13356879397842216411,5618316261611735953,36171420318768020,2611507312015225318,13143340335421906907,14145227768494295936,2093594432905117288,16590735362400217584,7112981196944055953,2188767204595591454,4890627789806141663,3552772499748175347,6792799536797769472,3178557133060924976,17367373236031250193,3840997715322279245,1351855056766833439,13583102297574768863,819244531242668738,9685103153426530480,12819564927226500319,5617147669685284480,3287892401279005939,11597534888729841800,2727194499543513497,12821951063704240657,13767337350542594792,10425835027552055680,13126745763378572134,7353000563746844850,4631071785795760520,9802958890433452827,3180300758974798635,13294828526286635547,5616464871305621680,16074138787473592084,17373593654108292436,13294937773260023117,1276553938268725680,16114267695018362079,5618820049551824468,9345400832873140597,5616483149016039707,9777464518169533476,1011940095138761567,13297024469739204887,9658949196778092679,16105075175145387958,8175828894913927508,12759085968165826993,17417813059523274257,5616299970602546253,17343839499532863684,9759599824194352961,1921375133811350289]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_16 : List (List Nat) := [[w33,w4,w50,w1,w0,w3,w2],[w4,w50,w1,w0,w3,w2,w48],[w72,w4,w50,w1,w0,w3,w2],[w221,w4,w1,w0,w14,w3,w2],[w258,w4,w1,w0,w14,w3,w2],[w258,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w14,w3,w2],[w9,w4,w1,w14,w3,w2],[w4,w0,w14,w3,w2,w10],[w11,w4,w0,w14,w3,w2],[w4,w1,w0,w14,w3,w7,w2],[w4,w1,w0,w14,w7,w2],[w17,w4,w1,w0,w14,w2],[w4,w1,w0,w14,w3,w2,w6],[w4,w1,w14,w3,w2,w6],[w52,w4,w1,w14,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_16 : LevelN true s14_T 7 s14_d_7_16 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 976 [6668235515793768584,9275278178669778143,17710902809699555339,2475866576134412506,830290188758474930,17610286153483424232,67730947821022208,2277020476549827421,7185053465988739771,12948886933859834383,11597245200687104240,6115783806466938079,12686475289780265213,299826047683344,17302572937455203025,17733065808279106893,5617126780095783169,2238747490197304436,2277020476549827344,12690880653411136187,9298544251512090896,12934455391139816990,6379535797336281568,840098551601107032,578862189114000401,792730317217097350,9295711864736474335,9259691690001817630,1732619975325647150,3834030264223152152,3716482562558079792,8301003062226660139,15870112116789969379,583242589427730435,13837891163431832446,9178478844452759146,7953656596003302905,12733474281326601752,13265379140102611296,4496110712397385201,9610451273784363819,1578624248557996830,16104342267201894120,9502909721834140802,7268540467810107438,16746785195676459190,7451330826753026081,1261375690368321160,797442927496335376,3312645876652444433,1203803332306016856,7268611934201896782,10830577765969759143,2356087056551529969,75172199230113560,2233979205284929008,13143276452008995842,10044399132686902880,2188949856628815883,3110592494987250443,804784287228074251,3110731222311512875,12732273230348599474,6917722584985509653,4661230727062232566,17319439124358553344,6940414257357870141,15442273774466293550,5616194233643874827,7268640523014765158,11990541872626972259,17344103994870008619,17704225279867225933,13136449257904753697,16191197919153163104,12683274675669741572,16117367383645749312,2164875038718035476,5617783921614283999,8421465269162370599,9430465180627640499,104776796633873254,2167047354594279596,6290953037302818015,17748110839411906584,1590586674901225318,7443870816427647547,8660983380228732695,3320949660702601399,17637438709410001375,1748486391766913360,8421616189342801694,7268684550462983674,1302189126390321434,1665794686660253457,2010378194255154974,1157426204037243238,76843788570856944,8147417523325638246,481]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_17 : List (List Nat) := [[w4,w1,w0,w3,w2,w31],[w152,w4,w1,w0,w3,w2],[w4,w1,w0,w14,w3,w2,w48],[w134,w9,w4,w1,w0,w3,w2],[w9,w4,w47,w1,w0,w3,w2],[w4,w47,w1,w0,w3,w2],[w79,w9,w4,w1,w0,w3,w2],[w9,w64,w4,w1,w0,w3,w2],[w4,w1,w0,w14,w3,w2],[w9,w4,w1,w0,w3,w163,w2],[w240,w9,w4,w1,w0,w3,w2],[w216,w9,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w3,w2,w15],[w4,w1,w0,w3,w2,w15],[w23,w9,w4,w1,w0,w3,w2],[w23,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w67,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_17 : LevelN true s14_T 7 s14_d_7_17 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 1050 [13238193526215782888,16733221414516953568,16216911434208030910,9419311655612112769,5873126612764497963,7021508091834347825,10489212334997893393,16275905184239463179,1203803332457016830,9333736665408608334,5616193344585908408,12757309157604790583,2760130476015291152,16190457200496389137,12834989959248612116,12879860487098949904,13191244704601840016,9275331707668771760,12898321474941685259,7785564845151096241,121909413894228763,5339862148703093983,16076470017875778364,12803975565492093572,16069330149098970881,5615994291679854724,14232746224036069446,9821778512420818419,16347870941533537503,7377037478518316809,12127613324900742664,16120720559433899776,6788561670033640580,15266972092258528816,230619691990868786,3707354443028804435,5617046330021531123,16071462454802309096,9080264959900643732,12707273532973047612,562669122449571921,26189269228713664,5616270800026309855,47654964707917977,1962474020317278235,17294061497894081759,2011224401813454141,10727294694273528288,4882962665461116938,17412287294672442591,7906077968166496845,1204368481366073190,16076443411291546847,16130553405916443009,5354205345601138707,8812971233816235504,9620680021949737020,2188768179588366515,1578096501042196072,9764569907620185702,5210088357961892232,12734508423900271839,12745390980930253232,9358321824622668578,17777590557224650194,7521488286834691056,1971846998462478008,795754733345008667,11880244148478941995,12761911710540947640,800263303759154673,13164686963046423310,12732158517334548257,7808584363668085664,1196354344496263601,11653712683704049627,2136077778510718175,1974914137055416497,4261033141944161503,1274931088351686939,5616416306475438513,8897716818866921336,1275661548488028433,13033411059308733663,3311132948173361424,1504005729185685423,1259615574031420922,3120415862383647611,7736932706539517151,16094543406740506235,10037950201933461172,13033148677009028319,16126068612920690139,8205295960888294836,4681414309424134077,4466430495396162411,15267023782632742673,13033167822124043766,16091577931720351582,17372711287443370436,16073677258330911040,1620013168583447492,17586410706280298423,13314012123390635085,16098037798120251159,13568772496019028676,5616749665229599083,17972506296014547932,5616868320171650125,17415909797659087115,12732158560273824845,17417817652629622257,13164497872807991885,13033411059307844849,1990623955498504624,18019214238576165855,3264534804080303437,15339008902714831283,10858937025598672372,5620392138389125403,16114355631389204235,7740303451362292209,16137591474700095823,1274819625477863379,15339097203152720305,1938783616367677349,10974694519464179377,17370766574511559903,4261033705594782797,2157520324895905649,5616511541532754248,166054350214467725,1756803385826283868,13288667706528423710,7785348081452404214,380702897]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_18 : List (List Nat) := [[w9,w91,w4,w1,w3,w2],[w9,w4,w1,w0,w3,w88,w2],[w110,w9,w4,w1,w0,w3,w2],[w9,w4,w38,w1,w0,w3,w2],[w9,w4,w1,w0,w3,w2,w10],[w9,w4,w0,w3,w2,w10],[w11,w9,w4,w1,w0,w3,w2],[w11,w9,w4,w0,w3,w2],[w9,w33,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w3,w7,w2],[w9,w4,w1,w0,w7,w2],[w9,w17,w4,w1,w0,w2],[w9,w4,w1,w0,w3,w2,w6],[w9,w51,w4,w1,w0,w3,w2],[w9,w4,w1,w0,w3,w2,w48],[w72,w9,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_18 : LevelN true s14_T 7 s14_d_7_18 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 1111 [7676025527684598,7197066713826108639,1156018493462571102,5617147669416775952,831071427116523496,17099590239023344427,7785360327500280312,9273449229266749659,1732581184534659374,10571685080181342475,1011902657961077606,799536683714404534,12804890393794841371,3110592721831770240,1975790625427142322,13410324459580754824,1220951127438856368,13147751073770989425,16073829803505715217,13822918416512651972,16077307171681132317,13141816682095930436,9642401492612639760,2025118453888221624,13297013260637279455,17883316893879677472,1294536371183007053,9275175727042431195,16492050460515964952,6737588129528045748,9574513574847974280,6507136951982247411,17802925500275931272,7948280573336689485,17428784934070772959,822869053989727732,11330480878601190897,16105023883564885215,13239427177810430692,12789059993199332848,822764475063371879,17644834548070871217,17415769738684194576,1153404290708432689,1950259166833612305,13605852301731006475,16073829803505715217,12759173908967527364,17402209887497752961,12802222963841056333,1945866687785363217,12761900697697786640,5616476228049301777,7717781175382514632,3120421805745971634,18048691036203758815,13366929626058678045,16100718250673698486,13407819583738213715,17644989050860293622,16076266608279215891,17906116342733018868,11279814562458404173,9732684180079806556,11479109994250821384,830503828182491016,9638002827536203960,4612824473048838462,11140054085949328230,11061600106757404121,2789612917683493147,7786073308794177024,6748303631288022704,18210335366968232731,7336559396189351757,1640953784440351499,5162496392893131628,12208180682770215398,17632963813277912569,45716994711510093,16099668137718320751,17821833370257853684,5617789748880850237,16115794768199837238,16090884259061825268,7338165561645312996,14318850551968718326,11723073951953498294,17484674828471115268,17786086735753468749,15037719060759625037,13101171828277162165,270750340477920720,7376969092202779615,16117508813076456971,7402511216182080500,17777079317141107041,15339233911488085069,2299071907782662012,10754015370029125107,15784466136545514463,17645013063577264480,5616276666102795764,3485207793693210876,798846762962777782,10037951210900425580,17832057636197453297,12836303570354503872,8149761463158103923,6772764045471580439,5616297012480184656,6919324192639508922,1585747821453017823,7356179669591384422,12821764972967710196,12877437962503785227,7763165579752824690,1988739712111310699,16112740045043392409,67672800566359425,9346858948248931083,9249820155114342427,1808488867524817163,1952620090003883487,12757578299788166623,1792535971725598205,15087341729754406385,17584293289840914613,7823511996656038145,14721688474993765273,1255481097889871633,818929652355608607,4273]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_19 : List (List Nat) := [[w4,w120,w1,w0,w3,w2],[w120,w1,w0,w3,w2],[w673,w1,w0,w3,w2],[w4,w1,w0,w402,w2],[w4,w1,w0,w3,w2,w108],[w4,w1,w0,w3,w108],[w4,w1,w403,w0,w3],[w91,w4,w1,w3,w2,w6],[w91,w4,w1,w0,w3,w2,w48],[w674,w4,w1,w0,w3,w2],[w150,w4,w1,w0,w3,w2],[w4,w675,w1,w0,w3,w2],[w4,w1,w0,w411,w3,w2],[w4,w1,w168,w0,w3,w2],[w1,w168,w0,w3,w2],[w252,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_19 : LevelN true s14_T 7 s14_d_7_19 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 760 [6801341654953309798,3545244276775661747,4049638984133107507,10633890657781245541,7435748508146545331,13251421346794572606,7170778377117326832,4463932758404827934,4495526317014769430,17345585933738620939,6275167664307134813,5180970812894733909,2202794617123954462,3127220122249225186,9804874489709079398,17365898896983400032,9389426799386101309,5859489045481017600,1765718966588925488,359839949677598849,1228087973643356939,17755038195018443531,16009716180916930760,6771749039665704976,9331881430839353521,1004597117012981734,16653785744836430029,2195054527024078433,7383526666299382758,707154133489882591,6768911422729424897,1081706209244737761,16072017101741685205,811785976339624469,3101741615127666446,8120192532225242923,4254610175101897575,1011913669704880443,13259263580464787471,69261583229389696,795748111791882486,3906101593401280921,8226744912571675440,5279418529161179874,2204520832013976553,6035361291318497762,15365211166921008607,15125742934445701221,8278304595119354549,4382334437558290492,10308526387444424463,16806908145574643160,3333201531085137365,4805873121790336579,13358524438953018693,10511527847186345618,12819810955035795998,13045708487804297696,810122268401535792,16816637480639605582,13348142324131963058,8278304594791710354,3545245298977794345,8494407936007960435,2441042477949580126,3109225589256611614,2843307895640199826,3716100764591419438,137111440695619841,16081834552109966083,13714841037480358693,1217343082008106327,425383741211177444]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_20 : List (List Nat) := [[w11,w4,w1,w0,w3,w2],[w4,w1,w0,w35,w3,w2],[w4,w1,w35,w3,w2],[w404,w4,w1,w3,w2],[w4,w1,w0,w82,w2],[w4,w38,w1,w0,w3,w10],[w17,w4,w38,w1,w0,w2],[w4,w38,w1,w0,w3,w6],[w104,w4,w1,w0,w3,w2,w10],[w69,w4,w1,w0,w3,w2,w10],[w69,w4,w1,w0,w3,w2],[w11,w4,w1,w0,w3,w10],[w4,w1,w0,w7,w2,w10],[w17,w4,w1,w0,w2,w10],[w4,w1,w0,w3,w2,w10,w6],[w52,w4,w1,w0,w3,w2,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_20 : LevelN true s14_T 7 s14_d_7_20 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 855 [1231197349363134801,8264829422665077535,2173775882908893560,4479045668456371175,17830911107757737847,13970071561884357213,17883218125968780792,6770508667308511967,16653787665558008674,2064020412199919523,2743571396131348385,16080144111082333982,2966062507319261477,8536141478235874783,2729049561390559038,16311471764515479035,3881855651336319458,1395538513078903312,16285312635430135271,1216217496120606321,16100982168525682673,16086420168517742994,4499633765783377748,16653908893979505385,17880099394030612099,16683428586369722669,8606908983559970699,2892496093352866530,4261164164107143966,802251111646060018,4769978249340379678,10533350671556158018,16078521655103759119,2460761872150689829,3881907306149683386,2194420560031064614,11786729062431105306,6771221273581056482,7445116451485507475,1273170553141093095,17717866443021623578,9761701855418082141,12835460912269090588,12839191356404863344,5618271700912705820,13634048769048754334,5210442528081534448,8583439795571133256,13238668513333082040,17907862185299718688,4049229838385398317,2198179623820194280,12917976881402365407,5034884438405013376,3906088962067675157,3653425983022052144,3330445138281832245,9223513048480706096,12733893318241466379,2453087508165955770,9172418600042460939,4489514780526250925,5034778880779608712,9832587184313142054,2157418503833879170,8897193108377140168,17585149946638497762,16097639614351680605,6771129104840127716,17345186590350369380,5034888447518246733,10571177554840862249,16192206334917251618,12875985613438524967,6769157298014171824,12740440214093040580,16072315994400612135,50677593456453924,12829383959160757771,803819166304706736,17347379638948651190,8530907847467141953,17420542242451426231,8224098820893570141,1539650899236321047,13221800905615611928,6769232800405395063,16075438534727726901,16713282106309702949,14390221126098125599,8598882355274875153,9322846481799426786,16102502055171287144,1225268107612745955,12817938818663585713,16075517600904739703,8278241797103625813,1]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_21 : List (List Nat) := [[w4,w1,w153,w0,w3,w2,w10],[w21,w4,w1,w0,w3,w2,w10],[w21,w4,w1,w0,w3,w2],[w4,w1,w0,w58,w2,w10],[w30,w4,w1,w0,w2,w10],[w30,w4,w1,w0,w2],[w299,w11,w4,w1,w0,w3,w2],[w4,w676,w1,w0,w3,w2],[w166,w11,w4,w1,w0,w3,w2],[w360,w11,w4,w1,w0,w3,w2],[w4,w1,w0,w188,w3,w2],[w23,w11,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w10],[w11,w33,w4,w1,w0,w3],[w11,w4,w1,w0,w7,w2],[w11,w17,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_21 : LevelN true s14_T 7 s14_d_7_21 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 865 [3312318025135677212,8680697688638820745,831049957572474808,1011940095138457624,827491686433911063,6771174664412104721,2054087135883659397,16491931778911196639,1012052656698122126,8894916075627830770,16073814560041197416,5618390293640941365,9538045564978694382,6187805923218231563,6771194294410721420,16086670811839455092,7544900816446894181,7340598598636894328,10621140949405971122,4962874765226455225,4471500567038287353,3665890642970836872,12733852710904344048,13131932549294110390,17908477822632059871,6769333242870401869,16098973968586709059,6769442807036229957,12782726435808075557,11758318917746996912,2441269721951297292,17431257528125655112,16323340959287410253,1300989807927799986,14221790278789756961,13394410667669237938,18357198878273990176,16297733189342835501,9603327171251003267,9719473755645075230,9380248015929431519,5624420792937609193,18172833720320753544,6115675142575085869,1374079345838317449,13410490134384546225,1950360519314551328,4733636267859842385,2166707625551110625,3977555756993157802,3113729188884329781,374136547625374611,1518190131977511230,13410490101903856049,1275678727013015984,12755004704123150815,12759166334159362817,2238765836198288145,17373705505345499571,12804334190112900701,7605656686903792,6778393645403976673,11736849716147327259,1375034850032825055,10439146350721233685,2264771951024647696,652453044766951955,12795167631516263903,6997219526175102482,16073836154040213275,16073822824161156197,4472550591982318532,16220577292144980251,14930241026550508193,9620680030558234545,8655482950690741891,7532384856726233646,2501797017627872760,16100782597781728041,8206154557154005813,16106253075269253214,10583182244860298720,16321595763694101167,2460191395054657718,7664367879514356330,11701581026358891042,3029284251924847451,11742256038506637950,2468520025424525026,13106308748969139698,12732836836242748080,11682980712294630562,13161441018138451878,17343560210429637088,809273698531609409,10444484014223592354,17946816193841323818,16116242175681020493,2453090365308187636,8493553702092699103,2]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_22 : List (List Nat) := [[w11,w4,w1,w0,w3,w2,w6],[w11,w4,w1,w0,w3,w6],[w11,w52,w4,w1,w0,w3,w2],[w11,w51,w4,w1,w0,w3],[w4,w165,w1,w0,w3,w2],[w165,w1,w0,w3,w2],[w315,w1,w0,w3,w2],[w4,w1,w0,w94,w3,w2],[w17,w33,w4,w1,w0,w2],[w223,w4,w1,w0,w3,w2],[w4,w87,w1,w0,w3,w2],[w84,w4,w1,w0,w3,w2],[w89,w4,w1,w0,w7,w2],[w223,w4,w1,w0,w7,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_22 : LevelN true s14_T 7 s14_d_7_22 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 825 [7054872398351368379,16713282106309025318,4465110389472236319,14807031691987902454,17370726114558034655,17399500443199033165,16289943767180330845,2819885012391255537,1632404303234377502,1272291776059019681,11736156526033836646,16075332728516566945,6771010167147197813,12278184320764549767,6771744654767813855,16080849441516061079,1661250122956090981,16078256249773323743,7508057060934754672,2765668742304170150,9303551411331166494,3039410196580342401,11606188910358012959,8609327907601478177,1231197348270444913,5935168059670470182,11736174118211293671,16291477941178720930,4026463496184487416,6783318460160227379,3690195460170266087,2995501931158513200,16321186299645490987,9083186396010782321,2174242321338663811,2173144385242747367,16527785627705287143,11479104414098478459,6806139859378839112,4818671320537006527,16095431720454204919,3568503816697364341,10003866449052856802,16323414311920231880,17717775000143867505,12867507799334529117,802399664970561394,16288163217533969074,2612618673473462849,2747796681019236530,17508380028446837538,16288163200354214492,4061669841528134034,7607346491736372308,4487606299318851222,307410548663338051,10512038049236511006,1968305344928357150,15943551516392075699,13430219631619074464,10838355303132737714,12805754811072585622,10428266215325978096,16335104407033814878,11049643500401234577,11037080799981307529,16749698944128870758,836753911916133553,11002098116068254185,10656091962989493912,4924789496225894942,7217936170337459700,16086367779950971209,4918568801509068610,17503535672618012144,10562034678844520541,6768910825629417550,2975019165820149912,16809967359082366046,2171272810463502914,8208132425]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_23 : List (List Nat) := [[w4,w87,w1,w0,w7,w2],[w84,w4,w1,w0,w7,w2],[w4,w1,w0,w7,w2,w6],[w4,w1,w7,w2,w6],[w52,w4,w1,w7,w2],[w4,w677,w1,w0,w3,w2],[w4,w1,w678,w0,w3,w2],[w4,w679,w1,w0,w3,w2],[w4,w1,w0,w7,w2],[w17,w4,w1,w0,w2,w6],[w17,w51,w4,w1,w0,w2],[w4,w1,w0,w255,w3,w2],[w1,w0,w255,w3,w2],[w680,w1,w0,w3,w2],[w4,w1,w0,w256,w3,w2],[w4,w0,w256,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_23 : LevelN true s14_T 7 s14_d_7_23 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 691 [741833756633325386,373229931554917370,12220867379221275359,11278666679887473574,16090792842002867682,12824349774859685530,9646500059716075049,835862931583273741,6771563029452733622,2157418503271754184,14653074852104096585,849841270061293049,13831926574460331231,834259045816065936,5544097138053037609,7395719151485937248,16077335565143391782,7349945604304293765,16313727103771495926,10799378322755575285,5286645922354781682,7392059938320012511,2964131488744203814,18397149562195579435,2608674067188932473,6771045350291309535,17717910105113354121,18200699456325875293,2462147583278045533,1000044473233596971,16457947784482927071,17529208510507902514,7305601877909174621,16317151878946827109,16824992881706133106,2189740643759173249,7197383972320322025,2500317116498109995,12819890386963476007,49541464299679825,7111718441126010464,16317151878946827054,16824995081266390642,2603716004066377793,7353862649960537698,4310208742053996130,17560139845227232527,12950420354885630928,2188919885031002354,17992043101496930306,20741207126893133,7160145504141369190,2411078398261413343,12872940414246626783,5358710525779402224,2500173315950503435,7125732565467705915,6768947906301600354,17447520147651813978,1292552823701400157,2171179081895386720,2766936910715560422,7147550433062368870,11952326801561608846,7306635090726497847,3110062246678390118,11952305350496442231,2174647213523866424,16597268476690125287,13799565263234342465,4060057015192399491,7342941247205437922,3110062246674720734,16287419397891320295,16653790693636324977,5]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_24 : List (List Nat) := [[w257,w4,w1,w0,w3,w2],[w257,w4,w0,w3,w2],[w4,w1,w0,w405,w2],[w54,w4,w1,w0,w3,w2,w6],[w4,w1,w0,w3,w2,w6,w34],[w36,w4,w1,w0,w3,w2,w6],[w68,w4,w1,w0,w3,w2,w6],[w68,w4,w1,w0,w3,w2],[w4,w12,w1,w0,w3,w2,w6],[w4,w12,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w6,w31],[w23,w4,w1,w0,w3,w2,w6],[w26,w4,w1,w0,w3,w2,w6],[w26,w4,w1,w0,w3,w2],[w4,w183,w1,w0,w3,w2],[w4,w1,w681,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_24 : LevelN true s14_T 7 s14_d_7_24 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 930 [10532557123205738577,8741054600884882,6801533978863337489,11952305444969412066,2189285010482532362,17356624997811909090,2189847962314998018,7362090352450105833,6769210319402788455,7761737501007902394,843671623738814566,16069049848971080671,5616089571941809317,8493634269776043911,819091795142663669,10799521922488055263,17059915493026675127,4469524520790346164,11952494440872141791,6769076600932860685,13105241123238305667,7736609896376524275,627652918484098544,337852633137405771,4272679420527066608,9596590272410734832,1229125703737617904,14114118770674480607,2160517456466158519,3737850517792734121,18065590672898198460,16136782270129224541,6772487911043365173,10799626812581601243,630675040427178416,3317381179569344396,4260975307240365825,17501088965420148592,18065590684294860349,18029561923546102621,16081331662421460829,12204191697904464837,18130361372260676320,6006779302128116480,3114583507223147379,17790069426958328659,11239853938675244605,16211612160504487931,17346471307830606263,16128302843921661709,5616046870284333715,13105241123375669203,17791460182662602236,14258180254944689245,8849841246997258792,17614949337018034791,8139991417282873165,8493585891196231162,16076650406654369561,3177674303052052165,1880827193002268127,1993454648685956881,3582011374723423733,18022230459405352731,14035203976389944621,17551617996285374706,15339008616562650685,1693113627409330676,11440795809199382807,3110857448136610233,1276513326235705201,12763136331506732529,6769217068403355889,10799399504787140885,963190990875070370,16077344752944726298,17561188588412017299,16213252995962362717,1736168193026448882,17639638626792463857,2692573209618885213,4272802567701224945,16073763862604861681,13474975908278826612,2571855611313964511,5618175522717430706,17623676002640597388,16132823992835750205,6773050860258586805,5617895147223781692,16086116741588914509,11952390517393110165,12776548405561368995,18136282491013634726,2407017279101427037,15411062225701532594,4890656242674257392,16076546584977071888,1230826163964605877,16081813931836966367,6769708344049932917,11378729261139877693,11316157273829844447,15411098596010990859,9765921782620521350,7532132631146146694,13972610318455047814,16192068637139742197,830967311298477585,822291695310215144,1005259712401367310,9096697178711253967,7377802407194255155,3653425983022064997,12474519280649450293,6770130557380414283,9236462705154870199,49551821047694213,16609660834196558081,9837975640359840645,129041852289]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_25 : List (List Nat) := [[w4,w135,w1,w0,w3,w2],[w4,w1,w0,w238,w2],[w4,w1,w0,w3,w2,w6],[w4,w149,w1,w0,w3,w2],[w149,w1,w0,w3,w2],[w205,w1,w0,w3,w2],[w4,w1,w209,w0,w3,w2],[w4,w218,w1,w0,w3,w2],[w682,w4,w1,w0,w3,w2],[w4,w136,w1,w0,w3,w2],[w123,w4,w1,w0,w3,w2],[w131,w4,w1,w0,w3,w2],[w4,w260,w1,w0,w3,w2],[w260,w1,w0,w3,w2],[w217,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_25 : LevelN true s14_T 7 s14_d_7_25 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 756 [122447719593870619,482122714533199888,3809920206493703937,10858937042055980547,14186181784362678555,7378887538797465076,6187683180713811553,7740308860608831253,2443517672050190577,7112980285281658430,16573540962448335542,2194277623519452705,7377290022492505531,15411165255402680802,9309501728332533232,12839329774553933414,17543621056356100386,3675837809699271606,9454073069621376482,3110635299746829107,8463801309707444882,16646115793102315014,16078698406392716789,6769199763265825749,11952322659210895424,16075794469100019317,4918568640592483589,17848756548121036263,16653792150317671725,3347268013318413958,2778005048574510968,8587002822244086456,16648451190254172006,3312993543191205143,7020674087456530357,2965939979130368273,13424652014590584619,8549484856896601633,15411092766355724638,12891883332428641852,16815954211440903490,2171272810499155011,3725949269201535721,12731903793184355643,11749635439082413553,16085560142874943977,12776310517788818901,5616471569953662754,5661066371498970053,16800993023556664865,17899725586419647873,3111585717580000605,2158042748511498866,3314419696089903081,16777401715428288861,10511976774913638033,4274957538156690206,2206717497187743758,3109210748852316987,1296493392506004146,1293503820390699487,8421450875676823567,16301674472467881470,4922032606615920273,5274916054830957620,1035251076378992889,5288073906705630003,13211123876034308395,16664137888193650178,3472329403082415761,16073475843705872633,2374216270547061765,5617490100827886055,10513405466734621157,8206054446]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_26 : List (List Nat) := [[w4,w1,w189,w0,w3,w2],[w4,w312,w1,w0,w3,w2],[w4,w1,w0,w119,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_26 : LevelN true s14_T 7 s14_d_7_26 := levelStep_fast (nl := 1363) (nx := s14_x_6) (decHints s14_P 184 [8277348076268049128,16653907598406185157,10995785184320199059,9432190772062709566,3346938869719414934,1833502840265566507,16114173083901039381,11066442828007667314,10572589010347168097,1202790053977729838,16806998304158146033,16073799100661187058,12691033211128099489,5646939554731908953,1225528747598090131,16564061712061306335,10960360575592167446,9011578136690597135,8264876139350243646,42536336974374699]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := ((((s14_d_7_0 ++ (s14_d_7_1 ++ s14_d_7_2)) ++ (s14_d_7_3 ++ (s14_d_7_4 ++ s14_d_7_5))) ++ ((s14_d_7_6 ++ (s14_d_7_7 ++ s14_d_7_8)) ++ ((s14_d_7_9 ++ s14_d_7_10) ++ (s14_d_7_11 ++ s14_d_7_12)))) ++ (((s14_d_7_13 ++ (s14_d_7_14 ++ s14_d_7_15)) ++ ((s14_d_7_16 ++ s14_d_7_17) ++ (s14_d_7_18 ++ s14_d_7_19))) ++ ((s14_d_7_20 ++ (s14_d_7_21 ++ s14_d_7_22)) ++ ((s14_d_7_23 ++ s14_d_7_24) ++ (s14_d_7_25 ++ s14_d_7_26)))))
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_0 (LevelN_append s14_l_7_1 s14_l_7_2)) (LevelN_append s14_l_7_3 (LevelN_append s14_l_7_4 s14_l_7_5))) (LevelN_append (LevelN_append s14_l_7_6 (LevelN_append s14_l_7_7 s14_l_7_8)) (LevelN_append (LevelN_append s14_l_7_9 s14_l_7_10) (LevelN_append s14_l_7_11 s14_l_7_12)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_13 (LevelN_append s14_l_7_14 s14_l_7_15)) (LevelN_append (LevelN_append s14_l_7_16 s14_l_7_17) (LevelN_append s14_l_7_18 s14_l_7_19))) (LevelN_append (LevelN_append s14_l_7_20 (LevelN_append s14_l_7_21 s14_l_7_22)) (LevelN_append (LevelN_append s14_l_7_23 s14_l_7_24) (LevelN_append s14_l_7_25 s14_l_7_26)))))
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 403 = s14_d_7.length := by decide +kernel
def s14_d_8_0 : List (List Nat) := [[w18,w4,w1,w0,w3,w2],[w4,w1,w49,w0,w3,w2],[w44,w4,w1,w0,w3,w2],[w19,w4,w1,w0,w3,w2],[w75,w4,w1,w0,w3,w2],[w4,w1,w0,w13,w3,w2],[w22,w4,w1,w0,w3,w2],[w56,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w222,w2],[w109,w4,w1,w0,w3,w2],[w219,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w5],[w1,w0,w3,w2,w5],[w8,w4,w1,w0,w3,w2],[w8,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_0 : LevelN true s14_T 8 s14_d_8_0 := levelStep_fast (nl := 403) (nx := s14_x_7) (decHints s14_P 972 [7301973222481851109,3671934715794379445,6638092949740942677,9175226962431659886,284060486656619775,5748269072721920143,6782233152458810360,3834098162993676085,6142170303988843845,13279095491261954053,7705680898447999296,3968432755342226531,13040822838300185487,5719361555456896832,6148696987852025425,3410723231581416278,5728105314290980183,1289306780235421020,17613318953532409880,6147536035151495512,17488709780850798691,13524108704703229924,8014031824902107826,1654324367118010613,3838550339516776245,18207939975971821167,12657635045656173837,9725856770497240909,17350385891736008948,17648187320063544589,5899960763312039384,6220946689912528670,12876324933033612587,16532166631814536786,13798561134072094577,18005636631274870097,2181966317156396843,7302118008478220789,8024817360320152878,17356701165161412154,16132724082204413425,16095598936194937840,17356675017179350768,18154255724252696057,7994135004525809421,17488767903026858863,134962813544632349,4491779736972773172,10085055585827881439,2158725240997892789,7198199105560335776,17996214054697169893,1287937076991247897,4927520592947650032,7053834513309310454,17754967770084576246,14697891195470045469,7380765810793558502,4991507183751615319,16087392501117177653,18307659206980533009,3239220579636727609,16335996394550936901,4764232944636470354,3106960575411905200,2636463503826925867,11067475012174424862,6134429724977576340,6278544913141456725,8454704923187263061,5932663663333914085,18023932636667436885,2170984305313690141,3326785876334816043,6710890477474764121,6148996055244595029,16534212545739041622,4689124561553319291,17680697023118042910,17683089014176150324,17559567888947213083,6134171132835722740,2157275342080439639,5545974188603465539,17551405124618778527,12906747199221068600,17857649882004840228,17537136757190943517,17488730965935154027,2159795655242621981,11311018429533773620,17447524966499566047,14950334341528287008,2454331996021988858,16122032379577446255,5899659398998782545,8225620155995332085,2157823397719831055,16086398753186422693,11481184331759967057,5959763781060285785,17678271161997532661,6191311860973000054,6804774049634669893,17393428453247537013,2158176258756978205,16101569704416790342,16093407073305228897,14939635517021444193,16140054919061460062,2161553960427453793,8205302463562130439,17804968084904027250,127712926586653]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_1 : List (List Nat) := [[w191,w4,w1,w0,w3,w2],[w4,w50,w1,w0,w3,w2],[w4,w1,w0,w14,w3,w2],[w9,w4,w1,w0,w3,w2],[w91,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w88,w2],[w110,w4,w1,w0,w3,w2],[w4,w38,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w10],[w11,w4,w1,w0,w3,w2],[w33,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w7,w2],[w4,w1,w0,w7,w2],[w683,w4,w1,w0,w3,w2],[w17,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_1 : LevelN true s14_T 8 s14_d_8_1 := levelStep_fast (nl := 403) (nx := s14_x_7) (decHints s14_P 994 [2159326474829684599,6194533642492409719,16513426021206681463,8598855227081569585,8368322144113854293,11490854313536922654,7374317963552640636,17343909610166092879,18288991577800999453,7111718345906378269,7362025425585954710,1737816019613261302,4043654680066257638,2158774392381635359,9808271676166479720,10340985497118571295,16098609440889424633,18123011944900745857,17369043409222486045,7052362267300414237,7313643442165118494,2270341434474761006,7313608250937610719,2157424509222752735,16097432831296140857,3137051363625342609,8685506279317043313,6526242597962374923,18271631218103259615,9171570085697019874,10421856390065233397,8260128568920613343,17699673519965839839,16573105305540323869,3246516785810963759,17591587211648646134,5989208275975774749,18402234838497575391,2159009778991802141,15754118824539313802,15716996046766349813,17415946900233254527,7347124841966086941,2158867655839025142,11177363293044364923,17950774627879834086,2192041217504752102,12817186393992604459,614547745398005357,16069137185537831398,16573371831954569281,1736150303797550578,16072052325113355880,1005614384951636161,10572514773232907359,2603715835509184917,16336977101794582002,3139768375894223761,16297434108602706190,10440110481263997617,10647036827700205975,10719094425887356313,8762080287863781017,13782968551485685940,4043654277456061119,3139258188950527755,16289004811309015566,17824154373388952241,2267417405549931549,1007083241637540120,16095427333962506111,13970056221646289089,10912986865656536698,8607138338945417695,8206151853068812767,17014022020532126175,17906645607599169399,16221397132378292019,17960882310585459211,5823681471501514269,3251020389728925944,14564077703251984863,2159337354203865567,17441085056899553244,8500365204858752285,2159591271930778079,2858974297255274617,9881667042470988658,17428119104683741739,1579951977312259101,8436771583372022239,16276002393464889207,2964129551634537971,287455482949479193,2160022339402149649,11489842781324812033,2818677643004878327,17761925479581359607,2157636615181300087,7934764483637409597,17933860897149633010,8926661655293566493,8673878035439908642,8538050252892927262,10923247209021432287,16106834348383630007,2085467754861559008,16325161129875501538,16692577598386941553,5472119200313659205,10777873366620627638,7071814981504701849,10440107113780974047,16081959955148749099,7269572989218071537,13334643249595426338,17406299488757846242,14919852363672801204,2159921262856638943,6205396717066383967,12817008273180029407,17473718037037309794,17730156229002480925,10532496620261445405,7374194410893235858,13122973827726711542,289486457161562098,2189352098408346086,1021016267292810795,16337792527965250150,5066144327261531969,8205303382965826015,2158978071197245291,7673990957205938156,12338590175]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_2 : List (List Nat) := [[w4,w1,w434,w0,w3,w2],[w4,w1,w0,w3,w2,w6],[w52,w4,w1,w0,w3,w2],[w51,w4,w1,w0,w3,w2],[w4,w1,w0,w3,w2,w48],[w72,w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_2 : LevelN true s14_T 8 s14_d_8_2 := levelStep_fast (nl := 403) (nx := s14_x_7) (decHints s14_P 416 [17730722268985756767,2171832586238042157,206994071383073767,16302580963163799397,207049458517941873,7448504522225950312,16088819670524749598,17739993387989167312,6700848131519488720,2159020682399054799,206981976761694039,18159322229494475770,7346938755315267155,17857038797879582198,16275883837695720477,1360069692814974841,7646532805705932272,17428691075613201119,8066474496109883176,2503173950790919798,3311924626714251513,7372724601284355649,16111173233178390006,1359917948082218770,10439095860425942008,8511226403759784483,16097666694786743199,9015633853484770192,7706185793428709855,10461289593333512062,8624725292192764639,8633732501535272439,7113320811980133087,13183968011123175270,17828897093354525151,16653790837374838732,206926037093588465,17651282794940692064,2818737721365296362,16225899195705946690,17776235052933874143,2481732679602211869,12691952091213782935,11054492272424620722,12878392964152162665,3313065588113157010,16112072019391146290,16111229793488966946,1449644039188616994,3111130136262793460,12816984501749201182,3110613445710326551,16337104701620282041,0]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8 : List (List Nat) := (s14_d_8_0 ++ (s14_d_8_1 ++ s14_d_8_2))
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := (LevelN_append s14_l_8_0 (LevelN_append s14_l_8_1 s14_l_8_2))
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 36 = s14_d_8.length := rfl
def s14_d_9 : List (List Nat) := [[w4,w1,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 36) (nx := s14_x_8) (decHints s14_P 44 [18167487856431462175,8430596851546476340,10306751900929236779,8357607114907043313,16569463397485727531,12626112787535625519,17888169056916533943,80207179361269]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)

def s15_T : Nat := 137649987242173676
def s15_R : List Nat := [0,1,2,3,4,5]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,3,11),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,10,[5,0,2,4,1],false) := mkSlice (w := 8) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,10,[5,0,2,4,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[2,13,19,22,29,32,37,38,41],[0,12,15,17,18,27,30,36,45,57,61])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8192,524288,4194304,536870912,4294967296,137438953472,274877906944,2199023255552]
def s15_QM : List Nat := [1,4096,32768,131072,262144,134217728,1073741824,68719476736,35184372088832,144115188075855872,2305843009213693952]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_10 : List (List Nat) := [[w4,w1,w0,w3,w2,w684]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_10 : LevelN true s15_T 10 s15_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [192480]) s15_cfg (LevelN_nil true s15_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 11 := lowSearch s15_B s15_l_10 (by decide +kernel)

def T_raw : Nat := 18309094086467377939
def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s15_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 19) (by decide +kernel) (by decide +kernel) s15_B (by change LowN true s15_R s15_T 11; exact s15_L) h hlt

end PEqualNP.Outside.V_meta_128711__k13

theorem PEqualNP.Outside.V_meta_128711__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18309094086467377939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18309094086467377939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128711__k13.upper, PEqualNP.Outside.V_meta_128711__k13.lower⟩
